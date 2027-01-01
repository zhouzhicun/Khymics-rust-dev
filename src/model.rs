//! Join runtime registration with metadata. Never guess a method by address
//! when more than one managed method shares that implementation.
use crate::{
    graph::{Reg, V0, bit},
    input::Inputs,
    metadata::{Metadata, MethodDef, TypeDef},
    native::{ExceptionError, FunctionFrame, Native, RelocationBuffer, TypeInfo},
};
use anyhow::{Context, Result, bail, ensure};
use std::{collections::HashMap, sync::OnceLock};

pub(crate) struct MethodBody<'a> {
    pub start: u64,
    pub bytes: &'a [u8],
    pub frame: Result<FunctionFrame, ExceptionError>,
}

mod float_record;
mod source_names;
type Hfa = (u8, u8);

#[derive(Default)]
struct ArgRegs {
    general: u8,
    vector: u8,
    mask: u128,
}

impl ArgRegs {
    // AAPCS64 C.1-C.3: an HFA must fit in full or pass on the stack,
    // consuming the remaining vector slots. Integer slots are independent.
    fn assign(&mut self, vector_lanes: u8, pair: bool) -> Reg {
        let (next, base, n) = if vector_lanes == 0 {
            (&mut self.general, 0, if pair { 2 } else { 1 })
        } else {
            (&mut self.vector, V0, vector_lanes)
        };
        if n > 8 - *next {
            *next = 8;
            return u8::MAX;
        }
        let first = base + *next;
        *next += n;
        self.mask |= (bit(n) - 1) << first;
        first
    }
}

/// Method definitions sharing an implementation, in declaration order.
/// Most addresses have a single definition and need no separate allocation.
#[derive(Debug, Clone)]
pub enum AddressMethods {
    Single(usize),
    Shared(Vec<usize>),
}

impl AddressMethods {
    fn push(&mut self, id: usize) {
        match self {
            Self::Single(first) => *self = Self::Shared(vec![*first, id]),
            Self::Shared(ids) => ids.push(id),
        }
    }

    pub fn as_slice(&self) -> &[usize] {
        match self {
            Self::Single(id) => std::slice::from_ref(id),
            Self::Shared(ids) => ids,
        }
    }
}

impl std::ops::Deref for AddressMethods {
    type Target = [usize];
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

/// Both IL2CPP table indices are u32. A shared native entry can still have
/// one MethodDef while being unsuitable to prove an exact instantiation.
/// MAX is not a row index in a table with a u32 count.
#[derive(Clone, Copy)]
struct Specialization {
    method: u32,
    spec: u32,
}

impl Specialization {
    fn merge(&mut self, other: Self) {
        if self.method != other.method {
            self.method = u32::MAX;
        }
        if self.spec != other.spec {
            self.spec = u32::MAX;
        }
    }
}

// Build both indexes from the final entry points. The lookup must preserve
// definition order for aliases. The upper bound must also include generic
// bodies that were not selected as representatives of their definition.
fn address_indexes(
    addresses: &[Option<u64>],
    specializations: &HashMap<u64, Specialization>,
    parallel: bool,
) -> (HashMap<u64, AddressMethods>, Vec<u64>) {
    let count = addresses.iter().flatten().count();
    let by_address = || {
        let mut map = HashMap::<u64, AddressMethods>::with_capacity(count);
        for (id, &address) in addresses.iter().enumerate() {
            if let Some(addr) = address {
                map.entry(addr)
                    .and_modify(|ids| ids.push(id))
                    .or_insert(AddressMethods::Single(id));
            }
        }
        map
    };
    let bounds = || {
        let mut entries = Vec::with_capacity(count + specializations.len());
        entries.extend(addresses.iter().flatten().copied());
        entries.extend(specializations.keys().copied());
        entries.sort_unstable();
        entries.dedup();
        // Retain only a compact index when many definitions fold together.
        if entries.len() < entries.capacity() / 2 {
            entries.shrink_to_fit();
        }
        entries
    };
    if parallel {
        rayon::join(by_address, bounds)
    } else {
        (by_address(), bounds())
    }
}

#[test]
fn shared_and_specialized_bodies_constrain_both_address_indexes() {
    let addresses = [Some(0x180), None, Some(0x100), Some(0x180), Some(0x180)];
    let specs =
        HashMap::from([0x140, 0x180, 0x120].map(|pc| (pc, Specialization { method: 0, spec: 1 })));
    let verify = |parallel| {
        let (map, bounds) = address_indexes(&addresses, &specs, parallel);
        assert_eq!(map.len(), 2);
        assert_eq!(map[&0x180].as_slice(), [0, 3, 4]);
        assert_eq!(map[&0x100].as_slice(), [2]);
        assert_eq!(bounds, [0x100, 0x120, 0x140, 0x180]);
    };
    verify(false);
    rayon::ThreadPoolBuilder::new()
        .num_threads(2)
        .build()
        .unwrap()
        .install(|| verify(true));
}

// One immutable image and one lifting convention per cache. Keep a small
// number of complete short bodies, never a slot per registered MethodSpec.
// Callers still prove their own join edges, operand uses and live outputs.
type Getter = (crate::graph::Graph, String);
const GETTER_SLOTS: usize = 16;
struct GetterEntry {
    key: (u32, usize),
    body: Option<Getter>,
}

#[derive(Default)]
pub(crate) struct GetterCache {
    slots: OnceLock<Box<[OnceLock<GetterEntry>; GETTER_SLOTS]>>,
}

impl GetterCache {
    pub(crate) fn lookup<'a>(
        &'a self,
        local: &'a mut HashMap<(u32, usize), Option<Getter>>,
        key: (u32, usize),
        mut build: impl FnMut() -> Option<Getter>,
    ) -> Option<&'a Getter> {
        let slots = self
            .slots
            .get_or_init(|| Box::new(std::array::from_fn(|_| OnceLock::new())));
        let entry =
            slots[key.0 as usize % GETTER_SLOTS].get_or_init(|| GetterEntry { key, body: build() });
        if entry.key == key {
            entry.body.as_ref()
        } else {
            // A colliding MethodSpec uses the caller's original local cache.
            // Thread scheduling can affect reuse, never the selected body.
            local.entry(key).or_insert_with(build).as_ref()
        }
    }
}

// Metadata includes every registered type, even for a single-method
// recovery. Allocate pages independently; recursive lookups only
// take place after the page itself is initialized.
const TYPE_PAGE: usize = 512;
pub(crate) struct TypeCache<T> {
    len: usize,
    pages: Box<[OnceLock<Box<[T]>>]>,
}
impl<T: Default> TypeCache<T> {
    fn new(len: usize) -> Self {
        Self {
            len,
            pages: (0..len.div_ceil(TYPE_PAGE))
                .map(|_| OnceLock::new())
                .collect(),
        }
    }
    #[inline]
    pub(crate) fn get(&self, index: usize) -> Option<&T> {
        if index >= self.len {
            return None;
        }
        let slot = index / TYPE_PAGE;
        let page = self.pages[slot].get_or_init(|| {
            let n = TYPE_PAGE.min(self.len - slot * TYPE_PAGE);
            (0..n).map(|_| T::default()).collect()
        });
        page.get(index % TYPE_PAGE)
    }
}

pub struct Model<'a> {
    pub md: Metadata<'a>,
    pub native: Native<'a>,
    pub addresses: Vec<Option<u64>>,
    pub address_map: HashMap<u64, AddressMethods>,
    pub image_of_type: Vec<usize>,
    boundaries: Vec<u64>,
    hfas: Vec<OnceLock<Option<Hfa>>>,
    pair_sizes: TypeCache<OnceLock<Option<u8>>>,
    info_cache: TypeCache<OnceLock<Option<TypeInfo>>>,
    byref_types: OnceLock<HashMap<(u8, u64), i32>>,
    pub(crate) type_ids: OnceLock<crate::native::TypeIndex>,
    pub(crate) fields: Vec<OnceLock<Vec<crate::infer::Field>>>,
    pub(crate) instantiated_fields: TypeCache<crate::layout::FieldCache>,
    pub(crate) constructed_types: OnceLock<crate::layout::Constructed>,
    pub(crate) split_q_words: bool,
    pub(crate) unity_math: OnceLock<Option<crate::emit::math::Unity>>,
    pub(crate) binary_operators: OnceLock<Vec<usize>>,
    pub(crate) fully_shared_methods: Vec<(u16, u16)>,
    pub(crate) reference_owners: Vec<u8>,
    callback_names: HashMap<u32, OnceLock<Vec<bool>>>,
    pub(crate) layout_ctors: HashMap<u32, Vec<(u32, u64)>>,
    specializations: HashMap<u64, Specialization>,
    static_sources: HashMap<u32, u64>,
    pub(crate) property_sources: HashMap<u32, u64>,
    pub(crate) getter_cache: GetterCache,
    pub(crate) static_getters: crate::infer::StaticGetters,
    /// Diagnostic mode for comparing coverage with a conservative CFG.
    pub keep_fallthrough: bool,
    pub readable_names: bool,
    core_array: std::sync::OnceLock<Option<i32>>,
    pub disable_jump_tables: bool,
    pub(crate) interface_count_offset: Option<i64>,
    pub(crate) defaults: Option<crate::usage::defaults::Table>,
    pub(crate) element_class_offset: Option<i64>,
    pub(crate) class_init_offset: Option<i64>,
    pub(crate) guarded_initializers: HashMap<(u64, u32), u64>,
    pub(crate) helpers: HashMap<u64, crate::helpers::Helper>,
}
#[test]
fn identifier_preserves_unicode_letters_and_escapes_non_decimal_numbers() {
    assert_eq!(ident("½A²"), "_u00BD_A_u00B2_");
    assert_ne!(ident("a¼"), ident("a¾"));
    assert_eq!(ident("Ȁ汉字β١"), "Ȁ汉字β١");
    assert_eq!(ident("0x"), "_0x");
    assert_eq!(ident("return"), "@return");
}

// Keep parameters distinct from SSA expressions and switch pattern
// variables. Match after normalization, just as the signature does.
fn generated_local(label: &str) -> bool {
    let Some(name) = label.strip_prefix("__") else {
        return false;
    };
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    if let Some(id) = name.strip_prefix("bit") {
        return digits(id);
    }
    let Some((reg, id)) = name.split_once('_') else {
        return false;
    };
    digits(id)
        && (matches!(reg, "sp" | "nzcv" | "mem")
            || reg.strip_prefix(['x', 'v']).is_some_and(digits))
}

pub fn ident(text: &str) -> String {
    let mut s = String::with_capacity(text.len());
    for (i, c) in text.chars().enumerate() {
        // Rust's alphanumeric class includes vulgar fractions and
        // superscripts. Keep their identities distinct in C# identifiers.
        if !c.is_ascii()
            && c.is_alphanumeric()
            && (c.len_utf16() != 1
                || !unicode_ident::is_xid_continue(c)
                || (i == 0 && !c.is_numeric() && !unicode_ident::is_xid_start(c)))
        {
            use std::fmt::Write;
            let _ = write!(s, "_u{:04X}_", c as u32);
            continue;
        }
        if i == 0 && c.is_numeric() {
            s.push('_')
        }
        s.push(if c.is_alphanumeric() || c == '_' {
            c
        } else {
            '_'
        });
    }
    if s.is_empty() {
        return "_".to_owned();
    }
    if matches!(
        s.as_str(),
        "as" | "abstract"
            | "base"
            | "bool"
            | "break"
            | "byte"
            | "case"
            | "catch"
            | "char"
            | "checked"
            | "class"
            | "const"
            | "continue"
            | "decimal"
            | "default"
            | "delegate"
            | "do"
            | "double"
            | "else"
            | "enum"
            | "event"
            | "explicit"
            | "extern"
            | "false"
            | "finally"
            | "fixed"
            | "float"
            | "for"
            | "foreach"
            | "goto"
            | "if"
            | "implicit"
            | "in"
            | "int"
            | "interface"
            | "internal"
            | "is"
            | "lock"
            | "long"
            | "namespace"
            | "new"
            | "null"
            | "object"
            | "operator"
            | "out"
            | "override"
            | "params"
            | "private"
            | "protected"
            | "public"
            | "readonly"
            | "ref"
            | "return"
            | "sbyte"
            | "sealed"
            | "short"
            | "sizeof"
            | "stackalloc"
            | "static"
            | "string"
            | "struct"
            | "switch"
            | "this"
            | "throw"
            | "true"
            | "try"
            | "typeof"
            | "uint"
            | "ulong"
            | "unchecked"
            | "unsafe"
            | "ushort"
            | "using"
            | "virtual"
            | "void"
            | "volatile"
            | "while"
    ) {
        s.insert(0, '@')
    }
    s
}
pub fn namespace(text: &str) -> String {
    text.split('.').map(ident).collect::<Vec<_>>().join(".")
}
pub fn bare(name: &str) -> String {
    ident(name.split('`').next().unwrap_or(name))
}
pub fn access(flags: u16) -> &'static str {
    match flags & 7 {
        1 => "private",
        2 => "private protected",
        3 => "internal",
        4 => "protected",
        5 => "protected internal",
        6 => "public",
        _ => "private",
    }
}
pub fn user_image(name: &str) -> bool {
    let starts = |prefix: &str| {
        name.get(..prefix.len())
            .is_some_and(|part| part.eq_ignore_ascii_case(prefix))
    };
    starts("Assembly-CSharp")
        || (!name.trim().is_empty()
            && name != "__Generated"
            && ![
                "mscorlib",
                "netstandard",
                "System",
                "Mono.",
                "Microsoft.",
                "I18N",
                "Accessibility",
                "UnityEngine",
                "UnityEditor",
                "Unity.",
                "Burst.",
                "Addressables",
                "Newtonsoft.",
                "Firebase.",
                "Google.",
                "DOTween",
                "DG.Tweening",
                "PrimeTween",
                "LitMotion",
                "TMPro",
                "TextMeshPro",
                "Cinemachine",
                "UniTask",
                "Cysharp.",
                "ZString",
                "R3",
                "UniRx",
                "Sirenix.",
                "Odin",
                "Spine",
                "FMOD",
                "Mirror",
                "Photon",
                "PlayFab",
                "Facebook.",
                "Sentry",
                "Protobuf",
                "MessagePack",
                "MemoryPack",
                "FlatBuffers",
                "LitJson",
                "Zenject",
                "VContainer",
                "XLua",
                "HybridCLR",
                "Puerts",
                "BestHTTP",
                "AppsFlyer",
                "Adjust",
                "IronSource",
                "MaxSdk",
                "AppLovin",
                "ByteDance.",
                "OneSignal",
                "Purchasing.",
                "InAppPurchasing",
                "Analytics.",
                "NaughtyAttributes",
                "MoreMountains.",
                "Feel.",
                "EasySave",
                "ES3",
                "AstarPathfinding",
                "Pathfinding.",
                "Rewired",
                "InControl",
                "LeanTouch",
                "I2.",
                "Localization",
            ]
            .iter()
            .any(|s| starts(s)))
}
impl<'a> Model<'a> {
    pub fn load(pair: &'a Inputs) -> Result<Self> {
        Self::from_slices(&pair.elf, &pair.metadata, RelocationBuffer::default())
    }

    pub(crate) fn from_slices(
        elf: &'a [u8],
        metadata: &'a [u8],
        buffer: RelocationBuffer,
    ) -> Result<Self> {
        // Only borrow capacity inside the caller's worker pool. A standalone
        // load should neither start the global pool nor ignore a -j 1 limit.
        let parallel = rayon::current_thread_index().is_some() && rayon::current_num_threads() > 1;
        let (md, image) = if parallel {
            let (md, image) = rayon::join(
                || Metadata::parse(metadata),
                || Native::read_image_with_buffer(elf, buffer),
            );
            (md?, image?)
        } else {
            (
                Metadata::parse(metadata)?,
                Native::read_image_with_buffer(elf, buffer)?,
            )
        };
        let images = md.images.iter().map(|i| i.name.clone()).collect::<Vec<_>>();
        let native = image.register(&images)?;
        let mut image_of_type = vec![usize::MAX; md.types.len()];
        for (i, image) in md.images.iter().enumerate() {
            if image.type_count == 0 {
                continue;
            }
            let start = image.type_start as usize;
            let range = image_of_type
                .get_mut(start..start + image.type_count as usize)
                .context("invalid image type range")?;
            for v in range {
                ensure!(*v == usize::MAX, "overlapping image type ranges");
                *v = i
            }
        }
        let mut addresses = Vec::with_capacity(md.methods.len());

        {
            let lookups: Vec<_> = images
                .iter()
                .map(|name| native.method_lookup(name))
                .collect();
            for m in &md.methods {
                let image = *image_of_type
                    .get(m.declaring_type as usize)
                    .context("invalid method owner")?;
                let lookup = lookups.get(image).context("type outside images")?;
                addresses.push(lookup(m.token));
            }
        }
        let mut static_sources = HashMap::new();
        let mut property_sources = HashMap::new();
        let mut specializations = HashMap::new();
        let mut layout_ctors = HashMap::<u32, Vec<(u32, u64)>>::new();
        // Keep the receiver layout specific to the selected entry point.
        // Another body of the same definition may use a different ABI.
        let mut reference_owners: Vec<_> = addresses
            .iter()
            .map(|a| if a.is_some() { 0 } else { u8::MAX })
            .collect();
        let mut receivers = Vec::new();
        // The helper scan only needs the registered image. Resolve
        // address collisions once managed specializations are known.
        let mut link = || {
            native.link_generics(&mut addresses, &md.types, |addr, id, spec, arity| {
                let method = &md.methods[id];
                if method.flags & 16 == 0
                    && method.generic_container == -1
                    && md
                        .types
                        .get(method.declaring_type as usize)
                        .is_some_and(|d| d.generic_container >= 0 && d.bitfield & 1 == 0)
                {
                    receivers.push((addr, id as u32, arity));
                }
                if (2..=7).contains(&method.parameters.len())
                    && method.name == ".ctor"
                    && let Some(owner) = md.types.get(method.declaring_type as usize)
                    && owner.bitfield & 3 == 1
                    && owner.flags & 0x18 == 0
                    && owner.field_count as usize == method.parameters.len()
                    && method.generic_container == -1
                    && method.flags & 0x10 == 0
                    && owner.generic_container >= 0
                {
                    layout_ctors
                        .entry(method.declaring_type)
                        .or_default()
                        .push((spec, addr));
                }
                // A method definition may have many different native bodies.
                // Keep the address for this exact MethodSpec only. Conflicting
                // registrations cannot serve as a source for clone matching.
                if method.flags & 16 != 0
                    && method.generic_container >= 0
                    && method.parameters.is_empty()
                {
                    let source = static_sources.entry(spec).or_insert(addr);
                    if *source != addr {
                        *source = 0;
                    }
                }
                // A generic struct getter can be compiled separately for
                // each value layout. Its representative entry alone cannot
                // establish the concrete instance's field displacements.
                if method.flags & 0xc57 == 0x806
                    && method.generic_container == -1
                    && method.parameters.is_empty()
                    && md
                        .types
                        .get(method.declaring_type as usize)
                        .is_some_and(|d| {
                            d.generic_container >= 0 && d.bitfield & 3 == 1 && d.property_count != 0
                        })
                {
                    let source = property_sources.entry(spec).or_insert(addr);
                    if *source != addr {
                        *source = 0;
                    }
                }
                // link_generics obtains the definition from a u32 row.
                let entry = Specialization {
                    method: id as u32,
                    spec,
                };
                specializations
                    .entry(addr)
                    .and_modify(|s: &mut Specialization| s.merge(entry))
                    .or_insert(entry);
            })
        };
        let scan = || crate::helpers::discover(elf, &native);
        let (fully_shared_methods, mut helpers) = if parallel {
            rayon::join(link, scan)
        } else {
            (link(), scan())
        };
        for (addr, id, arity) in receivers {
            let i = id as usize;
            if addresses[i] == Some(addr) {
                let n = &mut reference_owners[i];
                if *n == u8::MAX {
                    *n = arity;
                } else if *n != arity {
                    *n = 0;
                }
            }
        }
        let (address_map, boundaries) = address_indexes(&addresses, &specializations, parallel);
        crate::helpers::async_delegates(&md, &native, &addresses, &mut helpers);
        helpers.retain(|addr, _| {
            !address_map.contains_key(addr) && !specializations.contains_key(addr)
        });
        let interface_count_offset = crate::helpers::interface_count_offset(&native, &helpers);
        let (corlib, element_class_offset) = crate::helpers::layout_getters(elf, &native);
        let defaults =
            corlib.and_then(|pc| crate::usage::defaults::Table::find(pc, &native, md.version));
        let class_init_offset = crate::helpers::class_init_offset(&native, &helpers);
        let guarded_initializers = crate::helpers::guarded_initializers(&native, &helpers);
        let cached_types = native.type_count().min(500_000) as usize;
        Ok(Self {
            hfas: (0..md.types.len()).map(|_| OnceLock::new()).collect(),
            pair_sizes: TypeCache::new(cached_types),
            split_q_words: source_names::legacy_vectors(&md),
            type_ids: OnceLock::new(),
            byref_types: OnceLock::new(),
            constructed_types: OnceLock::new(),
            info_cache: TypeCache::new(cached_types),
            fields: (0..md.types.len()).map(|_| OnceLock::new()).collect(),
            instantiated_fields: TypeCache::new(cached_types),
            native,
            addresses,
            address_map,
            image_of_type,
            boundaries,
            callback_names: md
                .types
                .iter()
                .enumerate()
                .filter(|(_, d)| d.method_count > 64)
                .map(|(i, _)| (i as u32, OnceLock::new()))
                .collect(),
            md,
            layout_ctors,
            unity_math: OnceLock::new(),
            binary_operators: OnceLock::new(),
            fully_shared_methods,
            reference_owners,
            specializations,
            static_sources,
            property_sources,
            getter_cache: GetterCache::default(),
            static_getters: crate::infer::StaticGetters::default(),
            helpers,
            keep_fallthrough: false,
            readable_names: false,
            core_array: Default::default(),
            disable_jump_tables: false,
            interface_count_offset,
            defaults,
            element_class_offset,
            class_init_offset,
            guarded_initializers,
        })
    }
    /// C# normalization can merge different compiler-generated names.
    /// Cache collision flags for large owners only when a callback is
    /// actually bound. Never accept an ambiguous overload by name.
    pub(crate) fn unique_callback_name(&self, id: usize) -> Option<String> {
        let f = self.md.methods.get(id)?;
        let owner = f.declaring_type;
        let d = self.md.types.get(owner as usize)?;
        let start = d.method_start as usize;
        let end = d.method_start.checked_add(d.method_count)? as usize;
        let methods = self.md.methods.get(start..end)?;
        let offset = id.checked_sub(start)?;
        methods.get(offset)?;
        let name = ident(&f.name);
        let unique = if let Some(cache) = self.callback_names.get(&owner) {
            let flags = cache.get_or_init(|| {
                let mut flags = vec![true; methods.len()];
                let mut seen = HashMap::with_capacity(methods.len());
                for (i, method) in methods.iter().enumerate() {
                    if let Some(other) = seen.insert(ident(&method.name), i) {
                        flags[other] = false;
                        flags[i] = false;
                    }
                }
                flags
            });
            *flags.get(offset)?
        } else {
            !methods
                .iter()
                .enumerate()
                .any(|(i, other)| i != offset && ident(&other.name) == name)
        };
        unique.then_some(name)
    }

    /// Look up the exact T& record for a closed T. Never substitute a
    /// by-value type: a floating or composite T would use a different ABI.
    pub(crate) fn reference_to(&self, ty: i32) -> Option<i32> {
        let t = self.info(ty as u32)?;
        if t.by_ref {
            return None;
        }
        self.byref_types
            .get_or_init(|| {
                let mut map = HashMap::new();
                for i in 0..self.native.type_count().min(i32::MAX as u32) {
                    if let Some(info) = self.native.type_info(i)
                        && info.by_ref
                    {
                        map.entry((info.kind, info.data)).or_insert(i as i32);
                    }
                }
                map
            })
            .get(&(t.kind, t.data))
            .copied()
    }
    pub(crate) fn info(&self, index: u32) -> Option<TypeInfo> {
        if let Some(slot) = self.info_cache.get(index as usize) {
            *slot.get_or_init(|| self.native.type_info(index))
        } else {
            self.native.type_info(index)
        }
    }
    pub fn image(&self, id: usize) -> &str {
        let m = &self.md.methods[id];
        &self.md.images[self.image_of_type[m.declaring_type as usize]].name
    }
    pub(crate) fn registered_static(&self, spec: u32) -> Option<u64> {
        self.static_sources
            .get(&spec)
            .copied()
            .filter(|&addr| addr != 0)
    }
    pub(crate) fn static_source(&self, spec: u32, target: u64) -> Option<u64> {
        let registered = self.registered_static(spec)?;
        self.unregistered(target).then_some(registered)
    }
    pub(crate) fn unregistered(&self, target: u64) -> bool {
        !self.address_map.contains_key(&target)
            && !self.specializations.contains_key(&target)
            && !self.helpers.contains_key(&target)
    }
    pub(crate) fn unique_spec(&self, addr: u64) -> Option<u32> {
        let s = self.specializations.get(&addr)?;
        (s.spec != u32::MAX && self.unique(addr) == Some(s.method as usize)).then_some(s.spec)
    }

    pub fn unique(&self, addr: u64) -> Option<usize> {
        match (
            self.address_map.get(&addr).map(AddressMethods::as_slice),
            self.specializations.get(&addr).map(|s| s.method as usize),
        ) {
            (None, Some(id)) if id != u32::MAX as usize => Some(id),
            (Some([id]), other) if other.is_none_or(|x| x == *id) => Some(*id),
            _ => None,
        }
    }
    pub fn resolve(&self, selector: &str, image: Option<&str>) -> Result<usize> {
        let number = |s: &str| -> Result<u64> {
            Ok(
                if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
                    u64::from_str_radix(hex, 16)?
                } else {
                    s.parse()?
                },
            )
        };
        let candidates = if let Some(tok) = selector.strip_prefix("token:") {
            let token = u32::try_from(number(tok)?)?;
            self.md
                .methods
                .iter()
                .enumerate()
                .filter_map(|(i, m)| (m.token == token).then_some(i))
                .collect()
        } else if let Some(raw) = selector.strip_prefix("index:") {
            let id = usize::try_from(number(raw)?)?;
            ensure!(id < self.md.methods.len(), "method index out of range");
            vec![id]
        } else {
            self.address_map
                .get(&number(selector)?)
                .map(|ids| ids.to_vec())
                .unwrap_or_default()
        };
        let filtered = candidates
            .into_iter()
            .filter(|&i| image.is_none_or(|img| self.image(i) == img))
            .collect::<Vec<_>>();
        match filtered.as_slice() {
            [id] => Ok(*id),
            [] => bail!("no matching method for {selector}"),
            _ => bail!("ambiguous method {selector}, use an image and token or index:N"),
        }
    }
    pub fn body(&self, id: usize, limit: usize) -> Result<(u64, &[u8])> {
        let body = self.body_with_frame(id, limit)?;
        Ok((body.start, body.bytes))
    }
    pub(crate) fn body_with_frame(&self, id: usize, limit: usize) -> Result<MethodBody<'_>> {
        let addr = self.addresses[id].context("method has no registered native address")?;
        let next = self
            .boundaries
            .get(self.boundaries.partition_point(|a| *a <= addr))
            .copied();
        let frame = self.native.lookup_frame(addr);
        let end = frame
            .as_ref()
            .ok()
            .map(|frame| frame.end)
            .filter(|e| *e > addr)
            .into_iter()
            .chain(next)
            .min()
            .context("no defensible method boundary")?;
        let size = usize::try_from(end - addr)? & !3;
        ensure!(
            size > 0 && size / 4 <= limit,
            "method size {} instructions outside configured limit {limit}",
            size / 4
        );
        Ok(MethodBody {
            start: addr,
            bytes: self
                .native
                .bytes_at(addr, size)
                .context("unmapped native code range")?,
            frame,
        })
    }
    pub fn generic(&self, container: i32) -> String {
        let Some(c) = self.md.generic_containers.get(container as usize) else {
            return String::new();
        };
        let names: Vec<_> = self
            .md
            .generic_parameters
            .iter()
            .skip(c.parameter_start as usize)
            .take(c.parameter_count as usize)
            .map(|p| ident(&p.name))
            .collect();
        if names.is_empty() {
            String::new()
        } else {
            format!("<{}>", names.join(", "))
        }
    }
    // SZARRAY and ARRAY carry their element or rank data, not a TypeDef.
    // Only inherited slots on the unique core System.Array can be used.
    pub(crate) fn core_array(&self) -> Option<i32> {
        *self.core_array.get_or_init(|| {
            let mut matches = self.md.types.iter().enumerate().filter(|(i, t)| {
                t.name == "Array"
                    && t.namespace == "System"
                    && t.generic_container < 0
                    && t.declaring_type < 0
                    && self
                        .image_of_type
                        .get(*i)
                        .and_then(|j| self.md.images.get(*j))
                        .is_some_and(|im| {
                            matches!(
                                im.name.as_str(),
                                "mscorlib.dll" | "System.Private.CoreLib.dll"
                            )
                        })
            });
            let (index, d) = matches.next()?;
            let t = self.info(d.byval_type as u32)?;
            (matches.next().is_none()
                && t.kind == 0x12
                && !t.by_ref
                && t.definition == Some(index as u32))
            .then_some(d.byval_type)
        })
    }
    pub fn typedef(&self, i: u32) -> &TypeDef {
        &self.md.types[i as usize]
    }
    pub fn ty(&self, index: i32) -> String {
        self.info(index as u32)
            .map(|t| self.render_type(t, 0))
            .unwrap_or_else(|| format!("T_{index}").replace('-', "_"))
    }
    pub(crate) fn render_type(&self, t: TypeInfo, depth: usize) -> String {
        if depth > 12 {
            return "nint".into();
        }
        let primitives = [
            "nint", "void", "bool", "char", "sbyte", "byte", "short", "ushort", "int", "uint",
            "long", "ulong", "float", "double", "string",
        ];
        let inner = |ptr| {
            self.native
                .type_at(ptr)
                .map(|t| self.render_type(t, depth + 1))
                .unwrap_or_else(|| "nint".into())
        };
        let mut name = match t.kind {
            1..=14 => primitives[t.kind as usize].to_owned(),
            0xf => "nint".into(),
            0x10 => format!("ref {}", inner(t.data)),
            0x11 | 0x12 | 0x15 => {
                let mut s = t
                    .definition
                    .and_then(|id| self.md.types.get(id as usize))
                    .map(|d| bare(&d.name))
                    .unwrap_or_else(|| "nint".into());
                if t.kind == 0x15
                    && let Some(inst) = self.native.pointer(t.data.saturating_add(8))
                    && let Some(count) = self
                        .native
                        .bytes_at(inst, 4)
                        .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
                    && (1..=32).contains(&count)
                    && let Some(argv) = self.native.pointer(inst.saturating_add(8))
                {
                    // Guard generic recursion by limiting expansion at the display boundary.
                    if depth < 5 {
                        let generics: Vec<_> = (0..count)
                            .map(|i| {
                                self.native
                                    .pointer(argv.saturating_add(8 * i as u64))
                                    .map(inner)
                                    .unwrap_or_else(|| "nint".into())
                            })
                            .collect();
                        s.push_str(&format!("<{}>", generics.join(", ")));
                    }
                }
                s
            }
            0x13 | 0x1e => self
                .md
                .generic_parameters
                .get(t.data as u32 as usize)
                .map(|p| ident(&p.name))
                .unwrap_or_else(|| "T".into()),
            0x14 => {
                let rank = self
                    .native
                    .bytes_at(t.data.saturating_add(8), 1)
                    .map_or(1, |b| b[0].clamp(1, 32));
                format!(
                    "{}[{}]",
                    self.native
                        .pointer(t.data)
                        .map(inner)
                        .unwrap_or_else(|| "nint".into()),
                    ",".repeat(rank as usize - 1)
                )
            }
            0x18 => "nint".into(),
            0x19 => "nuint".into(),
            0x1c => "object".into(),
            0x1d => format!("{}[]", inner(t.data)),
            _ => "nint".into(),
        };
        if t.by_ref && !name.starts_with("ref ") {
            name.insert_str(0, "ref ")
        }
        name
    }
    /// A homogeneous floating-point aggregate's lane width in bits and
    /// number of consecutive SIMD argument/result registers. Scalars have
    /// their own classification. Field names play no part in this decision.
    pub fn hfa(&self, index: i32) -> Option<(u8, u8)> {
        self.hfa_info(self.info(index as u32)?)
    }

    /// Names are safe only for a flat, fully measured aggregate. Nested and
    /// explicit layouts still use positional extraction in the renderer.
    pub(crate) fn hfa_members(&self, ty: i32) -> Option<Vec<String>> {
        let (bits, count) = self.hfa(ty)?;
        let t = self.info(ty as u32)?;
        let owner = t.definition?;
        let d = self.md.types.get(owner as usize)?;
        let bytes = u32::from(bits / 8);
        let generic = t.kind == 0x15 && float_record::shape(self, t) == Some((bits, count));
        if !generic
            && (t.kind != 0x11
                || d.generic_container != -1
                || self.boxed_size(owner)? != 16 + bytes * u32::from(count))
        {
            return None;
        }
        let mut names = Vec::with_capacity(count as usize);
        for i in 0..d.field_count {
            let field = self.md.fields.get(d.field_start.checked_add(i)? as usize)?;
            let f = self.info(field.type_index as u32)?;
            if f.attributes & 0x50 != 0 {
                continue;
            }
            if f.attributes & 7 != 6
                || f.by_ref
                || !generic
                    && (!matches!((bits, f.kind), (32, 12) | (64, 13))
                        || self.native.field_offset(owner, i)?
                            != 16 + bytes as i32 * names.len() as i32)
            {
                return None;
            }
            let name = ident(&field.name);
            if name != field.name || name.is_empty() || names.contains(&name) {
                return None;
            }
            names.push(name);
        }
        (names.len() == usize::from(count)).then_some(names)
    }

    /// A flat HFA may also be assembled from independently computed
    /// lanes. An object initializer must not run user initialization code
    /// or assign a readonly field, even if reading its name was valid.
    pub(crate) fn writable_hfa_members(&self, ty: i32, scalar_lanes: bool) -> Option<Vec<String>> {
        let fields = self.hfa_members(ty)?;
        let def = self
            .md
            .types
            .get(self.info(ty as u32)?.definition? as usize)?;
        if (def.flags & 0x18 != 8 && self.info(ty as u32)?.kind != 0x15) || def.bitfield & 3 != 1 {
            return None;
        }
        for field in self
            .md
            .fields
            .get(def.field_start as usize..def.field_start.checked_add(def.field_count)? as usize)?
        {
            let t = self.info(field.type_index as u32)?;
            if t.attributes & 0x50 == 0 && t.attributes & 0x20 != 0 {
                return None;
            }
        }
        if self
            .md
            .methods
            .get(
                def.method_start as usize..def.method_start.checked_add(def.method_count)? as usize,
            )?
            .iter()
            .any(|f| match f.name.as_ref() {
                ".ctor" => f.parameters.is_empty(),
                // No parameterless instance constructor: the initializer
                // lowers to initobj + stfld, never newobj or a static read.
                // Reject strict initialization and unknown lane conversions.
                ".cctor" => {
                    def.flags & 0x0010_0000 == 0
                        || f.flags & 16 == 0
                        || !f.parameters.is_empty()
                        || !scalar_lanes
                }
                _ => false,
            })
        {
            return None;
        }
        Some(fields)
    }

    fn hfa_info(&self, info: TypeInfo) -> Option<Hfa> {
        if info.by_ref || !matches!(info.kind, 0x11 | 0x15) {
            return None;
        }
        let definition = info.definition?;
        // Cache only completed top-level queries. Nested definitions never
        // take a second lock and cyclic metadata cannot deadlock workers.
        let fixed = *self
            .hfas
            .get(definition as usize)?
            .get_or_init(|| self.aggregate(definition, &mut [0; 8], 0));
        if fixed.is_none() && info.kind == 0x15 {
            float_record::shape(self, info)
        } else {
            fixed
        }
    }

    fn aggregate(&self, definition: u32, path: &mut [u32; 8], depth: usize) -> Option<Hfa> {
        if depth >= path.len() || path[..depth].contains(&definition) {
            return None;
        }
        path[depth] = definition;
        let ty = self.md.types.get(definition as usize)?;
        if ty.bitfield & 3 != 1 || ty.flags & 0x10 != 0 {
            return None;
        }
        let mut count = 0u8;
        let mut width = 0;
        let fields = self
            .md
            .fields
            .get(ty.field_start as usize..(ty.field_start + ty.field_count) as usize)?;
        for (ordinal, field) in fields.iter().enumerate() {
            let info = self.info(field.type_index as u32)?;
            if info.attributes & (0x10 | 0x40) != 0 {
                continue;
            } // static or literal
            if info.by_ref {
                return None;
            }
            let (bits, lanes) = match info.kind {
                0x0c => (32, 1),
                0x0d => (64, 1),
                0x11 | 0x15 => self.aggregate(info.definition?, path, depth + 1)?,
                _ => return None,
            };
            if count != 0 && bits != width || count + lanes > 4 {
                return None;
            }
            // Field offsets and instance_size include the 16-byte boxed
            // object header. Reject holes, overlaps and tail padding.
            if let Some(offset) = self.native.field_offset(definition, ordinal as u32)
                && offset != 16 + i32::from(count * (bits / 8))
            {
                return None;
            }
            width = bits;
            count += lanes;
        }
        if count == 0 {
            return None;
        }
        // Native::metadata_at validates that the type size table following
        // fieldOffsets contains one pointer per type definition.
        if let Some(size) = self.boxed_size(definition)
            && size != 16 + u32::from(count * (width / 8))
        {
            return None;
        }
        Some((width, count))
    }

    pub(crate) fn boxed_size(&self, definition: u32) -> Option<u32> {
        if definition >= self.native.definition_count() {
            return None;
        }
        let metadata = self.native.registration().1?;
        let sizes = self.native.pointer(metadata.checked_add(0x68)?)?;
        if sizes == 0 {
            return None;
        }
        let size = self
            .native
            .pointer(sizes.checked_add(8 * u64::from(definition))?)?;
        if size == 0 {
            return None;
        }
        let bytes = self.native.bytes_at(size, 4)?;
        let value = u32::from_le_bytes(bytes.try_into().ok()?);
        (value > 0).then_some(value)
    }

    fn vector_lanes(&self, info: TypeInfo) -> u8 {
        if info.by_ref {
            0
        } else if matches!(info.kind, 0xc | 0xd) {
            1
        } else {
            self.hfa_info(info).map_or(0, |(_, n)| n)
        }
    }

    // Use the full runtime type index. Two closed instances of one
    // definition can differ in size, HFA classification and dispatch ABI.
    pub(crate) fn pair_size(&self, index: i32) -> Option<u8> {
        let t = self.info(index as u32)?;
        if t.by_ref || !matches!(t.kind, 0x11 | 0x15) {
            return None;
        }
        let measure = || crate::layout::pair_size(self, t);
        self.pair_sizes
            .get(index as usize)
            .map_or_else(measure, |slot| *slot.get_or_init(measure))
    }

    fn place_argument(&self, slots: &mut ArgRegs, ty: i32) -> Reg {
        let lanes = self.info(ty as u32).map_or(0, |t| self.vector_lanes(t));
        slots.assign(lanes, lanes == 0 && self.pair_size(ty).is_some())
    }

    // Consumers of a call need register and type identity, not the
    // sanitized names used in a method definition. No heap allocation.
    pub(crate) fn abi_inputs(
        &self,
        method: &MethodDef<'_>,
    ) -> impl Iterator<Item = (Reg, bool, i32)> {
        let mut slots = ArgRegs::default();
        let receiver = (method.flags & 16 == 0).then(|| {
            (
                slots.assign(0, false),
                true,
                self.typedef(method.declaring_type).byval_type,
            )
        });
        receiver
            .into_iter()
            .chain(method.parameters.iter().map(move |p| {
                (
                    self.place_argument(&mut slots, p.type_index),
                    false,
                    p.type_index,
                )
            }))
    }

    // Both the emitter and liveness analysis must see the same register
    // allocation. Mask-only queries avoid constructing parameter names.
    pub(crate) fn layout(&self, method: &MethodDef, mut visit: impl FnMut(usize, Reg)) -> u128 {
        let mut slots = ArgRegs::default();
        if method.flags & 16 == 0 {
            slots.assign(0, false);
        }
        for (n, p) in method.parameters.iter().enumerate() {
            visit(n, self.place_argument(&mut slots, p.type_index));
        }
        slots.mask
    }
    pub fn params(&self, method: &MethodDef) -> Vec<(Reg, String, i32)> {
        let mut list = Vec::with_capacity(method.parameters.len() + 1);
        if method.flags & 16 == 0 {
            list.push((
                0,
                "this".to_string(),
                self.typedef(method.declaring_type).byval_type,
            ));
        }
        self.layout(method, |n, r| {
            let p = &method.parameters[n];
            let mut label = ident(&p.name);
            let taken = |name: &str| list.iter().any(|(_, s, _)| s == name);
            if label == "_" || generated_local(&label) || taken(&label) {
                label = format!("arg{n}");
                while taken(&label) {
                    label.push('_');
                }
            }
            list.push((r, label, p.type_index));
        });
        list
    }
    pub fn param_mask(&self, method: &MethodDef) -> u128 {
        self.layout(method, |_, _| {})
    }
    pub fn is_float(&self, ty: i32) -> bool {
        self.info(ty as u32)
            .is_some_and(|t| !t.by_ref && matches!(t.kind, 0xc | 0xd))
    }
    pub fn return_mask(&self, id: usize) -> u128 {
        self.result_mask(&self.md.methods[id])
    }
    pub(crate) fn result_mask(&self, m: &MethodDef) -> u128 {
        let info = self.info(m.return_type as u32);
        if matches!(m.name.as_ref(), ".ctor" | ".cctor")
            || info.is_some_and(|t| t.kind == 1 && !t.by_ref)
        {
            return 0;
        }
        let lanes = info.map_or(0, |t| self.vector_lanes(t));
        if lanes == 0 {
            if self.pair_size(m.return_type).is_some() {
                bit(0) | bit(1)
            } else {
                bit(0)
            }
        } else {
            (bit(lanes) - 1) << V0
        }
    }
    pub fn return_reg(&self, id: usize) -> Option<Reg> {
        let mask = self.return_mask(id);
        (mask != 0).then(|| mask.trailing_zeros() as Reg)
    }
    // For a bounded jump table, prove that a direct call cannot borrow
    // the private selector slots. At most two IL2CPP arguments fit even
    // at the ABI upper bound of two GPRs or four FP lanes each, including
    // a receiver and the trailing MethodInfo in the integer register bank.
    pub(crate) fn spill_call(&self, pc: u64, borrowed: Option<Reg>) -> bool {
        if let Some(h) = self.helpers.get(&pc) {
            return borrowed.is_none()
                || borrowed == Some(1) && h.name == "il2cpp_value_box" && h.args == 2;
        }
        let Some(id) = self.unique(pc) else {
            return false;
        };
        let f = &self.md.methods[id];
        if borrowed.is_none() {
            return f.parameters.len() <= 2 || self.outgoing_stack(pc) == Some(0);
        }
        // A disjoint local can be the receiver of a primitive operation
        // returning a managed string, never a byref or interior pointer.
        borrowed == Some(0)
            && f.flags & 16 == 0
            && f.parameters.is_empty()
            && f.generic_container == -1
            && self
                .info(self.typedef(f.declaring_type).byval_type as u32)
                .is_some_and(|t| !t.by_ref && matches!(t.kind, 2..=13))
            && self
                .info(f.return_type as u32)
                .is_some_and(|t| !t.by_ref && t.kind == 14)
    }

    /// Prove that all arguments, including IL2CPP's MethodInfo*, fit
    /// registers. Unknown composite ABI or stack placement stays unknown.
    pub(crate) fn outgoing_stack(&self, target: u64) -> Option<u64> {
        let m = &self.md.methods[self.unique(target)?];
        let mut ok = true;
        let mask = self.layout(m, |_, r| ok &= r < 64);
        if !ok || mask & bit(7) != 0 {
            return None;
        }
        for p in &m.parameters {
            let t = self.info(p.type_index as u32)?;
            // Closed generic classes still travel as one reference.
            // Never use this fact for a generic value type or VAR.
            if t.kind == 0x15
                && crate::infer::reference(self, t)
                && crate::layout::closed_element(self, t)
            {
                continue;
            }
            if !t.by_ref
                && matches!(t.kind, 0x11 | 0x13 | 0x15 | 0x1e)
                && self.hfa_info(t).is_none()
                && self.pair_size(p.type_index).is_none()
            {
                return None;
            }
        }
        Some(0)
    }
    pub(crate) fn effects(&self, addr: u64) -> crate::graph::CallEffects {
        if let Some(&h) = self.helpers.get(&addr) {
            if h == crate::helpers::memory::FENCE {
                return crate::graph::CallEffects {
                    inputs: 0,
                    clobbers: 0,
                };
            }
            return h.inputs().into();
        }
        self.call_mask(addr).into()
    }
    pub fn call_mask(&self, addr: u64) -> u128 {
        if let Some(helper) = self.helpers.get(&addr) {
            return helper.inputs();
        }
        self.unique(addr)
            .map(|i| self.param_mask(&self.md.methods[i]))
            .unwrap_or(0xff | (0xff << V0))
    }
    pub fn label(&self, id: usize) -> String {
        let m = &self.md.methods[id];
        let t = self.typedef(m.declaring_type);
        format!(
            "{}:{}{}{}::{}",
            self.image(id),
            t.namespace,
            if t.namespace.is_empty() { "" } else { "." },
            t.name,
            m.name
        )
    }
    pub fn signature(&self, id: usize) -> String {
        let m = &self.md.methods[id];
        let d = self.typedef(m.declaring_type);
        let prefix = if m.name == ".cctor" {
            "static ".into()
        } else {
            format!(
                "{} {}",
                access(m.flags),
                if m.flags & 16 != 0 {
                    "static "
                } else {
                    self.dispatch_modifier(id).unwrap_or("")
                }
            )
        };
        let fun = if matches!(m.name.as_ref(), ".ctor" | ".cctor") {
            bare(&d.name)
        } else {
            format!(
                "{} {}{}",
                self.ty(m.return_type),
                ident(&m.name),
                self.generic(m.generic_container)
            )
        };
        let parameters = self
            .params(m)
            .into_iter()
            .filter(|(_, s, _)| s != "this")
            .map(|(_, s, t)| {
                let mut ty = self.ty(t);
                if self
                    .info(t as u32)
                    .is_some_and(|v| v.by_ref && v.attributes & 3 == 2)
                {
                    ty = ty.replacen("ref ", "out ", 1);
                }
                format!("{ty} {s}")
            })
            .collect::<Vec<_>>();
        format!("{prefix}{fun}({})", parameters.join(", "))
    }
}

#[cfg(test)]
mod abi_tests {
    use super::*;
    use crate::metadata::{FieldDef, Parameter};

    #[test]
    fn parameters_do_not_alias_generated_temporaries_or_pattern_variables() {
        let pair = input(4, 24);
        let mut m = Model::load(&pair).unwrap();
        let f = &mut m.md.methods[0];
        f.flags = 16;
        f.return_type = 3;
        f.parameters = [
            "arg2",
            "arg2_",
            "__bit115",
            "__x0_123",
            "__v1_3",
            "__bitrate",
            "__x2_",
            "__bit.0",
        ]
        .map(|name| Parameter {
            name: name.into(),
            type_index: 3,
            token: 0,
        })
        .to_vec();
        let params = m.params(&m.md.methods[0]);
        let names = params
            .iter()
            .map(|(_, s, _)| s.as_str())
            .collect::<Vec<_>>();
        assert_eq!(
            names,
            [
                "arg2",
                "arg2_",
                "arg2__",
                "arg3",
                "arg4",
                "__bitrate",
                "__x2_",
                "__bit_0"
            ]
        );
        let signature = m.signature(0);
        assert!(
            signature.contains(" arg2__,") && signature.contains(" arg3,"),
            "{signature}"
        );
        let text = pair_render(&m, 0, &[0x2a0203e0, 0xd65f03c0]); // mov w0,w2; ret
        assert!(
            text.contains("arg2__") && !text.contains("__bit115"),
            "{text}"
        );
    }

    #[test]
    fn getter_cache_is_lazy_and_does_not_alias_specs_or_models() {
        fn value(name: &str) -> Getter {
            let g =
                crate::graph::Graph::build(0x1000, &0xd65f03c0u32.to_le_bytes(), |_| 1, 1).unwrap();
            (g, name.to_owned())
        }
        let cache = GetterCache::default();
        assert!(cache.slots.get().is_none());
        let mut local = HashMap::new();
        let first = (3, 7);
        assert_eq!(
            cache
                .lookup(&mut local, first, || Some(value("first")))
                .unwrap()
                .1,
            "first"
        );
        assert!(local.is_empty());
        for key in [(3 + GETTER_SLOTS as u32, 7), (3, 8)] {
            assert_eq!(
                cache
                    .lookup(&mut local, key, || Some(value("other")))
                    .unwrap()
                    .1,
                "other"
            );
            assert_eq!(
                cache.lookup(&mut local, key, || panic!()).unwrap().1,
                "other"
            );
        }
        assert_eq!(
            cache
                .lookup(&mut HashMap::new(), first, || panic!())
                .unwrap()
                .1,
            "first"
        );
        let other = GetterCache::default();
        assert!(other.lookup(&mut HashMap::new(), first, || None).is_none());
        assert!(
            other
                .lookup(&mut HashMap::new(), first, || panic!())
                .is_none()
        );
    }

    #[test]
    fn getter_cache_initializes_the_same_spec_once_across_workers() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let cache = GetterCache::default();
        let calls = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| {
                    let mut local = HashMap::new();
                    assert!(
                        cache
                            .lookup(&mut local, (2, 4), || {
                                calls.fetch_add(1, Ordering::Relaxed);
                                None
                            })
                            .is_none()
                    );
                    assert!(local.is_empty());
                });
            }
        });
        assert_eq!(calls.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn static_copy_source_excludes_ambiguous_and_registered_addresses() {
        let pair = input(4, 24);
        let mut m = Model::load(&pair).unwrap();
        let addr = 0x4010;
        m.static_sources.insert(11, 0x5000);
        m.static_sources.insert(12, 0);
        assert_eq!(m.static_source(11, addr), Some(0x5000));
        assert_eq!(m.static_source(12, addr), None);
        assert_eq!(m.static_source(13, addr), None);
        m.specializations.insert(
            addr,
            Specialization {
                method: u32::MAX,
                spec: 0,
            },
        );
        assert_eq!(m.static_source(11, addr), None);
        m.specializations.remove(&addr);
        m.address_map.insert(addr, AddressMethods::Single(1));
        assert_eq!(m.static_source(11, addr), None);
    }

    #[test]
    fn inline_address_is_unique_until_an_alias_conflicts() {
        let pair = input(4, 24);
        let mut m = Model::load(&pair).unwrap();
        let addr = 0x4010;
        m.address_map.insert(addr, AddressMethods::Single(1));
        assert_eq!(m.unique(addr), Some(1));
        m.specializations
            .insert(addr, Specialization { method: 1, spec: 0 });
        assert_eq!(m.unique(addr), Some(1));
        assert_eq!(m.unique_spec(addr), Some(0));
        m.specializations
            .get_mut(&addr)
            .unwrap()
            .merge(Specialization { method: 1, spec: 7 });
        assert_eq!(m.unique(addr), Some(1));
        assert_eq!(m.unique_spec(addr), None);
        m.specializations
            .insert(addr, Specialization { method: 2, spec: 0 });
        assert_eq!(m.unique_spec(addr), None);
        assert_eq!(m.unique(addr), None);
        m.specializations.remove(&addr);
        let ids = m.address_map.get_mut(&addr).unwrap();
        ids.push(3);
        ids.push(7);
        assert_eq!(ids.as_slice(), &[1, 3, 7]);
        assert_eq!(m.unique(addr), None);
        assert!(m.resolve("0x4010", None).is_err());
    }

    fn input(stride: u32, boxed: u32) -> Inputs {
        let mut elf = crate::native::tests::example();
        elf[0x480..0x48b].copy_from_slice(b"Example.dll");
        let mut put = |offset: usize, value: u64| {
            elf[offset..offset + 8].copy_from_slice(&value.to_le_bytes())
        };
        put(0x530, 20);
        put(0x538, 0x740);
        put(0x550, 2);
        put(0x558, 0x700);
        put(0x560, 2);
        put(0x568, 0x710);
        put(0x700, 0x8a0);
        put(0x708, 0x8c0);
        put(0x710, 0x8e0);
        put(0x718, 0x8f0);
        // Value type, float, double, static int, ref float, inner struct,
        // class, ref struct. The runtime types and metadata IDs are distinct.
        let kinds = [
            0x8011_0000,
            0x000c_0000,
            0x000d_0000,
            0x0008_0010,
            0x200c_0000,
            0x8011_0000,
            0x0012_0000,
            0xa011_0000,
        ];
        for id in 0..20 {
            put(
                0x740 + id * 8,
                if id < kinds.len() {
                    0x800 + id as u64 * 16
                } else {
                    0x810
                },
            );
        }
        for (id, kind) in kinds.into_iter().enumerate() {
            put(0x800 + id * 16, u64::from(id == 5));
            put(0x808 + id * 16, kind);
        }
        put(0x8c0, 16 | (20 << 32));
        put(0x8e0, u64::from(boxed));
        put(0x8f0, 24);
        for i in 0..5 {
            let off = 0x8a0 + i * 4;
            elf[off..off + 4].copy_from_slice(&(16 + stride * i as u32).to_le_bytes());
        }
        Inputs {
            elf,
            metadata: crate::metadata::tests::fixture(31, 4),
        }
    }

    fn aggregate<'a>(input: &'a Inputs, types: &[i32]) -> Model<'a> {
        let mut m = Model::load(input).unwrap();
        let n = types.len() as u32;
        m.md.types[0].bitfield = 1;
        m.md.types[0].field_count = n;
        m.md.types[0].byval_type = 0;
        let mut inner = m.md.types[0].clone();
        inner.field_start = n;
        inner.field_count = 2;
        m.md.types.push(inner);
        m.md.fields = types
            .iter()
            .copied()
            .chain([1, 1])
            .map(|type_index| FieldDef {
                name: Default::default(),
                type_index,
                token: 0,
            })
            .collect();
        m
    }

    #[test]
    fn large_callback_owner_retains_only_unique_normalized_names() {
        let data = input(4, 20);
        let mut m = Model::load(&data).unwrap();
        m.md.types[0].method_start = 0;
        m.md.types[0].method_count = 1200;
        let mut item = m.md.methods[0].clone();
        item.declaring_type = 0;
        m.md.methods = (0..1200)
            .map(|i| {
                item.name = format!("Callback_{i}").into();
                item.clone()
            })
            .collect();
        m.md.methods[2].name = "Callback+11".into();
        m.md.methods[803].name = "Callback.11".into();
        m.callback_names.insert(0, OnceLock::new());
        for id in [2, 11, 803, 1200] {
            assert_eq!(m.unique_callback_name(id), None);
        }
        assert_eq!(
            m.unique_callback_name(1198).as_deref(),
            Some("Callback_1198")
        );
        assert!(m.callback_names[&0].get().is_some());
    }

    #[test]
    fn reference_index_preserves_element_identity_and_struct_layout() {
        let data = input(4, 24);
        let mut m = aggregate(&data, &[1, 1]);
        m.md.types[0].generic_container = -1;
        assert_eq!(
            crate::layout::referenced_struct(&m, m.info(7).unwrap()),
            Some(0)
        );
        assert_eq!(m.reference_to(0), Some(7));
        assert_eq!(m.reference_to(1), Some(4));
        assert_eq!(m.reference_to(5), None);
        assert_eq!(m.reference_to(7), None);
        assert_eq!(
            crate::layout::referenced_struct(&m, m.info(4).unwrap()),
            None
        );
    }

    #[test]
    fn borrowed_array_elements_must_be_closed_and_acyclic() {
        for (kind, target, expected) in [
            (0x000c0000, 0x810, true),
            (0x00130000, 0x810, false),
            (0x001e0000, 0x810, false),
            (0x000c0000, 0x870, false),
        ] {
            let mut data = input(4, 24);
            data.elf[0x818..0x820].copy_from_slice(&u64::to_le_bytes(kind));
            data.elf[0x870..0x878].copy_from_slice(&u64::to_le_bytes(target));
            data.elf[0x878..0x880].copy_from_slice(&0x201d0000u64.to_le_bytes());
            let m = aggregate(&data, &[1, 1]);
            assert_eq!(
                crate::layout::closed_element(&m, m.info(7).unwrap()),
                expected
            );
        }
    }

    #[test]
    fn flat_hfa_names_require_public_unambiguous_fields_and_offsets() {
        fn named(d: &Inputs) -> Model<'_> {
            let mut m = aggregate(d, &[1, 1]);
            m.md.types[0].generic_container = -1;
            m.md.fields[0].name = "first".into();
            m.md.fields[1].name = "second".into();
            m
        }
        let mut data = input(4, 24);
        assert!(named(&data).hfa_members(0).is_none());
        data.elf[0x818] = 6;
        let mut m = named(&data);
        assert_eq!(m.hfa_members(0).unwrap(), ["first", "second"]);
        m.md.types[0].flags = 8;
        m.md.types[0].bitfield = 1;
        m.md.types[0].method_count = 0;
        assert_eq!(
            m.writable_hfa_members(0, true).unwrap(),
            ["first", "second"]
        );
        m.md.types[0].method_count = 1;
        m.md.methods[0].parameters.clear();
        m.md.methods[0].name = ".ctor".into();
        assert!(m.writable_hfa_members(0, true).is_none());
        m.md.methods[0].name = ".cctor".into();
        assert!(m.writable_hfa_members(0, true).is_none());
        m.md.methods[0].flags = 0x1891;
        assert!(m.writable_hfa_members(0, true).is_none());
        m.md.types[0].flags |= 0x0010_0000;
        assert!(m.writable_hfa_members(0, true).is_some());
        assert!(m.writable_hfa_members(0, false).is_none());
        m.md.methods[0].name = ".ctor".into();
        m.md.methods[0].flags = 0x1886;
        assert!(m.writable_hfa_members(0, true).is_none());
        let mut readonly = input(4, 24);
        readonly.elf[0x818] = 0x26;
        let mut other = named(&readonly);
        other.md.types[0].flags = 8;
        other.md.types[0].bitfield = 1;
        other.md.types[0].method_count = 0;
        assert!(other.hfa_members(0).is_some());
        assert!(other.writable_hfa_members(0, true).is_none());
        m.md.fields[1].name = "first".into();
        assert!(m.hfa_members(0).is_none());
        let mut gap = input(8, 24);
        gap.elf[0x818] = 6;
        assert!(named(&gap).hfa_members(0).is_none());
    }

    #[test]
    fn layouts_require_homogeneous_contiguous_instance_fields() {
        let four = input(4, 32);
        let pair = input(8, 32);
        let scalar = input(4, 20);
        assert_eq!(aggregate(&four, &[1, 1, 1, 1]).hfa(0), Some((32, 4)));
        assert_eq!(aggregate(&pair, &[2, 2]).hfa(0), Some((64, 2)));
        assert_eq!(aggregate(&scalar, &[1, 3]).hfa(0), Some((32, 1)));
        for fields in [&[1, 2][..], &[1, 4], &[1, 6], &[3], &[0], &[1; 5], &[]] {
            assert_eq!(aggregate(&input(4, 0), fields).hfa(0), None);
        }
        assert_eq!(aggregate(&four, &[1, 1]).hfa(0), None); // trailing padding
        assert_eq!(aggregate(&input(8, 0), &[1, 1]).hfa(0), None); // gap
        let mut explicit = aggregate(&pair, &[2, 2]);
        explicit.md.types[0].flags |= 0x10;
        assert_eq!(explicit.hfa(0), None);
    }

    #[test]
    fn reassemble_unmodified_aggregate_only_in_original_order() {
        let data = input(4, 24);
        let mut model = aggregate(&data, &[1, 1]);
        let m = &mut model.md.methods[0];
        m.return_type = 0;
        m.parameters = vec![Parameter {
            name: "pair".into(),
            type_index: 0,
            token: 0,
        }];
        for (word, whole) in [
            (0xd503201fu32, true),
            (0x1e204001, false),
            (0x1e604001, false),
        ] {
            let code = [word.to_le_bytes(), 0xd65f03c0u32.to_le_bytes()].concat();
            let g = crate::graph::Graph::build(0x4100, &code, |_| 0, model.return_mask(0)).unwrap();
            let facts = crate::usage::Facts::default();
            let a = crate::infer::Analysis::new(&g, &model, 0, &facts);
            let (text, _, _) = crate::emit::render(&model, &g, 0, facts, a).unwrap();
            assert_eq!(text.contains("return pair;"), whole, "{text}");
        }
    }

    #[test]
    fn incoming_hfa_reads_pair_without_exposing_padding_or_reused_slots() {
        let mut data = input(4, 28);
        data.elf[0x818] = 6;
        let mut m = aggregate(&data, &[1, 1, 1]);
        m.md.types[0].flags = 8;
        m.md.types[0].generic_container = -1;
        for (field, name) in m.md.fields.iter_mut().zip(["a", "b", "c"]) {
            field.name = name.into();
        }
        let f = &mut m.md.methods[0];
        f.flags = 16;
        f.generic_container = -1;
        let mut param = f.parameters[0].clone();
        param.type_index = 1;
        f.parameters = vec![param.clone(); 7];
        param.name = "triple".into();
        param.type_index = 0;
        f.parameters.push(param);
        let incoming = |words: &[u32]| {
            let code = words
                .iter()
                .flat_map(|w| w.to_le_bytes())
                .collect::<Vec<_>>();
            let g = crate::graph::Graph::build(0x2000, &code, |_| 0, 0).unwrap();
            let p = crate::stack::Plan::for_method(
                &g,
                |_| Some(0),
                Some((&m, &Default::default())),
                None,
                Some(0),
            );
            let mut names = p.incoming.into_values().collect::<Vec<_>>();
            names.sort();
            names
        };
        let (pair, store, ret) = (0x2d4087e0, 0xbd0007e2, 0xd65f03c0); // ldp s0,s1,[sp,#4]
        assert_eq!(incoming(&[pair, store, ret]), ["triple.b", "triple.c"]);
        assert!(incoming(&[store, pair, ret]).is_empty());
        assert!(incoming(&[0x2d4107e0, ret]).is_empty()); // s1 would read padding
    }

    #[test]
    fn overflow_hfa_preserves_lane_order_padding_and_memory_versions() {
        let mut data = input(4, 28);
        data.elf[0x818] = 6;
        let render = |stores: &[u32], duplicate_field: bool| {
            let mut m = aggregate(&data, &[1, 1, 1]);
            let owner = &mut m.md.types[0];
            owner.flags = 8;
            owner.generic_container = -1;
            owner.method_count = 0;
            for (v, n) in m.md.fields.iter_mut().zip(["a", "b", "c"]) {
                v.name = n.into();
            }
            if duplicate_field {
                m.md.fields[0].name = "b".into();
            }
            let mut f = m.md.methods[0].clone();
            f.flags = 16;
            f.return_type = 1;
            f.generic_container = -1;
            f.name = "Use".into();
            let mut param = f.parameters[0].clone();
            param.type_index = 1;
            f.parameters = vec![param.clone(); 7];
            param.type_index = 0;
            f.parameters.push(param.clone());
            param.type_index = 1;
            f.parameters.push(param);
            m.md.methods[0] = f;
            m.addresses[0] = Some(0x2400);
            m.address_map.insert(0x2400, AddressMethods::Single(0));
            let mut words = vec![0xd10083ffu32]; // reserve 32 bytes
            words.extend(stores);
            words.push(0x94000100 - words.len() as u32);
            words.extend([0x910083ff, 0xd65f03c0]);
            let bytes = words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>();
            let g =
                crate::graph::Graph::build(0x2000, &bytes, |t| m.call_mask(t), m.return_mask(0))
                    .unwrap();
            let facts = crate::usage::analyze(&g, &m);
            let a = crate::infer::Analysis::new(&g, &m, 0, &facts);
            crate::emit::render(&m, &g, 0, facts, a).unwrap().0
        };
        // Store s2, then {s1,s0}, then s3 after the HFA's padding.
        let stores = [0xbd000be2, 0x2d0003e1, 0xbd0013e3];
        let out = render(&stores, false);
        assert!(
            out.contains("a = __stack0, b = __stack1, c = __stack2 }, __stack3)")
                && !out.contains("Native.Stack"),
            "{out}"
        );
        assert!(out.find("__stack2 =").unwrap() < out.find("__stack0 =").unwrap());
        // One packed zero and one scalar. Both fields come from the same XZR.
        let packed = render(&[0xf90003ff, stores[0], stores[2]], false);
        assert!(
            packed.contains("a = 0.0F, b = 0.0F, c = __stack0"),
            "{packed}"
        );
        for bad in [
            0x390007ff, // partial overlap
            0xbd4003e4, // observable reload
            0x910003e0, // frame escapes into the call
            0xd63f0120, // intervening call
            0x34000041, // independent predecessor
        ] {
            let out = render(&[stores[0], stores[1], bad, stores[2]], false);
            assert!(
                out.contains("Native.StackArg") && out.contains("Native.StackWrite"),
                "{bad:x}: {out}"
            );
        }
        assert!(render(&stores, true).contains("Native.StackArg"));
        assert!(render(&[stores[1], stores[2]], false).contains("Native.StackArg"));
    }

    #[test]
    fn nested_hfa_masks_and_overflow_are_consistent() {
        let data = input(8, 32);
        let mut model = aggregate(&data, &[5, 5]);
        assert_eq!(model.hfa(0), Some((32, 4)));
        assert_eq!(model.hfa(1), None);
        assert_eq!(model.hfa(7), None);
        let m = &mut model.md.methods[0];
        m.return_type = 0;
        m.parameters = [0, 1, 0, 2, 7]
            .into_iter()
            .enumerate()
            .map(|(n, type_index)| Parameter {
                name: format!("p{n}").into(),
                type_index,
                token: 0,
            })
            .collect();
        let m = &model.md.methods[0];
        let regs: Vec<_> = model.params(m).iter().map(|p| p.0).collect();
        assert_eq!(regs, [0, V0, V0 + 4, u8::MAX, u8::MAX, 1]);
        let compare = |f: &MethodDef<'_>| {
            assert_eq!(
                model.abi_inputs(f).collect::<Vec<_>>(),
                model
                    .params(f)
                    .into_iter()
                    .map(|(r, n, t)| (r, n == "this", t))
                    .collect::<Vec<_>>()
            );
        };
        compare(m);
        let mut static_method = m.owned_signature();
        static_method.flags |= 16;
        for p in &mut static_method.parameters {
            p.name = "_".into();
        }
        compare(&static_method);
        assert_eq!(model.return_reg(0), Some(V0));
        assert_eq!(model.return_mask(0), 0xf << V0);
        assert_eq!(model.param_mask(m), 3 | (0x1f << V0));
        assert_eq!(model.call_mask(0x4100), model.param_mask(m));
    }
    fn pair_render(model: &Model<'_>, method: usize, words: &[u32]) -> String {
        let code = words
            .iter()
            .copied()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        let g = crate::graph::Graph::build(
            0x5100,
            &code,
            |pc| model.call_mask(pc),
            model.return_mask(method),
        )
        .unwrap();
        let facts = crate::usage::Facts::default();
        let a = crate::infer::Analysis::new(&g, model, method, &facts);
        crate::emit::render(model, &g, method, facts, a).unwrap().0
    }

    fn pair_field_input() -> Inputs {
        let mut data = input(8, 32);
        data.elf[0x828..0x830].copy_from_slice(&0xa0000u64.to_le_bytes());
        data.elf[0x8c4..0x8c8].copy_from_slice(&24u32.to_le_bytes());
        data.elf[0x8f0..0x8f4].copy_from_slice(&32u32.to_le_bytes());
        data
    }

    fn pair_field(data: &Inputs) -> Model<'_> {
        let mut m = aggregate(data, &[5]);
        m.fields.push(Default::default());
        m.hfas.push(Default::default());
        m.md.types[0].bitfield = 0;
        m.md.types[0].byval_type = 6;
        m.md.types[1].byval_type = 5;
        m.md.types[1].flags = 8;
        m.md.types[1].generic_container = -1;
        m.md.fields[0].name = "Captured".into();
        m.md.fields[1].type_index = 2;
        m.md.fields[2].type_index = 2;
        m.md.methods[0].flags = 6;
        m.md.methods[0].parameters.clear();
        m.md.methods[0].return_type = 5;
        m
    }

    #[test]
    fn paired_frame_copies_read_the_value_after_the_barrier() {
        let data = pair_field_input();
        let mut m = pair_field(&data);
        m.md.types[0].generic_container = -1;
        m.md.types[1].declaring_type = -1;
        m.md.types[1].name = "Record".into();
        m.md.types[1].namespace = "Example".into();
        let f = &mut m.md.methods[0];
        f.flags = 16;
        f.parameters = vec![Parameter {
            name: "arg".into(),
            type_index: 5,
            token: 0,
        }];
        assert_eq!(m.pair_size(5), Some(16));
        m.helpers.insert(
            0x5200,
            crate::helpers::Helper::new("il2cpp_codegen_write_barrier_dirty", 1, false),
        );
        let ops = [
            0xd10083ff, // sub sp,sp,#32
            0xa90107e0, // stp x0,x1,[sp,#16]
            0x910043e0, // add x0,sp,#16
            0x9400003d, // bl dirty
            0xd503201f, // nop
            0xa94127e8, // ldp x8,x9,[sp,#16]
            0xd503201f, // nop
            0xa90027e8, // stp x8,x9,[sp]
            0x910083ff, 0xd65f03c0,
        ];
        let out = pair_render(&m, 0, &ops);
        let read = "Native.StackRead16<global::Example.Record>(-16)";
        assert!(out.contains(read), "{out}");
        assert!(out.find("il2cpp_codegen_write_barrier_dirty").unwrap() < out.find(read).unwrap());
        assert!(out.contains("Native.StackWrite16(-32, __x8_"), "{out}");
        for (n, op) in [
            (1, 0xa90103e1), // reversed initial pair
            (2, 0x910003e0), // unrelated barrier address
            (3, 0x9400003f), // unknown call
            (4, 0xf9000bff), // overwrite half
            (5, 0xa94027e8), // other source
            (6, 0xaa0803ea), // extra use
            (6, 0x14000001), // block boundary
            (7, 0xa90023e9), // swapped
            (7, 0x290027e8), // narrow
        ] {
            let mut bad = ops;
            bad[n] = op;
            let out = pair_render(&m, 0, &bad);
            assert!(!out.contains(read), "{bad:x?} {out}");
        }
    }

    #[test]
    fn record_transfers_keep_the_source_order_and_the_stack_access() {
        let data = pair_field_input();
        let mut m = pair_field(&data);
        m.md.types[0].generic_container = -1;
        m.md.types[1].declaring_type = -1;
        m.md.types[1].name = "Record".into();
        m.md.types[1].namespace = "Example".into();
        let field_read = 0x3dc00401; // ldr q1,[x0,#16]
        let field_write = 0x3d800401; // str q1,[x0,#16]
        let clear = 0xa9017c1f; // stp xzr,xzr,[x0,#16]
        let save = 0x3d8003e1; // str q1,[sp]
        let reload = 0x3dc003e1; // ldr q1,[sp]
        let ret = 0xd65f03c0;
        let frame = |m: &Model<'_>, body: &[u32]| {
            let mut words = vec![0xd10043ff, 0x910003e1]; // sub sp,sp,#16; mov x1,sp
            words.extend_from_slice(&body[..body.len() - 1]);
            words.extend_from_slice(&[0x910043ff, ret]);
            pair_render(m, 0, &words)
        };
        let pair_read = 0xa9412408; // ldp x8,x9,[x0,#16]
        let pair_write = 0xa9012408; // stp x8,x9,[x0,#16]
        let pair_save = 0xa90027e8; // stp x8,x9,[sp]
        let pair_reload = 0xa94027e8; // ldp x8,x9,[sp]
        let copy = frame(&m, &[pair_read, clear, pair_save, ret]);
        assert!(
            copy.contains(" = this.Captured;") && copy.contains("Native.StackWrite16(-16, __x8_"),
            "{copy}"
        );
        assert!(copy.find(" = this.Captured;") < copy.find("this.Captured = default;"));
        let copy = frame(&m, &[pair_reload, pair_write, ret]);
        assert!(
            copy.contains("Native.StackRead16<global::Example.Record>(-16)")
                && copy.contains("this.Captured = __x8_"),
            "{copy}"
        );
        for ops in [
            vec![pair_read, 0xa90023e9, ret], // reverse the two halves
            vec![pair_read, 0xaa0903ea, pair_save, ret], // second use of high half
            vec![pair_read, 0x14000001, pair_save, ret], // block boundary
        ] {
            assert!(!frame(&m, &ops).contains("Native.StackWrite16("));
        }
        let read = frame(&m, &[field_read, clear, save, ret]);
        assert!(
            read.contains(" = this.Captured;") && read.contains("Native.StackWrite16("),
            "{read}"
        );
        assert!(
            read.find(" = this.Captured;") < read.find("this.Captured = default;")
                && read.find("this.Captured = default;") < read.find("Native.StackWrite16("),
            "{read}"
        );
        let write = frame(&m, &[reload, field_write, ret]);
        assert!(
            write.contains("Native.StackRead16<global::Example.Record>(")
                && write.contains("this.Captured = __v1_"),
            "{write}"
        );
        for ops in [
            vec![field_read, save, save, ret],       // second use
            vec![field_read, 0xfd0003e1, ret],       // str d1, [sp]
            vec![field_read, 0x14000001, save, ret], // cross block
            vec![field_read, 0x3d800421, ret],       // unknown address
        ] {
            let output = frame(&m, &ops);
            assert!(!output.contains(" = this.Captured;"), "{ops:x?} {output}");
        }
        m.md.types[1].flags = 16;
        assert!(!frame(&m, &[reload, field_write, ret]).contains("this.Captured = __v1_"));
    }

    #[test]
    fn clearing_a_pair_requires_one_whole_writable_record_on_this() {
        let mut data = pair_field_input();
        let clear = 0xa9017c1f; // stp xzr,xzr,[x0,#16]
        let emit = |m: &Model<'_>, op| pair_render(m, 0, &[op, 0xd65f03c0]);
        {
            let mut m = pair_field(&data);
            m.md.types[0].generic_container = -1;
            let text = emit(&m, clear);
            assert_eq!(
                text.matches("this.Captured = default;").count(),
                1,
                "{text}"
            );
            assert!(!text.contains("Native.stp"), "{text}");
            for op in [
                0xa901041f, // x1 supplies the high word
                0xa9017c01, // x1 supplies the low word
                0xa901fc1f, // shifted offset
                0x29027c1f, // only the first eight bytes
                0xa9817c1f, // pre-index updates the base
                0xa9017c3f, // not this
            ] {
                let text = emit(&m, op);
                assert!(!text.contains(" = default;"), "{op:x} {text}");
            }
            m.md.types[1].flags = 16;
            assert!(!emit(&m, clear).contains(" = default;"));
        }
        data.elf[0x858] = 0x20; // initonly
        let mut m = pair_field(&data);
        m.md.types[0].generic_container = -1;
        assert!(!emit(&m, clear).contains(" = default;"));
    }

    #[test]
    fn adjacent_loads_need_the_same_field_and_exact_return_width() {
        let data = pair_field_input();
        let m = pair_field(&data);
        let lo = 0xf9400800;
        let hi = 0xf9400c01;
        let ret = 0xd65f03c0;
        for words in [vec![hi, lo, ret], vec![0xaa0003e8, lo, 0xf9400d01, ret]] {
            let text = pair_render(&m, 0, &words);
            assert!(
                text.contains("this.Captured;") && !text.contains("Native.FromWords"),
                "{text}"
            );
        }
        for words in [
            vec![0xf9401001, lo, ret],
            vec![0xf9400c41, lo, ret],
            vec![0xb9401801, lo, ret],
            vec![hi, 0xb9001001, lo, ret],
            vec![hi, lo, 0xaa0103e2, ret],
            vec![0xf9400801, 0xf9400c00, ret],
        ] {
            let text = pair_render(&m, 0, &words);
            assert!(!text.contains("this.Captured;"), "{words:x?} {text}");
        }
    }

    #[test]
    fn private_reference_projection_needs_the_exact_unboxed_leaf_getter() {
        for (load, ret, expected) in [
            (0xf9400000u32, 0xd65f03c0u32, true),
            (0xf9400400, 0xd65f03c0, false), // different offset
            (0xb9400000, 0xd65f03c0, false), // narrower read
            (0xf9400000, 0xd503201f, false), // further effects possible
        ] {
            let mut data = input(8, 32);
            data.elf[0x100..0x104].copy_from_slice(&load.to_le_bytes());
            data.elf[0x104..0x108].copy_from_slice(&ret.to_le_bytes());
            data.elf[0x868..0x870].copy_from_slice(&0x000e0001u64.to_le_bytes());
            let mut m = aggregate(&data, &[6, 6]);
            m.md.types[0].generic_container = -1;
            m.md.types[0].method_start = 0;
            m.md.types[0].method_count = 1;
            m.md.fields[0].name = "k".into();
            m.md.fields[1].name = "v".into();
            m.boundaries = vec![0x4100, 0x4108];
            let f = &mut m.md.methods[0];
            f.name = "get_First".into();
            f.parameters.clear();
            f.return_type = 6;
            f.flags = 6;
            f.generic_container = -1;
            let mut caller = f.clone();
            caller.name = "Select".into();
            caller.declaring_type = 1;
            caller.flags = 16;
            caller.parameters = vec![Parameter {
                type_index: 0,
                name: "entry".into(),
                token: 0,
            }];
            let index = m.md.methods.len();
            m.md.methods.push(caller);
            assert_eq!(m.pair_size(0), Some(16));
            let text = pair_render(&m, index, &[0xd65f03c0]);
            assert_eq!(
                text.contains("return entry.get_First();"),
                expected,
                "{text}"
            );
            assert_eq!(
                text.contains("Native.StructWord(entry, 0)"),
                !expected,
                "{text}"
            );
        }
    }

    #[test]
    fn public_record_reassembly_distinguishes_word_sources_from_word_destinations() {
        let mut data = input(4, 28);
        data.elf[0x818..0x820].copy_from_slice(&0x00090006u64.to_le_bytes());
        let mut m = aggregate(&data, &[1, 1, 1]);
        m.md.types[0].generic_container = -1;
        m.md.types[0].flags = 8;
        m.md.types[0].method_count = 0;
        m.md.types[0].method_start = 0;
        for (field, name) in m.md.fields.iter_mut().zip(["a", "b", "c"]) {
            field.name = name.into();
        }
        let f = &mut m.md.methods[0];
        f.flags = 16;
        f.name = "Triple".into();
        f.return_type = 0;
        f.parameters = ["p", "q", "r"]
            .map(|name| Parameter {
                name: name.into(),
                type_index: 1,
                token: 0,
            })
            .to_vec();
        // mov w0,w0; orr x0,x0,x1,lsl #32; mov w1,w2; ret.
        let mut words = [0x2a0003e0, 0xaa018000, 0x2a0203e1, 0xd65f03c0];
        let text = pair_render(&m, 0, &words);
        assert!(
            text.contains("return new Example { a =")
                && text.contains(", b =")
                && text.contains(", c ="),
            "{text}"
        );
        // smull x0,w0,w1 writes a full 64 bits even though the first
        // operand read aliases its destination and is only 32 bits.
        words[0] = 0x9b217c00;
        let text = pair_render(&m, 0, &words);
        assert!(text.contains("Native.FromWords<Example>"), "{text}");
        m.md.methods[0].parameters[0].type_index = 0;
        let text = pair_render(&m, 0, &[0xd37ff800, 0xd65f03c0]); // lsl x0,x0,#1
        assert!(text.contains("Native.FromWords<Example>"), "{text}");
    }

    #[test]
    fn flag_record_requires_boolean_bits_and_an_exact_constructor() {
        for (store, value, expected) in [
            (0x39001002u32, 0xd2c00020, true), // strb w2,[x0,#4], byte = 1
            (0x39001002, 0xd2c00040, false),   // byte = 2, not canonical
            (0x39001402, 0xd2c00020, false),   // wrong offset
            (0xb9000402, 0xd2c00020, false),   // wrong width
            (0x39001001, 0xd2c00020, false),   // duplicated first argument
        ] {
            let mut data = input(4, 28);
            data.elf[0x818..0x820].copy_from_slice(&0x00080001u64.to_le_bytes());
            data.elf[0x828..0x830].copy_from_slice(&0x00020001u64.to_le_bytes());
            for (i, op) in [0xb9000001, store, 0xb9000803, 0xd65f03c0]
                .into_iter()
                .enumerate()
            {
                data.elf[0x100 + i * 4..0x104 + i * 4].copy_from_slice(&op.to_le_bytes());
            }
            let mut m = aggregate(&data, &[1, 2, 1]);
            m.boundaries = vec![0x4100, 0x4110];
            let d = &mut m.md.types[0];
            d.generic_container = -1;
            d.flags = 8;
            d.method_start = 0;
            d.method_count = 1;
            for (f, name) in m.md.fields.iter_mut().zip(["a", "flag", "b"]) {
                f.name = name.into();
            }
            let f = &mut m.md.methods[0];
            f.name = ".ctor".into();
            f.flags = 6;
            f.generic_container = -1;
            f.parameters = [1, 2, 1]
                .map(|type_index| Parameter {
                    name: Default::default(),
                    type_index,
                    token: 0,
                })
                .to_vec();
            let mut caller = f.clone();
            caller.name = "Build".into();
            caller.declaring_type = 1;
            caller.flags = 16;
            caller.return_type = 0;
            caller.parameters.clear();
            let id = m.md.methods.len();
            m.md.methods.push(caller);
            assert_eq!(m.pair_size(0), Some(12));
            let text = pair_render(&m, id, &[value, 0x528000e1, 0xd65f03c0]);
            assert_eq!(text.contains("return new Example("), expected, "{text}");
            assert_eq!(text.contains("Native.FromWords"), !expected, "{text}");
        }
    }
    #[test]
    fn scalar_from_an_argument_word_needs_a_matching_field_and_ssa_source() {
        let mut data = input(4, 32);
        data.elf[0x818..0x820].copy_from_slice(&0x000c0006u64.to_le_bytes());
        data.elf[0x868..0x870].copy_from_slice(&0x000e0006u64.to_le_bytes());
        let mut m = aggregate(&data, &[1, 1, 6]);
        m.md.types[0].generic_container = -1;
        m.md.types[0].flags = 8;
        for (field, name) in m.md.fields.iter_mut().zip(["a", "b", "c"]) {
            field.name = name.into();
        }
        let f = &mut m.md.methods[0];
        f.flags = 16;
        f.generic_container = -1;
        f.return_type = 1;
        f.parameters[0].type_index = 0;
        f.parameters[0].name = "item".into();
        assert_eq!(m.pair_size(0), Some(16));
        let render = |ops: &[u32]| pair_render(&m, 0, ops);
        let low = render(&[0x1e270000, 0xd65f03c0]);
        assert!(low.contains("return item.a;"), "{low}");
        let high = render(&[0xd360fc09, 0xd28000a8, 0x1e270120, 0xd65f03c0]);
        assert!(high.contains("return item.b;"), "{high}");
        for ops in [
            &[0xd360fc09, 0xd28000a9, 0x1e270120, 0xd65f03c0][..],
            &[0xd35ffc09, 0x1e270120, 0xd65f03c0],
            &[0x1e270020, 0xd65f03c0],
            &[0x9e670000, 0xd65f03c0],
        ] {
            let s = render(ops);
            assert!(
                !s.contains("return item.b;") && !s.contains("return item.c;"),
                "{s}"
            );
        }
    }
}

#[cfg(test)]
mod cache_tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn sparse_registered_types_allocate_only_touched_pages_and_keep_the_limit() {
        let cache = TypeCache::<OnceLock<Option<u64>>>::new(500_000);
        let pages = || cache.pages.iter().filter(|p| p.get().is_some()).count();
        assert_eq!(pages(), 0);
        assert!(cache.get(500_000).is_none() && cache.get(usize::MAX).is_none());
        let runs = AtomicUsize::new(0);
        std::thread::scope(|s| {
            for _ in 0..8 {
                s.spawn(|| {
                    assert_eq!(
                        cache.get(499_999).unwrap().get_or_init(|| {
                            runs.fetch_add(1, Ordering::Relaxed);
                            Some(91)
                        }),
                        &Some(91)
                    );
                });
            }
        });
        assert_eq!(runs.load(Ordering::Relaxed), 1);
        assert_eq!(pages(), 1);
        assert!(cache.get(0).unwrap().set(None).is_ok());
        assert!(cache.get(1).unwrap().get().is_none());
        assert_eq!(pages(), 2);
        assert!(TypeCache::<u32>::new(0).get(0).is_none());

        let tail = TypeCache::<OnceLock<usize>>::new(TYPE_PAGE + 1);
        let first = tail.get(TYPE_PAGE - 1).unwrap();
        let value = first.get_or_init(|| *tail.get(TYPE_PAGE - 2).unwrap().get_or_init(|| 11));
        assert_eq!(*value, 11);
        assert!(tail.get(TYPE_PAGE).unwrap().set(13).is_ok());
        assert_eq!(tail.pages[1].get().unwrap().len(), 1);
        assert!(tail.get(TYPE_PAGE + 1).is_none());
    }
}
