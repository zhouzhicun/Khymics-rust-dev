//! IL2CPP global-metadata.dat. Numeric references to Il2CppType (including
//! parent_type and return_type) index the native registration, not `types`.
//! Definition ranges and method.declaring_type are local table indices.
use anyhow::{Context, Result, bail, ensure};
use std::{borrow::Cow, ops::Range};
mod defaults;

#[derive(Debug)]
pub struct Metadata<'a> {
    pub version: u32,
    defaults: defaults::Defaults<'a>,
    /// Borrow the literal heap, including embedded NULs. A range may
    /// be shared by several entries in the old length/offset format.
    pub literal_data: Cow<'a, [u8]>,
    pub literal_ranges: Vec<Range<u32>>,
    /// (runtime type index, field ordinal within that type).
    pub field_refs: Vec<(i32, i32)>,
    pub images: Vec<Image>,
    pub assemblies: Vec<AssemblyDef>,
    pub types: Vec<TypeDef>,
    pub methods: Vec<MethodDef<'a>>,
    pub fields: Vec<FieldDef<'a>>,
    pub properties: Vec<PropertyDef>,
    pub events: Vec<EventDef>,
    pub nested_types: Vec<u32>,
    pub interfaces: Vec<i32>,
    pub referenced_assemblies: Vec<u32>,
    pub generic_containers: Vec<GenericContainer>,
    pub generic_parameters: Vec<GenericParameter>,
    pub generic_constraints: Vec<i32>,
    pub vtable_methods: Vec<u32>,
    pub interface_offsets: Vec<(i32, i32)>,
}

#[derive(Debug, Clone)]
pub struct Image {
    pub name: String,
    pub assembly_index: i32,
    pub type_start: u32,
    pub type_count: u32,
    pub entry_point: i32,
    pub token: u32,
}

#[derive(Debug, Clone)]
pub struct AssemblyDef {
    pub name: String,
    pub image_index: u32,
    pub token: u32,
    pub referenced_start: u32,
    pub referenced_count: u32,
}

#[derive(Debug, Clone)]
pub struct TypeDef {
    pub namespace: String,
    pub name: String,
    pub byval_type: i32,
    pub declaring_type: i32,
    pub parent_type: i32,
    pub generic_container: i32,
    pub flags: u32,
    pub bitfield: u32,
    pub token: u32,
    pub method_start: u32,
    pub method_count: u32,
    pub field_start: u32,
    pub field_count: u32,
    pub event_start: u32,
    pub event_count: u32,
    pub property_start: u32,
    pub property_count: u32,
    pub nested_start: u32,
    pub nested_count: u32,
    pub interface_start: u32,
    pub interface_count: u32,
    pub vtable_start: u32,
    pub vtable_count: u32,
    pub interface_offset_start: u32,
    pub interface_offset_count: u32,
}

#[derive(Debug, Clone)]
pub struct MethodDef<'a> {
    pub name: Cow<'a, str>,
    pub declaring_type: u32,
    pub token: u32,
    pub return_type: i32,
    pub flags: u16,
    pub impl_flags: u16,
    pub slot: u16,
    pub generic_container: i32,
    pub parameter_start: u32,
    pub parameters: Vec<Parameter<'a>>,
}

impl MethodDef<'_> {
    /// A closed signature in the analysis cache owns its names so that
    /// it doesn't tie the entire analysis to the raw input buffer.
    pub(crate) fn owned_signature(&self) -> MethodDef<'static> {
        MethodDef {
            name: Cow::Owned(self.name.to_string()),
            declaring_type: self.declaring_type,
            token: self.token,
            return_type: self.return_type,
            flags: self.flags,
            impl_flags: self.impl_flags,
            slot: self.slot,
            generic_container: self.generic_container,
            parameter_start: self.parameter_start,
            parameters: self
                .parameters
                .iter()
                .map(|p| Parameter {
                    name: Cow::Owned(p.name.to_string()),
                    token: p.token,
                    type_index: p.type_index,
                })
                .collect(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct Parameter<'a> {
    pub name: Cow<'a, str>,
    pub type_index: i32,
    pub token: u32,
}

#[derive(Debug, Clone)]
pub struct FieldDef<'a> {
    pub name: Cow<'a, str>,
    pub type_index: i32,
    pub token: u32,
}

/// Accessors are relative to the declaring type's method_start.
#[derive(Debug, Clone)]
pub struct PropertyDef {
    pub name: String,
    pub get: i32,
    pub set: i32,
    pub attributes: u32,
    pub token: u32,
}

#[derive(Debug, Clone)]
pub struct EventDef {
    pub name: String,
    pub type_index: i32,
    pub add: i32,
    pub remove: i32,
    pub raise: i32,
    pub token: u32,
}

#[derive(Debug, Clone)]
pub struct GenericContainer {
    pub owner: u32,
    pub is_method: bool,
    pub parameter_start: u32,
    pub parameter_count: u32,
}

#[derive(Debug, Clone)]
pub struct GenericParameter {
    pub owner: u32,
    pub name: String,
    pub constraint_start: u32,
    pub constraint_count: u32,
    pub number: u16,
    pub flags: u16,
}

struct Cursor<'a>(&'a [u8]);

impl Cursor<'_> {
    // Decode the fixed-width little-endian fields inside the row reader.
    // Out-of-line Result calls otherwise repeat both bounds and ABI work
    // for every field in dense metadata tables.
    #[inline(always)]
    fn take<const N: usize>(&mut self) -> Result<[u8; N]> {
        let (value, rest) = self
            .0
            .split_first_chunk::<N>()
            .context("truncated metadata")?;
        self.0 = rest;
        Ok(*value)
    }

    #[inline(always)]
    fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.take()?))
    }
    #[inline(always)]
    fn u16(&mut self) -> Result<u16> {
        Ok(u16::from_le_bytes(self.take()?))
    }

    // The all-ones sentinel survives index narrowing (0xff, 0xffff, 0xffffffff).
    #[inline(always)]
    fn index(&mut self, width: usize) -> Result<i32> {
        Ok(match width {
            1 => match self.take::<1>()?[0] {
                u8::MAX => -1,
                n => n.into(),
            },
            2 => match self.u16()? {
                u16::MAX => -1,
                n => n.into(),
            },
            4 => self.u32()? as i32,
            _ => bail!("invalid index width {width}"),
        })
    }
}

const NAME_SLOTS: usize = 8192;

// Most names end in the first two words. Subtracting one in every byte
// marks zero bytes in the high bit. A borrow can also mark a following
// 0x01, but cannot change the first mark in little-endian order.
#[inline]
fn name_len(mut bytes: &[u8]) -> Option<usize> {
    let mut offset = 0;
    for _ in 0..4 {
        let Some((word, rest)) = bytes.split_first_chunk::<8>() else {
            break;
        };
        let w = u64::from_le_bytes(*word);
        let zero = w.wrapping_sub(0x0101_0101_0101_0101) & !w & 0x8080_8080_8080_8080;
        if zero != 0 {
            return Some(offset + (zero.trailing_zeros() as usize >> 3));
        }
        offset += 8;
        bytes = rest;
    }
    Some(
        offset
            + std::ffi::CStr::from_bytes_until_nul(bytes)
                .ok()?
                .to_bytes()
                .len(),
    )
}

struct Names<'a> {
    bytes: &'a [u8],
    remaining: usize,
    // A small per-heap cache covers shared parameter and member names.
    // The hash only selects a candidate. Its start must match exactly.
    cache: Vec<Option<&'a str>>,
}
impl<'a> Names<'a> {
    fn new(bytes: &'a [u8], remaining: usize) -> Self {
        Self {
            bytes,
            remaining,
            cache: vec![None; NAME_SLOTS],
        }
    }

    fn read(&mut self, row: &mut Cursor<'_>) -> Result<String> {
        Ok(self.borrow(row)?.to_owned())
    }
    // Many method, parameter and field names point into the same heap.
    // Validate every reference, but keep the bytes shared with the input.
    fn borrow(&mut self, row: &mut Cursor<'_>) -> Result<&'a str> {
        let index = row.u32()? as usize;
        let bytes = self
            .bytes
            .get(index..)
            .context("name index outside string heap")?;
        let slot = &mut self.cache[index % NAME_SLOTS];
        let name = if let Some(name) = *slot
            && name.as_ptr() == bytes.as_ptr()
        {
            name
        } else {
            let len = name_len(bytes).context("unterminated metadata name")?;
            let name = std::str::from_utf8(&bytes[..len]).context("invalid UTF-8 metadata name")?;
            *slot = Some(name);
            name
        };
        // Charge every reference, including hits, against the expansion limit.
        self.remaining = self
            .remaining
            .checked_sub(name.len())
            .context("excessive metadata name expansion")?;
        Ok(name)
    }
}

#[derive(Clone, Copy)]
struct Table<'a> {
    bytes: &'a [u8],
    count: Option<usize>,
}

impl<'a> Table<'a> {
    fn measured(&self) -> Result<Option<usize>> {
        match self.count {
            Some(0) => {
                ensure!(self.bytes.is_empty(), "nonempty table with zero rows");
                Ok(None)
            }
            Some(n) => {
                ensure!(
                    self.bytes.len().is_multiple_of(n),
                    "inconsistent metadata record count"
                );
                Ok(Some(self.bytes.len() / n))
            }
            None => Ok(None),
        }
    }

    fn len(&self, width: usize) -> Result<usize> {
        ensure!(
            width > 0 && self.bytes.len().is_multiple_of(width),
            "table of {} bytes not divisible by row width {width}",
            self.bytes.len()
        );
        let count = self.bytes.len() / width;
        if let Some(declared) = self.count {
            ensure!(
                declared == count,
                "table has {count} rows, expected {declared}"
            );
        }
        Ok(count)
    }

    fn read<T>(
        &self,
        name: &str,
        width: usize,
        mut parse: impl FnMut(&mut Cursor) -> Result<T>,
    ) -> Result<Vec<T>> {
        let count = self.len(width).with_context(|| name.to_owned())?;
        let mut values = Vec::with_capacity(count);
        for (i, data) in self.bytes.chunks_exact(width).enumerate() {
            let mut row = Cursor(data);
            let value = parse(&mut row).with_context(|| format!("{name}[{i}]"))?;
            ensure!(row.0.is_empty(), "{name}[{i}] has unexpected trailing data");
            values.push(value);
        }
        Ok(values)
    }
}

fn directory(data: &[u8], version: u32, stride: usize) -> Result<Vec<Table<'_>>> {
    let mut cursor = Cursor(&data[8..]);
    let header = Cursor(cursor.0).u32()? as usize;
    let count = if version == 24 {
        if header == 8 + 33 * stride { 33 } else { 32 }
    } else {
        31
    };
    let mut end = 8 + count * stride;
    let mut tables = Vec::with_capacity(count);
    for i in 0..count {
        let offset = cursor.u32()? as usize;
        let size = cursor.u32()? as usize;
        ensure!(
            offset >= end && offset - end <= 4096,
            "invalid or overlapping directory entry {i}"
        );
        end = offset
            .checked_add(size)
            .context("metadata offset overflow")?;
        let bytes = data
            .get(offset..end)
            .with_context(|| format!("directory entry {i} exceeds metadata"))?;
        let count = if stride == 12 {
            let n = cursor.u32()? as usize;
            ensure!(n <= size, "invalid count in directory entry {i}");
            Some(n)
        } else {
            None
        };
        tables.push(Table { bytes, count });
    }
    Ok(tables)
}

fn narrow(count: usize) -> usize {
    match count {
        0..=255 => 1,
        256..=65535 => 2,
        _ => 4,
    }
}

fn width(value: usize) -> Result<usize> {
    ensure!(
        matches!(value, 1 | 2 | 4),
        "invalid metadata index width {value}"
    );
    Ok(value)
}

fn measured_index(table: Table, fixed: usize, fallback: usize) -> Result<usize> {
    match table.measured()? {
        Some(size) => width(size.checked_sub(fixed).context("short metadata row")?),
        None => Ok(fallback),
    }
}

#[inline(always)]
fn span(start: i32, count: u32, limit: usize) -> Result<Range<usize>> {
    if count == 0 {
        return Ok(0..0);
    }
    let begin = usize::try_from(start).context("missing start for nonempty range")?;
    let end = begin
        .checked_add(count as usize)
        .context("range overflow")?;
    ensure!(
        end <= limit,
        "metadata range {begin}..{end} exceeds {limit}"
    );
    Ok(begin..end)
}

// v24.0 and v24.1 put RGCTX records before the images. v24.2+ removed
// the column group from types and methods, and some headers gained WinRT
// strings at the end. Use all relevant row sizes to distinguish the layouts.
fn legacy_layout(tables: &[Table<'_>]) -> Result<(bool, bool)> {
    if tables.len() != 33 {
        return Ok((false, false));
    }
    let mut matching = None;
    for (ty, method, image, pos) in [(92, 32, 40, 20), (100, 52, 40, 21), (104, 56, 32, 21)] {
        let images = tables[pos].bytes.len();
        let assemblies = tables[pos + 1].bytes.len();
        if images == 0
            || !images.is_multiple_of(image)
            || !tables[19].bytes.len().is_multiple_of(ty)
            || !tables[5].bytes.len().is_multiple_of(method)
        {
            continue;
        }
        let count = images / image;
        if assemblies > 0
            && !(assemblies.is_multiple_of(count) && matches!(assemblies / count, 64 | 68))
        {
            continue;
        }
        ensure!(matching.is_none(), "ambiguous v24 metadata layout");
        matching = Some((pos == 21, ty == 104));
    }
    matching.context("unrecognized v24 metadata layout")
}

fn literal_ranges(table: Table<'_>, version: u32, data_size: u32) -> Result<Vec<Range<u32>>> {
    if table.bytes.is_empty() {
        return Ok(Vec::new());
    }
    ensure!(
        table.bytes.len().is_multiple_of(4),
        "truncated string literal table"
    );
    let words = table.bytes.len() / 4;
    let last = Cursor(&table.bytes[table.bytes.len() - 4..]).u32()?;
    // New directories may count the terminal offset as a row, or count
    // only actual strings. A pair table has exactly two words per row.
    let explicit_sentinel = table.count == Some(words - 1) && last == data_size;
    let compact = match table.count {
        Some(n) if n == words => true,
        Some(n) if n.checked_mul(2) == Some(words) && (version < 39 || !explicit_sentinel) => false,
        Some(_) if explicit_sentinel => true,
        Some(_) => bail!("inconsistent string literal count"),
        None => version >= 39,
    };
    if !compact {
        return table.read("stringLiteral", 8, |r| {
            let length = r.u32()?;
            let start = r.u32()?;
            let end = start
                .checked_add(length)
                .context("literal offset overflow")?;
            ensure!(end <= data_size, "literal outside stringLiteralData");
            Ok(start..end)
        });
    }
    let sentinel = explicit_sentinel || (version >= 39 && last == data_size);
    let count = words - usize::from(sentinel);
    let mut ranges = Vec::with_capacity(count);
    let mut row = Cursor(table.bytes);
    let mut start = row.u32()?;
    for i in 0..count {
        let end = if i + 1 < words { row.u32()? } else { data_size };
        ensure!(
            start <= end && end <= data_size,
            "bad stringLiteral[{i}] offsets"
        );
        ranges.push(start..end);
        start = end;
    }
    Ok(ranges)
}

impl<'a> Metadata<'a> {
    /// Returns only exact UTF-8 strings. An out-of-range index or an isolated
    /// UTF-16 surrogate encoded as WTF-8 must not produce invented text.
    pub fn literal(&self, index: u32) -> Option<&str> {
        let range = self.literal_ranges.get(index as usize)?;
        std::str::from_utf8(
            self.literal_data
                .get(range.start as usize..range.end as usize)?,
        )
        .ok()
    }

    pub fn literal_count(&self) -> usize {
        self.literal_ranges.len()
    }
    pub fn field_ref_count(&self) -> usize {
        self.field_refs.len()
    }

    pub fn parse(data: &'a [u8]) -> Result<Self> {
        let mut header = Cursor(data);
        ensure!(
            header.u32()? == 0xfab1_1baf,
            "invalid global-metadata.dat magic"
        );
        let version = header.u32()?;
        ensure!(
            (24..=39).contains(&version),
            "unsupported metadata version {version}"
        );
        // Reject ambiguous directories instead of interpreting an offset as a count.
        let tables = match (directory(data, version, 8), directory(data, version, 12)) {
            (Ok(t), Err(_)) | (Err(_), Ok(t)) => t,
            (Ok(_), Ok(_)) => bail!("ambiguous metadata directory"),
            (Err(old), Err(new)) => return Err(if version >= 38 { new } else { old }),
        };
        let literal_ranges = literal_ranges(tables[0], version, tables[1].bytes.len() as u32)?;
        let mut names = Names::new(tables[2].bytes, data.len().saturating_mul(8));
        let events = tables[3];
        let properties = tables[4];
        let methods = tables[5];
        let parameters = tables[10];
        let fields = tables[11];
        let generic_parameters = tables[12];
        let constraints = tables[13];
        let containers = tables[14];
        let nested = tables[15];
        let interfaces = tables[16];
        let vtable = tables[17];
        let interface_offsets = tables[18];
        let types = tables[19];
        let (legacy_rgctx, custom_attribute) = legacy_layout(&tables)?;
        let image_position = if legacy_rgctx { 21 } else { 20 };
        let images = tables[image_position];
        let assemblies = tables[image_position + 1];
        let refs_pos = image_position + if version == 24 { 4 } else { 2 };
        let refs = tables[refs_pos];
        let ref_type = measured_index(refs, 4, 4)?;
        let field_refs = refs.read("fieldRefs", ref_type + 4, |r| {
            Ok((r.index(ref_type)?, r.index(4)?))
        })?;
        let references = tables[refs_pos + 1];
        let attr = if custom_attribute { 4 } else { 0 };
        let legacy_method = if legacy_rgctx { 20 } else { 0 };
        let type_def = types.count.map(narrow).unwrap_or(4);
        let type_idx = measured_index(
            fields,
            8,
            measured_index(parameters, 8, measured_index(interface_offsets, 4, 4)?)?,
        )?;
        let generic = measured_index(
            generic_parameters,
            12,
            containers.count.map(narrow).unwrap_or(4),
        )?;
        let method_idx = match properties.measured()? {
            Some(n) if n >= 12 && n.is_multiple_of(2) => width((n - 12) / 2)?,
            _ => 4,
        };
        let method_fixed = 16
            + type_def
            + type_idx
            + generic
            + attr
            + legacy_method
            + if version >= 31 { 4 } else { 0 };
        let param_idx = measured_index(methods, method_fixed, 4)?;
        let param_size = 8 + type_idx + attr;
        let param_len = parameters.len(param_size).context("parameters")?;
        let method_len = methods.len(method_fixed + param_idx).context("methods")?;
        let type_size = 8
            + 3 * type_idx
            + generic
            + 4
            + 7 * 4
            + method_idx
            + 16
            + 8
            + if version == 24 { 4 } else { 0 }
            + if version <= 31 { 4 } else { 0 }
            + if legacy_rgctx { 8 } else { 0 }
            + attr;
        let type_len = types.len(type_size).context("types")?;
        ensure!(type_len > 0, "missing type definitions");

        let images = images.read(
            "images",
            28 + 2 * type_def + method_idx - if custom_attribute { 8 } else { 0 },
            |r| {
                let name = names.read(r)?;
                let assembly_index = r.index(4)?;
                let start = r.index(type_def)?;
                let type_count = r.u32()?;
                let type_start = span(start, type_count, type_len)?.start as u32;
                r.index(type_def)?; // exported types
                r.u32()?;
                let entry_point = r.index(method_idx)?;
                let token = r.u32()?;
                if !custom_attribute {
                    r.take::<8>()?;
                }
                Ok(Image {
                    name,
                    assembly_index,
                    type_start,
                    type_count,
                    entry_point,
                    token,
                })
            },
        )?;
        ensure!(!images.is_empty(), "missing metadata images");

        let referenced_assemblies = references.read("referencedAssemblies", 4, |r| r.u32())?;
        let assemblies = if assemblies.bytes.is_empty() {
            Vec::new()
        } else {
            let stride = assemblies.bytes.len() / images.len();
            ensure!(
                assemblies.bytes.len().is_multiple_of(images.len()) && matches!(stride, 64 | 68),
                "invalid assembly record size"
            );
            let mut index = 0;
            let rows = assemblies.read("assemblies", stride, |r| {
                let image_index = r.u32()?;
                let image = images
                    .get(image_index as usize)
                    .context("assembly image index")?;
                ensure!(
                    image.assembly_index == index,
                    "assembly/image index mismatch"
                );
                index += 1;
                let token = r.u32()?;
                if version >= 38 && stride == 68 {
                    r.u32()?;
                } // module token
                let start = r.index(4)?;
                let referenced_count = r.u32()?;
                let referenced_start =
                    span(start, referenced_count, referenced_assemblies.len())?.start as u32;
                let name = names.read(r)?;
                // Remaining bytes hold culture, public key and version details.
                r.0 = &[];
                Ok(AssemblyDef {
                    name,
                    image_index,
                    token: if custom_attribute { 0 } else { token },
                    referenced_start,
                    referenced_count,
                })
            })?;
            ensure!(
                referenced_assemblies
                    .iter()
                    .all(|&idx| (idx as usize) < rows.len()),
                "bad referenced assembly"
            );
            rows
        };

        let fields = fields.read("fields", param_size, |r| {
            let name = Cow::Borrowed(names.borrow(r)?);
            let type_index = r.index(type_idx)?;
            if custom_attribute {
                r.u32()?;
            }
            Ok(FieldDef {
                name,
                type_index,
                token: r.u32()?,
            })
        })?;
        let properties = properties.read("properties", 12 + 2 * method_idx + attr, |r| {
            let name = names.read(r)?;
            let get = r.index(method_idx)?;
            let set = r.index(method_idx)?;
            let attributes = r.u32()?;
            if custom_attribute {
                r.u32()?;
            }
            Ok(PropertyDef {
                name,
                get,
                set,
                attributes,
                token: r.u32()?,
            })
        })?;
        let events = events.read("events", 8 + type_idx + 3 * method_idx + attr, |r| {
            let name = names.read(r)?;
            let type_index = r.index(type_idx)?;
            let add = r.index(method_idx)?;
            let remove = r.index(method_idx)?;
            let raise = r.index(method_idx)?;
            if custom_attribute {
                r.u32()?;
            }
            Ok(EventDef {
                name,
                type_index,
                add,
                remove,
                raise,
                token: r.u32()?,
            })
        })?;

        let nested_width = measured_index(nested, 0, 4)?;
        let nested_types = nested.read("nestedTypes", nested_width, |r| {
            let idx = r.index(nested_width)? as u32;
            ensure!((idx as usize) < type_len, "nested type outside type table");
            Ok(idx)
        })?;
        let interfaces = interfaces.read("interfaces", type_idx, |r| r.index(type_idx))?;
        let vtable_methods = vtable.read("vtableMethods", 4, |r| r.u32())?;
        let interface_offsets = interface_offsets.read("interfaceOffsets", type_idx + 4, |r| {
            Ok((r.index(type_idx)?, r.u32()? as i32))
        })?;
        let generic_constraints =
            constraints.read("genericConstraints", type_idx, |r| r.index(type_idx))?;
        let container_len = containers.len(16).context("genericContainers")?;
        let generic_parameters =
            generic_parameters.read("genericParameters", generic + 12, |r| {
                let owner = r.index(generic)? as u32;
                ensure!(
                    (owner as usize) < container_len,
                    "invalid generic parameter owner"
                );
                let name = names.read(r)?;
                let start = r.index(2)?;
                let constraint_count = u32::from(r.u16()?);
                let constraint_start =
                    span(start, constraint_count, generic_constraints.len())?.start as u32;
                Ok(GenericParameter {
                    owner,
                    name,
                    constraint_start,
                    constraint_count,
                    number: r.u16()?,
                    flags: r.u16()?,
                })
            })?;
        let generic_containers = containers.read("genericContainers", 16, |r| {
            let owner = r.u32()?;
            let parameter_count = r.u32()?;
            let is_method = match r.u32()? {
                0 => false,
                1 => true,
                _ => bail!("unknown type of generic owner"),
            };
            ensure!(
                (owner as usize) < if is_method { method_len } else { type_len },
                "invalid generic owner index"
            );
            let parameter_start =
                span(r.index(4)?, parameter_count, generic_parameters.len())?.start as u32;
            Ok(GenericContainer {
                owner,
                is_method,
                parameter_start,
                parameter_count,
            })
        })?;

        let types = types.read("types", type_size, |r| {
            let name = names.read(r)?;
            let namespace = names.read(r)?;
            if custom_attribute {
                r.u32()?;
            }
            let byval_type = r.index(type_idx)?;
            if version == 24 {
                r.u32()?;
            } // byref
            let declaring_type = r.index(type_idx)?;
            let parent_type = r.index(type_idx)?;
            if version <= 31 {
                r.u32()?;
            } // element
            if legacy_rgctx {
                r.take::<8>()?;
            }
            let generic_container = r.index(generic)?;
            ensure!(
                generic_container == -1 || (generic_container as usize) < container_len,
                "bad type generic container"
            );
            let flags = r.u32()?;
            let field = r.index(4)?;
            let method = r.index(method_idx)?;
            let event = r.index(4)?;
            let property = r.index(4)?;
            let nested = r.index(4)?;
            let interface = r.index(4)?;
            let vtable = r.index(4)?;
            let offset = r.index(4)?;
            let method_count = u32::from(r.u16()?);
            let property_count = u32::from(r.u16()?);
            let field_count = u32::from(r.u16()?);
            let event_count = u32::from(r.u16()?);
            let nested_count = u32::from(r.u16()?);
            let vtable_count = u32::from(r.u16()?);
            let interface_count = u32::from(r.u16()?);
            let interface_offset_count = u32::from(r.u16()?);
            Ok(TypeDef {
                name,
                namespace,
                byval_type,
                declaring_type,
                parent_type,
                generic_container,
                flags,
                bitfield: r.u32()?,
                token: r.u32()?,
                method_start: span(method, method_count, method_len)?.start as u32,
                method_count,
                field_start: span(field, field_count, fields.len())?.start as u32,
                field_count,
                property_start: span(property, property_count, properties.len())?.start as u32,
                property_count,
                event_start: span(event, event_count, events.len())?.start as u32,
                event_count,
                nested_start: span(nested, nested_count, nested_types.len())?.start as u32,
                nested_count,
                interface_start: span(interface, interface_count, interfaces.len())?.start as u32,
                interface_count,
                vtable_start: span(vtable, vtable_count, vtable_methods.len())?.start as u32,
                vtable_count,
                interface_offset_start: span(
                    offset,
                    interface_offset_count,
                    interface_offsets.len(),
                )?
                .start as u32,
                interface_offset_count,
            })
        })?;

        let mut next_parameter = 0;
        let mut method_id = 0;
        let methods = methods.read("methods", method_fixed + param_idx, |r| {
            let name = Cow::Borrowed(names.borrow(r)?);
            let declaring_type = r.index(type_def)? as u32;
            let owner = types
                .get(declaring_type as usize)
                .context("method owner outside type table")?;
            ensure!(
                (owner.method_start..owner.method_start + owner.method_count).contains(&method_id),
                "method outside its declaring type"
            );
            method_id += 1;
            let return_type = r.index(type_idx)?;
            if version >= 31 {
                r.u32()?;
            } // return parameter token
            let start = r.index(param_idx)?;
            if custom_attribute {
                r.u32()?;
            }
            let generic_container = r.index(generic)?;
            ensure!(
                generic_container == -1 || (generic_container as usize) < container_len,
                "bad method generic container"
            );
            if legacy_rgctx {
                r.take::<20>()?;
            }
            let token = r.u32()?;
            let flags = r.u16()?;
            let impl_flags = r.u16()?;
            let slot = r.u16()?;
            let range = span(start, u32::from(r.u16()?), param_len)?;
            // Each parameter belongs to exactly one method. Decode directly
            // into that method instead of retaining a second set of strings.
            if !range.is_empty() {
                ensure!(
                    range.start == next_parameter,
                    "non-contiguous parameter range"
                );
                next_parameter = range.end;
            }
            let mut args = Vec::with_capacity(range.len());
            for row in parameters.bytes[range.start * param_size..range.end * param_size]
                .chunks_exact(param_size)
            {
                let mut p = Cursor(row);
                let name = Cow::Borrowed(names.borrow(&mut p)?);
                let token = p.u32()?;
                if custom_attribute {
                    p.u32()?;
                }
                args.push(Parameter {
                    name,
                    token,
                    type_index: p.index(type_idx)?,
                });
            }
            Ok(MethodDef {
                name,
                declaring_type,
                return_type,
                token,
                flags,
                impl_flags,
                slot,
                generic_container,
                parameter_start: range.start as u32,
                parameters: args,
            })
        })?;
        ensure!(next_parameter == param_len, "unreferenced parameters");
        Ok(Self {
            version,
            defaults: defaults::Defaults::read(tables[7], tables[8].bytes, type_idx)
                .map(|values| values.with_parameters(tables[6], type_idx))
                .unwrap_or_default(),
            literal_data: Cow::Borrowed(tables[1].bytes),
            literal_ranges,
            field_refs,
            images,
            assemblies,
            referenced_assemblies,
            types,
            methods,
            fields,
            properties,
            events,
            nested_types,
            interfaces,
            generic_containers,
            generic_parameters,
            generic_constraints,
            vtable_methods,
            interface_offsets,
        })
    }
}

#[cfg(test)]
#[path = "metadata/tests.rs"]
pub(crate) mod tests;
