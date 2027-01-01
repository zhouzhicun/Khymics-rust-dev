use super::*;
use crate::input::Inputs;

const THUNK: [u32; 2] = [0xaa1f03e1, 0x1400002f]; // mov x1,xzr; b 0x41c0

fn image(body: [u32; 2]) -> Inputs {
    let mut elf = crate::native::tests::example();
    elf[0x480..0x48b].copy_from_slice(b"Example.dll");
    let mut put = |at: usize, v: u64| elf[at..at + 8].copy_from_slice(&v.to_le_bytes());
    put(0x400, 0x4108);
    put(0x640, 0xffff_ffff_0000_0000);
    put(0x530, 20);
    put(0x538, 0x740);
    for id in 0..20 {
        put(
            0x740 + id * 8,
            match id {
                16 => 0x800,
                17 => 0x820,
                18 => 0x830,
                _ => 0x810,
            },
        );
    }
    put(0x808, 0x120000);
    put(0x818, 0x080000);
    put(0x828, 0x010000);
    put(0x830, 1);
    put(0x838, 0x1c0000);
    put(0x100, body[0] as u64 | ((body[1] as u64) << 32));
    Inputs {
        elf,
        metadata: crate::metadata::tests::fixture(31, 4),
    }
}

fn model(data: &Inputs) -> Model<'_> {
    let mut m = Model::load(data).unwrap();
    m.md.types[0].generic_container = -1;
    m.md.methods[0].generic_container = -1;
    m.md.types[0].parent_type = 18;
    m.md.types[0].field_count = 0;
    let mut parent = m.md.types[0].clone();
    parent.name = "Parent".into();
    parent.parent_type = -1;
    parent.byval_type = 18;
    parent.method_start = 1;
    m.md.types.push(parent);
    m.image_of_type.push(0);
    let ctor = &mut m.md.methods[0];
    ctor.name = ".ctor".into();
    ctor.parameters.clear();
    ctor.flags = 0x1886;
    ctor.return_type = 17;
    let mut p = ctor.clone();
    p.declaring_type = 1;
    m.md.methods.push(p);
    m.addresses.push(Some(0x41c0));
    m.address_map
        .insert(0x41c0, crate::model::AddressMethods::Single(1));
    m.helpers.insert(
        0x4184,
        crate::helpers::Helper::new("il2cpp_object_new", 1, true),
    );
    m
}

fn source(m: &Model<'_>, words: &[u32], allocate: bool) -> String {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let g = Graph::build(0x4100, &bytes, |t| m.call_mask(t), 0).unwrap();
    let mut f = crate::usage::Facts::default();
    if allocate {
        f.classes
            .insert(g.steps.iter().find_map(|s| s.written(0)).unwrap(), 16);
    }
    let a = crate::infer::Analysis::new(&g, m, 0, &f);
    crate::emit::render(m, &g, 0, f, a).unwrap().0
}

#[test]
fn initializer_is_the_first_unconditional_effect_on_this() {
    let data = image(THUNK);
    let mut m = model(&data);
    for words in [
        &THUNK[..],
        &[0xf81f0ffe, 0xaa1f03e1, 0x9400002e, 0xf84107fe, 0xd65f03c0],
    ] {
        let text = source(&m, words, false);
        assert!(
            text.contains(" : base()") && !text.contains("Native.Constructor"),
            "{text}"
        );
    }
    for first in [0xb9001001, 0xaa0203e0, 0x2a0003e0] {
        // field write, changed receiver, truncated receiver
        let text = source(&m, &[first, THUNK[0], 0x1400002e], false);
        assert!(
            !text.contains(" : base()") && text.contains("Native.Constructor"),
            "{text}"
        );
    }
    for first in [0xaa0203e1, 0xd503201f] {
        assert!(!source(&m, &[first, THUNK[1]], false).contains(" : base()"));
    }
    // A conditional edge to the same target is not an initializer.
    assert!(!source(&m, &[THUNK[0], 0x540005e0, 0xd65f03c0], false).contains(" : base()"));
    m.md.methods[1].parameters.push(crate::metadata::Parameter {
        name: "offset".into(),
        type_index: 19,
        token: 0x08000001,
    });
    assert!(!source(&m, &THUNK, false).contains(" : base()"));
    m.md.methods[1].parameters.clear();
    m.md.methods[1].flags = 0x1881;
    assert!(!source(&m, &THUNK, false).contains(" : base()"));
    m.md.methods[1].flags = 0x1886;
    m.md.types[0].parent_type = -1;
    assert!(!source(&m, &THUNK, false).contains(" : base()"));
}

#[test]
fn inlined_allocation_requires_an_exact_forwarder_and_no_escape() {
    // ldr x0,[x0]; bl object_new; mov x1,xzr; mov x19,x0; bl Parent::.ctor; ret
    let mut code = [
        0xf9400000, 0x94000020, THUNK[0], 0xaa0003f3, 0x9400002c, 0xd65f03c0,
    ];
    for (body, fold) in [
        (THUNK, true),
        ([0xf900001f, THUNK[1]], false),
        ([THUNK[0], 0x1400002e], false),
    ] {
        let data = image(body);
        let text = source(&model(&data), &code, true);
        assert_eq!(text.contains(" = new "), fold, "{text}");
        assert_eq!(text.contains("Native.Constructor"), !fold, "{text}");
        assert_eq!(text.contains("Native.Allocate"), !fold, "{text}");
    }
    let data = image(THUNK);
    let mut ambiguous = model(&data);
    ambiguous.md.types[0].method_count = 2;
    assert!(source(&ambiguous, &code, true).contains("Native.Allocate"));
    for op in [0xf9000260, 0xaa0203e1, 0xaa0203e0, 0x94000020] {
        code[3] = op;
        let text = source(&model(&data), &code, true);
        assert!(
            text.contains("Native.Allocate") && text.contains("Native.Constructor"),
            "{text}"
        );
    }
}

// Parent::.ctor(); this.Field = arg; return
const INT_CTOR: [u32; 10] = [
    0xf81e0ffe, 0xa9014ff4, 0x2a0103f3, 0xaa1f03e1, 0xaa0003f4, 0x9400002b, 0xb9001293, 0xa9414ff4,
    0xf84207fe, 0xd65f03c0,
];
const ZERO_SITE: [u32; 10] = [
    0xf81f0ffe, 0xf9400000, 0x9400001f, THUNK[0], 0xaa0003f3, 0x9400002b, 0xaa1303e0, 0xb900127f,
    0xf84107fe, 0xd65f03c0,
];

fn extended(body: &[u32]) -> Inputs {
    let mut data = image(THUNK);
    data.elf[0x400..0x408].copy_from_slice(&(0x4100 + 4 * body.len() as u64).to_le_bytes());
    for (i, w) in body.iter().enumerate() {
        data.elf[0x100 + 4 * i..0x104 + 4 * i].copy_from_slice(&w.to_le_bytes());
    }
    data
}

fn with_int(data: &Inputs) -> Model<'_> {
    let mut m = model(data);
    m.md.types[0].field_count = 1;
    m.md.fields[0].type_index = 19;
    m.md.methods[0].parameters.push(crate::metadata::Parameter {
        name: "arg".into(),
        type_index: 19,
        token: 0x08000001,
    });
    m
}

#[test]
fn inlined_int_constructor_matches_parent_and_one_exact_store() {
    let data = extended(&INT_CTOR);
    let m = with_int(&data);
    let text = source(&m, &ZERO_SITE, true);
    assert!(
        text.contains(" = new global::Ns.Example(0);")
            && !text.contains("Native.Constructor")
            && !text.contains(".Field ="),
        "{text}"
    );
    // No write on the wrong path, no nonzero value, no alternate
    // receiver, no shifted offset, no intervening read or escape.
    for (idx, word) in [
        (6, 0xb4000053),
        (7, 0xb9001261),
        (7, 0xb900129f),
        (7, 0xb900167f),
        (6, 0xf9400260),
        (6, 0xf9000260),
        (7, 0xf900127f),
    ] {
        let mut site = ZERO_SITE;
        site[idx] = word;
        let text = source(&m, &site, true);
        assert!(
            text.contains("Native.Allocate") && text.contains("Native.Constructor"),
            "{idx} {word:x} {text}"
        );
    }
    for (idx, word) in [
        (5, 0x9400002a),
        (6, 0xb900129f),
        (6, 0xb9001693),
        (1, 0xa90153f4),
        (3, 0xaa0103e1),
        (4, 0xaa0103f4),
        (7, 0xa9414bf4),
        (9, 0xd503201f),
    ] {
        let mut ctor = INT_CTOR;
        ctor[idx] = word;
        let data = extended(&ctor);
        let text = source(&with_int(&data), &ZERO_SITE, true);
        assert!(
            text.contains("Native.Allocate") && text.contains("Native.Constructor"),
            "{idx} {word:x} {text}"
        );
    }
    let mut wrong = with_int(&data);
    wrong.md.fields[0].type_index = 16;
    assert!(source(&wrong, &ZERO_SITE, true).contains("Native.Allocate"));
    let mut wrong = with_int(&data);
    wrong.md.methods[0].parameters[0].type_index = 16;
    assert!(source(&wrong, &ZERO_SITE, true).contains("Native.Allocate"));
}

#[test]
fn exact_incoming_argument_is_preserved_in_the_initializer() {
    let data = image(THUNK);
    let mut m = with_int(&data);
    let arg = m.md.methods[0].parameters[0].clone();
    m.md.methods[1].parameters.push(arg);
    let code = [0xaa1f03e2, THUNK[1]];
    let text = source(&m, &code, false);
    assert!(
        text.contains("Example(int arg) : base(arg)") && !text.contains("Native.Constructor"),
        "{text}"
    );
    for first in [0x2a0103e1, 0xaa0003e1, 0xaa1f03e1, 0xf9400001, 0xb9001001] {
        let text = source(&m, &[first, code[0], 0x1400002e], false);
        assert!(
            !text.contains(" : base(") && text.contains("Native.Constructor"),
            "{first:x} {text}"
        );
    }
    assert!(!source(&m, &THUNK, false).contains(" : base("));
    m.md.methods[1].parameters[0].type_index = 16;
    assert!(!source(&m, &code, false).contains(" : base("));
    m.md.methods[1].flags = 0x1881;
    m.md.methods[1].parameters[0].type_index = 19;
    assert!(!source(&m, &code, false).contains(" : base("));
}

#[test]
fn bypassed_parent_requires_an_accessible_exact_forwarder() {
    // Child -> Example -> Parent. The original call targets Parent directly.
    for (words, visibility, ok) in [
        (THUNK, 0x1884, true),
        ([0xb900101f, THUNK[1]], 0x1886, false),
        ([THUNK[0], 0x1400002e], 0x1886, false),
        (THUNK, 0x1881, false),
    ] {
        let data = image(words);
        let mut m = model(&data);
        let mut child = m.md.types[0].clone();
        child.name = "Child".into();
        child.parent_type = 16;
        child.method_start = 2;
        m.md.types.push(child);
        m.image_of_type.push(0);
        let mut ctor = m.md.methods[0].clone();
        ctor.declaring_type = 2;
        m.md.methods.push(ctor);
        m.md.methods[0].flags = visibility;
        m.addresses.push(Some(0x4160));
        let bytes: Vec<_> = [THUNK[0], 0x14000017]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        let g = Graph::build(0x4160, &bytes, |t| m.call_mask(t), 0).unwrap();
        let f = crate::usage::Facts::default();
        let a = crate::infer::Analysis::new(&g, &m, 2, &f);
        let text = crate::emit::render(&m, &g, 2, f, a).unwrap().0;
        assert_eq!(text.contains("Child() : base()"), ok, "{text}");
        assert_eq!(text.contains("Native.Constructor"), !ok, "{text}");
    }
}

#[test]
fn a_public_constructor_cannot_make_an_internal_type_public() {
    let data = extended(&INT_CTOR);
    let mut m = with_int(&data);
    m.md.types[0].flags = 0;
    let graph_bytes: Vec<_> = ZERO_SITE.into_iter().flat_map(u32::to_le_bytes).collect();
    for (image, allowed) in [(1, false), (0, true)] {
        m.image_of_type[1] = image;
        let g = Graph::build(0x4100, &graph_bytes, |t| m.call_mask(t), 0).unwrap();
        let mut f = crate::usage::Facts::default();
        f.classes
            .insert(g.steps.iter().find_map(|s| s.written(0)).unwrap(), 16);
        let a = crate::infer::Analysis::new(&g, &m, 1, &f);
        let text = crate::emit::render(&m, &g, 1, f, a).unwrap().0;
        assert_eq!(
            text.contains("new global::Ns.Example(0)"),
            allowed,
            "{text}"
        );
        assert!(!text.contains("new Example(0)"), "{text}");
        assert_eq!(text.contains("Native.Allocate"), !allowed, "{text}");
    }
}

#[test]
fn implicit_empty_parent_keeps_field_initializers_in_place() {
    let run = |entry: u32, prefix: u32, call: u32| {
        let mut input = image(THUNK);
        input.elf[0x1c0..0x1c4].copy_from_slice(&entry.to_le_bytes());
        input.elf[0x1c4..0x1c8].copy_from_slice(&0xd65f03c0u32.to_le_bytes());
        let m = model(&input);
        if call >> 26 == 0x25 {
            source(
                &m,
                &[
                    0xf81f0ffe,
                    0xb9001001,
                    prefix,
                    call - 1,
                    0xf84107fe,
                    0xd65f03c0,
                ],
                false,
            )
        } else {
            source(&m, &[0xb9001001, prefix, call], false)
        }
    };
    for first in [0xd65f03c0, 0xd503245f] {
        for invoke in [0x1400002e, 0x9400002e] {
            let text = run(first, THUNK[0], invoke);
            assert!(
                !text.contains("Native.Constructor") && text.contains("Native.str4("),
                "{text}"
            );
        }
    }
    for first in [0xd65f0000, 0xb9001001, 0xd503233f] {
        assert!(run(first, THUNK[0], 0x1400002e).contains("Native.Constructor"));
    }
    assert!(run(0xd65f03c0, 0xaa0203e0, 0x1400002e).contains("Native.Constructor"));
}

pub(in crate::emit) fn delegate_image() -> Inputs {
    let mut data = image(THUNK);
    let mut put = |at: usize, v: u64| data.elf[at..at + 8].copy_from_slice(&v.to_le_bytes());
    put(0x550, 5);
    put(0x560, 5);
    put(0x558, 0x8a0);
    put(0x568, 0x8d0);
    for (slot, def) in [(12, 2), (13, 3), (14, 4), (15, 0)] {
        let addr = 0x840 + (slot - 12) * 16;
        put(0x740 + slot * 8, addr as u64);
        put(addr, def);
        put(addr + 8, if slot == 15 { 0x180000 } else { 0x120000 });
    }
    data
}

pub(in crate::emit) fn delegate_model(data: &Inputs) -> Model<'_> {
    use crate::metadata::Parameter;
    let mut m = model(data);
    m.md.types[0].method_start = 0;
    m.md.types[0].method_count = 1;
    m.md.types[0].bitfield = 0;
    m.md.types[0].flags = 1;
    for (i, name) in ["Action", "MulticastDelegate", "Delegate"]
        .into_iter()
        .enumerate()
    {
        let mut d = m.md.types[0].clone();
        d.name = name.into();
        d.namespace = "System".into();
        d.byval_type = 12 + i as i32;
        d.parent_type = d.byval_type + 1;
        d.method_start = 1;
        d.method_count = if i == 0 { 2 } else { 0 };
        m.md.types.push(d);
        m.image_of_type.push(0);
    }
    m.md.methods[0].name = "Callback".into();
    m.md.methods[0].flags = 1;
    let mut invoke = m.md.methods[0].clone();
    invoke.declaring_type = 2;
    invoke.name = "Invoke".into();
    invoke.flags = 0x46;
    m.md.methods.push(invoke);
    let ctor = &mut m.md.methods[1];
    ctor.declaring_type = 2;
    ctor.parameters = [18, 15]
        .into_iter()
        .map(|type_index| Parameter {
            name: "p".into(),
            type_index,
            token: 0,
        })
        .collect();
    m
}

#[test]
fn method_group_needs_exact_invoke_and_single_stable_methoddef() {
    let data = delegate_image();
    let mut m = delegate_model(&data);
    // Preserve this in X19, allocate, bind callback in X2, invoke .ctor.
    let render = |m: &Model<'_>, stable: bool, rx: u32| {
        let words = [
            0xaa0003f3, 0xf9400000, 0x9400001f, rx, 0xf9400262, 0x9400002b, 0xd65f03c0,
        ];
        let code: Vec<u8> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let g = Graph::build(0x4100, &code, |t| m.call_mask(t), 0).unwrap();
        let mut f = crate::usage::Facts::default();
        f.classes.insert(g.steps[1].written(0).unwrap(), 12);
        let method = g.steps[4].written(2).unwrap();
        f.methods.insert(method, 0);
        f.derefs
            .insert(method, "Native.Method(0, \"label\")".into());
        if stable {
            f.fixed_methods.insert(method);
        }
        let a = crate::infer::Analysis::new(&g, m, 0, &f);
        crate::emit::render(m, &g, 0, f, a).unwrap().0
    };
    let this = 0xaa1303e1;
    let null = 0xaa1f03e1;
    let code = render(&m, true, this);
    assert!(
        code.contains("new global::System.Action(this.Callback)"),
        "{code}"
    );
    assert!(render(&m, false, this).contains("Native.Method"));
    assert!(render(&m, true, null).contains("Native.Method"));
    m.md.methods[0].flags |= 0x40;
    assert!(render(&m, true, this).contains("Native.Method"));
    m.md.methods[0].flags = 0x11;
    assert!(render(&m, true, this).contains("Native.Method"));
    let code = render(&m, true, null);
    assert!(
        code.contains("new global::System.Action(Example.Callback)"),
        "{code}"
    );
    m.md.methods[2].return_type = 19;
    assert!(render(&m, true, null).contains("Native.Method"));
    m.md.methods[2].return_type = 17;
    m.md.types[4].name = "Other".into();
    assert!(render(&m, true, null).contains("Native.Method"));
}

#[test]
fn metadata_guard_before_base_requires_clean_paths_and_original_receiver() {
    let data = image(THUNK);
    let mut m = model(&data);
    let init = crate::helpers::Helper::new("il2cpp_codegen_initialize_runtime_metadata", 1, false);
    m.helpers.insert(0x4518, init);
    let run = |prefix, restore, ctx| {
        let words = [
            0x90000014u32,
            0x394aa288,
            prefix,
            0x370000c8,
            0x90000000,
            0xf941e400,
            0x94000100,
            0x52800028,
            0x390aa288,
            restore,
            ctx,
            0x14000025,
        ]; // join: mov x0,x19 ; mov x1,xzr ; b Parent
        let bytes: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let g = Graph::build(0x4100, &bytes, |t| m.call_mask(t), 0).unwrap();
        let mut f = crate::usage::Facts::default();
        f.slots
            .insert(g.steps[6].read(0).unwrap(), "verified".into());
        let a = crate::infer::Analysis::new(&g, &m, 0, &f);
        crate::emit::render(&m, &g, 0, f, a).unwrap().0
    };
    let ok = run(0xaa0003f3, 0xaa1303e0, THUNK[0]);
    assert!(
        ok.contains(" : base()")
            && ok.contains("metadata initialization")
            && !ok.contains("Native.Constructor"),
        "{ok}"
    );
    for (copy, restore, ctx) in [
        (0xaa0003f3, 0xaa1403e0, THUNK[0]),   // different receiver
        (0xaa0003f3, 0xaa1303e0, 0xaa1403e1), // unknown method context
        (0xb900101f, 0xaa1303e0, THUNK[0]),   // effect before guard
        (0xaa0003f3, 0xb900127f, THUNK[0]),   // effect on the joined path
    ] {
        let text = run(copy, restore, ctx);
        assert!(
            !text.contains(" : base(") && text.contains("Native.Constructor"),
            "{text}"
        );
    }
}

#[test]
fn object_allocation_must_match_the_exact_public_root_constructor() {
    let data = image(THUNK);
    let mut m = model(&data);
    let run = |m: &Model<'_>| {
        let words = [
            0xf9400000u32,
            0x94000020,
            THUNK[0],
            0xaa0003f3,
            0x9400002c,
            0xd65f03c0,
        ];
        let bytes: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let g = Graph::build(0x4100, &bytes, |t| m.call_mask(t), 0).unwrap();
        let mut f = crate::usage::Facts::default();
        f.classes.insert(g.steps[0].written(0).unwrap(), 18);
        let a = crate::infer::Analysis::new(&g, m, 0, &f);
        crate::emit::render(m, &g, 0, f, a).unwrap().0
    };
    let text = run(&m);
    assert!(
        text.contains("new object()") && !text.contains("Native.Constructor"),
        "{text}"
    );
    m.md.types[1].parent_type = 16;
    assert!(run(&m).contains("Native.Constructor"));
    m.md.types[1].parent_type = -1;
    m.md.methods[1].flags = 0x1881;
    assert!(run(&m).contains("Native.Constructor"));
    m.md.methods[1].flags = 0x1886;
    m.md.types[1].byval_type = 16;
    assert!(run(&m).contains("Native.Constructor"));
}

#[test]
fn generic_base_needs_exact_method_and_identical_closed_type_arguments() {
    let run = |arg: u64, target: u64, fixed: bool, visibility: u16, words: &[u32], leaf: u32| {
        let mut data = image(THUNK);
        // Native parent is TypeDef 0. Its closed TypeInfo (index 19)
        // and its MethodSpec own separate one-element type lists.
        for (at, value) in [
            (0x640, target),
            (0x648, 0xffff_ffff),
            (0x670, arg),
            (0x7d8, 0x850),
            (0x850, 0x860),
            (0x858, 0x150000),
            (0x860, 0x800),
            (0x868, 0x870),
            (0x870, 1),
            (0x878, 0x880),
            (0x880, 0x810),
        ] {
            data.elf[at..at + 8].copy_from_slice(&value.to_le_bytes());
        }
        data.elf[0x1c0..0x1c4].copy_from_slice(&leaf.to_le_bytes());
        let mut m = model(&data);
        m.md.types[1].parent_type = 19;
        m.md.types[1].method_start = 0;
        m.md.types[0].generic_container = 0;
        m.md.types[0].method_start = 1;
        m.md.types[0].byval_type = 16;
        m.md.generic_containers = vec![crate::metadata::GenericContainer {
            owner: 0,
            is_method: false,
            parameter_count: 1,
            parameter_start: 0,
        }];
        m.md.methods[0].declaring_type = 1;
        m.md.methods[1].declaring_type = 0;
        m.md.methods[1].flags = visibility;
        let bytes: Vec<_> = words.iter().copied().flat_map(u32::to_le_bytes).collect();
        let g = Graph::build(0x4100, &bytes, |t| m.call_mask(t), 0).unwrap();
        let id = g.steps[0].written(1).unwrap();
        let mut f = crate::usage::Facts::default();
        f.specs.insert(id, 0);
        f.derefs.insert(id, "Native.GenericMethod(0)".into());
        if fixed {
            f.fixed_specs.insert(id);
        }
        let a = crate::infer::Analysis::new(&g, &m, 0, &f);
        crate::emit::render(&m, &g, 0, f, a).unwrap().0
    };
    let initialize =
        |arg, target, fixed, vis| run(arg, target, fixed, vis, &[0xf9400041u32, THUNK[1]], 0);
    let ok = initialize(0x810, 1, true, 0x1884);
    assert!(
        ok.contains(" : base()") && !ok.contains("Native.Constructor"),
        "{ok}"
    );
    for bad in [
        initialize(0x800, 1, true, 0x1884),
        initialize(0x810, 0, true, 0x1884),
        initialize(0x810, 1, false, 0x1884),
        initialize(0x810, 1, true, 0x1881),
    ] {
        assert!(
            !bad.contains(" : base()") && bad.contains("Native.Constructor"),
            "{bad}"
        );
    }

    // Blindly moving the parent call ahead of a store is invalid. Its entire
    // implementation must return without effects, with the correct context.
    let stores = [0xf9400041, 0xb900101f, 0x1400002e];
    let ret = 0xd65f03c0;
    let ok = run(0x810, 1, true, 0x1884, &stores, ret);
    assert!(
        !ok.contains("Native.Constructor") && ok.contains("Native.str"),
        "{ok}"
    );
    for bad in [
        run(0x800, 1, true, 0x1884, &stores, ret),
        run(0x810, 0, true, 0x1884, &stores, ret),
        run(0x810, 1, false, 0x1884, &stores, ret),
        run(0x810, 1, true, 0x1881, &stores, ret),
        run(0x810, 1, true, 0x1884, &stores, 0xb9001001),
        run(
            0x810,
            1,
            true,
            0x1884,
            &[0xf9400041, 0xb900101f, THUNK[0], 0x1400002d],
            ret,
        ),
        run(
            0x810,
            1,
            true,
            0x1884,
            &[0xf9400041, 0x14000001, 0xb900101f, 0x1400002d],
            ret,
        ),
    ] {
        assert!(bad.contains("Native.Constructor"), "{bad}");
    }
}

#[test]
fn two_stage_initializer_requires_the_same_private_call_result_and_object() {
    // Parent(); this.a = arg; this.b = Read();  The call at 0x4120 targets 0x4300.
    let body = [
        INT_CTOR[0],
        INT_CTOR[1],
        INT_CTOR[2],
        INT_CTOR[3],
        INT_CTOR[4],
        INT_CTOR[5],
        0xaa1f03e0,
        INT_CTOR[6],
        0x94000078,
        0xb9001680,
        INT_CTOR[7],
        INT_CTOR[8],
        INT_CTOR[9],
    ];
    let mut input = extended(&body);
    input.elf[0x6f4..0x6f8].copy_from_slice(&20u32.to_le_bytes());
    let mut m = with_int(&input);
    let mut field = m.md.fields[0].clone();
    field.name = "Other".into();
    m.md.fields.push(field);
    m.md.types[0].field_count = 2;
    let mut read = m.md.methods[0].clone();
    read.name = "Read".into();
    read.flags = 0x16;
    read.parameters.clear();
    read.return_type = 19;
    m.md.methods.push(read);
    m.addresses.push(Some(0x4300));
    m.address_map
        .insert(0x4300, crate::model::AddressMethods::Single(2));
    let site = [
        ZERO_SITE[0],
        ZERO_SITE[1],
        ZERO_SITE[2],
        ZERO_SITE[3],
        ZERO_SITE[4],
        ZERO_SITE[5],
        0x12800028,
        0xaa1f03e0,
        0xb9001268,
        0x94000077,
        0x2a0003e8,
        0xaa1303e0,
        0xb9001668,
        ZERO_SITE[8],
        ZERO_SITE[9],
    ];
    let src = source(&m, &site, true);
    assert!(
        src.contains("new global::Ns.Example(-2)")
            && !src.contains("Read()")
            && !src.contains("Native.Constructor"),
        "{src}"
    );
    let mut shifted = site;
    shifted[6] = 0x52a00028; // movz w8, #1, lsl #16
    assert!(source(&m, &shifted, true).contains("new global::Ns.Example(65536)"));
    let mut zero = site;
    zero[6] = 0xd503201f;
    zero[8] = 0xb900127f;
    assert!(source(&m, &zero, true).contains("new global::Ns.Example(0)"));
    for (at, word) in [
        (6, 0x2a0103e8),  // source unknown
        (7, 0xaa0203e0),  // non-null context
        (8, 0xb9001668),  // different first field
        (9, 0x94000076),  // different target
        (10, 0x2a0103e8), // different call result
        (11, 0xf9400260), // unrelated load
        (11, 0x2a0003e9), // shared result
        (12, 0xb9001688), // different object
        (12, 0xb9001268), // different field
    ] {
        let mut bad = site;
        bad[at] = word;
        let src = source(&m, &bad, true);
        assert!(src.contains("Native.Constructor"), "{at} {src}");
    }
    m.md.methods[2].flags = 6;
    assert!(source(&m, &site, true).contains("Native.Constructor"));
}

fn staged(m: &Model<'_>, words: &[u32]) -> (Initializers, String) {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let g = Graph::build(0x4100, &bytes, |t| m.call_mask(t), 0).unwrap();
    let f = crate::usage::Facts::default();
    let a = crate::infer::Analysis::new(&g, m, 0, &f);
    let mut init = Initializers::new();
    let text = Writer::new(m, &g, 0, f, a)
        .render(Some(&mut init), None)
        .unwrap()
        .0;
    (init, text)
}

#[test]
fn pre_base_store_requires_a_matching_declaration_and_complete_type_export() {
    let words = [0x52800068, 0xb9001008, THUNK[0], 0x1400002d];
    let data = extended(&words);
    let mut m = with_int(&data);
    assert!(staged(&m, &words).0.is_empty());
    m.md.methods[0].parameters.clear();
    let plain = source(&m, &words, false);
    assert!(
        plain.contains("Native.Constructor") && plain.contains("this.Field = 3;"),
        "{plain}"
    );
    let (init, text) = staged(&m, &words);
    assert_eq!(init, Initializers::from([(0, "3".into())]), "{text}");
    assert!(
        text.contains(" : base()") && !text.contains("this.Field"),
        "{text}"
    );
    for wrong in [
        &[0x52800068, 0xb9001408, THUNK[0], 0x1400002d][..],
        &[0x52800068, 0xb9001008, 0xaa0203e1, 0x1400002d],
        &[0x52800068, 0xb9001008, 0xb9001008, THUNK[0], 0x1400002c],
        &[0xb9001001, THUNK[0], 0x1400002e],
        &[0x52800068, 0xf9000808, THUNK[0], 0x1400002d],
    ] {
        assert!(staged(&m, wrong).0.is_empty(), "{wrong:x?}");
    }
    m.md.types[0].flags |= 0x10;
    assert!(staged(&m, &words).0.is_empty());
}

#[test]
fn base_arguments_follow_their_own_registers_and_one_trailing_context() {
    let data = image(THUNK);
    let mut m = with_int(&data);
    let arg = m.md.methods[0].parameters[0].clone();
    for i in 1..4 {
        let mut extra = arg.clone();
        extra.name = format!("extra{i}").into();
        m.md.methods[0].parameters.push(extra);
    }
    m.md.methods[1].parameters = m.md.methods[0].parameters.clone();
    let code = [0xaa1f03e5, THUNK[1]]; // mov x5,xzr; b parent
    let got = source(&m, &code, false);
    assert!(
        got.contains(" : base(arg, extra1, extra2, extra3)") && !got.contains("Native.Constructor"),
        "{got}"
    );
    for bad in [0xaa1f03e4, 0xaa1f03e6, 0x2a0103e5] {
        assert!(!source(&m, &[bad, THUNK[1]], false).contains(" : base("));
    }
    // X2 and X1 are intentionally exchanged through X8.
    let reorder = [0xaa0103e8, 0xaa0203e1, 0xaa0803e2, 0xaa1f03e5, 0x1400002c];
    let got = source(&m, &reorder, false);
    assert!(
        got.contains(" : base(extra1, arg, extra2, extra3)"),
        "{got}"
    );
    for bad in [0x2a0803e2, 0xaa0003e2, 0xaa0603e2, 0xf9400002, 0xb9001002] {
        let mut rejected = reorder;
        rejected[2] = bad;
        assert!(
            !source(&m, &rejected, false).contains(" : base("),
            "{bad:x}"
        );
    }
    m.md.methods[1].parameters[2].type_index = 16;
    assert!(!source(&m, &code, false).contains(" : base("));
    m.md.methods[1].parameters[2].type_index = 19;
    for _ in 0..3 {
        m.md.methods[1].parameters.push(arg.clone());
    }
    assert!(!source(&m, &[0xaa1f03e8, THUNK[1]], false).contains(" : base("));
}

#[test]
fn scalar_fp_saves_may_precede_a_proven_base_but_arithmetic_and_stores_may_not() {
    let data = image(THUNK);
    let m = model(&data);
    for save in [0x1e204008, 0x1e604008] {
        let s = source(&m, &[save, THUNK[0], 0x1400002e], false);
        assert!(s.contains(" : base()"), "{s}");
    }
    for bad in [0x1e212808, 0xbd001008] {
        assert!(!source(&m, &[bad, THUNK[0], 0x1400002e], false).contains(" : base()"));
    }
}

const REFERENCE_CTOR: [u32; 12] = [
    INT_CTOR[0],
    INT_CTOR[1],
    0xaa0103f3,
    THUNK[0],
    0xaa0003f4,
    INT_CTOR[5],
    0xf8010e93, // str x19,[x20,#16]!
    0xaa1403e0,
    0xaa1303e1,
    INT_CTOR[7],
    INT_CTOR[8],
    0x140000b5, // b 0x4400
];
const REFERENCE_SITE: [u32; 14] = [
    0xf81f0ffe, 0xaa0103f3, 0xf9400000, 0x9400001e, THUNK[0], 0xaa0003f4, 0x9400002a, 0xaa1403e0,
    0xaa1303e1, 0xf8010c13, // str x19,[x0,#16]!
    0x940000b6, 0xaa1403e0, 0xf84107fe, 0xd65f03c0,
];

fn with_reference(data: &Inputs) -> Model<'_> {
    let mut m = with_int(data);
    m.md.fields[0].type_index = 16;
    m.md.methods[0].parameters[0].type_index = 16;
    m.helpers.insert(
        0x4400,
        crate::helpers::Helper::new("il2cpp_codegen_write_barrier_dirty", 1, false),
    );
    m
}

#[test]
fn reference_constructor_needs_the_same_argument_field_and_barrier() {
    let data = extended(&REFERENCE_CTOR);
    let m = with_reference(&data);
    let text = source(&m, &REFERENCE_SITE, true);
    assert!(
        text.contains("new global::Ns.Example((Example)(object)arg)")
            && !text.contains("Native.Constructor")
            && !text.contains(".Field ="),
        "{text}"
    );
    let mut reordered = REFERENCE_SITE;
    reordered.swap(7, 8);
    assert!(source(&m, &reordered, true).contains("new global::Ns.Example((Example)(object)arg)"));
    for (pos, word) in [
        (1, 0xaa0203f3),
        (4, 0xaa0203e1),
        (7, 0xaa1303e0),
        (8, 0xaa1403e1),
        (9, 0xf8018c13),
        (9, 0xf8010c14),
        (9, 0xf8010413),
        (10, 0x940000b5),
        (11, 0xaa0003f3),
    ] {
        let mut site = REFERENCE_SITE;
        site[pos] = word;
        let bad = source(&m, &site, true);
        assert!(bad.contains("Native.Constructor"), "{pos} {bad}");
    }
}

#[test]
fn reference_constructor_checks_complete_template_and_declared_type() {
    for (pos, word) in [
        (0, 0xf81f0ffe),
        (1, 0xa90153f4),
        (2, 0xaa0203f3),
        (3, 0xaa1303e1),
        (4, 0xaa0103f4),
        (5, 0x9400002a),
        (6, 0xf8018e93),
        (7, 0xaa1303e0),
        (8, 0xaa1403e1),
        (9, 0xa94153f4),
        (10, 0xf84107fe),
        (11, 0x140000b6),
    ] {
        let mut body = REFERENCE_CTOR;
        body[pos] = word;
        let data = extended(&body);
        let native = source(&with_reference(&data), &REFERENCE_SITE, true);
        assert!(native.contains("Native.Constructor"), "{pos} {native}");
    }
    let data = extended(&REFERENCE_CTOR);
    let mut wrong = with_reference(&data);
    wrong.md.fields[0].type_index = 18;
    assert!(source(&wrong, &REFERENCE_SITE, true).contains("Native.Constructor"));
    let mut wrong = with_reference(&data);
    wrong.helpers.remove(&0x4400);
    assert!(source(&wrong, &REFERENCE_SITE, true).contains("Native.Constructor"));
}

#[test]
fn no_effect_chain_must_reach_a_real_return_via_exact_parent_entries() {
    for (words, leaf, ok) in [
        (THUNK, 0xd65f03c0u32, true),
        (THUNK, 0xb900101f, false),
        ([0xaa0203e1, THUNK[1]], 0xd65f03c0, false),
        ([THUNK[0], 0x9400002f], 0xd65f03c0, false),
        ([THUNK[0], 0x1400002e], 0xd65f03c0, false),
        ([THUNK[0], 0x17ffffff], 0xd65f03c0, false),
    ] {
        let mut data = image(words);
        data.elf[0x1c0..0x1c4].copy_from_slice(&leaf.to_le_bytes());
        let mut m = model(&data);
        assert_eq!(empty_chain(&m, 0, 0x4100).is_some(), ok);
        m.md.types[0].parent_type = -1;
        assert!(empty_chain(&m, 0, 0x4100).is_none());
    }
}

#[test]
fn an_inlined_reference_forwarder_must_copy_all_arguments_and_clear_context() {
    let site = [
        0xf81f0ffe, 0xaa0103f3, 0xf9400000, 0x9400001e, 0xaa1303e1, 0xaa1f03e2, 0xaa0003f4,
        0x94000029, 0xaa1403e0, 0xf84107fe, 0xd65f03c0,
    ];
    let body = [0xaa1f03e2, THUNK[1]];
    let data = image(body);
    fn make(d: &Inputs) -> Model<'_> {
        let mut m = with_reference(d);
        m.md.methods[1].parameters = m.md.methods[0].parameters.clone();
        m
    }
    let m = make(&data);
    let valid = source(&m, &site, true);
    assert!(
        valid.contains("new global::Ns.Example((Example)(object)arg)")
            && !valid.contains("Native.Constructor"),
        "{valid}"
    );
    let mut null = site;
    null[4] = THUNK[0];
    let src = source(&m, &null, true);
    assert!(
        src.contains("new global::Ns.Example((Example)null)"),
        "{src}"
    );
    for (at, w) in [
        (1, 0xaa0203f3),
        (4, 0x2a1303e1),
        (5, 0xaa0103e2),
        (6, 0xb900101f),
        (7, 0x94000028),
    ] {
        let mut bad = site;
        bad[at] = w;
        assert!(source(&m, &bad, true).contains("Native.Allocate"), "{at}");
    }
    for words in [THUNK, [body[0], 0x1400002e], [body[0], 0x9400002f]] {
        let bad = image(words);
        assert!(source(&make(&bad), &site, true).contains("Native.Allocate"));
    }
    // An overloaded constructor may narrow a reference forwarded to
    // its parent. The reverse conversion must never be inferred.
    let mut derived = image(body);
    derived.elf[0x550..0x558].copy_from_slice(&2u64.to_le_bytes());
    derived.elf[0x560..0x568].copy_from_slice(&2u64.to_le_bytes());
    derived.elf[0x7b8..0x7c0].copy_from_slice(&0x880u64.to_le_bytes());
    derived.elf[0x880..0x888].copy_from_slice(&1u64.to_le_bytes());
    derived.elf[0x888..0x890].copy_from_slice(&0x120000u64.to_le_bytes());
    let mut hierarchy = make(&derived);
    hierarchy.md.types[0].parent_type = 15;
    hierarchy.md.types[1].byval_type = 15;
    hierarchy.md.methods[1].parameters[0].type_index = 15;
    let up = source(&hierarchy, &site, true);
    assert!(
        up.contains("new global::Ns.Example((Example)(object)arg)"),
        "{up}"
    );
    hierarchy.md.methods[1].parameters[0].type_index = 16;
    hierarchy.md.methods[0].parameters[0].type_index = 15;
    assert!(source(&hierarchy, &site, true).contains("Native.Allocate"));
    let mut wrong = make(&data);
    wrong.md.methods[1].parameters[0].type_index = 18;
    assert!(source(&wrong, &site, true).contains("Native.Allocate"));
}

#[test]
fn scheduled_capture_read_needs_a_proven_receiver_and_unpublished_destination() {
    // Parent(); this.a = arg; this.b = Read();  The call at 0x4120 targets 0x4300.
    let body = [
        INT_CTOR[0],
        INT_CTOR[1],
        INT_CTOR[2],
        INT_CTOR[3],
        INT_CTOR[4],
        INT_CTOR[5],
        0xaa1f03e0,
        INT_CTOR[6],
        0x94000078,
        0xb9001680,
        INT_CTOR[7],
        INT_CTOR[8],
        INT_CTOR[9],
    ];
    let mut input = extended(&body);
    input.elf[0x6f4..0x6f8].copy_from_slice(&20u32.to_le_bytes());
    input.elf[0x1c0..0x1c4].copy_from_slice(&0xd65f03c0u32.to_le_bytes());
    input.elf[0x6f8..0x6fc].copy_from_slice(&24u32.to_le_bytes());
    let mut m = with_int(&input);
    let mut field = m.md.fields[0].clone();
    field.name = "Other".into();
    m.md.fields.push(field);
    let mut field = m.md.fields[0].clone();
    field.name = "Capture".into();
    field.type_index = 16;
    m.md.fields.push(field);
    m.md.types[0].field_count = 3;
    let mut read = m.md.methods[0].clone();
    read.name = "Read".into();
    read.flags = 0x16;
    read.parameters.clear();
    read.return_type = 19;
    m.md.methods.push(read);
    m.addresses.push(Some(0x4300));
    m.address_map
        .insert(0x4300, crate::model::AddressMethods::Single(2));

    let site = [
        0xaa0003f5, // x21 = this
        0xb94012a8, // successful read of this.Field
        ZERO_SITE[0],
        ZERO_SITE[1],
        0x9400001d,
        ZERO_SITE[3],
        ZERO_SITE[4],
        0x94000029,
        0xaa1f03e0,
        0xb900127f,
        0x94000076,
        0xf9400ea1, // read this.Capture before the final result store
        0xb9001660,
        0xaa1303e0,
        ZERO_SITE[8],
        ZERO_SITE[9],
    ];
    let good = source(&m, &site, true);
    assert!(
        good.contains("new global::Ns.Example(0)")
            && good.contains("this.Capture")
            && !good.contains("Native.Constructor"),
        "{good}"
    );
    for (at, word) in [
        (1, 0xd503201f),
        (11, 0xf9400e61),
        (11, 0xf9400e81),
        (11, 0xf9000ea1),
        (11, 0xf9400ea0),
    ] {
        let mut bad = site;
        bad[at] = word;
        assert!(
            source(&m, &bad, true).contains("Native.Constructor"),
            "{at} {word:x}"
        );
    }
}

fn bool_data(body: &[u32]) -> Inputs {
    let mut data = extended(body);
    data.elf[0x818..0x820].copy_from_slice(&0x020000u64.to_le_bytes());
    data
}

#[test]
fn inline_bool_requires_a_canonical_literal_and_the_exact_byte_store() {
    let mut ctor = INT_CTOR;
    ctor[6] = 0x39004293; // strb w19,[x20,#16]
    let data = bool_data(&ctor);
    let m = with_int(&data);
    let mut site = ZERO_SITE;
    site[7] = 0x3900427f; // strb wzr,[x19,#16]
    let check = |words: &[u32], want: Option<&str>| {
        let text = source(&m, words, true);
        if let Some(value) = want {
            assert!(
                text.contains(&format!(" = new global::Ns.Example({value});"))
                    && !text.contains(".Field =")
                    && !text.contains("Native.Constructor")
                    && !text.contains("Native.Allocate"),
                "{text}"
            );
        } else {
            assert!(
                text.contains("Native.Allocate") && text.contains("Native.Constructor"),
                "{text}"
            );
        }
    };
    check(&site, Some("false"));
    site[6] = 0x52800029; // mov w9,#1
    site[7] = 0x39004269; // strb w9,[x19,#16]
    check(&site, Some("true"));
    for (i, word) in [
        (6, 0x52800049),
        (6, 0x52802029),
        (7, 0x39004669),
        (7, 0xb9001269),
        (7, 0x39004289),
    ] {
        let mut bad = site;
        bad[i] = word;
        check(&bad, None);
    }
    for barrier in [0xf9400288, 0xf9000293, 0xb4000053, 0x9400002a] {
        let mut bad = site.to_vec();
        bad.insert(6, barrier);
        check(&bad, None);
    }
    for word in [0x39004693, 0xb9001293, 0x3900429f] {
        let mut bad = ctor;
        bad[6] = word;
        let data = bool_data(&bad);
        assert!(source(&with_int(&data), &site, true).contains("Native.Constructor"));
    }
    let byte = extended(&ctor);
    assert!(source(&with_int(&byte), &site, true).contains("Native.Constructor"));
}

#[test]
fn inline_bool_crosses_a_fixed_class_slot_only_after_a_proven_empty_base() {
    let mut ctor = INT_CTOR;
    ctor[6] = 0x39004293;
    let run = |fixed: bool, empty: bool| {
        let mut data = bool_data(&ctor);
        let leaf: u32 = if empty { 0xd65f03c0 } else { 0xf900001f };
        data.elf[0x1c0..0x1c4].copy_from_slice(&leaf.to_le_bytes());
        let m = with_int(&data);
        let mut site = ZERO_SITE.to_vec();
        site[7] = 0x3900427f;
        site.insert(6, 0xf9400288);
        let code: Vec<_> = site.into_iter().flat_map(u32::to_le_bytes).collect();
        let g = Graph::build(0x4100, &code, |t| m.call_mask(t), 0).unwrap();
        let mut f = crate::usage::Facts::default();
        f.classes.insert(g.steps[1].written(0).unwrap(), 16);
        let result = g.steps[6].written(8).unwrap();
        f.classes.insert(result, 16);
        if fixed {
            f.class_slots.insert(result, 0x4000);
        }
        let a = crate::infer::Analysis::new(&g, &m, 0, &f);
        crate::emit::render(&m, &g, 0, f, a).unwrap().0
    };
    let text = run(true, true);
    assert!(text.contains("new global::Ns.Example(false)"), "{text}");
    assert!(run(false, true).contains("Native.Constructor"));
    assert!(run(true, false).contains("Native.Constructor"));
}

#[test]
fn direct_ctor_preserves_a_private_float_literal_spill() {
    // Save LR, load class, allocate, materialize .75f from a fixed pool,
    // save the argument in a private slot and reload it after the ctor.
    let code = [
        0xf81f0ffeu32,
        0xf9400000,
        0x9400001f,
        0x90000008,
        0xaa0003f3,
        0xbd400100,
        0xbd000be0,
        0x94000029,
        0xbd400be1,
        0xbd001261,
        0xf84107fe,
        0xd65f03c0,
    ];
    let render = |words: &[u32], fixed: bool, span: u8, lsda: bool| {
        let mut data = image(THUNK);
        data.elf[0x818..0x820].copy_from_slice(&0x0c0000u64.to_le_bytes());
        if span != 0 {
            // One FDE starting at the exact synthetic entry. A zero
            // PC-relative LSDA field means no local exception table.
            let b = &mut data.elf;
            b[56] = 4;
            let header = [
                u64::from(object::elf::PT_GNU_EH_FRAME) | (4u64 << 32),
                0x160,
                0x4160,
                0,
                20,
                20,
                4,
            ];
            for (dst, w) in b[232..288].as_chunks_mut::<8>().0.iter_mut().zip(header) {
                *dst = w.to_le_bytes();
            }
            b[0x160..0x174].copy_from_slice(&[
                1, 0x1b, 3, 0x3b, 0x1c, 0, 0, 0, 1, 0, 0, 0, 0xa0, 255, 255, 255, 0x34, 0, 0, 0,
            ]);
            b[0x180..0x194].copy_from_slice(&[
                16, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'L', b'R', 0, 1, 0x78, 30, 2, 0x1b, 0x1b, 0,
            ]);
            b[0x194..0x1ac].copy_from_slice(&[
                20, 0, 0, 0, 24, 0, 0, 0, 0x64, 255, 255, 255, span, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0,
                0,
            ]);
            if lsda {
                b[0x1a5..0x1a9].copy_from_slice(&(-0x85i32).to_le_bytes());
            }
        }
        let mut m = with_int(&data);
        if span != 0 {
            let frame = m.native.function_frame(0x4100).unwrap();
            assert_eq!(
                (frame.start, frame.end, frame.has_lsda()),
                (0x4100, 0x4100 + u64::from(span), lsda)
            );
        }

        m.md.methods[1] = m.md.methods[0].clone();
        m.md.methods[0].name = "Make".into();
        m.md.methods[0].parameters.clear();
        m.md.types[0].method_count = 2;
        let bytes: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let g = Graph::build(0x4100, &bytes, |t| m.call_mask(t), 0).unwrap();
        let mut f = crate::usage::Facts::default();
        f.classes.insert(g.steps[1].written(0).unwrap(), 16);
        if fixed {
            let arg = g.steps[5].written(V0).unwrap();
            f.literals.literal(arg, 0.75f32.to_bits() as u128);
            f.derefs.insert(arg, "0.75F".into());
        }
        let a = crate::infer::Analysis::new(&g, &m, 0, &f);
        crate::emit::render(&m, &g, 0, f, a).unwrap().0
    };
    let run = |words: &[u32], fixed| render(words, fixed, 48, false);
    let text = run(&code, true);
    for (span, table) in [(0, false), (28, false), (48, true)] {
        assert!(
            render(&code, true, span, table).contains("Native.Constructor"),
            "{span} {table}"
        );
    }
    assert!(
        text.contains(" = new global::Ns.Example(0.75F);")
            && text.contains("__stack0 = 0.75F;")
            && text.find("__stack0 = ") < text.find(" = new global::Ns.Example(")
            && !text.contains("Native.Constructor"),
        "{text}"
    );
    assert!(run(&code, false).contains("Native.Constructor"));
    for (i, w) in [
        (4, 0xf9000280),
        (4, 0xf9400288),
        (6, 0xbd000260),
        (6, 0xbd000be1),
        (6, 0xfd0007e0),
        (4, 0xaa1403e0),
    ] {
        let mut bad = code;
        bad[i] = w;
        let text = run(&bad, true);
        assert!(text.contains("Native.Constructor"), "{i} {w:x} {text}");
    }
}

#[test]
fn forwarding_chain_requires_every_intermediate_constructor() {
    // Child -> Middle -> Example -> Parent, with a native tail call directly to Parent.
    let run = |middle: u32, first: u32, private: bool, dest: u32| {
        let mut data = image([first, THUNK[1]]);
        for (p, v) in [
            (0x550, 4),
            (0x560, 4),
            (0x7b8, 0x840u64),
            (0x840, 2),
            (0x848, 0x120000),
            (0xf8, u64::from(middle) | (u64::from(dest) << 32)),
        ] {
            data.elf[p..p + 8].copy_from_slice(&v.to_le_bytes());
        }
        let mut m = model(&data);
        for (i, parent, name, addr) in [(2, 16, "Middle", 0x40f8), (3, 15, "Child", 0x4160)] {
            let mut t = m.md.types[0].clone();
            t.name = name.into();
            t.parent_type = parent;
            t.byval_type = 15;
            t.method_start = i;
            t.method_count = 1;
            m.md.types.push(t);
            m.image_of_type.push(0);
            let mut f = m.md.methods[0].clone();
            f.declaring_type = i;
            m.md.methods.push(f);
            m.addresses.push(Some(addr));
            m.address_map
                .insert(addr, crate::model::AddressMethods::Single(i as usize));
        }
        if private {
            m.md.methods[0].flags = 0x1881;
        }
        let bytes: Vec<_> = [THUNK[0], 0x14000017]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        let g = Graph::build(0x4160, &bytes, |t| m.call_mask(t), 0).unwrap();
        let f = crate::usage::Facts::default();
        let a = crate::infer::Analysis::new(&g, &m, 3, &f);
        crate::emit::render(&m, &g, 3, f, a).unwrap().0
    };
    let ok = run(THUNK[0], THUNK[0], false, 0x14000001);
    assert!(ok.contains(" : base()"), "{ok}");
    assert!(run(THUNK[0], THUNK[0], false, 0x14000031).contains(" : base()"));
    for bad in [
        run(THUNK[0], THUNK[0], false, 0x14000002),
        run(THUNK[0], 0xb9001001, false, 0x14000031),
        run(0xb9001001, THUNK[0], false, 0x14000001),
        run(THUNK[0], 0xb9001001, false, 0x14000001),
        run(THUNK[0], THUNK[0], true, 0x14000001),
    ] {
        assert!(bad.contains("Native.Constructor"), "{bad}");
    }
}

#[test]
fn inlined_empty_parent_must_end_in_an_effect_free_ancestor() {
    let run = |parent: [u32; 2], leaf: u32, private: bool| {
        let mut data = image(parent);
        data.elf[0x1c0..0x1c4].copy_from_slice(&leaf.to_le_bytes());
        let mut m = model(&data);
        m.md.types[0].byval_type = 16;
        let mut child = m.md.types[0].clone();
        child.method_start = 2;
        child.parent_type = 16;
        m.md.types.push(child);
        m.image_of_type.push(0);
        let mut ctor = m.md.methods[0].clone();
        ctor.declaring_type = 2;
        m.md.methods.push(ctor);
        m.addresses.push(Some(0x4160));
        m.address_map
            .insert(0x4160, crate::model::AddressMethods::Single(2));
        if parent == THUNK && !private {
            assert_eq!(
                initializers::has_empty_forwarder(&m, 2, 1, 0x41c0),
                leaf == 0xd65f03c0
            );
            // A direct RET alone doesn't justify changing the field form.
            assert!(!initializers::has_empty_forwarder(&m, 0, 1, 0x41c0));
        }
        if private {
            m.md.methods[0].flags = 0x1881;
        }
        let bytes: Vec<_> = [0xb900101f, THUNK[0], 0x14000016]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        let g = Graph::build(0x4160, &bytes, |t| m.call_mask(t), 0).unwrap();
        let f = crate::usage::Facts::default();
        let a = crate::infer::Analysis::new(&g, &m, 2, &f);
        crate::emit::render(&m, &g, 2, f, a).unwrap().0
    };
    let ret = 0xd65f03c0;
    let ok = run(THUNK, ret, false);
    assert!(
        !ok.contains("Native.Constructor") && ok.contains("Native.str"),
        "{ok}"
    );
    for bad in [
        run(THUNK, 0xb9001001, false),
        run(THUNK, ret, true),
        run([0xb9001001, THUNK[1]], ret, false),
        run([THUNK[0], 0x1400002e], ret, false),
    ] {
        assert!(bad.contains("Native.Constructor"), "{bad}");
    }
}

#[test]
fn bare_transfer_needs_a_dead_context_and_the_complete_thunk() {
    for (code, expected) in [
        (&[0x14000030u32][..], Some(0x41c0)),
        (&[0x94000030], None), // BL also changes the return address
        (&[0x14000030, 0xd503201f], None),
        (&[0xb9001001, THUNK[1]], None),
    ] {
        let input = extended(code);
        let m = model(&input);
        assert_eq!(forwarding_target(&m, 0, true), expected);
        assert_eq!(forwarding_target(&m, 0, false), None);
    }
}

#[test]
fn declaration_staging_can_sort_disjoint_scalar_stores_only() {
    let words = [
        0x52800068, 0xb9001408, 0x528000a8, 0xb9001008, THUNK[0], 0x1400002b,
    ];
    let mut input = extended(&words);
    input.elf[0x6f4..0x6f8].copy_from_slice(&20u32.to_le_bytes());
    let mut m = with_int(&input);
    m.md.methods[0].parameters.clear();
    let mut field = m.md.fields[0].clone();
    field.name = "Other".into();
    m.md.fields.push(field);
    m.md.types[0].field_count = 2;
    let (values, text) = staged(&m, &words);
    assert_eq!(
        values,
        Initializers::from([(0, "5".into()), (1, "3".into())]),
        "{text}"
    );
    for bad in [0xb9001408, 0xf9000808, 0xb9001001, 0xb9001028] {
        let mut mutated = words;
        mutated[3] = bad;
        assert!(staged(&m, &mutated).0.is_empty(), "{bad:x}");
    }
}

#[test]
fn skipped_parent_must_forward_the_exact_nonempty_signature() {
    let tail = 0x1400002f;
    for (words, param, visible, ok) in [
        ([0xaa1f03e2, tail], 19, 0x1884, true),
        ([0xaa1f03e1, tail], 19, 0x1884, false), // argument overwritten
        ([0xaa1f03e2, tail], 16, 0x1884, false),
        ([0xaa1f03e2, tail], 19, 0x1881, false),
        ([0xb9001001, tail], 19, 0x1884, false),
        ([0xaa1f03e2, tail - 1], 19, 0x1884, false),
    ] {
        let data = image(words);
        let mut m = with_int(&data);
        let mut child = m.md.types[0].clone();
        child.name = "Child".into();
        child.parent_type = 16;
        child.method_start = 2;
        m.md.types.push(child);
        m.image_of_type.push(0);
        let mut caller = m.md.methods[0].clone();
        caller.declaring_type = 2;
        m.md.methods[1].parameters = caller.parameters.clone();
        m.md.methods.push(caller);
        m.md.methods[0].parameters[0].type_index = param;
        m.md.methods[0].flags = visible;
        m.addresses.push(Some(0x4160));
        let bytes: Vec<_> = [0xaa1f03e2u32, 0x14000017]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        let g = Graph::build(0x4160, &bytes, |t| m.call_mask(t), 0).unwrap();
        let f = crate::usage::Facts::default();
        let a = crate::infer::Analysis::new(&g, &m, 2, &f);
        let text = crate::emit::render(&m, &g, 2, f, a).unwrap().0;
        assert_eq!(text.contains("Child(int arg) : base(arg)"), ok, "{text}");
        assert_eq!(text.contains("Native.Constructor"), !ok, "{text}");
    }
}

#[test]
fn delegating_tail_preserves_parameters_and_typed_constants() {
    let data = image(THUNK);
    let mut m = with_int(&data);
    let mut full = m.md.methods[0].clone();
    let mut extra = full.parameters[0].clone();
    extra.name = "extra".into();
    full.parameters.push(extra);
    m.md.methods[1] = full;
    m.md.types[0].method_count = 2;
    let code = [0x52800142, 0xaa1f03e3, 0x1400002e]; // w2=10, x3=0
    let got = source(&m, &code, false);
    assert!(
        got.contains(" : this(arg, 10)") && !got.contains("Native.Constructor"),
        "{got}"
    );
    for bad in [0xaa0003e2, 0xf9400002, 0x2a0103e2, 0xb9001001] {
        assert!(!source(&m, &[bad, code[1], code[2]], false).contains(" : this("));
    }
    assert!(!source(&m, &[code[0], 0xaa0103e3, code[2]], false).contains(" : this("));
    m.md.methods[1].parameters[1].type_index = 16;
    assert!(!source(&m, &code, false).contains(" : this("));
    let nil = [0xaa1f03e2, code[1], code[2]];
    let got = source(&m, &nil, false);
    assert!(got.contains(" : this(arg, (Example)null)"), "{got}");
    m.md.methods[1].parameters.pop();
    assert!(!source(&m, &[0xaa1f03e2, THUNK[1]], false).contains(" : this("));
}

#[test]
fn copied_parent_effects_require_the_entire_body_and_original_receiver() {
    // Example writes -1 before jumping to Parent. Child was compiled with
    // the entire Example constructor inlined, including its one field write.
    let parent = [0x12800008, THUNK[0], 0xb9001008, 0x1400002d];
    let child = [parent[0], parent[1], parent[2], 0x14000015];
    let run = |p: &[u32], c: &[u32], private: bool| {
        let mut data = extended(p);
        data.elf[0x550..0x558].copy_from_slice(&3u64.to_le_bytes());
        data.elf[0x560..0x568].copy_from_slice(&3u64.to_le_bytes());
        let mut m = model(&data);
        m.md.types[0].method_count = 1;
        let mut t = m.md.types[0].clone();
        t.name = "Child".into();
        t.parent_type = 16;
        t.method_start = 2;
        m.md.types.push(t);
        m.image_of_type.push(0);
        let mut method = m.md.methods[0].clone();
        method.declaring_type = 2;
        m.md.methods.push(method);
        if private {
            m.md.methods[0].flags = 0x1881;
        }
        m.addresses.push(Some(0x4160));
        m.address_map
            .insert(0x4160, crate::model::AddressMethods::Single(2));
        let bytes = c.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>();
        let g = Graph::build(0x4160, &bytes, |a| m.call_mask(a), 0).unwrap();
        let facts = crate::usage::Facts::default();
        let a = crate::infer::Analysis::new(&g, &m, 2, &facts);
        crate::emit::render(&m, &g, 2, facts, a).unwrap().0
    };
    let ok = run(&parent, &child, false);
    assert!(
        ok.contains("Child() : base()") && !ok.contains("Native."),
        "{ok}"
    );
    assert!(!run(&parent, &child, true).contains(" : base()"));
    let mut longer = parent.to_vec();
    longer.push(0xd503201f);
    assert!(!run(&longer, &child, false).contains(" : base()"));
    for (i, w) in [
        (0, 0x12800028),
        (1, 0xd503201f),
        (2, 0xb9001408),
        (3, 0x1400002e),
    ] {
        let mut altered = parent;
        altered[i] = w;
        assert!(!run(&altered, &child, false).contains(" : base()"));
    }
    for (i, w) in [
        (0, 0x12800000),
        (0, 0x10000008),
        (1, 0xaa0003e1),
        (2, 0xb9001048),
        (2, 0xb9001001),
    ] {
        let (mut a, mut b) = (parent, child);
        a[i] = w;
        b[i] = w;
        assert!(!run(&a, &b, false).contains(" : base()"), "{w:08x}");
    }
}

#[test]
fn declaration_allocation_preserves_receiver_argument_and_hidden_method() {
    let data = image(THUNK);
    let m = with_int(&data);
    let run = |context: u32, receiver: u32, literal: &str| {
        // object_new, mov w1,#7, method context, receiver, Example::.ctor
        let words = [
            0x97ffffe1, 0x528000e1, context, receiver, 0x97ffffbc, 0xd65f03c0,
        ];
        let bytes = words
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<_>>();
        let g = Graph::build(0x4200, &bytes, |t| m.call_mask(t), 0).unwrap();
        let f = crate::usage::Facts::default();
        let a = crate::infer::Analysis::new(&g, &m, 0, &f);
        let mut writer = Writer::new(&m, &g, 0, f, a);
        writer.constants.literal(g.steps[1].written(1).unwrap(), 7);
        let allocated = g.steps[0].written(0).unwrap();
        let mut block = g.steps.as_slice();
        writer
            .literal_allocation(
                &mut block,
                allocated,
                m.info(16).unwrap(),
                "Example",
                literal,
            )
            .is_some()
    };
    assert!(run(0xaa1f03e2, 0xaa0003f3, "new Example(7)"));
    assert!(!run(0xaa1f03e2, 0xaa0003f3, "new Example(6)"));
    assert!(!run(0xaa0003e2, 0xaa0003f3, "new Example(7)"));
    assert!(!run(0xaa1f03e2, 0xaa1303e0, "new Example(7)"));
    assert!(!run(0xaa1f03e2, 0x9400001e, "new Example(7)"));
}

#[test]
fn metadata_result_is_never_used_as_a_receiver_without_a_dead_input_proof() {
    for (first, flags, verified, store, can_restore) in [
        (0xaa0103e0, 6, true, 0x390aa288, true),
        (0xaa0003e1, 6, true, 0x390aa288, false), // reads x0
        (0xaa0103e0, 0x46, true, 0x390aa288, false), // virtual
        (0xaa0103e0, 6, false, 0x390aa288, false), // unverified slot
        (0xaa0103e0, 6, true, 0x390aa688, false), // different flag address
    ] {
        let data = image([first, 0xd65f03c0]);
        let mut m = model(&data);
        m.md.methods[0].name = "Run".into();
        m.md.methods[0].flags = flags;
        m.md.methods[1].name = "Caller".into();
        m.md.methods[1].flags = 6;
        m.md.methods[1].declaring_type = 0;
        m.helpers.insert(
            0x4518,
            crate::helpers::Helper::new("il2cpp_codegen_initialize_runtime_metadata", 1, true),
        );
        // A synthetic caller branches around one metadata update. BL
        // targets the registered leaf at 0x4100 on both incoming edges.
        let bytes = [
            0x90000014u32,
            0x394aa288,
            0xaa0003f3,
            0x370000c8,
            0x90000000,
            0xf941e400,
            0x94000100,
            0x52800028,
            store,
            0x97fffff7,
            0xd65f03c0,
        ]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect::<Vec<_>>();
        let mut g = Graph::build(0x4100, &bytes, |_| 1, 0).unwrap();
        let old = g.dump();
        let uses = g.uses.clone();
        let mut facts = crate::usage::Facts::default();
        if verified {
            facts
                .slots
                .insert(g.steps[6].read(0).unwrap(), "verified".into());
        }
        assert_ne!(g.steps[9].read(0), Some(0));
        crate::emit::receiver::metadata_this(&mut g, &m, 1, &facts);
        assert_eq!(g.steps[9].read(0) == Some(0), can_restore, "{}", g.dump());
        if can_restore {
            assert_eq!(g.uses[0], uses[0]);
            assert_eq!(g.uses[g.steps[6].written(0).unwrap() as usize], 0);
            assert!(!g.blocks[2].phis.iter().any(|p| p.reg == 0));
        } else {
            assert_eq!(g.dump(), old);
            assert_eq!(g.uses, uses);
        }
    }
}
