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
        crate::helpers::Helper {
            name: "il2cpp_object_new",
            args: 1,
            returns: true,
        },
    );
    m
}

fn source(m: &Model<'_>, words: &[u32], allocate: bool) -> String {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let g = Graph::build(0x4100, &bytes, |t| m.call_mask(t), 0).unwrap();
    let mut f = crate::usage::Facts::default();
    if allocate {
        f.classes.insert(g.steps[0].written(0).unwrap(), 16);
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
