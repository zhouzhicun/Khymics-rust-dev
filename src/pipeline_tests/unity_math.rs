use super::*;
use crate::helpers::libm;

// A second, explicitly referenced image with just the public API under test.
fn math(code: &[u32], name: &str, arity: usize, edit: impl FnOnce(&mut Model<'_>)) -> String {
    let mut data = example(code);
    data.elf[0x7c8..0x7d0].copy_from_slice(&0x830u64.to_le_bytes());
    data.elf[0x838..0x840].copy_from_slice(&0xc0000u64.to_le_bytes());
    let mut m = Model::load(&data).unwrap();
    let md = &mut m.md;
    let mut assembly = md.assemblies[0].clone();
    assembly.name = "UnityEngine.CoreModule".into();
    assembly.image_index = 1;
    let mut image = md.images[0].clone();
    image.name = format!("{}.dll", assembly.name);
    image.assembly_index = 1;
    image.type_start = md.types.len() as u32;
    image.type_count = 1;
    let mut owner = md.types[0].clone();
    owner.name = "Mathf".into();
    owner.namespace = "UnityEngine".into();
    owner.declaring_type = -1;
    owner.flags = 1;
    owner.method_start = md.methods.len() as u32;
    owner.method_count = 1;
    let f = &mut md.methods[0];
    f.flags |= 16;
    f.return_type = 17;
    f.parameters[0].type_index = 17;
    let mut api = f.clone();
    api.name = name.to_string().into();
    api.declaring_type = image.type_start;
    api.flags = 0x16;
    api.generic_container = -1;
    api.parameters = vec![f.parameters[0].clone(); arity];
    md.methods.push(api);
    md.types.push(owner);
    md.images.push(image);
    md.assemblies.push(assembly);
    md.referenced_assemblies = vec![1];
    md.assemblies[0].referenced_start = 0;
    md.assemblies[0].referenced_count = 1;
    md.assemblies[1].referenced_start = 0;
    md.assemblies[1].referenced_count = 0;
    m.image_of_type.push(1);
    edit(&mut m);
    recover(&m, 0, 128, true).unwrap().source
}

#[test]
fn import_needs_available_public_overload_and_keeps_the_typed_call_site() {
    let code = &[0x94000040, 0xd65f03c0];
    let import = |m: &mut Model<'_>| {
        m.helpers.insert(0x4200, libm::import("exp2f").unwrap());
    };
    let ok = math(code, "Pow", 2, import);
    assert!(
        ok.contains("global::UnityEngine.Mathf.Pow(2.0F, (float)(arg))"),
        "{ok}"
    );
    assert!(
        ok.contains("float __v0_") && !ok.contains("dynamic"),
        "{ok}"
    );
    for bad in [
        math(code, "Pow", 1, import),
        math(code, "Pow", 2, |m| {
            import(m);
            m.md.assemblies[0].referenced_count = 0;
        }),
        math(code, "Pow", 2, |m| {
            import(m);
            m.md.methods.last_mut().unwrap().flags = 0x11;
        }),
        math(code, "Pow", 2, |m| {
            import(m);
            m.md.methods.last_mut().unwrap().parameters[1].type_index = 0;
        }),
        math(code, "Pow", 2, |m| {
            import(m);
            m.md.assemblies[1].name = "User".into();
        }),
    ] {
        assert!(bad.contains("float.Exp2("), "{bad}");
    }
}

#[test]
fn clamp_proves_the_same_input_and_unordered_arm() {
    // s1=1; compare x with zero; s0=fmin(x,1); s1=0; select PL.
    let mut code = [
        0x1e2e1001, 0x1e202008, 0x1e215800, 0x1e2703e1, 0x1e215c00, 0xd65f03c0,
    ];
    let normal = math(&code, "Clamp01", 1, |_| {});
    assert!(normal.contains("Mathf.Clamp01((float)(arg))"), "{normal}");
    let general = math(&code, "Clamp", 3, |_| {});
    assert!(
        general.contains("Mathf.Clamp((float)(arg), 0.0F, 1.0F)"),
        "{general}"
    );
    for (index, word) in [
        (4, 0x1e21ac00), // GE selects zero for unordered
        (1, 0x1e202028), // compare the cap instead
        (2, 0x1e217800), // FMINNM suppresses a quiet NaN
        (0, 0x1e2703e1), // zero high endpoint
        (3, 0x1e2e1001), // low result differs from threshold
    ] {
        let original = code[index];
        code[index] = word;
        let v = math(&code, "Clamp01", 1, |_| {});
        assert!(!v.contains("Mathf.Clamp"), "{v}");
        code[index] = original;
    }
}
