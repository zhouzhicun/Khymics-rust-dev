//! Well-known C# constants, keyed by the managed use and its exact bits.
//! Never rename an untyped register, an address, a bit mask or an enum here.
type Name = (u64, &'static str);

// .NET Epsilon is the smallest positive subnormal, not Rust's
// distance from one to the next representable number.
const FLOAT: &[Name] = &[
    (f32::MIN.to_bits() as u64, "float.MinValue"),
    (f32::MAX.to_bits() as u64, "float.MaxValue"),
    (1, "float.Epsilon"),
    (0x8000_0001, "(-float.Epsilon)"),
    (
        std::f32::consts::PI.to_bits() as u64,
        "global::System.MathF.PI",
    ),
    (
        std::f32::consts::E.to_bits() as u64,
        "global::System.MathF.E",
    ),
];
const DOUBLE: &[Name] = &[
    (f64::MIN.to_bits(), "double.MinValue"),
    (f64::MAX.to_bits(), "double.MaxValue"),
    (1, "double.Epsilon"),
    (0x8000_0000_0000_0001, "(-double.Epsilon)"),
    (std::f64::consts::PI.to_bits(), "global::System.Math.PI"),
    (std::f64::consts::E.to_bits(), "global::System.Math.E"),
];

fn names(kind: u8) -> &'static [Name] {
    match kind {
        3 => &[(0xffff, "char.MaxValue")],
        4 => &[(0x80, "sbyte.MinValue"), (0x7f, "sbyte.MaxValue")],
        5 => &[(0xff, "byte.MaxValue")],
        6 => &[(0x8000, "short.MinValue"), (0x7fff, "short.MaxValue")],
        7 => &[(0xffff, "ushort.MaxValue")],
        8 => &[(0x8000_0000, "int.MinValue"), (0x7fff_ffff, "int.MaxValue")],
        9 => &[(u32::MAX as u64, "uint.MaxValue")],
        10 => &[
            (i64::MIN as u64, "long.MinValue"),
            (i64::MAX as u64, "long.MaxValue"),
        ],
        11 => &[(u64::MAX, "ulong.MaxValue")],
        12 => FLOAT,
        13 => DOUBLE,
        _ => &[],
    }
}

pub(crate) fn exact(kind: u8, bits: u64) -> Option<&'static str> {
    names(kind)
        .iter()
        .find_map(|&(n, name)| (n == bits).then_some(name))
}

// Only for a terminal conversion which already consumes this many bits.
pub(crate) fn integer(kind: u8, word: i64) -> Option<&'static str> {
    let bits = match kind {
        4 | 5 => u64::from(word as u8),
        3 | 6 | 7 => u64::from(word as u16),
        8 | 9 => u64::from(word as u32),
        10 | 11 => word as u64,
        _ => return None,
    };
    exact(kind, bits)
}

// Constructor recovery may move an expression to a field initializer.
// Only these closed, type-matched names are known not to capture locals.
pub(crate) fn is_named(kind: u8, value: &str) -> bool {
    names(kind).iter().any(|&(_, name)| value == name)
}

#[test]
fn bounds_use_the_declared_type_and_width() {
    assert_eq!(integer(4, 0x80), Some("sbyte.MinValue"));
    assert_eq!(integer(5, -1), Some("byte.MaxValue"));
    assert_eq!(integer(8, 0x8000_0000), Some("int.MinValue"));
    assert_eq!(integer(9, 0x8000_0000), None);
    assert_eq!(integer(10, 0x8000_0000), None);
    assert_eq!(integer(11, -1), Some("ulong.MaxValue"));
    assert_eq!(integer(0x11, i32::MAX.into()), None);
    for kind in 3..=13 {
        assert_eq!(exact(kind, 0), None);
        for &(bits, name) in names(kind) {
            assert_eq!(exact(kind, bits), Some(name));
            assert!(is_named(kind, name));
            assert!(!is_named(kind, &format!("{name} + x")));
            for other in 3..=13 {
                assert_eq!(is_named(other, name), kind == other);
            }
        }
    }
}
