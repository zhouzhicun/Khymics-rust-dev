//! Optional differential test. run.sh points these paths at the two real
//! implementations without vendoring the reference or adding it to Khymics.
#[allow(dead_code)]
#[path = "reference.rs"]
mod reference;
#[allow(dead_code)]
#[path = "semantics.rs"]
mod semantics;

use reference::{Aarch64IntrinsicOp::ShiftByRegister, evaluate};
use semantics::SimdShift;

fn main() {
    let mut vectors = 0;
    let mut lanes = 0;
    let mut scalars = 0;
    for signed in [true, false] {
        // Seven vector arrangements and the D-register scalar encoding.
        for (register, lane, template) in [
            (64u8, 8, 0x0e20_4400u32),
            (64, 16, 0x0e60_4400),
            (64, 32, 0x0ea0_4400),
            (128, 8, 0x4e20_4400),
            (128, 16, 0x4e60_4400),
            (128, 32, 0x4ea0_4400),
            (128, 64, 0x4ee0_4400),
            (64, 64, 0x5ee0_4400),
        ] {
            // Rd = Rm = 20, Rn = 17. Includes the observed 6eb44634.
            let word = template | (u32::from(!signed) << 29) | 20 << 16 | 17 << 5 | 20;
            let shift = SimdShift::from_word(word).unwrap();
            assert_eq!(
                shift,
                SimdShift {
                    bits: lane,
                    lanes: register / lane,
                    signed
                }
            );
            // zword's ShiftByRegister accepts only lane < bits. Check D scalar
            // against lane 0 of 2D, with a zero high input, and require zero high output.
            let scalar = register == lane;
            let spec = ShiftByRegister {
                signed,
                bits: if scalar { 128 } else { register },
                lane,
            };
            let mask = u128::MAX >> (128 - register);
            for byte in 0..=255u128 {
                let mut control = u128::MAX;
                for i in 0..shift.lanes {
                    let offset = i * lane;
                    control ^= ((byte + 43 * u128::from(i)) & 255) << offset;
                }
                for data in [
                    0,
                    u128::MAX,
                    1,
                    0x8000_0001_cdef_0123_007f_8000_00ff_9901,
                    control,
                ] {
                    let expected = evaluate(spec, &[data & mask, control & mask]).unwrap();
                    assert_eq!(
                        shift.eval(data, control),
                        expected,
                        "word={word:08x} data={data:032x} control={control:032x}"
                    );
                    if scalar {
                        scalars += 1;
                    } else {
                        vectors += 1;
                        lanes += u32::from(shift.lanes);
                    }
                }
            }
        }
    }
    println!("PASS USHL/SSHL 14 vector layouts: {vectors} vectors, {lanes} lanes");
    println!("PASS USHL/SSHL 2 scalar layouts via low lane of 2D: {scalars} cases");
}
