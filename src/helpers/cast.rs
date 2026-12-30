//! A cast failure builds a message from both classes, constructs the managed
//! exception, then raises it. The following string cleanup is a landing pad.
use super::{Helper, Native, destination, sites::*};

const CAST: Helper = Helper::new("il2cpp_codegen_raise_invalid_cast_exception", 2, false);

fn target(body: &Body, i: usize, link: bool) -> Option<u64> {
    destination(body.pc.checked_add(4 * i as u64)?, *body.ops.get(i)?, link)
}

fn proof(
    body: &Body,
    known: &Known,
    read: impl Fn(u64) -> Option<Body>,
    literal: impl Fn(u64, &str) -> bool,
) -> Option<Helper> {
    // x0 = object->klass->element_class, x1 = destination class, x8 = &message.
    // Decode both possible short/long libc++ string representations. The
    // factory result reaches the throw helper unchanged in x0.
    if !matches!(
        body.ops.as_slice(),
        [
            0xd100c3ff,
            0xa9024ffe | 0xa9027bf3,
            0xf9400008,
            0x910023f3,
            0xf9402100,
            0x910023e8,
            _,
            0x394023e8,
            0xf9400fe9,
            0xb240026a,
            0x7200011f,
            0x9a890140,
            _,
            ZERO_X1,
            _,
            ..
        ]
    ) {
        return None;
    }
    // Do not claim an enclosing function containing a catch-and-return
    // path. Accept either the end of an FDE or the destructor landing pad.
    match &body.ops[15..] {
        [] => {}
        [
            0x394023e8,
            0xaa0003f3,
            0x36000068,
            0xf9400fe0,
            _,
            0xaa1303e0,
            _,
        ] => {
            target(body, 19, true)?;
            target(body, 21, true)?;
        }
        _ => return None,
    }
    let raise = known.get(&target(body, 14, true)?)?;
    if !matches!(
        raise.name,
        "il2cpp_codegen_raise_exception_reset_trace" | "il2cpp_codegen_raise_exception"
    ) || !raise.noreturn()
    {
        return None;
    }
    let factory = read(target(body, 12, true)?)?;
    let ops = &factory.ops;
    let restore = match *ops.first()? {
        SAVE_A => 0xa8c14ffe,
        SAVE_B => 0xa8c17bf3,
        _ => return None,
    };
    // The name and namespace are independent ADRP+ADD pairs. No other
    // instructions may intervene before the direct tail call to FromNameMsg.
    if ops.get(1) != Some(&0xaa0003f3)
        || !matches!(ops.get(7..)?,[0xaa1303e3,r,_]|[0xaa1303e3,r,0xd50323bf,_] if *r==restore)
        || known.get(&target(&factory, 2, true)?)?.name != "il2cpp_get_corlib"
        || known.get(&target(&factory, ops.len() - 1, false)?)?.name
            != "il2cpp_exception_from_name_msg"
        || !literal(pointer(factory.pc + 12, &ops[3..7], 1)?, "System")
        || !literal(
            pointer(factory.pc + 12, &ops[3..7], 2)?,
            "InvalidCastException",
        )
    {
        return None;
    }
    let message = read(target(body, 6, true)?)?;
    // Verify the two input checks and the literal components of the cast
    // diagnostic. Different libc++ versions may inline string::append.
    let ops = &message.ops;
    if !matches!(ops.get(2..8)?,[0xa9007d1f,0xf900091f,a,0xaa0103f4,b,0xaa0003f5]
        if a&0xff00001f==0xb4000000 && b&0xff00001f==0xb4000001)
    {
        return None;
    }
    let source = ops
        .iter()
        .position(|w| matches!(w, 0xf9400aa1 | 0xf9400ab5))?;
    let dest = ops
        .iter()
        .position(|w| matches!(w, 0xf9400a81 | 0xf9400a94))?;
    if source >= dest {
        return None;
    }
    let mut texts = ops
        .windows(2)
        .enumerate()
        .filter_map(|(i, w)| pointer(message.pc + i as u64 * 4, w, 1).map(|p| (i, p)));
    if !texts.any(|(i, p)| i < source && literal(p, "Unable to cast object of type '"))
        || !texts.any(|(i, p)| source < i && i < dest && literal(p, "' to type '"))
    {
        return None;
    }
    Some(CAST)
}

pub(super) fn collect(n: &Native<'_>, sites: &Sites, known: &mut Known) {
    for &pc in &sites.cast {
        if let Some(body) = Body::read(n, pc, 32)
            && let Some(h) = proof(
                &body,
                known,
                |a| n.is_executable(a).then(|| Body::read(n, a, 64)).flatten(),
                |a, text| {
                    n.readonly(a, text.len() + 1)
                        .and_then(|s| s.strip_suffix(&[0]))
                        == Some(text.as_bytes())
                },
            )
        {
            known.entry(pc).or_insert(h);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fixture(change: impl FnOnce(&mut Body, &mut Body, &mut Body, &mut Known)) -> Option<Helper> {
        let mut body = Body {
            pc: 0x1000,
            ops: vec![
                0xd100c3ff, 0xa9024ffe, 0xf9400008, 0x910023f3, 0xf9402100, 0x910023e8, 0x940003fa,
                0x394023e8, 0xf9400fe9, 0xb240026a, 0x7200011f, 0x9a890140, 0x940007f4, ZERO_X1,
                0x94000bf2,
            ],
        };
        let mut builder = Body {
            pc: 0x2000,
            ops: vec![
                0xa9be57fe, 0xa9014ff4, 0xa9007d1f, 0xf900091f, 0xb40002e0, 0xaa0103f4, 0xb40002a1,
                0xaa0003f5, 0x90000001, 0x91040021, 0xaa0803e0, 0xaa0803f3, 0x94000010, 0xf9400aa1,
                0xaa1303e0, 0x9400000d, 0x90000001, 0x91080021, 0xaa1303e0, 0x94000009, 0xf9400a81,
                0xaa1303e0, 0x94000006, RET,
            ],
        };
        let mut factory = Body {
            pc: 0x3000,
            ops: vec![
                SAVE_A, 0xaa0003f3, 0x940007fe, 0x90000001, 0x90000002, 0x91040021, 0x91080042,
                0xaa1303e3, 0xa8c14ffe, 0x14000bf7,
            ],
        };
        let mut known = Known::from([
            (
                0x4000,
                Helper::new("il2cpp_codegen_raise_exception_reset_trace", 2, false),
            ),
            (0x5000, Helper::new("il2cpp_get_corlib", 0, true)),
            (
                0x6000,
                Helper::new("il2cpp_exception_from_name_msg", 4, true),
            ),
        ]);
        change(&mut body, &mut factory, &mut builder, &mut known);
        proof(
            &body,
            &known,
            |a| {
                let b = [&builder, &factory].into_iter().find(|b| b.pc == a)?;
                Some(Body {
                    pc: b.pc,
                    ops: b.ops.clone(),
                })
            },
            |a, s| {
                matches!(
                    (a, s),
                    (0x2100, "Unable to cast object of type '")
                        | (0x2200, "' to type '")
                        | (0x3100, "System")
                        | (0x3200, "InvalidCastException")
                )
            },
        )
    }

    #[test]
    fn cast_preserves_both_arguments_and_the_message() {
        let h = fixture(|_, _, _, _| {}).unwrap();
        assert!(h.noreturn() && !h.returns && h.exception().is_none());
        assert_eq!(h.args, 2);
        assert_eq!(
            fixture(|b, _, _, _| b.ops.extend([
                0x394023e8, 0xaa0003f3, 0x36000068, 0xf9400fe0, 0x9400001a, 0xaa1303e0, 0x9400001a
            ])),
            Some(h)
        );
    }

    #[test]
    fn missing_evidence_or_an_alternate_exit_rejects_cast() {
        assert!(
            fixture(|_, _, _, k| {
                k.remove(&0x4000);
            })
            .is_none()
        );
        assert!(
            fixture(|_, _, _, k| {
                k.remove(&0x5000);
            })
            .is_none()
        );
        assert!(fixture(|b, _, _, _| b.ops.push(RET)).is_none());
        assert!(fixture(|b, _, _, _| b.ops[13] = 0xb4000080).is_none());
        assert!(fixture(|b, _, _, _| b.ops[12] ^= 0x80000000).is_none());
        assert!(fixture(|_, f, _, _| f.ops[6] += 0x400).is_none());
        assert!(fixture(|_, f, _, _| f.ops[9] ^= 0x80000000).is_none());
        assert!(fixture(|_, _, m, _| m.ops[9] += 0x400).is_none());
        assert!(fixture(|_, _, m, _| m.ops[20] = 0xf9400aa1).is_none());
    }
}
