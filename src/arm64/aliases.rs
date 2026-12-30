//! Alias only after collecting register widths, immediates and writeback.
use super::{Bitfield, Condition, FieldKind, Instruction};

fn zero(reg: &str) -> bool {
    matches!(reg, "xzr" | "wzr")
}

fn alias_field(field: Bitfield, args: &mut Vec<String>) -> &'static str {
    let (from, to, width) = field.range();
    let signed = field.kind == FieldKind::Signed;
    args.truncate(2);
    if field.kind != FieldKind::Insert {
        if field.end == field.bits - 1 {
            args.push(format!("#{from:#x}"));
            return if signed { "asr" } else { "lsr" };
        }
        if field.rotate == 0 {
            let extend = match (signed, field.bits, width) {
                (true, _, 8) => Some("sxtb"),
                (true, _, 16) => Some("sxth"),
                (true, 64, 32) => Some("sxtw"),
                (false, 32, 8) => Some("uxtb"),
                (false, 32, 16) => Some("uxth"),
                _ => None,
            };
            if let Some(name) = extend {
                if args[1].starts_with('x') {
                    args[1].replace_range(..1, "w");
                }
                return name;
            }
        }
        if !signed && field.rotate == field.end + 1 {
            args.push(format!("#{to:#x}"));
            return "lsl";
        }
    }
    args.push(format!("#{:#x}", from + to));
    args.push(format!("#{width:#x}"));
    match (field.kind, to != 0) {
        (FieldKind::Insert, true) => "bfi",
        (FieldKind::Insert, false) => "bfxil",
        (FieldKind::Unsigned, true) => "ubfiz",
        (FieldKind::Unsigned, false) => "ubfx",
        (FieldKind::Signed, true) => "sbfiz",
        (FieldKind::Signed, false) => "sbfx",
    }
}

pub(super) fn normalize(inst: &mut Instruction) {
    let args = &mut inst.operands;
    let op = inst.mnemonic.as_str();
    let alias = match op {
        // The decoder stores op1 and op2 in the opcode, not its operand list.
        // Put the result of SYSL first so data-flow sees a register definition.
        "sys" | "sysl" => {
            let reg = if inst.word & 31 == 31 {
                "xzr".to_owned()
            } else {
                format!("x{}", inst.word & 31)
            };
            args.clear();
            args.extend([
                format!("#{:#x}", inst.word >> 16 & 7),
                format!("c{}", inst.word >> 12 & 15),
                format!("c{}", inst.word >> 8 & 15),
                format!("#{:#x}", inst.word >> 5 & 7),
            ]);
            if op == "sysl" {
                args.insert(0, reg);
            } else {
                args.push(reg);
            }
            return;
        }
        "sbfm" | "ubfm" | "bfm" if args.len() == 4 => alias_field(inst.bitfield.unwrap(), args),
        "hint" => {
            let number = (inst.word >> 5) & 127;
            args.clear();
            match number {
                0 => "nop",
                1 => "yield",
                2 => "wfe",
                3 => "wfi",
                4 => "sev",
                5 => "sevl",
                6 => "dgh",
                7 => "xpaclri",
                16 => "esb",
                20 => "csdb",
                32 => "bti",
                34 | 36 | 38 => {
                    args.push(
                        match number {
                            34 => "c",
                            36 => "j",
                            _ => "jc",
                        }
                        .into(),
                    );
                    "bti"
                }
                _ => {
                    args.push(format!("#{number:#x}"));
                    return;
                }
            }
        }
        "ret" if args == &["x30"] => {
            args.clear();
            return;
        }
        "isb" if args == &["#0xf"] => {
            args.clear();
            return;
        }
        "adds" | "subs" | "ands" if args.len() >= 3 && zero(&args[0]) => {
            args.remove(0);
            match op {
                "adds" => "cmn",
                "subs" => "cmp",
                _ => "tst",
            }
        }
        "orr"
            if args.len() == 3
                && (zero(&args[1]) || (args[0].starts_with('v') && args[1] == args[2])) =>
        {
            args.remove(1);
            "mov"
        }
        "add"
            if args.len() == 3
                && args[2] == "#0x0"
                && args[..2].iter().any(|s| s == "sp" || s == "wsp") =>
        {
            args.pop();
            "mov"
        }
        "sub" | "subs" | "orn" | "sbc" | "sbcs" if args.len() >= 3 && zero(&args[1]) => {
            args.remove(1);
            match op {
                "sub" => "neg",
                "subs" => "negs",
                "orn" => "mvn",
                "sbc" => "ngc",
                _ => "ngcs",
            }
        }
        "madd" | "msub" | "smaddl" | "umaddl" | "smsubl" | "umsubl"
            if args.len() == 4 && zero(&args[3]) =>
        {
            args.pop();
            match op {
                "madd" => "mul",
                "msub" => "mneg",
                "smaddl" => "smull",
                "umaddl" => "umull",
                "smsubl" => "smnegl",
                _ => "umnegl",
            }
        }
        "csinc" | "csinv" | "csneg"
            if args.len() == 4
                && args[1] == args[2]
                && inst.condition.is_some_and(|c| (c as u8) < 14) =>
        {
            let cond = Condition::from_code(inst.condition.unwrap() as u8 ^ 1);
            inst.condition = Some(cond);
            args.truncate(2);
            let set = zero(&args[1]) && op != "csneg";
            if set {
                args.pop();
            }
            args.push(cond.name().into());
            match (op, set) {
                ("csinc", true) => "cset",
                ("csinv", true) => "csetm",
                ("csinc", false) => "cinc",
                ("csinv", false) => "cinv",
                _ => "cneg",
            }
        }
        "extr" if args.len() == 4 && args[1] == args[2] => {
            args.remove(2);
            "ror"
        }
        "lslv" => "lsl",
        "lsrv" => "lsr",
        "asrv" => "asr",
        "rorv" => "ror",
        _ => return,
    };
    inst.mnemonic = alias.into();
}
