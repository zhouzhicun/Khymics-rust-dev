//! Inlined metadata publication sometimes rebuilds the flag's page after
//! the helper. A different SSA base is safe only with a private immediate
//! page materialization and the same checked byte address.
use super::*;

pub(super) fn pending<'a>(
    g: &Graph,
    body: &'a [Step],
    addr: (Id, i64),
    va: u64,
    interior: bool,
) -> Option<(Id, &'a [Step])> {
    let (store, calls) = body.split_last()?;
    if store.ins.mnemonic != "strb" {
        return None;
    }
    let value = store.read(reg(store.ins.operands.first()?)?)?;
    let dst = byte_address(store)?;
    if dst == addr {
        return Some((value, calls));
    }
    if !interior || dst.1 != addr.1 {
        return None;
    }
    let [prefix @ .., a, b] = calls else {
        return None;
    };
    let (materialize, one) = if page(a).is_some() { (a, b) } else { (b, a) };
    if page(materialize)? != (dst.0, va)
        || single_use(g, materialize)? != dst.0
        || one.ins.word & 0x7fff_ffe0 != 0x5280_0020
        || single_use(g, one)? != value
    {
        return None;
    }
    Some((value, prefix))
}
