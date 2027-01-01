use super::*;

// The incoming value is an address only when the exact RGCTX class
// tested as a value type. Reference arguments were snapshotted before
// argv was populated. Never issue a second read on that path.
pub(super) fn transfer(name: &str, ty: &str, payload: &str, returns: bool) -> String {
    let slot = format!("Native.ByRef<{ty}>((nint)({payload}))");
    if returns {
        format!("{slot} = {name}();")
    } else {
        format!("{name}(typeof({ty}).IsValueType ? {slot} : ({ty})(object)({payload}));")
    }
}

impl Writer<'_> {
    pub(super) fn emit_open_call(&mut self, s: &Step, c: &mut Code) -> Option<()> {
        if let Some((_, ty)) = self.analysis.invoker_arguments.get(&s.ins.pc).cloned() {
            let r = (s.ins.word & 31) as u8;
            let address = self.get(s, ((s.ins.word >> 5) & 31) as u8);
            self.assign_value(
                s,
                r,
                format!("Native.ByRef<{ty}>((nint)({address}))"),
                Some(&ty),
                c,
            );
            return Some(());
        }
        if let Some(pc) = self.analysis.open_allocations.get(&s.ins.pc) {
            let ctor = self.analysis.open_calls.get(pc)?;
            let ty = ctor.receiver.clone()?;
            let args = if let Some(group) = &ctor.allocation.as_ref()?.group {
                format!("{}.{}", self.values[group.receiver as usize], group.method)
            } else {
                String::new()
            };
            self.assign_value(s, 0, format!("new {ty}({args})"), Some(&ty), c);
            return Some(());
        }
        let call = self.analysis.open_calls.get(&s.ins.pc)?;
        if call.allocation.is_some() {
            return Some(());
        }
        let cast = |r, ty: &str| format!("(({ty})(object)({}))", self.get(s, r));
        let (name, start) = if let Some(ty) = &call.receiver {
            (
                format!(
                    "{}.{}",
                    cast(if call.payload.is_some() { 2 } else { 0 }, ty),
                    call.method
                ),
                1,
            )
        } else {
            (call.method.clone(), 0)
        };
        if let Some((id, ty, read)) = &call.payload {
            let payload = self.invoker_buffer(*id)?;
            c.body.push(transfer(&name, ty, payload, read.is_none()));
            return Some(());
        }
        let args = call
            .args
            .iter()
            .enumerate()
            .map(|(i, t)| cast(start + i as u8, t))
            .collect::<Vec<_>>();
        let expr = format!("{name}({})", args.join(", "));
        if s.ins.flow == Flow::JumpIndirect {
            if call.result.is_some() {
                c.exit = Some(format!("return {expr};"));
            } else {
                c.body.push(format!("{expr};"));
                c.exit = Some("return;".into());
            }
            return Some(());
        }
        if let Some(ty) = call.result.clone() {
            if ty == "bool" {
                self.managed_bools.insert(s.written(0)?);
            }
            self.assign_value(s, 0, expr, Some(&ty), c);
        } else {
            c.body.push(format!("{expr};"));
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn transfer_reads_only_value_addresses_and_keeps_returns_as_writes() {
        assert_eq!(
            transfer("list.Add", "Item", "argv0", false),
            "list.Add(typeof(Item).IsValueType ? Native.ByRef<Item>((nint)(argv0)) : (Item)(object)(argv0));"
        );
        assert_eq!(
            transfer("getter.Invoke", "Item", "destination", true),
            "Native.ByRef<Item>((nint)(destination)) = getter.Invoke();"
        );
    }
}
