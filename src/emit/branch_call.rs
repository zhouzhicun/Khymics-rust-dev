//! A method pointer can select two different virtual slots before a
//! common BLR/BR. Select at the original call position. All operands
//! retain the snapshots taken along the selected control-flow edge.
use super::*;

impl Writer<'_> {
    fn joined_invocation(&self, s: &Step, id: usize) -> String {
        let method = &self.model.md.methods[id];
        let owner = self
            .model
            .source_type(self.model.typedef(method.declaring_type).byval_type);
        let receiver = self.get(s, 0);
        let receiver = format!("(({owner})(object)({receiver}))");
        let mut args = Vec::new();
        self.model.layout(method, |n, r| {
            let index = method.parameters[n].type_index;
            let ty = self.model.source_type(index);
            let v = self.get(s, r);
            let t = self.model.info(index as u32).expect("verified parameter");
            args.push(if crate::infer::reference(self.model, t) {
                if v == "0" {
                    format!("({ty})null")
                } else if ty == "object" {
                    format!("(object)({v})")
                } else {
                    format!("({ty})(object)({v})")
                }
            } else if t.kind == 2 {
                format!("global::System.Convert.ToBoolean((object)({v}))")
            } else if t.kind == 0x11 && self.model.hfa(index).is_some() {
                self.pack(s, r, index)
            } else if t.kind == 0x11 {
                format!("unchecked(({ty})(int)({v}))")
            } else {
                format!("unchecked(({ty})({v}))")
            });
        });
        if method.flags & 0x800 != 0 {
            let property = ident(method.name.strip_prefix("set_").expect("verified setter"));
            format!("{receiver}.{property} = {}", args[0])
        } else {
            format!("{receiver}.{}({})", ident(&method.name), args.join(", "))
        }
    }

    pub(super) fn joined_call(&mut self, s: &Step, c: &mut Code) -> bool {
        let Some(join) = self.analysis.virtual_joins.get(&s.ins.pc) else {
            return false;
        };
        let [first, second] = join.methods;
        let a = self.joined_invocation(s, first);
        let returns = self.model.return_mask(first) != 0;
        let text = if first == second {
            a
        } else {
            let selector = &self.values[join.target as usize];
            let b = self.joined_invocation(s, second);
            if returns {
                format!("({selector} ? {a} : {b})")
            } else {
                format!("if ({selector}) {{ {a}; }} else {{ {b}; }}")
            }
        };
        if returns {
            let ty = self.model.ty(self.model.md.methods[first].return_type);
            self.assign_value(s, V0, text, Some(&ty), c);
        } else {
            c.body.push(if first == second {
                format!("{text};")
            } else {
                text
            });
            if s.ins.flow == Flow::JumpIndirect {
                c.exit = Some("return;".into())
            }
        }
        true
    }
}
