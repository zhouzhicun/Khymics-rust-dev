//! Recover only complete, adjacent CLR properties. No method is moved,
//! synthesized, or evaluated twice. If either body fails, keep both methods.
use super::{Model, ident};

pub(crate) struct Property<'a> {
    pub first: usize,
    pub paired: bool,
    name: &'a str,
}

impl Model<'_> {
    pub(crate) fn projected_property(&self, id: usize) -> Option<Property<'_>> {
        let f = self.md.methods.get(id)?;
        if !matches!(f.flags & 0xc47, 0x801 | 0x804 | 0x806) || f.generic_container != -1 {
            return None;
        }
        let d = self.md.types.get(f.declaring_type as usize)?;
        if d.generic_container != -1
            || d.flags & 0x20 != 0
            || d.declaring_type != -1 && (f.flags & 7 != 1 || ident(&d.name) != d.name)
            || d.property_count > 1024
            || d.bitfield & 1 != 0
        {
            return None;
        }
        let start = d.method_start as usize;
        let end = start.checked_add(d.method_count as usize)?;
        let props = self.md.properties.get(
            d.property_start as usize..d.property_start.checked_add(d.property_count)? as usize,
        )?;
        let index = i32::try_from(id.checked_sub(start)?).ok()?;
        let p = props.iter().find(|p| p.get == index || p.set == index)?;
        if p.name.is_empty()
            || ident(&p.name) != p.name
            || p.get < 0
            || p.set != -1 && p.set != p.get.checked_add(1)?
            || props.iter().filter(|x| x.name == p.name).count() != 1
        {
            return None;
        }
        let first = start.checked_add(p.get as usize)?;
        let paired = p.set != -1;
        let last = first.checked_add(usize::from(paired))?;
        if last >= end || !(first..=last).contains(&id) {
            return None;
        }
        let get = self.md.methods.get(first)?;
        let output = self.info(get.return_type as u32)?;
        if get.declaring_type != f.declaring_type
            || get.name.strip_prefix("get_") != Some(&p.name)
            || !get.parameters.is_empty()
            || get.generic_container != -1
            || get.flags & 0xc57 != f.flags & 0xc57
            || output.by_ref
            || !matches!(output.kind, 2..=14 | 0x11 | 0x12 | 0x15 | 0x1c | 0x1d)
        {
            return None;
        }
        if paired {
            let set = self.md.methods.get(last)?;
            let [arg] = set.parameters.as_slice() else {
                return None;
            };
            let input = self.info(arg.type_index as u32)?;
            let ret = self.info(set.return_type as u32)?;
            if set.declaring_type != get.declaring_type
                || set.name.strip_prefix("set_") != Some(&p.name)
                || set.flags & 0xc57 != get.flags & 0xc57
                || set.generic_container != -1
                || ret.by_ref
                || ret.kind != 1
                || arg.name != "value"
                || input.by_ref
                || input.kind != output.kind
                || input.data != output.data
                || input.definition != output.definition
            {
                return None;
            }
        }
        Some(Property {
            first,
            paired,
            name: &p.name,
        })
    }
}

impl Property<'_> {
    pub(super) fn header(&self, model: &Model<'_>) -> String {
        let f = &model.md.methods[self.first];
        let modifier = if f.flags & 16 != 0 { "static " } else { "" };
        let access = crate::model::access(f.flags);
        format!(
            "{access} {modifier}{} {}",
            model.ty(f.return_type),
            self.name
        )
    }
}

// Preserve the method token and the complete block, replacing just the signature.
pub(super) fn accessor(raw: &str, keyword: &str) -> Option<String> {
    let mut lines = raw.trim_start_matches('\n').splitn(3, '\n');
    let comment = lines.next()?;
    let _sig = lines.next()?;
    let body = lines.next()?;
    if !comment.starts_with("    // Method ")
        || !body.starts_with("    {\n")
        || !body.ends_with("    }\n")
    {
        return None;
    }
    let mut result = format!("    {comment}\n        {keyword}\n");
    for line in body.lines() {
        result.push_str("    ");
        result.push_str(line);
        result.push('\n');
    }
    Some(result)
}

#[test]
fn preserve_the_method_row_and_reject_missing_accessors() {
    let body = "\n    // Method 9, token 0x06\n    public bool get_Flag()\n    {\n        return this.ready;\n    }\n";
    assert_eq!(
        accessor(body, "get").unwrap(),
        "        // Method 9, token 0x06\n        get\n        {\n            return this.ready;\n        }\n"
    );
    assert!(
        accessor(
            "    // Method 9, token 0x06\n    // [missing] signature\n",
            "get"
        )
        .is_none()
    );
}
