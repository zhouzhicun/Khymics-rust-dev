//! SSA to C#-style source. Unresolved native operations stay explicit.
mod accumulator;
mod aggregate_places;
mod arithmetic;
mod array_check;
mod arrays;
mod barrier;
mod boolean;
mod borrowed;
mod bounds;
mod branch_call;
mod byref;
mod catch;
mod condition;
mod constructors;
mod cursors;
mod discrete;
mod elements;
mod events;
mod exact;
mod exits;
mod field_return;
mod field_store;
mod finally;
mod float_mask;
mod flow_types;
mod format_copy;
mod forward_member;
mod indirect_record;
mod inline_static;
mod lane;
mod list_add;
mod list_clear;
mod local_names;
pub(crate) mod math;
pub(crate) mod native_refs;
mod open;
mod operators;
mod packed;
mod pair;
mod property;
mod receiver;
mod rectangular;
mod reflection_type;
mod runtime;
mod scalar;
mod shared_unbox;
mod snapshot;
mod tables;
mod typed_result;
mod unbox;
mod value_arrays;
mod values;
use crate::{
    arm64::{Flow, Op},
    graph::{FLAGS, Graph, Id, MEM, Reg, Step, V0, bit, label as name, reg},
    model::{Model, bare, ident},
    structure::{Code, projected},
};
use anyhow::{Result, ensure};
use std::fmt::Write;

pub struct Recovered {
    pub source: String,
    pub ssa: String,
    pub exceptions: crate::graph::exception::ExceptionGraph,
    pub instructions: usize,
    pub blocks: usize,
    pub opaque: usize,
    pub unresolved_calls: usize,
    pub gotos: usize,
    pub edges: usize,
    pub phis: usize,
    pub invalid: usize,
    pub skipped_words: usize,
}
pub fn recover(model: &Model<'_>, id: usize, limit: usize, dump: bool) -> Result<Recovered> {
    ensure!(id < model.addresses.len(), "unknown method index {id}");
    let body = model.body_with_frame(id, limit)?;
    recover_member(model, id, limit, dump, body, None)
}

// Synthetic instruction tests may supply bytes without an unwind frame.
#[cfg(test)]
pub(crate) fn recover_body(
    model: &Model<'_>,
    id: usize,
    limit: usize,
    dump: bool,
    body: (u64, &[u8]),
) -> Result<Recovered> {
    let body = crate::model::MethodBody {
        start: body.0,
        bytes: body.1,
        frame: Err(crate::native::ExceptionError::MissingFrame),
    };
    recover_member(model, id, limit, dump, body, None)
}

// Type export can place proven initializers on declarations; a standalone
// method must keep its original pre-base effects.
pub(crate) type Initializers = std::collections::BTreeMap<u32, String>;
pub(crate) fn recover_member(
    model: &Model<'_>,
    id: usize,
    limit: usize,
    dump: bool,
    body: crate::model::MethodBody<'_>,
    fields: Option<&mut Initializers>,
) -> Result<Recovered> {
    let crate::model::MethodBody {
        start,
        bytes,
        frame,
    } = body;
    let mut graph = Graph::build_with_spill_facts(
        start,
        bytes,
        |a| model.effects(a),
        model.return_mask(id),
        |t| !model.keep_fallthrough && model.helpers.get(&t).is_some_and(|h| h.noreturn()),
        |pc| {
            if model.address_map.contains_key(&pc)
                || model.unique(pc).is_some()
                || model.helpers.contains_key(&pc)
                || !model.native.is_executable(pc)
            {
                return None;
            }
            Some(u32::from_le_bytes(
                model.native.bytes_at(pc, 4)?.try_into().ok()?,
            ))
        },
        (
            |va, len| {
                if model.disable_jump_tables {
                    None
                } else {
                    model.native.jump_table_bytes(va, len, start)
                }
            },
            |pc, borrowed| model.spill_call(pc, borrowed),
        ),
    )?;
    ensure!(
        graph.steps.len() <= limit,
        "outlined blocks exceed method limit"
    );
    let facts = crate::usage::analyze(&graph, model);
    let mut analysis = crate::infer::Analysis::new(&graph, model, id, &facts);
    analysis.bind_replicas(&graph, model);
    analysis.direct_pairs(&mut graph, model, id, &facts);
    analysis.bind_shared_results(&graph, model, &facts);
    analysis.bind_register_operators(&graph, model, &facts, id);
    analysis.bind_aggregate_operators(&mut graph, model, &facts);
    let entry = &model.md.methods[id];
    let incoming = model.param_mask(entry);
    let runtime = (entry.impl_flags & 3 == 3).then_some(id);
    let unresolved = graph.refine_arguments(incoming, |s| {
        if analysis.runtime_invoke.is_some_and(|v| v.0 == s.ins.pc) {
            return Some((bit(0) | bit(1) | bit(2), 0));
        }
        if let Some(open) = analysis.open_calls.get(&s.ins.pc) {
            return Some(open.masks());
        }
        if analysis.aggregate_operators.contains_key(&s.ins.pc) {
            return Some((bit(0) | bit(1) | bit(8), 0));
        }
        if analysis.shared_results.contains_key(&s.ins.pc) {
            // X0 is the unboxed receiver, X1 the destination. The fixed
            // MethodInfo in X2 is already part of the binding.
            return Some((bit(0) | bit(1), 0));
        }
        if let Some((def, _)) = analysis.specialized.get(&s.ins.pc) {
            return Some((
                analysis.delegate_mask(s.ins.pc, runtime, model.param_mask(def))
                    | analysis
                        .buffered_delegates
                        .get(&s.ins.pc)
                        .map_or(0, |v| bit(v.result.reg)),
                analysis.special_result(model, s.ins.pc, def),
            ));
        }
        if let Some(join) = analysis.virtual_joins.get(&s.ins.pc) {
            let mid = join.methods[0];
            return Some((
                model.param_mask(&model.md.methods[mid]),
                model.return_mask(mid),
            ));
        }
        if let Some(&mid) = analysis.calls.get(&s.ins.pc) {
            return Some((
                model.param_mask(&model.md.methods[mid]),
                model.return_mask(mid),
            ));
        }
        if let Flow::Call(t) = s.ins.flow {
            if let Some(h) = model.helpers.get(&t) {
                return Some((model.call_mask(t), h.result()));
            }
            if facts.init.contains(&t) {
                return Some((bit(0), bit(0)));
            }
            if let Some(mid) = model.unique(t) {
                return Some((model.call_mask(t), model.return_mask(mid)));
            }
        }
        None
    });
    graph.limit_unknown_inputs(model, &unresolved);
    receiver::metadata_this(&mut graph, model, id, &facts);
    // A later unknown call initially reads all speculative clobbers.
    // Prove the exclusive boolean use only after pruning those inputs.
    if !unresolved.is_empty() {
        analysis.bind_predicates(&graph, model, &facts);
        analysis.bind_field_getters(&mut graph, model, &facts);
    }
    let mut exceptions =
        crate::graph::exception::ExceptionGraph::build(&model.native, start, bytes, frame, &graph);
    let (source, opaque, unresolved_calls) = Writer::new(model, &graph, id, facts, analysis)
        .render(fields, Some((bytes, &mut exceptions)))?;
    let gotos = source.matches("goto L_").count();
    let mut ssa = String::new();
    if dump {
        ssa = graph.dump();
        exceptions.append_to(&mut ssa);
    }
    Ok(Recovered {
        ssa,
        exceptions,
        instructions: graph.steps.len(),
        blocks: graph.blocks.len(),
        edges: graph.blocks.iter().map(|b| b.edges.len()).sum(),
        phis: graph.blocks.iter().map(|b| b.phis.len()).sum(),
        invalid: graph
            .steps
            .iter()
            .filter(|s| s.ins.mnemonic == ".word")
            .count(),
        skipped_words: graph.words - graph.steps.len(),
        source,
        opaque,
        unresolved_calls,
        gotos,
    })
}

#[cfg(test)]
pub(crate) fn render(
    model: &Model<'_>,
    g: &Graph,
    id: usize,
    facts: crate::usage::Facts,
    analysis: crate::infer::Analysis,
) -> Result<(String, usize, usize)> {
    Writer::new(model, g, id, facts, analysis).render(None, None)
}

fn imm(text: &str) -> Option<i64> {
    let text = text.trim().trim_start_matches('#');
    if let Some(hex) = text.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).ok().map(|x| x as i64)
    } else if let Some(hex) = text.strip_prefix("-0x") {
        i64::from_str_radix(hex, 16).ok()?.checked_neg()
    } else {
        text.parse().ok()
    }
}
fn literal(text: &str) -> String {
    let s = text.trim().trim_start_matches('#');
    if let Some(n) = imm(text)
        && (-100..=100).contains(&n)
    {
        return n.to_string();
    }
    s.to_owned()
}
fn guarded(s: &str) -> String {
    if s.contains(' ') && !(s.starts_with('(') && s.ends_with(')')) {
        format!("({s})")
    } else {
        s.to_owned()
    }
}
fn ident_of(r: Reg, id: Id) -> String {
    // "__", a register label, "_", and at most ten decimal digits.
    let mut symbol = String::with_capacity(16);
    symbol.push_str("__");
    symbol.push_str(name(r));
    symbol.push('_');
    let _ = write!(symbol, "{id}");
    symbol
}
fn hfa_part(root: &str, n: u8, members: Option<&[String]>) -> String {
    if let Some(field) = members.and_then(|v| v.get(n as usize)) {
        format!("{root}.{field}")
    } else {
        format!("Native.HfaPart({root}, {n})")
    }
}
fn vector_lane(dst: &str, index: &str) -> Option<(Reg, &'static str, u8)> {
    let (name, suffix) = dst.split_once('.')?;
    let r = reg(name).filter(|r| name.starts_with('v') && (V0..V0 + 32).contains(r))?;
    let (kind, limit) = match suffix {
        "b" => ("b", 16),
        "h" => ("h", 8),
        "s" => ("s", 4),
        "d" => ("d", 2),
        _ => return None,
    };
    let lane = index.strip_suffix(']')?.parse::<u8>().ok()?;
    (lane < limit).then_some((r, kind, lane))
}
// SSA counts consumers, but one instruction can use the same value
// twice (e.g. STP Qn, Qn or FMUL Vn, Vn.S[i]). Count such uses only
// for expression sharing. Liveness and the private-use proofs must
// continue to operate on SSA edges.
fn vector_uses(
    g: &Graph,
    stack: &crate::stack::Plan,
    outgoing: &mut std::collections::HashSet<Id>,
    consumed: &mut std::collections::HashSet<Id>,
) -> std::collections::HashSet<Id> {
    let mut repeated = std::collections::HashSet::new();
    let mut unused = std::collections::HashSet::new();
    for s in g.steps.iter().rev() {
        // Long projected lanes can otherwise force unused intermediate
        // arithmetic into temporaries. Walk only single-use vector chains.
        // Do not discard the source loads, calls or other observable effects.
        if s.ins.op == Op::Vector
            && s.ins.flow == Flow::Next
            && let [(r, id)] = s.outputs.as_slice()
            && (V0..FLAGS).contains(r)
            && (g.uses[*id as usize] == 0 || unused.remove(id))
            && match s.ins.mnemonic.as_str() {
                "fadd" | "fsub" | "fmul" | "fdiv" | "fmla" | "fmls" => s.ins.operands.len() == 3,
                "ins" | "dup" => s.ins.operands.len() == 2,
                "mov" => {
                    matches!(s.ins.operands.as_slice(), [dst, src] if dst.ends_with(".16b") && src.ends_with(".16b"))
                }
                _ => false,
            }
        {
            consumed.insert(*id);
            for &(src, input) in &s.inputs {
                if (V0..FLAGS).contains(&src) && g.uses[input as usize] == 1 {
                    unused.insert(input);
                }
            }
            continue;
        }
        // Save a floating argument at its definition even when shortening
        // a member expression would otherwise move it through its SP store.
        if s.ins.op == Op::Store
            && s.ins
                .operands
                .first()
                .is_some_and(|arg| arg.starts_with(['s', 'd']))
        {
            for (n, arg) in s.ins.operands.iter().take(2).enumerate() {
                if let crate::stack::Action::Argument { kind, .. } = stack.action(s.ins.pc, n)
                    && matches!(
                        (kind, arg.as_bytes().first()),
                        (12, Some(b's')) | (13, Some(b'd'))
                    )
                    && let Some(id) = reg(arg).and_then(|r| s.read(r))
                {
                    outgoing.insert(id);
                }
            }
        }
        if let Some(sum) = crate::arm64::PairSum::decode(s.ins.word)
            && let Some(id) = s.read(V0 + sum.src)
        {
            repeated.insert(id);
        }
        let start = match s.ins.op {
            Op::Store if s.ins.operands.len() > 2 => 0,
            // vector() emits the old destination as its own input for
            // read-modify-write operations. INS Vd.D[1], Vd.D[0], for
            // example, reads the same SSA value twice in the output.
            Op::Vector
                if matches!(
                    s.ins.mnemonic.as_str(),
                    "ins" | "bsl" | "bit" | "bif" | "mla" | "mls" | "fmla" | "fmls"
                ) =>
            {
                0
            }
            Op::Vector | Op::VectorShift | Op::Float => 1,
            _ => continue,
        };
        let mut seen = 0;
        for r in s.ins.operands.iter().skip(start).filter_map(|a| reg(a)) {
            if seen & bit(r) != 0
                && let Some(id) = s.read(r)
            {
                repeated.insert(id);
            }
            seen |= bit(r);
        }
    }
    repeated
}

struct Writer<'a> {
    metadata: crate::semantic::Metadata,
    format_copy: Option<Box<format_copy::Plan>>,
    records: indirect_record::Plan,
    model: &'a Model<'a>,
    g: &'a Graph,
    id: usize,
    at: usize,
    values: values::Values,
    aggregates: std::collections::HashMap<Id, (i32, String)>,
    parts: std::collections::HashMap<Id, (Id, u8)>,
    consumed: std::collections::HashSet<Id>,
    scheduled: std::collections::HashSet<Id>,
    lookup: crate::infer::lookup::LookupPlan,
    cursors: cursors::Cursors,
    atomic_types: std::collections::HashMap<Id, String>,
    nullable_reads: std::collections::HashMap<(u64, usize), (String, &'static str)>,
    place_types: std::collections::HashMap<Id, String>,
    array_types: std::collections::HashMap<Id, String>,
    reference_types: std::collections::HashMap<Id, i32>,
    selected_references: std::collections::HashSet<Id>,
    reference_joins: std::collections::HashMap<Id, String>,
    array_expansion: usize,
    fixed_arrays: std::collections::HashMap<Id, u32>,
    allocation: Option<(Id, i32, usize)>,
    rectangular: Option<(u64, i32, String)>,
    constructed: std::collections::HashSet<Id>,
    constructor_steps: Option<[usize; 4]>,
    decls: String,
    shared_unbox: Option<Box<shared_unbox::Plan>>,
    slot_helper: Option<String>,
    opaque: usize,
    calls: usize,
    comparisons: std::collections::HashMap<Id, condition::Source>,
    repeated: std::collections::HashSet<Id>,
    outgoing: std::collections::HashSet<Id>,
    raw_q_words: std::collections::HashSet<Id>,
    raw_d_words: std::collections::HashSet<Id>,
    float_pairs: std::collections::HashSet<Id>,
    vector_defs: std::collections::HashSet<Id>,
    scalar_views: std::cell::OnceCell<std::collections::HashMap<Id, u8>>,
    product_words: std::cell::OnceCell<arithmetic::ProductWords>,
    mixed_fmoves: std::collections::HashMap<Id, u8>,
    bool_initializers: crate::structure::EdgeValues,
    bool_outputs: std::collections::HashSet<Id>,
    signed_stores: std::collections::HashSet<Id>,
    borrowed_returns: std::cell::OnceCell<std::collections::HashSet<Id>>,
    managed_bools: std::collections::HashSet<Id>,
    enum_results: std::collections::HashMap<Id, u8>,
    stack_words: std::collections::HashSet<Id>,
    raw_integers: std::collections::HashSet<Id>,
    snapshot_stores: std::collections::HashMap<u64, u64>,
    field_copies: std::collections::HashMap<(u64, usize), packed::FieldCopy>,
    last_record_store: Option<(u64, i32, i64)>,
    scaled_fields: std::collections::HashMap<(u64, usize), String>,
    wide_results: std::collections::HashSet<Id>,
    arithmetic_types: std::collections::HashMap<Id, u8>,
    bool_masks: std::collections::HashMap<Id, String>,
    live_in: Vec<bool>,
    projection: Option<(Reg, u8)>,
    argument_types: [Option<i32>; 8],
    byref: byref::Plan,
    flow_types: flow_types::Types,
    integer_moves: std::collections::HashMap<Id, u8>,
    stack: crate::stack::Plan,
    facts: crate::usage::Facts,
    analysis: crate::infer::Analysis,
    constants: crate::fold::Constants,
}
impl<'a> Writer<'a> {
    fn new(
        model: &'a Model<'a>,
        g: &'a Graph,
        id: usize,
        mut facts: crate::usage::Facts,
        mut analysis: crate::infer::Analysis,
    ) -> Self {
        // Argument refinement must precede the scalar use census. Share it
        // with MOVI, vector spills and other demands on the same SSA graph.
        let scalar_views = std::cell::OnceCell::new();
        analysis.track_static_values(g, model, id, &facts, |value, bits| {
            g.uses[value as usize] == 0
                || scalar_views
                    .get_or_init(|| scalar::scalar_views(g, model, id))
                    .get(&value)
                    == Some(&bits)
        });
        let mut values = values::Values::new(&g.uses);
        let mut aggregates = std::collections::HashMap::new();
        let mut parts = std::collections::HashMap::new();
        let mut live_in = vec![false; 66];
        let mut projection = None;
        let mut argument_types = [None; 8];
        // Explicit inputs and live phi edges are accounted for by the
        // final use counts. Most methods read very few entry registers.
        for r in 0..=MEM {
            if g.uses[r as usize] != 0 {
                values[r as usize] = format!("Native.Input(\"{}\")", name(r));
            }
        }
        for (r, label, t) in model.params(&model.md.methods[id]) {
            if let Some(slot) = argument_types.get_mut(r as usize) {
                *slot = Some(t);
            }
            if r == 1
                && let Some(pair) = &analysis.shared_pair
                && (!analysis.current_tails.is_empty() || !analysis.equality_tails.is_empty())
            {
                for (i, (ty, name)) in pair.iter().enumerate() {
                    argument_types[i + 1] = Some(*ty);
                    values[i + 1] = format!("{label}.{name}");
                    live_in[i + 1] = true;
                }
            } else if (V0..V0 + 8).contains(&r)
                && let Some((_, count)) = model.hfa(t)
            {
                let members = property::readable_lanes(model, t);
                for n in 0..count {
                    parts.insert(Id::from(r + n), (Id::from(r), n));
                    let slot = usize::from(r + n);
                    values[slot] = hfa_part(&label, n, members.as_deref());
                    live_in[slot] = true;
                }
                aggregates.insert(Id::from(r), (t, label));
            } else if r < 7 && label != "this" && model.pair_size(t).is_some() {
                for n in 0..2 {
                    parts.insert(Id::from(r + n), (Id::from(r), n));
                    values[(r + n) as usize] = pair::word(model, id, t, &label, n);
                    live_in[(r + n) as usize] = true;
                }
                aggregates.insert(Id::from(r), (t, label));
            } else if r < 64 {
                if r < 7
                    && label != "this"
                    && model.md.methods[id].parameters.len() == 1
                    && let Some(width) = crate::layout::input_width(model, t)
                {
                    projection = Some((r, width));
                }
                values[r as usize] = label;

                live_in[r as usize] = true
            }
        }
        // Only change the type of a predicate whose sole consumer is a
        // boolean return. Other consumers may need the integer 0 or 1.
        let mut bool_outputs = std::collections::HashSet::new();
        if model
            .info(model.md.methods[id].return_type as u32)
            .is_some_and(|t| t.kind == 2 && !t.by_ref)
        {
            for block in &g.blocks {
                if let Some(i) = block.ops.clone().next_back()
                    && let step = &g.steps[i]
                    && matches!(step.ins.flow, Flow::Return)
                    && let Some(v) = step.read(0)
                    && g.uses[v as usize] == 1
                {
                    bool_outputs.insert(v);
                }
            }
        }
        let (mut consumed, scheduled) = analysis.dispatch_plan(g, &facts);
        consumed.extend(&analysis.context_reads);
        consumed.extend(&analysis.open_reads);
        consumed.extend(analysis.shared_refs.values().map(|b| b.metadata));
        consumed.extend(analysis.shared_results.values().map(|b| b.metadata));
        consumed.extend(analysis.predicates.values().map(|b| b.metadata));
        let mut lookup = analysis.folded_lookups(g, model, &facts, &consumed);
        lookup
            .guards
            .extend(analysis.virtual_guards(g, model, &consumed));
        consumed.extend(lookup.retired.iter().copied());
        let cursors = cursors::plan(g, model, &analysis, &mut consumed);
        let mut decls = String::new();
        for b in &g.blocks {
            for p in &b.phis {
                if p.reg == MEM || lookup.retired.contains(&p.id) || cursors.contains_key(&p.id) {
                    continue;
                }
                let label = ident_of(p.reg, p.id);
                values[p.id as usize] = label;
            }
        }
        for join in analysis.virtual_joins.values() {
            for &v in &join.private {
                if v != join.target || join.methods[0] == join.methods[1] {
                    consumed.insert(v);
                    values[v as usize].clear();
                }
            }
        }
        for join in &analysis.delegate_joins {
            consumed.extend(join.private.iter().copied());
            values[join.target as usize].clear();
        }
        let stack = crate::stack::Plan::for_method(
            g,
            |target| {
                if model.helpers.contains_key(&target) || facts.init.contains(&target) {
                    return Some(0);
                }
                model.outgoing_stack(target)
            },
            Some((model, &analysis)),
            Some(&facts),
            Some(id),
        );
        consumed.extend(stack.boxed_loads.iter().copied());
        for &id in &stack.retired_links {
            values[id as usize].clear();
        }
        // SaveWord stores the low 32 bits after an explicit conversion.
        // The storage is unsigned. Consumers choose their own signedness.
        let words = stack.word_locals();
        for n in 0..stack.locals() {
            let ty = stack.typed.get(&n).map(|&ty| {
                model
                    .info(ty as u32)
                    .filter(|t| t.kind == 0x11 && !t.by_ref)
                    .and_then(|t| t.definition)
                    .and_then(|d| exact::public_type(model.typedef(d)))
                    .unwrap_or_else(|| model.ty(ty))
            });
            let ty = ty
                .as_deref()
                .or_else(|| stack.scalar_slots.get(&n).copied())
                .or_else(|| words.contains(&n).then_some("uint"))
                .unwrap_or("dynamic");
            let ty = ty.strip_prefix("ref ").unwrap_or(ty);
            let initial = if stack.box_fields.contains_key(&n) {
                " = default"
            } else {
                ""
            };
            let _ = writeln!(decls, "    {ty} __stack{n}{initial};");
        }
        // Three uses amortize the ref-return helper declaration.
        let slot_helper = if analysis.predicates.len()
            + analysis.field_getters.len()
            + 3 * analysis.aggregate_operators.len()
            + 2 * analysis.shared_results.len()
            >= 3
        {
            let sig = model.signature(id);
            let mut name = String::from("__slot");
            while sig.contains(&name) {
                name.push('_');
            }
            let _ = writeln!(
                decls,
                "    static unsafe ref __T {name}<__T>(nint __p) => ref global::System.Runtime.CompilerServices.Unsafe.AsRef<__T>((void*)__p);"
            );
            Some(name)
        } else {
            None
        };
        let shared_unbox = shared_unbox::Plan::prove(g, model, id, &mut decls).map(Box::new);
        let mut outgoing = std::collections::HashSet::new();
        let repeated = vector_uses(g, &stack, &mut outgoing, &mut consumed);
        let format_copy = format_copy::Plan::prove(g, model, &analysis, &facts).map(Box::new);
        let metadata = crate::semantic::Metadata::lower(g, model, &analysis, &stack);
        let mut w = Self {
            metadata,
            format_copy,
            records: Default::default(),
            model,
            g,
            id,
            at: 0,
            values,
            aggregates,
            parts,
            consumed,
            scheduled,
            lookup,
            cursors,
            atomic_types: Default::default(),
            nullable_reads: Default::default(),
            place_types: Default::default(),
            array_types: Default::default(),
            reference_types: Default::default(),
            selected_references: Default::default(),
            reference_joins: Default::default(),
            array_expansion: 4096,
            fixed_arrays: Default::default(),
            allocation: None,
            rectangular: None,
            constructed: Default::default(),
            constructor_steps: None,
            decls,
            opaque: 0,
            calls: 0,
            comparisons: Default::default(),
            repeated,
            outgoing,
            raw_q_words: Default::default(),
            raw_d_words: Default::default(),
            float_pairs: Default::default(),
            vector_defs: Default::default(),
            scalar_views,
            product_words: Default::default(),
            mixed_fmoves: Default::default(),
            bool_outputs,
            signed_stores: Default::default(),
            borrowed_returns: Default::default(),
            managed_bools: Default::default(),
            bool_initializers: Default::default(),
            slot_helper,
            shared_unbox,
            enum_results: Default::default(),
            stack_words: Default::default(),
            raw_integers: Default::default(),
            snapshot_stores: Default::default(),
            field_copies: Default::default(),
            last_record_store: None,
            scaled_fields: Default::default(),
            wide_results: Default::default(),
            arithmetic_types: Default::default(),
            bool_masks: Default::default(),
            live_in,
            projection,
            argument_types,
            byref: byref::Plan::default(),
            flow_types: flow_types::plan(g, model, id, &analysis, &facts),
            integer_moves: Default::default(),
            stack,
            constants: std::mem::take(&mut facts.literals),
            facts,
            analysis,
        };
        w.plan_records();
        w
    }
    fn render(
        mut self,
        fields: Option<&mut Initializers>,
        exception: Option<(&[u8], &mut crate::graph::exception::ExceptionGraph)>,
    ) -> Result<(String, usize, usize)> {
        if exception
            .as_ref()
            .is_none_or(|(_, eh)| eh.edges().is_empty())
            && self.copied_parent().is_some()
        {
            return Ok((
                format!("{} : base()\n{{\n}}\n", self.model.signature(self.id)),
                0,
                0,
            ));
        }
        if !self.facts.indexed_data.is_empty()
            && let Some(source) = self.guarded_word_table()
        {
            return Ok((source, 0, 0));
        }
        self.byref = byref::Plan::new(
            self.model,
            self.g,
            &self.analysis,
            &self.argument_types,
            exception
                .as_ref()
                .is_some_and(|(_, eh)| !eh.edges().is_empty()),
        );
        let mut codes: Vec<Code> = Vec::with_capacity(self.g.blocks.len());
        let guard = crate::guard::detect(self.g, self.model, &self.facts, &self.stack);
        let initializer = self.base_initializer(guard.as_ref());
        let base = initializer.as_ref().map(|(i, _)| *i);
        let mut initialized = false;
        let mut bytes = 0;
        let mut addresses = std::collections::HashMap::new();
        let barriers = self.static_barriers(&mut addresses);
        self.analysis.address_use_counts(
            self.g,
            self.model,
            &self.facts,
            guard.as_ref(),
            self.model.md.methods[self.id].declaring_type,
            &mut addresses,
        );
        let mut inline = if self.analysis.has_registered_static {
            inline_static::find(self.g, self.model, &self.facts, &self.consumed)
        } else {
            inline_static::Plan::default()
        };
        // A published string selected between metadata slots can be
        // scheduled between the class completion load and its test.
        if guard.is_some() {
            crate::guard::strings::resolve(self.g, &mut self.facts);
        }
        let mut class_init = crate::guard::class::initializers(
            self.g,
            self.model,
            &self.facts,
            &self.analysis,
            self.id,
            addresses,
            (
                &inline.removed,
                guard.is_some(),
                &self.metadata,
                &self.stack,
            ),
        );
        class_init.heads.extend(inline.heads);
        class_init.retired_phis.extend(inline.phis);
        self.consumed.extend(inline.metadata);
        self.consumed.extend(
            self.analysis
                .consumed_delegate(self.g, self.runtime_entry()),
        );
        let mut checked = self.analysis.project_casts(
            self.g,
            self.model,
            &self.facts,
            &self.stack,
            &mut self.lookup,
            self.id,
        );
        if exception
            .as_ref()
            .is_none_or(|(_, eh)| eh.edges().is_empty())
        {
            self.analysis.project_shared_tests(
                self.g,
                self.model,
                &self.facts,
                &mut self.lookup,
                self.id,
                &mut checked,
            );
        }
        self.atomic_types = self
            .analysis
            .atomic_types(self.g, self.model, self.id, &checked);
        let internal = crate::guard::interior(
            self.g,
            self.model,
            &self.facts,
            &self.stack,
            &self.lookup,
            &self.analysis,
            &class_init,
        );
        crate::guard::published_addresses(self.g, &self.facts, &internal, &mut self.consumed);
        let mut internal = internal.into_iter().peekable();
        for id in class_init.retired_phis {
            self.values[id as usize].clear();
        }
        self.consumed.extend(class_init.consumed);
        let mut arrays = self.value_arrays();
        self.array_types = std::mem::take(&mut arrays.types);
        for &id in &arrays.retired {
            self.values[id as usize].clear();
        }
        let aggregate_places = aggregate_places::Plan::build(&mut self);
        for &id in &aggregate_places.retired {
            self.values[id as usize].clear();
        }
        let mut add_return = None;
        let mut exact_nulls = crate::structure::EdgeValues::new();
        let places = self.plan_references(
            &mut exact_nulls,
            guard.is_some(),
            exception
                .as_ref()
                .is_some_and(|(_, eh)| !eh.edges().is_empty()),
        );
        let unboxes = unbox::checked::Plan::build(
            &mut self,
            exception
                .as_ref()
                .is_some_and(|(_, eh)| !eh.edges().is_empty()),
        );
        let mut discrete = std::collections::HashMap::new();
        for (index, b) in self.g.blocks.iter().enumerate() {
            self.allocation = None;
            let mut c = Code::default();
            if index == 0
                && (2..=10).contains(&self.g.steps.len())
                && let Some(transfer) = self.field_transfer()
            {
                codes.push(transfer);
                continue;
            }
            if index == 0
                && self.g.steps.len() == 2
                && let Some(exit) = self.forwarded_store()
            {
                c.external.push(exit);
                codes.push(c);
                continue;
            }
            if self.lookup.skip.get(index) == Some(&true)
                || (index > 0 && codes[index - 1].metadata_guard)
            {
                codes.push(c);
                continue;
            }
            if add_return == Some(index) {
                // Both terminal edges are now represented by one managed call.
                c.external.push((b.edges[0], "return;".into()));
                codes.push(c);
                add_return = None;
                continue;
            }
            self.discrete_joins(index, &mut discrete, &mut exact_nulls);
            let other = internal.next_if(|(i, _)| *i == index);
            let current = if index == 0 {
                guard.as_ref()
            } else {
                other.as_ref().map(|(_, g)| g)
            };
            let class_head = class_init.heads.contains(&index);
            c.reload_guard = class_head && class_init.expanded_arms.contains(&index);
            if let Some(&saved) = class_init.area_copies.get(&index) {
                c.area_copies = saved;
            }
            let scan = self.lookup.redirect.contains_key(&index);
            if !scan
                && !class_head
                && current.is_none()
                && b.ops.len() == 8
                && exception
                    .as_ref()
                    .is_none_or(|(_, eh)| eh.edges().is_empty())
                && let Some((fast, stmt)) = self.list_add(index)
            {
                add_return = Some(fast);
                c.body.push(stmt);
                codes.push(c);
                continue;
            }
            let array_test = self.array_test(b);
            let mut cleared_until = 0;
            for i in b.ops.clone() {
                if i < cleared_until {
                    continue;
                }
                if !inline.removed.is_empty() && inline.removed.contains(&self.g.steps[i].ins.pc) {
                    if let Some((out, reg, text)) = inline.calls.remove(&i) {
                        self.at = i;
                        self.assign(&self.g.steps[out], reg, text, true, &mut c);
                    }
                    if class_head && i + 1 == b.ops.end {
                        c.class_guard = true;
                    }
                    continue;
                }
                if !checked.is_empty()
                    && let Some(cast) = checked.get(&i)
                {
                    use crate::infer::CastDestination;
                    if matches!(cast.destination, CastDestination::HierarchySkip) {
                        cleared_until = b.ops.end;
                        continue;
                    }
                    let value = &self.values[cast.value as usize];
                    if let CastDestination::Merge(phi) = cast.destination {
                        let dst = &self.values[phi as usize];
                        let ty = self.model.source_type(cast.ty);
                        c.body.push(format!("{dst} = ({ty})(object)({value});"));
                        continue;
                    }
                    let d = self.model.typedef(
                        self.model
                            .info(cast.ty as u32)
                            .and_then(|t| t.definition)
                            .expect("validated cast class"),
                    );
                    let prefix = if d.namespace.is_empty() {
                        String::new()
                    } else {
                        format!("{}.", crate::model::namespace(&d.namespace))
                    };
                    let name = self
                        .model
                        .closed_type(cast.ty)
                        .unwrap_or_else(|| format!("global::{prefix}{}", bare(&d.name)));
                    if let CastDestination::Hierarchy { positive, selected } = cast.destination {
                        let not = if positive { "" } else { "not " };
                        c.condition = Some(if let Some(id) = selected {
                            let local = ident_of(0, id);
                            let _ = writeln!(self.decls, "    {name} {local};");
                            c.body
                                .push(format!("{local} = (object)({value}) as {name};"));
                            let test = if positive { "is not null" } else { "is null" };
                            self.values[id as usize] = local.clone();
                            format!("{local} {test}")
                        } else {
                            format!("(object)({value}) is {not}{name}")
                        });
                        cleared_until = b.ops.end;
                        continue;
                    }
                    if let CastDestination::As(id) | CastDestination::Is(id) = cast.destination {
                        let dst = &self.values[id as usize];
                        let op = if matches!(cast.destination, CastDestination::As(_)) {
                            "as"
                        } else {
                            "is"
                        };
                        c.body
                            .push(format!("{dst} = (object)({value}) {op} {name};"));
                        continue;
                    }
                    let expr = format!("({name})(object)({value})");
                    if matches!(cast.destination, CastDestination::Return) {
                        c.exit = Some(format!("return {expr};"));
                    } else {
                        c.body.push(format!("_ = {expr};"));
                    }
                    continue;
                }
                if scan && self.lookup.silent.contains(&i) {
                    continue;
                }
                if let Some(guard) = current {
                    if i == guard.load {
                        continue;
                    }
                    if i + 1 == b.ops.end {
                        c.metadata_guard = true;
                        let note = format!(
                            "// IL2CPP metadata initialization, slot count {}",
                            guard.count
                        );
                        c.shared_publication = guard.shared;
                        c.body.push(note);
                        continue;
                    }
                }
                if class_head {
                    if i + 1 == b.ops.end {
                        // A terminal CBZ skips a private return epilogue.
                        // Its verified helper lives on the taken edge.
                        c.metadata_guard = class_init.terminal == Some(index);
                        c.class_guard = !c.metadata_guard;
                        continue;
                    }
                    if class_init.loads.contains(&i) {
                        continue;
                    }
                }
                if let Some(sw) = &b.switch {
                    if i == sw.load {
                        c.switch = Some(self.get(&self.g.steps[i], sw.index));
                        if sw.residual {
                            self.dispatch_read(&self.g.steps[i], sw.index, &mut c);
                            continue;
                        }
                    }
                    if sw.residual && i + 1 == b.ops.end {
                        c.switch_default = Some(self.unresolved_jump(&self.g.steps[i], true));
                        continue;
                    }
                    if sw.skip(i) {
                        continue;
                    }
                }
                if self
                    .constructor_steps
                    .is_some_and(|steps| steps.contains(&i))
                {
                    continue;
                }
                self.at = i;
                if self.dimension(&self.g.steps[i], &mut c).is_some() {
                    continue;
                }
                if let Some(read) = self.stack.captures.get(&i) {
                    if let Some(&(k, array, index)) = read.as_ref() {
                        let ty = self.model.source_type(self.stack.typed[&k]);
                        let v = guarded(&self.values[array as usize]);
                        let element = if let Some((id, _)) =
                            self.analysis
                                .dimensions
                                .column(self.g.steps[i].ins.pc, array, index)
                        {
                            rectangular::first_row(id, index)
                        } else {
                            format!("(({ty}[])(object){v})[{index}]")
                        };
                        c.body.push(format!("__stack{k} = {element};"));
                    }
                    continue;
                }
                if unboxes.emit(&mut self, i, &mut c)
                    || places.emit(&mut self, i, &mut c)
                    || arrays.emit(&mut self, i, &mut c)
                    || aggregate_places.emit(&mut self, i, &mut c)
                {
                    continue;
                }
                let op = &self.g.steps[i];
                if op.ins.op == Op::Load
                    && !scan
                    && !class_head
                    && current.is_none()
                    && b.switch.is_none()
                    && self.exact_test(index, &mut c, &mut exact_nulls).is_some()
                {
                    cleared_until = i + 4;
                    continue;
                }
                if let Some(e) = &self.analysis.enumeration {
                    if e.hidden.contains(&i) {
                        continue;
                    }
                    if i == e.create {
                        let local = format!("__enumerator{}", e.current);
                        let _ = writeln!(
                            self.decls,
                            "    {}.Enumerator {local};",
                            self.model.ty(e.list)
                        );
                        c.body
                            .push(format!("{local} = {}.GetEnumerator();", self.get(op, 0)));
                        continue;
                    }
                    if e.receiver.contains(&i) {
                        self.values[op.written(0).unwrap() as usize] =
                            format!("__enumerator{}", e.current);
                        continue;
                    }
                    if i == e.read {
                        self.assign(
                            op,
                            (op.ins.word & 31) as Reg,
                            format!("__enumerator{}.Current", e.current),
                            true,
                            &mut c,
                        );
                        continue;
                    }
                }
                if base == Some(i)
                    && !scan
                    && !class_head
                    && c.body.is_empty()
                    && (guard.is_none()
                        || index == 2 && codes[0].metadata_guard && codes[0].body.len() == 1)
                {
                    initialized = true;
                    continue;
                }
                if !scan
                    && !class_head
                    && current.is_none()
                    && b.ops.end - i == 3
                    && !self.managed_bools.is_empty()
                    && let Some(condition) = self.boolean_test(&self.g.steps[i..b.ops.end])
                {
                    c.condition = Some(condition);
                    break;
                }
                if op.ins.word >> 24 == 0x8b
                    && op.ins.mnemonic == "add"
                    && self
                        .indexed_address(op, &self.g.steps[i + 1..b.ops.end])
                        .is_some()
                {
                    continue;
                }
                if matches!(op.ins.mnemonic.as_str(), "smaddl" | "umaddl" | "madd")
                    && self
                        .scaled_array(op, &self.g.steps[i + 1..b.ops.end])
                        .is_some()
                {
                    continue;
                }
                if op.ins.flow == Flow::Return
                    && let Some(ret) = self.joined_result(b, op)
                {
                    c.exit = Some(ret);
                    break;
                }
                if let Some(action) = self.stack.record.as_ref().and_then(|ops| ops.get(&i)) {
                    use crate::stack::RecordOp;
                    match action {
                        RecordOp::Closed { local, inputs } => {
                            let ty = self.model.ty(self.stack.typed[local]);
                            let args = inputs
                                .iter()
                                .enumerate()
                                .map(|(k, &(id, formal))| {
                                    let t = self.model.ty(formal);
                                    let r = if self.stack.scalar_input == Some(id) {
                                        V0
                                    } else {
                                        1 + k as Reg
                                    };
                                    let v = self.values[id as usize].as_str();
                                    if v.is_empty() {
                                        return format!("Native.Input(\"{}\")", name(r));
                                    }
                                    if t == "bool" {
                                        format!("global::System.Convert.ToBoolean({v})")
                                    } else {
                                        format!("unchecked(({t})({v}))")
                                    }
                                })
                                .collect::<Vec<_>>()
                                .join(", ");
                            c.body.push(format!("__stack{local} = new {ty}({args});"));
                        }
                        RecordOp::Construct { method, local } => {
                            let (method, local) = (*method, *local);
                            let ty = self.model.ty(self.stack.typed[&local]);
                            let (_, args) = self.arguments(op, method);
                            let inputs = args
                                .iter()
                                .zip(&self.model.md.methods[method].parameters)
                                .map(|(v, p)| {
                                    let t = self.model.ty(p.type_index);
                                    format!("unchecked(({t})({v}))")
                                })
                                .collect::<Vec<_>>()
                                .join(", ");
                            c.body.push(format!("__stack{local} = new {ty}({inputs});"));
                        }
                        RecordOp::Return(k) => {
                            c.exit = Some(format!("return __stack{k};"));
                            break;
                        }
                        RecordOp::Skip => (),
                        RecordOp::Statement(text) => c.body.push(text.clone()),
                        RecordOp::Read(expr) => self.assign(op, 0, expr.clone(), true, &mut c),
                    }
                    continue;
                }
                if op.ins.word & 0xffe0ffff == 0xaa0003e0
                    && !scan
                    && !class_head
                    && current.is_none()
                    && b.switch.is_none()
                    && exception
                        .as_ref()
                        .is_none_or(|(_, eh)| eh.edges().is_empty())
                    && let Some(stmt) = self.inline_wrapper(&self.g.steps[i..b.ops.end])
                {
                    c.body.push(stmt);
                    cleared_until = i + 5;
                    continue;
                }
                if op.ins.op == Op::Load
                    && !scan
                    && current.is_none()
                    && b.switch.is_none()
                    && exception
                        .as_ref()
                        .is_none_or(|(_, eh)| eh.edges().is_empty())
                    && let Some((n, stmt)) = self.inline_writer(&self.g.steps[i..b.ops.end])
                    && (!class_head
                        || (i + n < b.ops.end
                            && (i..i + n).all(|j| !class_init.loads.contains(&j))))
                {
                    c.body.push(stmt);
                    // A pure MOVZ in the region can also feed later stores.
                    self.at = i + 1;
                    self.step(&self.g.steps[i + 1], &mut c);
                    cleared_until = i + n;
                    continue;
                }
                if op.ins.op == Op::Store
                    && i + 1 < b.ops.end
                    && self.g.steps[i + 1].ins.op == Op::Store
                    && let Some((count, stmt)) = self.clear_record(&self.g.steps[i..b.ops.end])
                {
                    c.body.push(stmt);
                    cleared_until = i + count;
                    continue;
                }
                if op.ins.word & 0xffc0_001f == 0x2940_0002
                    && b.ops.end - i == 5
                    && !scan
                    && !class_head
                    && current.is_none()
                    && let Some(stmt) = self.list_clear(index, i)
                {
                    c.body.push(stmt);
                    break;
                }
                if op.ins.op == Op::Load
                    && i + 2 == b.ops.end
                    && b.edges.is_empty()
                    && exception
                        .as_ref()
                        .is_none_or(|(_, eh)| eh.edges().is_empty())
                    && let Some(exit) = self.field_return(op, &self.g.steps[i + 1])
                {
                    c.exit = Some(exit);
                    break;
                }
                if op.ins.op == Op::Load
                    && let Some(ret) = self.aggregate_return(b, i)
                {
                    c.exit = Some(ret);
                    break;
                }
                if op.ins.op == Op::Load
                    && i + 1 < b.ops.end
                    && self
                        .load_pair(op, &self.g.steps[i + 1..b.ops.end], &mut c)
                        .is_some()
                {
                    continue;
                }
                if let Some(array) = array_test
                    && i + 2 == b.ops.end
                {
                    self.test_element(op, array, &mut c);
                } else if let Some(ty) = class_init.defaults.get(&i) {
                    c.body.push(format!("System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor(typeof(global::System.{ty}).TypeHandle);"));
                } else if let Some(&(entry, _)) = class_init.guarded.get(&i) {
                    self.call(op, Some(entry), &mut c);
                } else if !matches!(op.ins.flow, Flow::Call(_))
                    || !(barriers.absorb(i, &mut c) || self.paired_barrier(b, i, &mut c))
                {
                    self.step(op, &mut c);
                }
                for &(r, id) in &op.outputs {
                    if r != MEM
                        && self.g.uses[id as usize] > 0
                        && self.values[id as usize].is_empty()
                    {
                        self.values[id as usize] =
                            format!("Native.After(0x{:X}UL, \"{}\")", op.ins.pc, name(r));
                    }
                }
            }
            for &edge in &b.edges {
                if !self.g.index.contains_key(&edge) {
                    let last = b.ops.end - 1;
                    let tail = if matches!(self.g.steps[last].ins.flow, Flow::Jump(_))
                        && ((initialized && base == Some(last))
                            || barriers.absorb(last, &mut c)
                            || self.paired_barrier(b, last, &mut c))
                    {
                        "return;".to_owned()
                    } else {
                        self.tail(&self.g.steps[last], edge)
                    };
                    c.external.push((edge, tail))
                }
            }
            bytes += c.body.iter().map(String::len).sum::<usize>();
            ensure!(
                bytes < 128 * 1024 * 1024,
                "output expression budget exceeded"
            );
            codes.push(c);
        }
        // A pair of phis may have become a single managed local. Emit
        // declarations once their surviving destinations are known.
        let (mut edge_values, boolean_phis) = self.boolean_returns();
        let selectors: std::collections::HashMap<_, _> = self
            .analysis
            .virtual_joins
            .values()
            .filter(|j| j.methods[0] != j.methods[1])
            .map(|j| (j.target, j.first))
            .collect();
        let mut phis = String::new();
        for p in self.g.blocks.iter().flat_map(|b| &b.phis) {
            let label = &self.values[p.id as usize];
            if p.reg == MEM
                || label.is_empty()
                || self.lookup.retired.contains(&p.id)
                || self.cursors.contains_key(&p.id)
            {
                continue;
            }
            if let Some(&first) = selectors.get(&p.id) {
                for &(pred, _) in &p.args {
                    if let Some(i) = pred {
                        let start = self.g.blocks[i].start;
                        edge_values.insert((start, p.id), (start == first).to_string());
                    }
                }
                let _ = writeln!(phis, "    bool {label};");
                continue;
            }
            let ty = discrete
                .get(&p.id)
                .or_else(|| self.array_types.get(&p.id))
                .or_else(|| self.place_types.get(&p.id))
                .or_else(|| self.atomic_types.get(&p.id))
                .or_else(|| self.reference_joins.get(&p.id))
                .map(String::as_str)
                .or_else(|| {
                    (boolean_phis.contains(&p.id) || self.managed_bools.contains(&p.id))
                        .then_some("bool")
                })
                .or_else(|| self.flow_types.name(p.id))
                .unwrap_or("dynamic");
            let _ = write!(phis, "    {ty} {label}");
            if p.args.iter().any(|(pred, _)| pred.is_none()) {
                let _ = write!(phis, " = {}", self.values[p.reg as usize]);
            }
            phis.push_str(";\n");
        }
        self.signed_copies(&mut edge_values);
        edge_values.extend(exact_nulls);
        edge_values.extend(std::mem::take(&mut self.bool_initializers));
        self.borrowed_nulls(&mut edge_values);
        self.enumeration_nulls(&mut edge_values);
        self.receiver_nulls(&mut edge_values);
        for join in &self.analysis.delegate_joins {
            for &(pc, phi, ref operand) in &join.edges {
                use crate::infer::DelegateOperand;
                let text = match *operand {
                    DelegateOperand::Value(value) => self.values[value as usize].clone(),
                    DelegateOperand::Bool(flag) => flag.to_string(),
                };
                edge_values.insert((pc, phi), text);
            }
        }
        self.array_interval(&mut codes);
        if let Some((_, eh)) = exception.as_ref() {
            exits::authorize(self.g, eh, &self.model.helpers, &mut codes);
        }
        if let Some(fields) = fields
            && !initialized
            && phis.is_empty()
            && let Some(plan) = self.pre_base_initializers(&codes)
        {
            let source = format!("{} : base()\n{{\n}}\n", self.model.signature(self.id));
            *fields = plan;
            return Ok((source, self.opaque, self.calls));
        }
        let mut body = None;
        if let Some((bytes, eh)) = exception
            && !eh.edges().is_empty()
        {
            use crate::graph::exception::{ExceptionGraph, Handler};
            let handler = if let Some(result) =
                catch::recover(self.model, self.id, self.g, bytes, eh)
                    .or_else(|| self.published_catch(bytes, eh, &codes))
            {
                let plain = projected(
                    self.g,
                    std::mem::take(&mut codes),
                    &self.values,
                    &self.lookup,
                    &edge_values,
                );
                body = Some(catch::wrap(&plain, &result));
                Some(Handler::Catch)
            } else if let Some(text) = self.completion_catch(bytes, eh, &codes, &edge_values) {
                body = Some(text);
                Some(Handler::Catch)
            } else if self.terminal_catch(bytes, eh, &mut codes).is_some()
                || self.local_catch(bytes, eh, &mut codes).is_some()
                || self.fallback_catch(bytes, eh, &mut codes).is_some()
            {
                Some(Handler::Catch)
            } else {
                body = self.finally_body(bytes, eh, &codes, &edge_values);
                body.as_ref().map(|_| Handler::Finally)
            };
            if let ExceptionGraph::Decoded { handler: state, .. } = eh {
                *state = handler;
            }
        }
        let body = body.unwrap_or_else(|| self.bounded_body(codes, &edge_values));
        let source = format!(
            "{}{}\n{{\n{phis}{}{}\n}}\n",
            self.model.signature(self.id),
            initializer
                .as_ref()
                .filter(|_| initialized)
                .map_or("", |(_, suffix)| suffix.as_str()),
            self.decls,
            body.trim_end()
        );
        // Explicit native inputs and effects are not evidence of exact C# recovery.
        let unresolved = native_refs::inputs(&source);
        let source = self.name_locals(source, &phis);
        Ok((source, self.opaque + unresolved, self.calls))
    }
    fn get(&self, s: &Step, r: Reg) -> String {
        s.read(r)
            .map(|id| self.values[id as usize].clone())
            .filter(|v| !v.is_empty())
            .unwrap_or_else(|| format!("Native.Input(\"{}\")", name(r)))
    }
    fn arg(&self, s: &Step, n: usize) -> String {
        let Some(a) = s.ins.operands.get(n) else {
            return "Native.Missing()".into();
        };
        if a == "xzr" || a == "wzr" {
            return "0".into();
        }
        if let Some(r) = reg(a) {
            if !self.mixed_fmoves.is_empty()
                && a.starts_with(['s', 'd'])
                && let Some(value) = self.moved_view(s, r, if a.starts_with('s') { 32 } else { 64 })
            {
                return value;
            }
            // A scalar FP consumer observes just the requested bits. In
            // particular MOVI Dn,#0 is a common source of an FCSEL input.
            if a.starts_with(['s', 'd'])
                && (scalar::float_inputs(&s.ins.mnemonic)
                    || s.ins.mnemonic.starts_with("frint")
                    || s.ins.mnemonic.starts_with("fcvt"))
                && let Some(id) = s.read(r)
                && let Some(v) = self
                    .constants
                    .scalar_float(id, if a.starts_with('s') { 32 } else { 64 })
            {
                return v;
            }
            if a.starts_with('w')
                && self.projection.is_some()
                && let Some(member) = self.integer_input(s, r, false)
            {
                return member;
            }
            if a.starts_with('w')
                && !self.parts.is_empty()
                && let Some(&(group, n)) = s.read(r).and_then(|id| self.parts.get(&id))
                && let Some((ty, value)) = self.aggregates.get(&group)
                && self.model.pair_size(*ty).is_some()
                && let Some(bits) =
                    pair::slice(self.model, self.id, *ty, value, 16 + 8 * i64::from(n), 4)
            {
                return format!("unchecked((int)({bits}))");
            }
            let v = self.get(s, r);
            if a.starts_with('x')
                && !self.arithmetic_types.is_empty()
                && s.read(r)
                    .and_then(|id| self.arithmetic_types.get(&id))
                    .is_some_and(|k| *k <= 9)
            {
                return format!("unchecked((long)(uint)({v}))");
            }
            if a.starts_with('w')
                && !self.wide_results.is_empty()
                && s.read(r).is_some_and(|id| self.wide_results.contains(&id))
            {
                return format!("unchecked((int)({v}))");
            }
            if !self.float_pairs.is_empty()
                && s.read(r).is_some_and(|id| self.float_pairs.contains(&id))
            {
                if a.starts_with('s') || a.ends_with(".s[0]") {
                    return format!("{v}.X");
                }
                if a.ends_with(".s[1]") {
                    return format!("{v}.Y");
                }
            }
            if a.starts_with(['s', 'd', 'h', 'b'])
                && s.read(r).is_some_and(|id| {
                    self.vector_defs.contains(&id)
                        || (a.starts_with('s') && self.raw_d_words.contains(&id))
                })
            {
                if (scalar::float_inputs(&s.ins.mnemonic)
                    || s.ins.mnemonic.starts_with("fcvt")
                    || s.ins.mnemonic.starts_with("frint"))
                    && let Some(value) = self.raw_lane(s, r, &a[..1], 0)
                {
                    return value;
                }
                if s.read(r).is_some_and(|id| self.vector_defs.contains(&id)) {
                    return format!("Native.Lane_{}({v}, 0)", &a[..1]);
                }
            }
            if let Some((layout, lane)) = a.split_once('[')
                && let Some((_, element)) = layout.split_once('.')
            {
                if let Some(index) = lane.strip_suffix(']').and_then(|v| v.parse().ok())
                    && let Some(value) = self.fp_element(s, r, element, index)
                {
                    return value;
                }
                return format!("Native.Lane_{element}({v}, {})", lane.trim_end_matches(']'));
            }
            v
        } else {
            literal(a)
        }
    }
    fn assign(&mut self, s: &Step, r: Reg, expr: String, effect: bool, c: &mut Code) {
        self.assign_value(s, r, expr, effect.then_some("dynamic"), c)
    }
    fn assign_value(
        &mut self,
        s: &Step,
        r: Reg,
        expr: String,
        snapshot: Option<&str>,
        c: &mut Code,
    ) {
        let effect = snapshot.is_some();
        let Some(id) = s.written(r) else {
            if effect {
                c.body.push(format!("_ = {expr};"))
            }
            return;
        };
        if !effect && self.stack.silent(id) {
            return;
        }
        let i = id as usize;
        if self.consumed.contains(&id) {
            return;
        }
        // A closed scalar constructor can consume V0 even when its open
        // VAR signature counted only X1 (the hidden MethodInfo).
        if self.g.uses[i] == 0 && self.stack.scalar_input != Some(id) {
            if effect {
                c.body.push(format!("_ = {expr};"))
            }
            return;
        }
        // Materialize calls and memory reads at their original position. Never
        // duplicate long expression trees or move a potentially throwing read.
        // A single-use flags value is a fallback for conditions that cannot
        // use the original comparison. Materializing it eagerly produces a
        // dead Native.Flags call as soon as the operands become long.
        // A terminal ORR packing one word of a returned record can be
        // discarded by field reconstruction. Keep that pure, single-use
        // expression inline through a short epilogue, with a hard size cap.
        let packed_return = !effect
            && (129..=384).contains(&expr.len())
            && r < 2
            && self.g.uses[i] == 1
            && s.ins.mnemonic == "orr"
            && self.g.steps[self.at + 1..]
                .iter()
                .take(8)
                .find(|op| op.ins.flow != Flow::Next)
                .is_some_and(|op| op.ins.flow == Flow::Return && op.read(r) == Some(id))
            && self
                .model
                .pair_size(self.model.md.methods[self.id].return_type)
                .is_some();
        if effect
            || (!self.outgoing.is_empty()
                && self.outgoing.contains(&id)
                && !expr.contains("Native.")
                && self.constants.bits(id).is_none())
            || !packed_return
                && (r != crate::graph::SP || self.analysis.enumeration.is_none())
                && (r != FLAGS || self.g.uses[i] != 1)
                && (expr.len() > 128
                    || (expr.len() > 26 && (self.g.uses[i] > 1 || self.repeated.contains(&id))))
        {
            let symbol = ident_of(r, id);
            // Keep primitive snapshots unboxed until the actual helper call.
            if let Some(ty) = self.stack.boxed_types.get(&id) {
                let _ = write!(self.decls, "    {} ", self.model.ty(*ty));
            } else {
                let ty = self
                    .array_types
                    .get(&id)
                    .or_else(|| self.place_types.get(&id))
                    .map(String::as_str)
                    .or_else(|| self.atomic_types.get(&id).map(String::as_str))
                    .or_else(|| snapshot.filter(|&v| v != "dynamic"))
                    .or_else(|| self.reference_joins.get(&id).map(String::as_str))
                    .or(snapshot)
                    .or_else(|| self.flow_types.name(id))
                    .or_else(|| self.converted_local(s, r))
                    .unwrap_or("dynamic");
                let _ = write!(self.decls, "    {ty} ");
            }
            self.decls.push_str(&symbol);
            self.decls.push_str(";\n");
            let mut statement = String::with_capacity(symbol.len() + expr.len() + 4);
            statement.push_str(&symbol);
            statement.push_str(" = ");
            statement.push_str(&expr);
            statement.push(';');
            c.body.push(statement);
            self.values[i] = symbol;
        } else {
            self.values[i] = expr;
        }
    }
    fn moved_view(&self, s: &Step, r: Reg, width: u8) -> Option<String> {
        let id = s.read(r)?;
        if *self.mixed_fmoves.get(&id)? == width {
            return None;
        }
        self.constants.crossed_literal(id, width)
    }
    // AAPCS64 passes scalar arguments and each HFA element in the low
    // portion of its own SIMD register. A splat is not a scalar float.
    fn scalar_arg(&self, s: &Step, r: Reg, width: u8) -> String {
        if !self.mixed_fmoves.is_empty()
            && let Some(value) = self.moved_view(s, r, width)
        {
            return value;
        }
        // MOVI Dn clears a whole register but does not establish a
        // float vs double view. Once the parameter or HFA lane width
        // is known, a zero bit pattern is +0 at either width. Preserve
        // all other uses, even when the register also feeds a raw store.
        if matches!(
            s.ins.flow,
            Flow::Call(_) | Flow::CallIndirect | Flow::Jump(_) | Flow::JumpIndirect
        ) && s.read(r).is_some_and(|id| self.constants.is_zero(id))
        {
            return if width == 32 { "0.0F" } else { "0.0D" }.into();
        }
        if let Some(id) = s.read(r)
            && (self.vector_defs.contains(&id) || width == 32 && self.raw_d_words.contains(&id))
        {
            if let Some(value) = self.constants.scalar_float(id, width) {
                return value;
            }
            let lane = if width == 32 { "s" } else { "d" };
            if let Some(value) = self.raw_lane(s, r, lane, 0) {
                return value;
            }
            return format!("Native.Lane_{lane}({}, 0)", self.get(s, r));
        }
        self.get(s, r)
    }
    fn pack(&self, s: &Step, first: Reg, ty: i32) -> String {
        if first >= V0
            && let Some((width, count)) = self.model.hfa(ty)
        {
            // Reconstruct an aggregate only from the same input/result,
            // in order and with matching types. Spills and phis stop the proof.
            if let Some(value) = self.whole(s, first, count, ty) {
                return value.to_owned();
            }
            let parts = (0..count)
                .map(|n| self.scalar_arg(s, first + n, width))
                .collect::<Vec<_>>();
            if let Some(names) = property::writable_lanes(
                self.model,
                ty,
                parts
                    .iter()
                    .all(|v| !v.is_empty() && !v.contains("Native.")),
            ) {
                let scalar = if width == 32 { "float" } else { "double" };
                let fields = names
                    .iter()
                    .zip(&parts)
                    .map(|(name, value)| format!("{name} = ({scalar})({value})"))
                    .collect::<Vec<_>>()
                    .join(", ");
                return format!("new {} {{ {fields} }}", self.model.ty(ty));
            }
            return format!("Native.Hfa<{}>({})", self.model.ty(ty), parts.join(", "));
        }
        if first >= V0
            && let Some(info) = self.model.info(ty as u32)
            && !info.by_ref
            && matches!(info.kind, 0xc | 0xd)
        {
            return self.scalar_arg(s, first, if info.kind == 0xc { 32 } else { 64 });
        }
        if first < 8
            && self.projection.is_some()
            && let Some(member) = self.typed_input(s, first, ty)
        {
            return member;
        }
        if first < 7 && self.model.pair_size(ty).is_some() {
            return self.pack_pair(s, first, ty);
        }
        if first < 8
            && !self.parts.is_empty()
            && let Some(value) = self.direct_field(s, first, ty)
        {
            return value;
        }
        if first < 8
            && !self.bool_masks.is_empty()
            && self
                .model
                .info(ty as u32)
                .is_some_and(|t| !t.by_ref && t.kind == 2)
            && let Some(id) = s.read(first)
            && let Some(src) = self.bool_masks.get(&id)
        {
            return src.clone();
        }
        let value = self.get(s, first);
        if first < V0
            && let Some(from) = s.read(first).and_then(|id| self.entry_integer(id))
            && let Some(to) = self.model.info(ty as u32).filter(|t| !t.by_ref)
            && matches!((from, to.kind), (8, 9) | (9, 8) | (10, 11) | (11, 10))
        {
            return format!("unchecked(({})({value}))", self.model.ty(ty));
        }
        // An enum passed directly to an integral formal needs a C# cast
        // even when the ABI passes the same 32 bits unchanged.
        if first < 8
            && let Some(id) = s.read(first)
            && let Some(source) = self
                .argument_types
                .get(self.analysis.root(id) as usize)
                .copied()
                .flatten()
            && let Some(argument) = self.model.info(source as u32)
            && !argument.by_ref
            && argument.kind == 0x11
            && let Some(storage) = crate::infer::enum_storage(self.model, source)
            && let Some(backing) = self.model.info(storage as u32)
            && let Some(formal) = self.model.info(ty as u32).filter(|t| !t.by_ref)
            && let Some(cast) = typed_result::enum_word(backing.kind, formal.kind, &value)
        {
            return cast;
        }
        // A register containing a raw byte slice may be wider than the
        // managed return value or call parameter. Apply the ABI narrowing
        // at this use, without changing the value for other consumers.
        if first < V0
            && !self.raw_integers.is_empty()
            && s.read(first)
                .is_some_and(|v| self.raw_integers.contains(&v))
            && let Some(info) = self.model.info(ty as u32).filter(|v| !v.by_ref)
        {
            match info.kind {
                8..=11
                    if s.read(first).and_then(|v| self.arithmetic_types.get(&v))
                        == Some(&info.kind) =>
                {
                    return value;
                }
                10 | 11
                    if s.read(first)
                        .and_then(|v| self.arithmetic_types.get(&v))
                        .is_some_and(|k| *k <= 9) =>
                {
                    return format!("unchecked(({})(uint)({value}))", self.model.ty(ty));
                }
                2 => return format!("(unchecked((byte){value}) != 0)"),
                3..=11 => return format!("unchecked(({}){value})", self.model.ty(ty)),
                _ => {}
            }
        }
        // Conversion is local to the managed argument/return. Other uses
        // of the same register may still be addresses, flags or bit masks.
        if first < 8
            && let Some(word) = imm(&value)
            && let Some(t) = self.model.info(ty as u32).filter(|t| !t.by_ref)
            && let Some(name) = crate::named::integer(t.kind, word)
        {
            return name.to_owned();
        }
        // W registers are zero-extended physically. A signed formal
        // selects the low word, including during overload resolution.
        if first < 8
            && matches!(s.ins.flow, Flow::Call(_) | Flow::Jump(_))
            && value.starts_with("0x")
            && let Some(n) = imm(&value)
            && (0x8000_0000..=0xffff_ffff).contains(&n)
            && self
                .model
                .info(ty as u32)
                .is_some_and(|t| !t.by_ref && t.kind == 8)
        {
            return (n as i32).to_string();
        }
        // A zero-extending load can still feed a signed short through a
        // W register. Overload resolution cannot recover its managed type
        // from a dynamic argument. Narrow only at the bound call site.
        if first < 8
            && let Some(t) = self.model.info(ty as u32).filter(|t| !t.by_ref)
            && matches!(t.kind, 3..=7)
            && (s.ins.flow != Flow::Return || t.kind == 3 || self.joined_return(s, first))
            && s.read(first).and_then(|id| self.entry_integer(id)) != Some(t.kind)
            && let Some(cast) = scalar::narrow_argument(t.kind, &value)
        {
            return cast;
        }
        value
    }
    // A join stored as dynamic can mix a narrow argument and an
    // int-valued computation. The C# binder cannot narrow that int
    // implicitly when returning from the joined block.
    fn joined_return(&self, s: &Step, r: Reg) -> bool {
        let block = self.g.blocks.partition_point(|b| b.ops.end <= self.at);
        self.g
            .blocks
            .get(block)
            .is_some_and(|b| b.phis.iter().any(|p| p.reg == r && s.read(r) == Some(p.id)))
    }
    fn arguments(&mut self, s: &Step, id: usize) -> (String, Vec<String>) {
        let m = self
            .analysis
            .specialized
            .get(&s.ins.pc)
            .map_or(&self.model.md.methods[id], |v| &v.0);
        let mut args = Vec::with_capacity(m.parameters.len());
        let mut receiver = if m.flags & 16 == 0 {
            String::new()
        } else {
            self.analysis.static_owners.get(&s.ins.pc).map_or_else(
                || {
                    let d = self.model.typedef(m.declaring_type);
                    if d.namespace == "System"
                        && d.name == "String"
                        && self
                            .model
                            .info(d.byval_type as u32)
                            .is_some_and(|t| t.kind == 14 && !t.by_ref)
                    {
                        return "global::System.String".into();
                    }
                    exact::external_type(d).unwrap_or_else(|| bare(&d.name))
                },
                |&ty| self.model.ty(ty),
            )
        };
        let mut original = self.model.md.methods[id].parameters.iter();
        for (r, is_receiver, ty) in self.model.abi_inputs(m) {
            let cursor = if self.cursors.is_empty() {
                None
            } else {
                s.read(r)
                    .and_then(|v| self.cursors.get(&self.analysis.root(v)))
            };
            let val = if let Some(&(base, index)) = cursor {
                // A dynamic index or base would route a ref argument through
                // the runtime binder instead of addressing the array directly.
                let array = self.model.ty(self.analysis.ty(base).expect("typed cursor"));
                format!(
                    "(({array}){})[(long){}]",
                    guarded(&self.values[base as usize]),
                    self.values[index as usize]
                )
            } else if is_receiver {
                // A value type receiver is an address, not a W-register scalar.
                if matches!(self.projection, Some((_, 8))) {
                    self.typed_input(s, r, ty).unwrap_or_else(|| self.get(s, r))
                } else {
                    self.get(s, r)
                }
            } else if r == 1
                && let Some(flag) = self.analysis.embedded_args.get(&s.ins.pc)
            {
                flag.to_string()
            } else if let Some(&(slot, (input, source))) = self
                .analysis
                .buffered_delegates
                .get(&s.ins.pc)
                .and_then(|v| v.args.iter().find(|(slot, _)| slot.reg == r))
            {
                // Only duplicate a stable SSA temporary or literal. The
                // original store remains observable in the physical frame.
                let value = &self.values[source as usize];
                let ty = self.model.ty(ty);
                if *value == ident_of(input, source)
                    || !value.is_empty() && value.bytes().all(|c| c.is_ascii_digit())
                {
                    format!("unchecked(({ty})({value}))")
                } else {
                    format!("Native.StackRead{}<{ty}>({})", slot.bytes, slot.offset)
                }
            } else if let Some(slot) = self
                .analysis
                .indirect_values
                .get(&s.ins.pc)
                .filter(|a| a.reg == r)
            {
                format!(
                    "Native.StackRead{}<{}>({})",
                    slot.bytes,
                    self.model.ty(ty),
                    slot.offset
                )
            } else if let Some(v) = self.record_operand(s.ins.pc, r) {
                v
            } else if let Some(k) = self.stack.copied_args.get(&(s.ins.pc, r)) {
                format!("__stack{k}")
            } else if r < 64 {
                self.pack(s, r, ty)
            } else if let Some(frame) = self.analysis.stack_interfaces.get(&s.ins.pc) {
                let i = args.len() - 7;
                match frame.sources[i] {
                    None => "0".into(),
                    Some(id) => {
                        let value = &self.values[id as usize];
                        // The original store already evaluated this value.
                        // Never replay an expression with side effects.
                        let literal = value
                            .strip_prefix('"')
                            .and_then(|v| v.strip_suffix('"'))
                            .is_some_and(|v| !v.contains('"'));
                        if literal
                            || value.starts_with("__x")
                                && value
                                    .bytes()
                                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                        {
                            value.clone()
                        } else {
                            format!(
                                "Native.StackRead8<{}>({})",
                                self.model.ty(ty),
                                frame.sp + 8 * i as i64
                            )
                        }
                    }
                }
            } else if let Some(text) = self.stack.arguments.get(&(s.ins.pc, args.len())) {
                text.clone()
            } else {
                self.opaque += 1;
                "Native.StackArg()".into()
            };
            if is_receiver {
                if let crate::stack::Action::Borrow(k) = self.stack.action(s.ins.pc, 0) {
                    receiver = format!("__stack{k}");
                    continue;
                }
                if let Some(&ty) = self.analysis.checked_receivers.get(&s.ins.pc)
                    && let Some(class) = self.model.info(ty as u32).and_then(|t| t.definition)
                {
                    let d = self.model.typedef(class);
                    let prefix = if d.namespace.is_empty() {
                        String::new()
                    } else {
                        format!("{}.", crate::model::namespace(&d.namespace))
                    };
                    receiver = format!("((global::{prefix}{}){})", bare(&d.name), guarded(&val));
                    continue;
                }
                if let Some(place) = self.primitive_receiver(s, id) {
                    receiver = place;
                    continue;
                }
                receiver = self
                    .analysis
                    .delegate_receivers
                    .get(&s.ins.pc)
                    .map_or_else(|| guarded(&val), |&id| guarded(&self.values[id as usize]));
                continue;
            }
            let parameter = original.next();
            if let Some(formal) = parameter.and_then(|p| self.model.info(p.type_index as u32))
                && formal.by_ref
                && let crate::stack::Action::Borrow(k) = self.stack.action(s.ins.pc, r as usize)
            {
                let mode = if formal.attributes & 3 == 2 {
                    "out"
                } else {
                    "ref"
                };
                args.push(format!("{mode} __stack{k}"));
                continue;
            }
            if let Some(formal) = parameter.and_then(|p| self.model.info(p.type_index as u32))
                && formal.by_ref
                && let Some(t) = self.model.info(ty as u32)
                && crate::layout::closed_element(self.model, t)
                && (t.by_ref
                    || (matches!(formal.kind, 0x13 | 0x1e)
                        && crate::infer::reference(self.model, t)))
            {
                let rendered = self.model.ty(ty);
                let element = rendered.strip_prefix("ref ").unwrap_or(&rendered);
                let mode = if formal.attributes & 3 == 2 {
                    "out"
                } else {
                    "ref"
                };
                let forwarded = s.read(r).and_then(|id| {
                    if cursor.is_some() {
                        return Some(&val);
                    }
                    let root = self.analysis.root(id) as usize;
                    let declared = (*self.argument_types.get(root)?)?;
                    let v = self.model.info(declared as u32)?;
                    (v.by_ref && v.kind == t.kind && v.data == t.data).then(|| &self.values[root])
                });
                // Preserve the original effective address. It may alias
                // a later stack read or another argument to this call.
                args.push(if let Some(name) = forwarded {
                    format!("{mode} {name}")
                } else if let Some((place, _)) = s
                    .read(r)
                    .and_then(|id| self.analysis.reference_access(self.model, id, t))
                    .and_then(|access| self.render_access(access, 0))
                {
                    format!("{mode} {place}")
                } else {
                    format!("{mode} Native.ByRef<{element}>({val})")
                });
                continue;
            }
            // Numeric zero is not a null reference to the dynamic binder.
            // A typed null also retains the overload selected by IL2CPP.
            if r < 8
                && val == "0"
                && parameter.is_some_and(|p| p.type_index == ty)
                && let Flow::Call(target) | Flow::Jump(target) = s.ins.flow
                && self.model.unique(target) == Some(id)
                && let Some(name) = scalar::null_argument(self.model, ty)
            {
                args.push(format!("({name})null"));
                continue;
            }
            // A zero word can be an absent optional value, not a
            // conversion from numeric zero. Reuse the ABI proof for
            // small closed records. Enum constants need their declared
            // type, including at dynamic call sites.
            let direct = r < 8
                && val
                    .as_bytes()
                    .first()
                    .is_some_and(|c| c.is_ascii_digit() || *c == b'-')
                && self.model.info(ty as u32).is_some_and(|t| {
                    !t.by_ref
                        && match t.kind {
                            2 | 0x11 => true,
                            0x15 => val == "0" && !crate::infer::reference(self.model, t),
                            _ => false,
                        }
                });
            if (direct || self.analysis.calls.contains_key(&s.ins.pc))
                && let Some(arg) = scalar::argument_literal(self.model, ty, &val)
            {
                args.push(arg);
                continue;
            }
            // Stack reloads preserve register bits but not a C# enum
            // identity. Restore it only at a verified parameter boundary.
            // Reuse the captured W value, including when the stack slot
            // is overwritten or another consumer interprets it as an int.
            if r < 8
                && !self.stack_words.is_empty()
                && parameter.is_some_and(|p| p.type_index == ty)
                && let Some(src) = s.read(r)
                && self.stack_words.contains(&self.analysis.root(src))
                && self.values[src as usize] == val
                && let Some(backing) = crate::infer::enum_storage(self.model, ty)
                && let Some(kind) = self.model.info(backing as u32)
                && let Some(name) = self.model.closed_type(ty)
                && let Some(cast) = typed_result::word_enum(kind.kind, &name, &val)
            {
                args.push(cast);
                continue;
            }
            args.push(val);
        }

        (receiver, args)
    }
    fn runtime_entry(&self) -> Option<usize> {
        (self.model.md.methods[self.id].impl_flags & 3 == 3).then_some(self.id)
    }

    fn invocation(&mut self, s: &Step, id: usize) -> String {
        let m = &self.model.md.methods[id];
        if let Some(&property) = self.analysis.static_accessors.get(&s.ins.pc) {
            let name = &self.model.md.properties[property].name;
            return format!("{}.{name}", self.model.ty(m.return_type));
        }
        let (mut receiver, args) = self.arguments(s, id);
        if let Some([target, code, method]) =
            self.analysis.entry_dispatch(s.ins.pc, self.runtime_entry())
        {
            // Keep the ABI field reads in native order. Arguments use the
            // managed signature so ref/out forwarding and FP lanes survive.
            let result = if self.model.return_mask(id) == 0 {
                String::new()
            } else {
                format!("<{}>", self.model.ty(m.return_type))
            };
            let value = |i: Id| self.values[i as usize].as_str();
            let mut inputs = vec![value(target), value(code)];
            inputs.extend(args.iter().map(String::as_str));
            inputs.push(value(method));
            return format!("Native.InvokeDelegate{result}({})", inputs.join(", "));
        }
        if let Some(op) = self.analysis.register_operators.get(&s.ins.pc)
            && let [left, right] = args.as_slice()
        {
            let ty = self.model.ty(m.return_type);
            return format!("(({ty})({left}) {op} ({ty})({right}))");
        }
        if m.name == "GetTypeFromHandle"
            && let [arg] = args.as_slice()
            && self.is_type_token(s, id, arg)
        {
            return arg.clone();
        }
        if s.ins.flow == Flow::JumpIndirect
            && self
                .analysis
                .equality_tails
                .iter()
                .any(|&(pc, _)| pc == s.ins.pc)
            && let [arg] = args.as_slice()
        {
            // Keep virtual Object.Equals(object) even if a dynamic receiver
            // also implements a more specific overload or equality operator.
            return format!("((object)({receiver})).Equals((object)({arg}))");
        }
        // A static conversion on a closed generic type has no receiver.
        // Bind its input statically so a byref-like result is never boxed
        // at a dynamic operator call site.
        if let Some(&owner) = self.analysis.static_owners.get(&s.ins.pc)
            && let Some((sig, _)) = self.analysis.specialized.get(&s.ins.pc)
            && sig.return_type == owner
            // Public, Static and SpecialName.
            && m.flags & 0x817 == 0x816
            && matches!(m.name.as_ref(), "op_Implicit" | "op_Explicit")
            && let [formal] = sig.parameters.as_slice()
            && let [arg] = args.as_slice()
            && self
                .model
                .info(formal.type_index as u32)
                .is_some_and(|t| t.kind == 0x1d && !t.by_ref)
        {
            return format!(
                "(({receiver})({})({arg}))",
                self.model.ty(formal.type_index)
            );
        }
        if let Some(expr) = self.event_call(s, id, &args) {
            return expr;
        }
        if let Some(expr) = self.accessor(s, id, &receiver, &args) {
            return expr;
        }
        if let Some(expr) = self.reference_bool(id, &args) {
            return expr;
        }
        if let Some(expr) = self.direct_operator(s, id, &args) {
            return expr;
        }
        if let Some(expr) = self.equality(id, &args) {
            return expr;
        }
        if self.unused_this(s, id) {
            receiver = "this".into();
        } else if let Some(ty) = self.elided_receiver(s, id) {
            if m.name == ".ctor" && !args.is_empty() {
                return format!("new {ty}({})", args.join(", "));
            }
            if s.read(0).and_then(|v| self.analysis.ty(v)).is_none() {
                receiver = format!("default({ty})");
            }
        }
        if m.name == ".ctor" {
            format!(
                "Native.Constructor({receiver}{})",
                args.iter().map(|a| format!(", {a}")).collect::<String>()
            )
        } else {
            let suffix = self
                .analysis
                .specialized
                .get(&s.ins.pc)
                .map_or("", |v| v.1.as_str());
            if receiver == "this"
                && args.is_empty()
                && suffix.is_empty()
                && let Flow::Call(addr) | Flow::Jump(addr) = s.ins.flow
                && s.read(0).is_some_and(|id| self.analysis.root(id) == 0)
                && self.model.direct_base(self.id, id, addr)
            {
                receiver = "base".into();
            }
            format!("{receiver}.{}{suffix}({})", ident(&m.name), args.join(", "))
        }
    }
    /// A new-expression represents exactly one allocation and one matching
    /// constructor. Never move it across an observable effect or block edge.
    fn construct(&mut self, s: &Step, id: usize, c: &mut Code) -> bool {
        let Some((allocated, ty, lines)) = self.allocation.take() else {
            return false;
        };
        let method = &self.model.md.methods[id];
        if lines == 0
            || !(lines..=lines + 1).contains(&c.body.len())
            || method.name != ".ctor"
            || method.flags & 16 != 0
            || s.read(0).map(|i| self.analysis.root(i)) != Some(allocated)
            || self.model.param_mask(method) & (bit(7) | bit(V0 + 7)) != 0
        {
            return false;
        }
        let Some(info) = self
            .model
            .info(ty as u32)
            .filter(|v| crate::infer::reference(self.model, *v))
        else {
            return false;
        };
        let forward =
            if info.definition == Some(method.declaring_type) || self.object_ctor(info, s, id) {
                constructors::Forward::Empty
            } else if let Some(f) = self.forwarding_constructor(s, allocated, ty, id) {
                f
            } else {
                return false;
            };
        let (receiver, mut args) = self.arguments(s, id);
        let dst = &self.values[allocated as usize];
        if receiver != *dst
            || args
                .iter()
                .any(|v| v.contains(dst) || v.contains("Native.StackArg("))
        {
            return false;
        }
        if c.body.len() != lines {
            let Some(literal) = self.literal_spill(s, id, allocated, ty, &c.body[lines]) else {
                return false;
            };
            if args != [literal] {
                return false;
            }
            c.body.swap(lines - 1, lines);
        } else if let constructors::Forward::Inline { argument, steps } = forward {
            self.constructor_steps = Some(steps);
            args.push(argument);
        } else if let constructors::Forward::Arguments(forwarded) = forward {
            args = forwarded;
        } else if args.len() == 2
            && let Some(group) = self.delegate_group(s, ty, method, &args)
        {
            args = vec![group];
        }
        self.constructed.insert(allocated);
        let last = c.body.len() - 1;
        let class = self.construction_name(ty);
        c.body[last] = format!("{dst} = new {class}({});", args.join(", "));
        true
    }
    fn math_operand(&self, s: &Step, fp: crate::helpers::libm::Math, r: Reg) -> Option<String> {
        let (ty, width, lane) = if fp.single {
            ("float", 32, "s")
        } else {
            ("double", 64, "d")
        };
        let id = s.read(r)?;
        let value = if let Some(k) = self.constants.scalar_float(id, width) {
            k
        } else if let Some(value) = self.raw_lane(s, r, lane, 0) {
            value
        } else if self.vector_defs.contains(&id) {
            format!("Native.Lane_{lane}({}, 0)", self.get(s, r))
        } else {
            self.get(s, r)
        };
        Some(format!("({ty})({value})"))
    }

    fn math_call(&self, s: &Step, h: crate::helpers::Helper) -> Option<String> {
        use crate::helpers::libm::Operation::*;
        let fp = h.math?;
        let ty = if fp.single { "float" } else { "double" };
        let arg = |r| self.math_operand(s, fp, r);
        let a = arg(V0)?;
        Some(match fp.op {
            Unary(name) => self.math_api().call(ty, name, &[&a]),
            Binary(name) => self.math_api().call(ty, name, &[&a, &arg(V0 + 1)?]),
            RoundAway => format!("{ty}.Round({a}, System.MidpointRounding.AwayFromZero)"),
            Scale => format!("{ty}.ScaleB({a}, unchecked((int)({})))", self.get(s, 0)),
            Remainder => format!("({a} % {})", arg(V0 + 1)?),
            // These calls also write through pointers. Keep every store
            // observable until its destination and aliasing are proven.
            Split => format!("Native.{}({a}, {})", h.name, self.get(s, 0)),
            SinCos => format!(
                "Native.{}({a}, {}, {})",
                h.name,
                self.get(s, 0),
                self.get(s, 1)
            ),
        })
    }

    fn helper(&self, s: &Step, addr: u64) -> Option<(String, bool, i32)> {
        let helper = self.model.helpers.get(&addr)?;
        if *helper == crate::helpers::RECTANGULAR
            && let Some((pc, t, creation)) = &self.rectangular
            && *pc == s.ins.pc
        {
            return Some((creation.clone(), true, *t));
        }
        if *helper == array_check::MISMATCH {
            return Some((
                "new global::System.ArrayTypeMismatchException()".into(),
                true,
                -1,
            ));
        }
        if let Some(label) = self.stack.boxed_arguments.get(&s.ins.pc) {
            let label = match label {
                crate::stack::BoxValue::Parameter(name) => name,
                crate::stack::BoxValue::Snapshot(id, _) => &self.values[*id as usize],
            };
            return Some((format!("(object){label}"), true, -1));
        }
        if helper.math.is_some() {
            return None;
        }
        let mut args = (0..helper.args).map(|r| self.get(s, r)).collect::<Vec<_>>();
        if *helper == crate::helpers::shared::WRITE {
            args[3] = format!("unchecked((uint)({}))", args[3]);
        }
        if let Some(expr) = self.runtime(s, *helper, &args) {
            return Some((expr, helper.returns, -1));
        }
        use crate::semantic::{ClassCall, ClassOp};
        // A reconstructed wrapper may have a different address from the
        // original call. Rebind it instead of using a stale PC entry.
        if let Some(call) = self
            .metadata
            .call(s, addr)
            .or_else(|| ClassCall::bind(self.model, &self.analysis, s, addr))
        {
            let t = call.ty;
            let ty = self.model.source_type(t);
            return Some(match call.op {
                ClassOp::IsInstance => (format!("({} as {ty})", args[0]), true, t),
                ClassOp::Initialize => {
                    let ty = self
                        .model
                        .info(t as u32)
                        .filter(|info| matches!(info.kind, 0x11 | 0x12))
                        .and_then(|info| self.model.md.types.get(info.definition? as usize))
                        .and_then(exact::external_type)
                        .unwrap_or(ty);
                    (
                        format!(
                            "System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor(typeof({ty}).TypeHandle)"
                        ),
                        false,
                        -1,
                    )
                }
                ClassOp::NewArray { narrow } => {
                    let length = if narrow {
                        format!("(uint)({})", args[1])
                    } else {
                        args[1].clone()
                    };
                    let (base, ranks) = arrays::allocation_parts(ty.strip_suffix("[]")?);
                    (format!("new {base}[{length}]{ranks}"), true, t)
                }
                // Allocation is distinct from running the managed constructor.
                ClassOp::Allocate => (format!("Native.Allocate<{ty}>()"), true, t),
            });
        }
        Some((
            format!("Native.{}({})", helper.name, args.join(", ")),
            helper.returns,
            -1,
        ))
    }
    fn unresolved_jump(&mut self, s: &Step, residual: bool) -> String {
        self.calls += 1;
        let target = self.arg(s, 0);
        let tail = if residual {
            format!("Native.Jump(unchecked({target}));")
        } else {
            format!("Native.Jump({target});")
        };
        if self.model.return_reg(self.id).is_some() {
            format!("return {tail}")
        } else {
            format!("{tail} return;")
        }
    }
    fn tail_result(&self, s: &Step, id: usize) -> bool {
        let callee = self
            .analysis
            .specialized
            .get(&s.ins.pc)
            .map_or(&self.model.md.methods[id], |s| &s.0);
        let actual = self.model.result_mask(callee);
        let caller = &self.model.md.methods[self.id];
        let expected = self.model.result_mask(caller);
        if actual == 3 || expected == 3 {
            return actual == expected
                && self
                    .model
                    .info(callee.return_type as u32)
                    .zip(self.model.info(caller.return_type as u32))
                    .is_some_and(|(a, b)| {
                        a.kind == b.kind && a.data == b.data && a.by_ref == b.by_ref
                    });
        }
        expected.trailing_zeros() == actual.trailing_zeros()
    }
    fn tail(&mut self, s: &Step, edge: u64) -> String {
        let ret = self.model.return_reg(self.id);
        if let Some(&h) = self.model.helpers.get(&edge)
            && let Some(fp) = h.math
            && let Some(result) = self
                .model
                .info(self.model.md.methods[self.id].return_type as u32)
            && !result.by_ref
            && result.kind
                == if !h.returns {
                    1
                } else if fp.single {
                    12
                } else {
                    13
                }
            && let Some(expr) = self.math_call(s, h)
        {
            return if h.returns {
                format!("return {expr};")
            } else {
                format!("{expr}; return;")
            };
        }
        if let Some(ex) = self.model.helpers.get(&edge).and_then(|h| h.exception()) {
            return format!("throw new System.{ex}();");
        }
        if let Flow::Jump(t) | Flow::Conditional(t) = s.ins.flow
            && t == edge
            && let Some(id) = self.model.unique(t)
            && (ret.is_none() || self.tail_result(s, id))
        {
            if self.model.md.methods[id].name == ".ctor" && self.empty_base(s, t, id) {
                return "return;".into();
            }
            let inv = self.invocation(s, id);
            return if ret.is_some() {
                format!("return {inv};")
            } else {
                format!("{inv}; return;")
            };
        }
        if matches!(s.ins.flow,Flow::Jump(t)|Flow::Conditional(t) if t==edge)
            && let Some((inv, result, _)) = self.helper(s, edge)
            && (ret.is_none() || (result && self.model.return_mask(self.id) != 3))
        {
            return if ret.is_some() {
                format!("return {inv};")
            } else {
                format!("{inv}; return;")
            };
        }
        self.opaque += 1;
        if ret.is_some() {
            format!("return Native.Tail(0x{edge:X}UL);")
        } else {
            format!("Native.Tail(0x{edge:X}UL); return;")
        }
    }
    // Use the same availability check at the metadata load and at BLR.
    // If the buffer is only known later, retain the earlier loads.
    fn invoker_buffer(&self, id: Id) -> Option<&str> {
        let p = self.values.get(id as usize)?.as_str();
        (!p.is_empty() && !p.starts_with("Native.After(")).then_some(p)
    }
    fn call(&mut self, s: &Step, addr: Option<u64>, c: &mut Code) {
        if self.shared_unbox.is_some() && self.shared_value(s, c).is_some() {
            return;
        }
        if addr.and_then(|a| self.model.helpers.get(&a)) == Some(&crate::helpers::memory::UNBOX)
            && self.unbox_nullable(s, c).is_some()
        {
            return;
        }
        let ptr = |r, ty: &str| {
            let address = self.get(s, r);
            match &self.slot_helper {
                Some(name) => format!("{name}<{ty}>((nint)({address}))"),
                None => format!(
                    "global::System.Runtime.CompilerServices.Unsafe.AsRef<{ty}>((void*)(nint)({address}))"
                ),
            }
        };
        if let Some(&(ty, op)) = self.analysis.aggregate_operators.get(&s.ins.pc) {
            let name = self.model.ty(ty);
            let (a, b, out) = (ptr(0, &name), ptr(1, &name), ptr(8, &name));
            c.body.push(format!("{out} = {a} {op} {b};"));
            return;
        }
        if let Some((ty, prop)) = self.analysis.field_getters.get(&s.ins.pc) {
            let prop = &self.model.md.properties[*prop].name;
            let receiver = ptr(0, ty);
            let before = c.body.len();
            self.assign(s, 0, format!("(int){receiver}.{prop}"), true, c);
            if self.slot_helper.is_none()
                && let Some(statement) = c.body.get_mut(before)
            {
                *statement = format!("unsafe {{ {statement} }}");
            }
            return;
        }
        if let Some(binding) = self.analysis.predicates.get(&s.ins.pc) {
            let prop = &self.model.md.properties[binding.property].name;
            let receiver = ptr(0, &binding.owner);
            if let Some(out) = s.written(0) {
                self.managed_bools.insert(out);
            }
            let before = c.body.len();
            self.assign(s, 0, format!("{receiver}.{prop}"), true, c);
            if self.slot_helper.is_none()
                && let Some(statement) = c.body.get_mut(before)
            {
                *statement = format!("unsafe {{ {statement} }}");
            }
            return;
        }
        if let Some(binding) = self.analysis.shared_results.get(&s.ins.pc) {
            let method = ident(&self.model.md.methods[binding.method].name);
            let receiver = ptr(0, &binding.owner);
            let result = ptr(1, &binding.result);
            // Keep the receiver an lvalue. A throwing invocation must
            // leave the destination alone and preserve receiver mutations.
            let call = format!("{result} = {receiver}.{method}();");
            c.body.push(if self.slot_helper.is_some() {
                call
            } else {
                format!("unsafe {{ {call} }}")
            });
            return;
        }
        if let Some(binding) = self.analysis.shared_refs.get(&s.ins.pc) {
            let mid = self.analysis.calls[&s.ins.pc];
            let method = ident(&self.model.md.methods[mid].name);
            let field = ident(&self.model.md.fields[binding.field].name);
            let [first, last] = binding.types.map(|t| self.model.ty(t));
            let pointer = self.get(s, 1);
            c.body.push(format!("this.{field}.{method}<{first}, {last}>(ref Native.ByRef<{first}>((nint)({pointer})), ref this);"));
            return;
        }
        if addr.is_none()
            && let Some(binding) = self.analysis.invokers.get(&s.ins.pc)
            && let Some(pointer) = self.invoker_buffer(binding.buffer)
        {
            let method = ident(&self.model.md.methods[binding.method].name);
            let ty = &binding.ty;
            c.body.push(open::transfer(
                &format!("this.{method}<{ty}>"),
                ty,
                pointer,
                binding.reference_read.is_none(),
            ));
            return;
        }
        if !self.model.keep_fallthrough
            && let Some(h) = addr.and_then(|a| self.model.helpers.get(&a))
            && h.noreturn()
        {
            c.exit = Some(if let Some(ex) = h.exception() {
                format!("throw new System.{ex}();")
            } else if matches!(
                h.name,
                "il2cpp_raise_exception"
                    | "il2cpp_codegen_raise_exception"
                    | "il2cpp_codegen_raise_exception_reset_trace"
            ) {
                format!("throw {};", self.get(s, 0))
            } else {
                let args = (0..h.args)
                    .map(|r| self.get(s, r))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("Native.{}({args}); // does not return", h.name)
            });
            return;
        }
        if let Some(fp) = addr.and_then(|a| self.model.helpers.get(&a)?.math)
            && self.stack.action(s.ins.pc, 0) == crate::stack::Action::MathCall
            && let Some(arg) = self.math_operand(s, fp, V0)
        {
            let ty = if fp.single { "float" } else { "double" };
            let pc = s.ins.pc;
            // Evaluate the argument once at the original call. Keep the
            // register return distinct from any pointer outputs.
            if fp.op == crate::helpers::libm::Operation::Split {
                let _ = writeln!(self.decls, "    {ty} __arg_{pc:X};");
                c.body.push(format!("__arg_{pc:X} = {arg};"));
                let _ = writeln!(self.decls, "    {ty} __whole_{pc:X};");
                let (whole, expr) = self.math_api().split(ty, pc);
                c.body.push(format!("__whole_{pc:X} = {whole};"));
                self.assign(s, V0, expr, true, c);
            } else {
                let _ = writeln!(self.decls, "    {ty} __sin_{pc:X}, __cos_{pc:X};");
                c.body.push(format!(
                    "(__sin_{pc:X}, __cos_{pc:X}) = {ty}.SinCos({arg});"
                ));
            }
            return;
        }
        if let Some(&h) = addr.and_then(|a| self.model.helpers.get(&a))
            && let Some(inv) = self.math_call(s, h)
        {
            if h.returns {
                let ty = if h.math.is_some_and(|fp| fp.single) {
                    "float"
                } else {
                    "double"
                };
                self.assign_value(s, V0, inv, Some(ty), c);
            } else {
                c.body.push(format!("{inv};"));
            }
            return;
        }
        if addr
            .and_then(|a| self.model.helpers.get(&a))
            .is_some_and(|h| h.name == "il2cpp_codegen_initialize_runtime_metadata_inline")
        {
            if let Some(text) = self.constructor_literal(s, c) {
                self.assign(s, 0, text, false, c);
                // Count only the fixed wrapper around an existing literal.
                // A raw address can cost less than the resolved text.
                if s.read(0).is_some_and(|slot| {
                    self.values[slot as usize].starts_with("Native.MetadataSlot(")
                }) {
                    let saved = "Native.il2cpp_codegen_initialize_runtime_metadata_inline(Native.MetadataSlot())";
                    c.folded_bytes = c.folded_bytes.saturating_add(saved.len() as u16);
                }
                return;
            }
            if let Some(role) = self.metadata_role(s) {
                c.body.push(format!(
                    "// IL2CPP metadata initialization, slot count 1 ({role})"
                ));
                return;
            }
        }
        if let Some(pc) = addr
            && self.reflection_type(s, pc).is_some()
        {
            let name = self.get(s, 0);
            self.assign_value(
                s,
                0,
                format!("global::System.Type.GetType((string)({name}))"),
                Some("global::System.Type"),
                c,
            );
            return;
        }
        if let Some((inv, ret, ty)) = addr.and_then(|a| self.helper(s, a)) {
            if ret {
                if addr.and_then(|pc| self.model.helpers.get(&pc)) == Some(&array_check::MISMATCH)
                    && let Some(out) = self.private_exception()
                {
                    self.values[out as usize] = inv;
                    return;
                }
                // A proven value_box creates an object at this call. Keep its
                // static result type for overload resolution, even for a null
                // consumer or a primitive whose conversions would otherwise bind.
                if self.stack.boxed_arguments.contains_key(&s.ins.pc) {
                    self.assign_value(s, 0, inv, Some("object"), c);
                    return;
                }
                if let Some(call) = addr.and_then(|pc| self.metadata.call(s, pc))
                    && matches!(call.op, crate::semantic::ClassOp::NewArray { .. })
                    && ty == call.ty
                    && self
                        .model
                        .info(ty as u32)
                        .and_then(|t| self.model.native.type_at(t.data))
                        .is_some_and(|t| !t.by_ref && t.kind == 0x1c)
                {
                    self.assign_value(s, 0, inv, Some("object[]"), c);
                    return;
                }
                let delegate = if ty >= 0
                    && addr
                        .and_then(|pc| self.model.helpers.get(&pc))
                        .is_some_and(|h| h.name == "il2cpp_object_new")
                {
                    crate::infer::delegate_declaration(self.model, ty)
                        .and_then(|_| self.model.closed_type(ty))
                } else {
                    None
                };
                let reference = delegate.or_else(|| {
                    (ty >= 0)
                        .then(|| self.reference_snapshot(s, 0, ty))
                        .flatten()
                });
                self.assign_value(
                    s,
                    0,
                    inv,
                    Some(reference.as_deref().unwrap_or("dynamic")),
                    c,
                );
                if ty >= 0
                    && addr
                        .and_then(|a| self.model.helpers.get(&a))
                        .is_some_and(|h| h.name == "il2cpp_object_new")
                    && let Some(id) = s.written(0)
                    && self.g.uses[id as usize] > 0
                {
                    self.allocation = Some((id, ty, c.body.len()));
                } else if ty >= 0
                    && let Some(h) = addr.and_then(|pc| self.model.helpers.get(&pc))
                    && h.args == 2
                    && matches!(
                        h.name,
                        "il2cpp_array_new_specific" | "il2cpp_codegen_array_new_specific_u32"
                    )
                    && self
                        .model
                        .info(ty as u32)
                        .is_some_and(|info| !info.by_ref && info.kind == 0x1d)
                    && let Some(id) = s.written(0)
                    && !self.values[id as usize].is_empty()
                    && let Some(n) = s.read(1).and_then(|v| self.constants.bits(v))
                    && n <= i32::MAX as u128
                {
                    self.fixed_arrays.insert(id, n as u32);
                }
            } else {
                c.body.push(format!("{inv};"))
            }
            return;
        }
        if let Some(a) = addr
            && self.facts.init.contains(&a)
            && let Some(label) = s.read(0).and_then(|id| self.facts.slots.get(&id))
        {
            self.assign(
                s,
                0,
                format!("Native.InitializeMetadata(0x{a:X}UL, {label})"),
                true,
                c,
            );
            return;
        }
        if let Some(id) = addr
            .and_then(|a| self.model.unique(a))
            .or_else(|| self.analysis.calls.get(&s.ins.pc).copied())
        {
            let m = &self.model.md.methods[id];
            if m.name == "InitializeArray"
                && addr.is_some_and(|a| self.model.unique(a) == Some(id))
                && let Some(line) = self.array_initializer(s, id, c)
            {
                let last = c.body.len() - 1;
                c.body[last] = line;
                return;
            }
            if m.name == ".ctor" && addr.is_some_and(|a| self.empty_base(s, a, id)) {
                return;
            }
            if self.construct(s, id, c) {
                return;
            }
            let text = self.invocation(s, id);
            if let Some(&Some(index)) = self.analysis.forwarded_interfaces.get(&s.ins.pc) {
                let ty = self.model.ty(m.return_type);
                let name = self.model.ty(index);
                let expr = format!(
                    "unchecked(({name})global::System.Runtime.CompilerServices.Unsafe.BitCast<{ty}, ulong>(({ty})({text})))"
                );
                self.assign(s, 0, expr, true, c);
                return;
            }
            if let Some(write) = self.record_result(s.ins.pc, &text) {
                c.body.push(write);
                return;
            }
            if let Some(k) = self.stack.returned_copies.get(&s.ins.pc) {
                c.body.push(format!("__stack{k} = {text};"));
                return;
            }
            let m = self.analysis.specialized.get(&s.ins.pc).map_or(m, |v| &v.0);
            if let Some(slot) = self
                .analysis
                .indirect_values
                .get(&s.ins.pc)
                .filter(|a| a.reg == 8)
                .or_else(|| {
                    self.analysis
                        .buffered_delegates
                        .get(&s.ins.pc)
                        .map(|v| &v.result)
                })
            {
                c.body.push(format!(
                    "Native.StackWrite{}<{}>({}, {text});",
                    slot.bytes,
                    self.model.ty(m.return_type),
                    slot.offset
                ));
                return;
            }
            let mask = self.analysis.special_result(self.model, s.ins.pc, m);
            if mask == 3 {
                self.pair_result(s, m.return_type, text, c);
            } else if let Some((_, count)) = self.model.hfa(m.return_type) {
                if (0..count).any(|n| {
                    s.written(V0 + n)
                        .is_some_and(|v| self.g.uses[v as usize] != 0)
                }) {
                    let fields = self.model.hfa_members(m.return_type);
                    // A proven static getter has a concrete owner and a
                    // closed HFA result. Evaluate it once even with split uses.
                    let (local_type, result) = if let Some(group) = s.written(V0)
                        && self.analysis.static_accessors.contains_key(&s.ins.pc)
                    {
                        (
                            std::borrow::Cow::Owned(self.model.ty(m.return_type)),
                            format!("__prop{group}"),
                        )
                    } else {
                        let ty = s
                            .written(V0)
                            .and_then(|id| self.array_types.get(&id))
                            .map(|name| std::borrow::Cow::Borrowed(name.as_str()))
                            .or_else(|| {
                                typed_result::hfa_name(
                                    self.model,
                                    m.return_type,
                                    mask,
                                    fields.as_deref(),
                                )
                                .map(std::borrow::Cow::Owned)
                            })
                            .unwrap_or(std::borrow::Cow::Borrowed("dynamic"));
                        (ty, format!("__result_{:X}", s.ins.pc))
                    };
                    let _ = writeln!(self.decls, "    {local_type} {result};");
                    c.body.push(format!("{result} = {text};"));
                    if let Some(group) = s.written(V0) {
                        self.aggregates
                            .insert(group, (m.return_type, result.clone()));
                        for n in 0..count {
                            if let Some(id) = s.written(V0 + n) {
                                self.parts.insert(id, (group, n));
                            }
                        }
                    }
                    let by_property = fields.is_none();
                    let members = fields
                        .or_else(|| property::property_lanes(self.model, m.return_type, false));
                    for n in 0..count {
                        // Repeated evaluations of a getter through a dynamic
                        // receiver must share a scalar snapshot. In particular,
                        // preserve the value for stack-passed call arguments.
                        let snapshot = by_property
                            && members.is_some()
                            && s.written(V0 + n).is_some_and(|id| {
                                !self.stack.silent(id)
                                    && (self.g.uses[id as usize] > 1 || self.repeated.contains(&id))
                            });
                        self.assign(
                            s,
                            V0 + n,
                            hfa_part(&result, n, members.as_deref()),
                            snapshot,
                            c,
                        );
                    }
                } else {
                    c.body.push(format!("_ = {text};"));
                }
            } else if mask != 0 {
                let r = mask.trailing_zeros() as Reg;
                if r == 0
                    && let Some(id) = s.written(r)
                    && let Some(t) = self.model.info(m.return_type as u32).filter(|t| !t.by_ref)
                {
                    if t.kind == 2 {
                        self.managed_bools.insert(id);
                    } else if t.kind == 0x11
                        && self.g.uses[id as usize] != 0
                        && let Some(storage) = crate::infer::enum_storage(self.model, m.return_type)
                        && let Some(backing) = self.model.info(storage as u32)
                        && matches!(backing.kind, 8..=11)
                    {
                        self.enum_results.insert(id, backing.kind);
                    }
                }
                let known = self
                    .model
                    .info(m.return_type as u32)
                    .filter(|t| !t.by_ref && mask == bit(r))
                    .and_then(|t| {
                        self.local_type(s, r, t.kind, None).or_else(|| {
                            if t.kind == 2 {
                                self.accumulator_input(s)
                            } else {
                                None
                            }
                        })
                    });
                let reference = self.reference_snapshot(s, r, m.return_type);
                if reference.is_some()
                    && known.is_none()
                    && let Some(id) = s.written(r)
                    && !self.array_types.contains_key(&id)
                    && !self.stack.boxed_types.contains_key(&id)
                {
                    self.reference_types.insert(id, m.return_type);
                }
                self.assign_value(
                    s,
                    r,
                    text,
                    Some(known.or(reference.as_deref()).unwrap_or("dynamic")),
                    c,
                )
            } else {
                c.body.push(format!("{text};"))
            }
        } else {
            self.calls += 1;
            let dest = addr
                .map(|a| format!("0x{a:X}UL"))
                .unwrap_or_else(|| self.arg(s, 0));
            let mut args = vec![dest];
            for r in (0..8).chain(V0..V0 + 8) {
                if let Some(id) = s.read(r)
                    && (id > MEM as u32 || self.live_in[r as usize])
                {
                    let v = &self.values[id as usize];
                    if !v.is_empty() && !v.starts_with("Native.After(") {
                        args.push(v.clone())
                    }
                }
            }
            let form = if addr.is_some() {
                "Call"
            } else {
                "CallIndirect"
            };
            self.assign(s, 0, format!("Native.{form}({})", args.join(", ")), true, c)
        }
    }
    fn managed_access(&self, s: &Step, n: usize, bytes: i64) -> Option<(String, i32)> {
        if let Some(access) = self.analysis.access(self.model, s, n, bytes) {
            if s.ins.op == Op::Load
                && n == 0
                && let crate::infer::Access::Static(t, f) = access
                && let Some(property) = self
                    .model
                    .static_getters
                    .scalar(self.model, self.id, t, f, s)
            {
                return Some((
                    format!(
                        "{}.{}",
                        self.model.ty(t),
                        self.model.md.properties[property].name
                    ),
                    f.ty,
                ));
            }
            if s.ins.op == Op::Store
                && let crate::infer::Access::Nested(root, outer, leaf) = access
                && let Some(place) = self.nested_store(root, outer, leaf)
            {
                return Some(place);
            }
            if let crate::infer::Access::Member(root, f) = access
                && self.analysis.spilled_values.contains(&root)
            {
                let member = pair::spill_member(
                    self.model,
                    self.id,
                    self.analysis.ty(root)?,
                    &f,
                    s.ins.op == Op::Load,
                )?;
                let value = self.values.get(root as usize).filter(|v| !v.is_empty())?;
                return Some((format!("{}.{}", guarded(value), member), f.ty));
            }
            if s.ins.op == Op::Load
                && let crate::infer::Access::Member(root, f) = access
                && let Some(name) = self.list_count(root, f)
            {
                return Some((name, f.ty));
            }
            if s.ins.op == Op::Load
                && let crate::infer::Access::Member(root, f) = access
                && matches!(
                    s.ins.mnemonic.as_str(),
                    "ldr" | "ldrb" | "ldrh" | "ldrsb" | "ldrsh"
                )
                && let Some(name) = self.private_getter(root, f)
            {
                return Some((name, f.ty));
            }
            return self.render_access(access, bytes);
        }
        let m = self.model;
        let (owner, outer, leaf) = self.analysis.static_leaf(
            m,
            s,
            n,
            bytes,
            m.md.methods[self.id].declaring_type,
            &self.facts,
        )?;
        let d = m.md.types.get(owner as usize)?;
        let mut name = if d.declaring_type >= 0 {
            m.closed_type(d.byval_type)?
        } else {
            let mut name = String::from("global::");
            if !d.namespace.is_empty() {
                name.push_str(&crate::model::namespace(&d.namespace));
                name.push('.');
            }
            name.push_str(&ident(&d.name));
            name
        };
        write!(
            name,
            ".{}.{}",
            ident(&m.md.fields.get(outer)?.name),
            ident(&m.md.fields.get(leaf.number)?.name)
        )
        .ok()?;
        Some((name, leaf.ty))
    }
    fn render_access(&self, access: crate::infer::Access, bytes: i64) -> Option<(String, i32)> {
        self.render_place(access, bytes, false)
    }
    fn render_place(
        &self,
        access: crate::infer::Access,
        bytes: i64,
        reference: bool,
    ) -> Option<(String, i32)> {
        use crate::infer::Access;
        let value = |id: Id| {
            self.values
                .get(id as usize)
                .filter(|s| !s.is_empty())
                .map(|s| guarded(s))
        };
        let field = |index: usize| ident(&self.model.md.fields[index].name);
        Some(match access {
            Access::Selected {
                root,
                offset,
                first,
                second,
            } => {
                if reference {
                    return None;
                }
                // Test the captured SSA value, never re-evaluate flags or
                // eagerly read both fields. The load remains at this PC.
                let [yes, no] = self.selected_names(root, [first.number, second.number])?;
                let receiver = if root == 0 && self.model.md.methods[self.id].flags & 16 == 0 {
                    String::from("this")
                } else {
                    let ty = self.model.closed_type(self.analysis.ty(root)?)?;
                    format!("(({ty})(object)({}))", value(root)?)
                };
                let test = match self.offset_test(offset) {
                    Some(test) => test,
                    None => format!("{} == {}", value(offset)?, first.offset),
                };
                (
                    format!("({test} ? {receiver}.{yes} : {receiver}.{no})"),
                    first.ty,
                )
            }
            Access::VectorField(root, f) => {
                if reference {
                    return None;
                }
                (format!("{}.{}", value(root)?, field(f.number)), -1)
            }
            Access::Member(root, f) => (format!("{}.{}", value(root)?, field(f.number)), f.ty),
            Access::Nested(root, outer, f) => (
                format!("{}.{}.{}", value(root)?, field(outer), field(f.number)),
                f.ty,
            ),
            Access::Static(t, f) => (format!("{}.{}", self.model.ty(t), field(f.number)), f.ty),
            Access::Length(root) => (
                format!(
                    "{}.{}",
                    value(root)?,
                    if bytes == 8 { "LongLength" } else { "Length" }
                ),
                -1,
            ),
            Access::Index {
                base,
                subscript,
                extend,
                delta,
                element,
                member,
            } => {
                if let Some(member) = member {
                    let index = if let Some(arg) = subscript {
                        let cast = match extend {
                            Some(true) => "int",
                            Some(false) => "uint",
                            None => "long",
                        };
                        let expr = value(arg)?;
                        if delta == 0 {
                            format!("unchecked(({cast})({expr}))")
                        } else {
                            format!("unchecked((long)({cast})({expr}) + {delta})")
                        }
                    } else {
                        delta.to_string()
                    };
                    return Some((
                        format!("{}[{index}].{}", value(base)?, field(member)),
                        element?,
                    ));
                }
                let index = if let Some(arg) = subscript {
                    let expr = value(arg)?;
                    let expr = match extend {
                        Some(true) => format!("(int)({expr})"),
                        Some(false) => format!("(uint)({expr})"),
                        None => expr,
                    };
                    if delta < 0 {
                        format!("{expr} - {}", delta.unsigned_abs())
                    } else if delta != 0 {
                        format!("{expr} + {delta}")
                    } else {
                        expr
                    }
                } else {
                    delta.to_string()
                };
                // Use a statically typed covariant receiver so a dynamic
                // store cannot unbox and then rebox a reference. A managed
                // array local already carries an array at runtime.
                let mut array = value(base)?;
                if reference {
                    array = array_check::receiver(&array);
                }
                (format!("{array}[{index}]"), element.unwrap_or(-1))
            }
        })
    }
    // A raw write consumes register bits, not a typed float or a
    // managed aggregate. Keep each store at its original address and
    // width, and do not change the definition seen by other users.
    fn stored_value(&self, s: &Step, n: usize, bytes: i64) -> String {
        // This argv cell can carry an existing boxed reference. A dynamic
        // invocation of stur8 could unbox it and create a different box.
        if bytes == 8
            && n == 0
            && !self.analysis.invoker_arguments.is_empty()
            && let Some(id) = s
                .ins
                .operands
                .first()
                .and_then(|v| reg(v))
                .and_then(|r| s.read(r))
            && self
                .analysis
                .invoker_arguments
                .values()
                .any(|&(payload, _)| id == payload)
        {
            return format!("(object)({})", self.arg(s, n));
        }
        if let Some(source) = s.ins.operands.get(n)
            && source.starts_with(['q', 'd', 's'])
            && self.constants.stored_bits(s, n) == Some(0)
        {
            match (source.as_bytes()[0], bytes) {
                (b'q', 16) if self.model.split_q_words => return "(0UL, 0UL)".into(),
                (b'q', 16) => return "default(global::System.UInt128)".into(),
                (b'd', 8) => return "0UL".into(),
                (b's', 4) => return "0U".into(),
                _ => {}
            }
        }
        self.arg(s, n)
    }

    fn memory(&mut self, s: &Step, c: &mut Code) -> bool {
        let ins = &s.ins;
        let Some(mem) = &ins.memory else { return false };
        let Some(base) = reg(&mem.base) else {
            return false;
        };
        if ins.mnemonic == "ld1"
            && !mem.writeback
            && !mem.post_index
            && mem.index.is_none()
            && mem.offset == 0
            && let Some(list) = ins.operands.first().and_then(|v| v.strip_prefix('{'))
            && let Some((dst, index)) = list.split_once("}[")
            && let Some((r, kind, lane)) = vector_lane(dst, index)
            && let Some(id) = s.written(r)
            && s.read(r).is_some()
        {
            self.vector_defs.insert(id);
            self.assign(
                s,
                r,
                format!(
                    "Native.LoadLane_{kind}({}, {}, {lane})",
                    self.get(s, base),
                    self.get(s, r)
                ),
                true,
                c,
            );
            return true;
        }
        let load = ins.op == Op::Load;
        let Some((bytes, count)) = crate::stack::layout(ins) else {
            return false;
        };
        if !load && self.write_dimensions(s, c).is_some() {
            return true;
        }
        if self.byref.active() && self.scalar_reference(s, base, bytes, c).is_some() {
            return true;
        }
        if !load
            && !self.snapshot_stores.is_empty()
            && let Some(pc) = self.snapshot_stores.remove(&ins.pc)
        {
            let read = self.analysis.static_reads[&pc];
            let copy = read.transfer.expect("registered snapshot transfer");
            let dest = copy.destination(
                self.model,
                || self.get(s, base),
                |id| self.values[id as usize].clone(),
            );
            let local = format!("__static{}", read.group);
            let text = if let Some(second) = read.second {
                let x = ident(&self.model.md.fields[read.first.number].name);
                let y = ident(&self.model.md.fields[second.number].name);
                format!("({dest}.{x}, {dest}.{y}) = ({local}.{x}, {local}.{y});")
            } else {
                format!("{dest} = {local};")
            };
            c.body.push(text);
            return true;
        }
        if load
            && !self.analysis.static_reads.is_empty()
            && let Some(&read) = self.analysis.static_reads.get(&ins.pc)
        {
            let local = format!("__static{}", read.group);
            if read.pc == ins.pc {
                let d = self.model.typedef(read.owner);
                let mut ty = String::from("global::");
                if !d.namespace.is_empty() {
                    ty.push_str(&crate::model::namespace(&d.namespace));
                    ty.push('.');
                }
                ty.push_str(&ident(&d.name));
                self.aggregates
                    .insert(read.group, (d.byval_type, local.clone()));
                let _ = writeln!(self.decls, "    {ty} {local};");
                c.body.push(format!(
                    "{local} = {ty}.{};",
                    self.model.md.properties[read.property].name
                ));
            }
            if let Some(copy) = read.transfer {
                self.snapshot_stores.insert(copy.pc, ins.pc);
                return true;
            }
            for (i, f) in std::iter::once(read.first).chain(read.second).enumerate() {
                let text = format!("{local}.{}", self.model.md.fields[f.number].name);
                let r = reg(&ins.operands[i]).unwrap();
                let index = usize::from(read.lane) + i;
                if let Some(id) = s.written(r) {
                    self.parts.insert(id, (read.group, index as u8));
                }
                // Only the snapshot reads static storage. Its scalar
                // projections are pure and can use normal SSA forwarding.
                self.assign(s, r, text, false, c);
            }
            return true;
        }
        if load
            && !self.facts.indexed_data.is_empty()
            && mem.index.is_some()
            && let Some((r, value)) = self.two_way_scalar(s)
        {
            self.assign(s, r, value, true, c);
            return true;
        }
        if bytes == 16 && count == 1 && load && self.record_load(s, c).is_some() {
            return true;
        }
        if !load
            && count == 2
            && let Some(clear) = self.clear_pair(s, bytes)
        {
            c.body.push(clear);
            return true;
        }
        if !load && bytes == 8 && count == 2 && self.store_pair(s, c).is_some() {
            return true;
        }
        let baseval = self.get(s, base);
        for n in 0..count {
            let off = if mem.post_index { 0 } else { mem.offset } + bytes * n as i64;
            let target = ins.operands.get(n).and_then(|o| reg(o));
            if load
                && let Some(r) = target
                && let Some(id) = s.written(r)
            {
                if bytes == 16 && ins.operands[n].starts_with('q') {
                    self.vector_defs.insert(id);
                }
                // A proven dispatch still observes the receiver here.
                // Never move its null check across another argument read.
                if !self.lookup.guards.is_empty()
                    && self.lookup.guards.contains(&id)
                    && let Some(object) = s.read(base).map(|v| self.analysis.root(v))
                {
                    if self.analysis.checked_receiver(
                        self.g,
                        self.g.blocks.partition_point(|b| b.ops.end <= self.at),
                        object,
                    ) {
                        // Private header reads used to materialize a dynamic
                        // temporary. Count only the minimum declaration and
                        // assignment text, excluding receiver and indentation.
                        let saved = "dynamic __x0_0;\n__x0_0 = Native.ldr8();".len();
                        c.vector_savings = c.vector_savings.saturating_add(saved as u16);
                        continue;
                    }
                    if self
                        .analysis
                        .ty(object)
                        .and_then(|t| self.model.info(t as u32))
                        .is_some_and(|ty| crate::infer::reference(self.model, ty))
                    {
                        c.body.push(format!(
                            "if ({baseval} is null) throw new System.NullReferenceException();"
                        ));
                        continue;
                    }
                }
                // The real managed call/access is emitted at its use site.
                // No unresolved operation is attributed to these proven reads.
                if self.consumed.contains(&id)
                    || self
                        .analysis
                        .invoker_reads
                        .get(&id)
                        .is_some_and(|&v| self.invoker_buffer(v).is_some())
                {
                    if self.scheduled.contains(&id) {
                        // Charge only the fixed text of the elided pointer
                        // read, excluding its address, destination and scope.
                        c.folded_bytes = c.folded_bytes.saturating_add("Native.ldr8".len() as u16);
                    }
                    continue;
                }
                if bytes == 16
                    && let Some(value) = self.constants.vector_bits(id)
                {
                    self.assign(s, r, value, false, c);
                    continue;
                }
                if let Some(parameter) = self.stack.incoming.get(&id) {
                    self.assign(s, r, parameter.clone(), false, c);
                    continue;
                }
                if self.facts.selected_strings.contains(&id) {
                    // The selected value already names the published string.
                    self.assign(s, r, baseval.clone(), true, c);
                    continue;
                }
                if let Some(value) = self.facts.derefs.get(&id) {
                    // A private metadata read may feed a typed operation
                    // across intervening instructions. Preserve the raw value
                    // for any fallback that still needs the descriptor.
                    if self.g.uses[id as usize] == 1
                        && self.facts.class_slots.contains_key(&id)
                        && self.metadata.private_class(id)
                    {
                        self.values[id as usize] = value.clone();
                    } else {
                        self.assign(s, r, value.clone(), false, c);
                    }
                    continue;
                }
                if let Some(value) = self.facts.slots.get(&id) {
                    // Keep a private immutable slot address attached to its
                    // immediately following resolver. Long metadata names
                    // must not leave dead address temporaries after folding.
                    let slot = format!("Native.MetadataSlot({value})");
                    if self.g.uses[id as usize] == 1
                        && self.facts.fixed_slot_addresses.contains(&id)
                        && let Some(next) = self.g.steps.get(self.at + 1)
                        && next.read(0) == Some(id)
                        && let Some(dst) = next.written(0)
                        && (self.facts.resolved_classes.contains_key(&dst)
                            || self.facts.resolved_methods.contains_key(&dst))
                    {
                        self.values[id as usize] = slot;
                    } else {
                        self.assign(s, r, slot, false, c);
                    }
                    continue;
                }
            }
            if let Some(slot) = self.stack.get(&ins.pc) {
                if load
                    && let Some(r) = target
                    && let Some((member, ty)) = self.nullable_reads.get(&(ins.pc, n)).cloned()
                {
                    self.assign_value(s, r, member, Some(ty), c);
                    continue;
                }
                let offset = slot + bytes * n as i64;
                use crate::stack::Action;
                match self.stack.action(ins.pc, n) {
                    Action::Drop => continue,
                    Action::Argument {
                        call,
                        parameter,
                        kind,
                        private,
                    } => {
                        // The argument proof found one complete reaching store.
                        // Only reuse an already evaluated scalar of the exact
                        // lane width. Inlining its expression could duplicate a
                        // read or move it across evaluation of another argument.
                        let snapshot = || {
                            let width = match kind {
                                12 => 32,
                                13 => 64,
                                _ => return None,
                            };
                            let op = ins.operands.get(n)?;
                            if !op.starts_with(if width == 32 { 's' } else { 'd' }) {
                                return None;
                            }
                            let r = reg(op)?;
                            let id = s.read(r)?;
                            let text = self.stored_scalar(s, r, width)?;
                            // A live scalar formal also names a stable value.
                            let formal = id == Id::from(r)
                                && self.live_in[r as usize]
                                && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
                            (formal || text == ident_of(r, id)).then_some(text)
                        };
                        let literal = self.constants.stored_bits(s, n).and_then(|bits| {
                            packed::literal(kind, bits & ((1u128 << (8 * bytes)) - 1))
                        });
                        if let Some(value) = literal.or_else(snapshot) {
                            self.stack
                                .arguments
                                .insert((call, parameter as usize), value);
                            if private {
                                continue;
                            }
                        }
                    }
                    Action::MathLoad { pc, role } if target.is_some() => {
                        if let Some(r) = target {
                            // The helper has already captured this SSA version.
                            self.assign(s, r, format!("__{role}_{pc:X}"), false, c);
                        }
                        continue;
                    }
                    Action::SaveScalar(k) => {
                        let ty = self.model.ty(self.stack.typed[&k]);
                        c.body.push(format!(
                            "__stack{k} = unchecked(({ty})({}));",
                            self.arg(s, n)
                        ));
                        continue;
                    }
                    Action::BoxPart(k, member) => {
                        let field = &self.stack.box_fields[&k][member];
                        let ty = if ins.operands[n].starts_with('s') {
                            "float"
                        } else {
                            "double"
                        };
                        c.body
                            .push(format!("__stack{k}.{field} = ({ty})({});", self.arg(s, n)));
                        continue;
                    }
                    Action::BoxInput(ty) => {
                        // Keep the conversion at the spill and box only at
                        // the following helper. In particular, never repeat
                        // a dynamic expression at a second call site.
                        let first = self.stack.box_joins.get(&ins.pc).copied().unwrap_or(ins.pc);
                        let local = format!("__result_{first:X}");
                        if first == ins.pc {
                            let _ = writeln!(self.decls, "    {ty} {local};");
                        }
                        c.body
                            .push(format!("{local} = unchecked(({ty})({}));", self.arg(s, n)));
                        continue;
                    }
                    Action::SaveWord(k) => {
                        c.body.push(format!(
                            "__stack{k} = unchecked((uint)({}));",
                            self.arg(s, n)
                        ));
                        continue;
                    }
                    Action::Save(k) => {
                        let value = if ins.operands[n] == "xzr" && self.stack.typed.contains_key(&k)
                        {
                            "null".to_string()
                        } else {
                            self.arg(s, n)
                        };
                        let value = if let Some(ty) = self.stack.scalar_slots.get(&k) {
                            format!("unchecked(({ty})({value}))")
                        } else {
                            value
                        };
                        c.body.push(format!("__stack{k} = {value};"));
                        continue;
                    }
                    Action::Result {
                        local,
                        field,
                        null_test,
                    } if target.is_some() => {
                        let mut expr = format!(
                            "__stack{local}.{}",
                            self.model.md.fields[field as usize].name
                        );
                        // In this case only CMP #0 and its EQ/NE result observe
                        // the word. Use a null test immune to overloaded equality.
                        if null_test {
                            expr = format!("({expr} is null ? 0 : 1)");
                        }
                        if let Some(r) = target {
                            self.assign(s, r, expr, true, c);
                        }
                        continue;
                    }
                    Action::Load(k) if target.is_some() => {
                        if let Some(r) = target {
                            let ty = self
                                .stack
                                .typed
                                .get(&k)
                                .and_then(|&ty| self.model.info(ty as u32))
                                .filter(|t| t.kind == 8 && !t.by_ref)
                                .map_or("dynamic", |_| "int");
                            let ty = self.stack.scalar_slots.get(&k).copied().unwrap_or(ty);
                            self.assign_value(s, r, format!("__stack{k}"), Some(ty), c);
                        }
                        continue;
                    }
                    _ => {}
                }
                if load {
                    let expr = format!("Native.StackRead_{}{}({offset})", ins.mnemonic, bytes);
                    if let Some(r) = target {
                        if bytes == 4
                            && ins.operands[n].starts_with('w')
                            && let Some(id) = s.written(r)
                        {
                            self.stack_words.insert(id);
                        }
                        if bytes == 8
                            && ins.operands[n].starts_with('d')
                            && let Some(id) = s.written(r)
                        {
                            self.raw_d_words.insert(id);
                        }
                        // Keep the real Q read even when only low S or D
                        // is observed. Project only after the 16-byte read.
                        if bytes == 16
                            && ins.operands[n].starts_with('q')
                            && let Some(id) = s.written(r)
                            && self.g.uses[id as usize] > 0
                            && let Some(&bits) = self
                                .scalar_views
                                .get_or_init(|| scalar::scalar_views(self.g, self.model, self.id))
                                .get(&id)
                        {
                            let kind = if bits == 32 { "s" } else { "d" };
                            let low =
                                lane::projection(&expr, 128, kind, 0, self.model.split_q_words)
                                    .expect("low S/D projection is in bounds");
                            self.vector_defs.remove(&id);
                            self.assign(s, r, low, true, c)
                        } else {
                            if bytes == 16
                                && ins.operands[n].starts_with('q')
                                && let Some(id) = s.written(r)
                            {
                                self.raw_q_words.insert(id);
                            }
                            self.assign(s, r, expr, true, c)
                        }
                    } else {
                        c.body.push(format!("_ = {expr};"))
                    }
                } else {
                    c.body.push(format!(
                        "Native.StackWrite{bytes}({offset}, {});",
                        self.stored_value(s, n, bytes)
                    ));
                }
                continue;
            }
            if !load
                && bytes == 8
                && let Some(access) = self.analysis.access(self.model, s, n, bytes)
                && self.reference_slot(access)
                && let Some((slot, _)) = self.render_place(access, bytes, true)
            {
                let value = self.arg(s, n);
                let fixed = matches!(
                    access,
                    crate::infer::Access::Index {
                        subscript: None,
                        ..
                    }
                );
                let object = array_check::stored_object(value, fixed);
                c.body.push(format!("{slot} = {object};"));
                continue;
            }
            // Only the actual emission of a proven whole-field assignment
            // can account for a following reference barrier. A queued copy
            // can still be superseded by another lowering at the store.
            if !load
                && !self.field_copies.is_empty()
                && let Some(copy) = self.field_copies.remove(&(s.ins.pc, n))
            {
                c.body.push(copy.text);
                self.last_record_store = copy.record.map(|ty| (s.ins.pc, ty, bytes));
                continue;
            }
            let field = self
                .managed_access(s, n, bytes)
                .or_else(|| self.borrowed_load(s, n, bytes));
            if field.is_none()
                && !load
                && matches!(bytes, 4 | 8)
                && let Some(bits) = self.constants.stored_bits(s, n)
                && let Some(array) = self.analysis.float_array_store(self.model, s, n, bytes)
                && let Some((target, _)) = self.render_access(array, bytes)
                && let Some(literal) = crate::fold::Constants::float_literal(bits, bytes)
            {
                c.body.push(format!("{target} = {literal};"));
                continue;
            }
            if let Some((text, ty)) = field {
                let info = self.model.info(ty as u32).filter(|v| !v.by_ref);
                if load {
                    let text = match (ins.mnemonic.as_str(), info.map(|t| t.kind)) {
                        ("ldrb" | "ldurb", Some(4)) => format!("unchecked((byte){text})"),
                        ("ldrh" | "ldurh", Some(6)) => format!("unchecked((ushort){text})"),
                        _ => text,
                    };
                    if let Some(r) = ins.operands.get(n).and_then(|o| reg(o)) {
                        let known = info
                            .and_then(|t| {
                                self.local_type(s, r, t.kind, Some((&ins.operands[n], bytes)))
                            })
                            .or_else(|| self.array_local(s, n, bytes, r));
                        let reference = self.reference_snapshot(s, r, ty);
                        if reference.is_some()
                            && let Some(id) = s.written(r)
                            && !self.array_types.contains_key(&id)
                            && !self.stack.boxed_types.contains_key(&id)
                        {
                            self.reference_types.insert(id, ty);
                        }
                        self.assign_value(
                            s,
                            r,
                            text,
                            Some(known.or(reference.as_deref()).unwrap_or("dynamic")),
                            c,
                        )
                    } else {
                        c.body.push(format!("_ = {text};"))
                    }
                } else {
                    if bytes == 1
                        && info.is_some_and(|i| i.kind == 2)
                        && let Some(id) = ins
                            .operands
                            .get(n)
                            .and_then(|op| reg(op))
                            .and_then(|r| s.read(r))
                        && let Some(expr) = self.bool_masks.get(&id)
                    {
                        c.body.push(format!("{text} = {expr};"));
                        continue;
                    }
                    let val = self.arg(s, n);
                    if info.is_some_and(|i| matches!(i.kind, 12 | 13))
                        && ins.operands[n].starts_with(['x', 'w'])
                    {
                        let exact=self.constants.stored_float(s,n,bytes).unwrap_or_else(||if bytes==4{
                            format!("System.BitConverter.Int32BitsToSingle(unchecked((int)({val})))")
                        }else{
                            format!("System.BitConverter.Int64BitsToDouble(unchecked((long)({val})))")
                        });
                        c.body.push(format!("{text} = {exact};"));
                        continue;
                    }
                    if let Some(kind) = info.map(|i| i.kind)
                        && matches!(kind, 3..=11)
                        && let Some(word) = imm(&val)
                        && let Some(name) = crate::named::integer(kind, word)
                    {
                        c.body.push(format!("{text} = {name};"));
                        continue;
                    }
                    // C# gives a high-bit hex literal type uint. Preserve
                    // the bits of an exact W store to a signed int field.
                    if bytes == 4
                        && info.is_some_and(|i| i.kind == 8)
                        && ins.operands[n].starts_with('w')
                        && val.starts_with("0x")
                        && let Some(bits) = self.constants.stored_bits(s, n)
                        && let Some(value) = packed::signed_word(&val, bits)
                    {
                        c.body.push(format!("{text} = {value};"));
                        continue;
                    }
                    // A word-sized enum can reach an integral field without
                    // any native conversion. C# still needs a conversion at
                    // that store, including for a dynamic receiver.
                    if bytes == 4
                        && let Some(target) = info.filter(|i| !i.by_ref && matches!(i.kind, 8 | 9))
                        && ins.operands[n].starts_with('w')
                        && let Some(id) = reg(&ins.operands[n]).and_then(|r| s.read(r))
                        && !val.is_empty()
                        && val == self.values[id as usize]
                        && let Some(source) = self.analysis.ty(id)
                        && let Some(backing) = crate::infer::enum_storage(self.model, source)
                        && let Some(ty) = self.model.info(backing as u32)
                        && let Some(cast) = typed_result::enum_word(ty.kind, target.kind, &val)
                    {
                        c.body.push(format!("{text} = {cast};"));
                        continue;
                    }
                    // Only a private low-word consumer may change the
                    // signedness of copies into a join. Other consumers
                    // still observe the original register bits.
                    if bytes == 4
                        && info.is_some_and(|i| i.kind == 8 && !i.by_ref)
                        && ins.operands[n].starts_with('w')
                        && let Some(id) = reg(&ins.operands[n]).and_then(|r| s.read(r))
                        && self.g.uses[id as usize] == 1
                        && val == self.values[id as usize]
                        && id > Id::from(MEM)
                        && !val.is_empty()
                    {
                        self.signed_stores.insert(id);
                    }
                    if info.is_some_and(|i| i.kind == 0x11)
                        && let Some(expr) = self.enum_literal(s, n, ty, bytes, &val)
                    {
                        c.body.push(format!("{text} = {expr};"));
                        continue;
                    }
                    let literal = match (val.as_str(), info) {
                        ("0", Some(t)) if crate::infer::reference(self.model, t) => "null",
                        ("0", Some(t)) if self.analysis.shared_variable(self.model, t) => "default",
                        ("0", Some(t)) if t.kind == 2 && !t.by_ref => "false",
                        ("1", Some(t)) if t.kind == 2 && !t.by_ref => "true",
                        _ => &val,
                    };
                    if bytes == 1
                        && n == 0
                        && info.is_some_and(|t| t.kind == 2)
                        && matches!(literal, "true" | "false")
                        && let Some(name) = self.analysis.bool_setter(self.model, self.id, s)
                    {
                        c.body.push(format!("this.{name} = {literal};"));
                        continue;
                    }
                    c.body.push(format!("{text} = {literal};"));
                    // Record only an emitted, full-width managed assignment.
                    // A raw store, a partial word or a different lowering
                    // must never suppress a subsequent card mark.
                    if bytes == 8
                        && n == 0
                        && matches!(ins.mnemonic.as_str(), "str" | "stur")
                        && ins.operands[0].starts_with('x')
                        && info.is_some_and(|t| matches!(t.kind, 0x11 | 0x15))
                    {
                        self.last_record_store = Some((s.ins.pc, ty, bytes));
                    }
                }
            } else {
                if load
                    && n == 0
                    && let Some((dst, expr, reference)) = self.selected_member(s, bytes)
                {
                    // A null test must never invoke an overloaded operator.
                    // This fact does not prove a typed C# local or receiver.
                    if reference && let Some(id) = s.written(dst) {
                        self.selected_references.insert(id);
                    }
                    self.assign(s, dst, expr, true, c);
                    continue;
                }
                if self.scalar_path(s, n, bytes, c).is_some()
                    || self.packed(s, n, bytes, c).is_some()
                {
                    continue;
                }
                let mut address = baseval.clone();
                if let Some(index) = mem.index.as_ref().and_then(|v| reg(v)) {
                    let index = self.get(s, index);
                    let index = match mem.extend.as_deref() {
                        Some("sxtw") => format!("(int)({index})"),
                        Some("uxtw") => format!("(uint)({index})"),
                        _ => index,
                    };
                    let _ = write!(address, " + (({index}) << {})", mem.shift);
                }
                if off != 0 {
                    let _ = write!(address, " {off:+}");
                }
                self.opaque += 1;
                let mode = ident(&ins.mnemonic);
                if load {
                    let text = format!("Native.{mode}{bytes}({address})");
                    if let Some(r) = ins.operands.get(n).and_then(|o| reg(o)) {
                        self.assign(s, r, text, true, c)
                    } else {
                        c.body.push(format!("_ = {text};"))
                    }
                } else {
                    c.body.push(format!(
                        "Native.{mode}{bytes}({address}, {});",
                        self.stored_value(s, n, bytes)
                    ))
                }
            }
        }
        if mem.writeback {
            self.assign(s, base, format!("({baseval} {:+})", mem.offset), false, c)
        }
        true
    }
    // A D word can also hold two independent Singles. Decode only
    // captured raw memory words and prove every consumer can take an
    // actual component. A phi or a use outside this window fails closed.
    fn float_pair(&self, s: &Step, r: Reg, id: Id) -> Option<String> {
        if self.float_pairs.contains(&id) {
            return self.float_word_op(s);
        }
        let op = match s.ins.mnemonic.as_str() {
            "fadd" => "+",
            "fsub" => "-",
            "fmul" => "*",
            "fdiv" => "/",
            _ => return None,
        };
        let [_, x, y] = s.ins.operands.as_slice() else {
            return None;
        };
        let input = |name: &str| {
            if !name.ends_with(".2s") {
                return None;
            }
            let src = reg(name)?;
            let v = s.read(src)?;
            if !self.raw_d_words.contains(&v) || self.get(s, src) != ident_of(src, v) {
                return None;
            }
            Some(ident_of(src, v))
        };
        let (a, b) = (input(x)?, input(y)?);
        let mut uses = 0;
        for step in self.g.steps[self.at + 1..].iter().take(16) {
            if step.read(r) != Some(id) {
                continue;
            }
            let args = &step.ins.operands;
            if self
                .scalar_sum(step)
                .is_some_and(|p| p.bits == 32 && p.src + V0 == r)
            {
                uses += 1;
                continue;
            }
            if step.ins.mnemonic == "dup" {
                if !args.first()?.starts_with('s')
                    || !(args.get(1)?.ends_with(".s[0]") || args.get(1)?.ends_with(".s[1]"))
                {
                    return None;
                }
            } else if !scalar::float_inputs(&step.ins.mnemonic)
                || !args.first()?.starts_with('s')
                || args
                    .iter()
                    .any(|a| reg(a) == Some(r) && !a.starts_with('s'))
            {
                return None;
            }
            uses += 1;
        }
        if uses == 0 || uses != self.g.uses[id as usize] {
            return None;
        }
        let pair = |v: &str| {
            format!(
                "new global::System.Numerics.Vector2(global::System.BitConverter.Int32BitsToSingle(unchecked((int)(ulong){v})), global::System.BitConverter.Int32BitsToSingle(unchecked((int)((ulong){v} >> 32))))"
            )
        };
        Some(format!("({} {op} {})", pair(&a), pair(&b)))
    }

    fn vector(&self, s: &Step, r: Reg) -> Option<String> {
        let ins = &s.ins;
        let op = ins.mnemonic.as_str();
        let dst = ins.operands.first()?;
        if op == "ins" && ins.operands.len() == 2 {
            let (name, index) = dst.split_once('[')?;
            let (reg, kind, lane) = vector_lane(name, index)?;
            if reg != r || s.read(r).is_none() {
                return None;
            }
            return Some(format!(
                "Native.InsertLane_{kind}({}, {lane}, {})",
                self.get(s, r),
                self.arg(s, 1)
            ));
        }
        if op == "dup"
            && !dst.starts_with('v')
            && ins.operands.get(1).is_some_and(|v| v.contains('['))
        {
            return Some(self.arg(s, 1));
        }
        let shape = ins
            .operands
            .iter()
            .find_map(|v| v.strip_prefix('v')?.split_once('.').map(|(_, x)| x))
            .unwrap_or_else(|| if dst.starts_with('d') { "1d" } else { "1s" });
        if !shape.chars().all(|x| x.is_ascii_alphanumeric()) {
            return None;
        }
        if matches!(op, "bic" | "orr") && ins.operands.get(1).is_some_and(|v| v.starts_with('#')) {
            let mask = crate::arm64::VectorImmediate::from_word(ins.word)?;
            return Some(format!(
                "Native.Neon_{op}_imm_{shape}({}, 0x{:x}U)",
                self.get(s, r),
                mask.lane
            ));
        }
        let source = self.arg(s, 1);
        if let Some(sh) = ins.simd_shift {
            return Some(format!(
                "Native.VectorShift({source}, {}, {}, {}, {})",
                self.arg(s, 2),
                sh.bits,
                sh.lanes,
                sh.signed
            ));
        }
        if op == "mov" && ins.operands.len() == 2 && shape == "16b" {
            return Some(source);
        }
        let mut args = vec![];
        match op {
            "movi" | "mvni" if ins.operands.len() == 2 => args.push(source),
            "scvtf" | "ucvtf" | "fcvtzs" | "fcvtzu" | "dup" | "neg" | "not" | "mvn" | "abs"
            | "xtn" | "addv" | "saddlv" | "uaddlv" | "cnt" | "fneg" | "fabs" | "rev64"
                if ins.operands.len() == 2 =>
            {
                args.push(source)
            }
            "fcmgt" | "fcmge"
                if crate::arm64::FloatMask::decode(ins.word).is_some()
                    && ins.operands.len() == 3 =>
            {
                args.push(source);
                args.push(self.arg(s, 2));
            }
            "fcmeq" | "ushll" | "sshll" | "ushll2" | "sshll2" | "and" | "orr" | "eor" | "bic"
            | "orn" | "cmhi" | "cmhs" | "cmgt" | "cmge" | "cmeq" | "cmtst" | "add" | "sub"
            | "mul" | "addp" | "shl" | "sshr" | "ushr" | "fadd" | "fsub" | "fmul" | "fdiv"
            | "fmax" | "fmin" | "smax" | "umax" | "smin" | "umin" | "zip1" | "zip2" | "uzp1"
            | "uzp2" | "trn1" | "trn2"
                if ins.operands.len() == 3 =>
            {
                args.push(source);
                args.push(self.arg(s, 2));
            }
            "bsl" | "bit" | "bif" | "mla" | "mls" | "fmla" | "fmls" if ins.operands.len() == 3 => {
                args.push(self.get(s, r));
                args.push(source);
                args.push(self.arg(s, 2));
            }
            _ => return None,
        }
        Some(format!("Native.Neon_{op}_{shape}({})", args.join(", ")))
    }
    fn shifted(&self, s: &Step, i: usize) -> String {
        let v = self.arg(s, i);
        let Some(modifier) = s.ins.operands.get(i + 1) else {
            return v;
        };
        let (kind, shift) = modifier.split_once(' ').unwrap_or((modifier, "0"));
        let n = literal(shift);
        let code = match kind {
            "lsl" => return format!("({v} << {n})"),
            "lsr" => return scalar::right_shift(&v, &n, s.ins.operands[i].starts_with('x'), false),
            "asr" => return format!("({v} >> {n})"),
            "ror" => return format!("Native.Ror({v}, {n})"),
            "sxtw" => "int",
            "uxtw" => "uint",
            "sxtb" => "sbyte",
            "uxtb" => "byte",
            "sxth" => "short",
            "uxth" => "ushort",
            "sxtx" => "long",
            "uxtx" => "ulong",
            _ => return v,
        };
        if n == "0" {
            format!("unchecked(({code})({v}))")
        } else if s.ins.word >> 31 != 0 {
            // Extend to the operation width before shifting, even for a W
            // source. The shift can populate bits above 31.
            format!("unchecked((long)({code})({v}) << {n})")
        } else {
            format!("unchecked((int)({code})({v}) << {n})")
        }
    }
    fn step(&mut self, s: &Step, c: &mut Code) {
        if (!self.analysis.open_calls.is_empty() || !self.analysis.invoker_arguments.is_empty())
            && self.emit_open_call(s, c).is_some()
        {
            return;
        }
        if self.format_copy.is_some() && self.format_copy_step(s, c).is_some() {
            return;
        }
        if let Some(&conversion) = self.analysis.conversions.get(&s.ins.pc) {
            if let Some(mid) = conversion {
                let f = &self.model.md.methods[mid];
                let (_, args) = self.arguments(s, mid);
                let ty = self.model.source_type(f.return_type);
                let input = self.model.source_type(f.parameters[0].type_index);
                let text = format!("unchecked(({ty})({input})({}))", args[0]);
                self.assign_value(s, 0, text, Some(&ty), c);
            } else {
                // The high word was padding. Only a same-type argument
                // reads this AND; its consumer needs the original value.
                let value = self.get(s, 0);
                self.assign(s, (s.ins.word & 31) as u8, value, false, c);
            }
            return;
        }
        if s.ins.op == Op::ThreadPointer {
            // TPIDR_EL0 is neither a managed thread id nor a constant. A
            // snapshot cannot be moved across another system access or call.
            let reg = (s.ins.word & 31) as Reg;
            if reg < 31 {
                self.assign_value(
                    s,
                    reg,
                    "Native.ReadThreadPointer()".into(),
                    Some("ulong"),
                    c,
                );
            } else {
                c.body.push("_ = Native.ReadThreadPointer();".into());
            }
            return;
        }
        if matches!(
            s.ins.mnemonic.as_str(),
            "fcmgt" | "fcmge" | "fcmeq" | "fmov"
        ) && self.mask_transfer(s, c).is_some()
        {
            return;
        }
        if s.ins.word & 0xffe0_8400 == 0x6e00_0400 && self.private_insert() {
            return;
        }
        if s.ins.mnemonic == "faddp" && self.pairwise_sum(s, c).is_some() {
            return;
        }
        if self.record_step(s.ins.pc, c) {
            return;
        }
        // The byref plan accounts for every use of this address. Emitting
        // a temporary for the MOV would read an unassigned out parameter.
        if self.byref.active() && self.byref.copied_address(s, &self.analysis) {
            return;
        }
        let ins = &s.ins;
        let op = ins.mnemonic.as_str();
        let ret = self.model.return_reg(self.id);
        if matches!(ins.flow, Flow::CallIndirect | Flow::JumpIndirect) && self.joined_call(s, c) {
            return;
        }
        match ins.flow {
            Flow::Return => {
                c.exit = Some(if let Some(r) = ret {
                    let ty = self.model.md.methods[self.id].return_type;
                    let mut val = self.pack(s, r, ty);
                    if let Some(t) = self.model.info(ty as u32).filter(|v| !v.by_ref) {
                        // Preserve the declared kind for a private return value.
                        // The selected schedule still has to prove the incoming copy.
                        if r == 0
                            && matches!(t.kind, 2 | 8 | 0x0e | 0x12 | 0x1c | 0x1d)
                            && let Some(id) = s.read(0)
                            && self.g.uses[id as usize] == 1
                            && val == ident_of(0, id)
                        {
                            c.return_kind = Some(t.kind);
                        }
                        val = match (val.as_str(), t.kind) {
                            (_, 2) if r == 0 && boolean::zero_return(self.g, self.at) => {
                                "false".into()
                            }
                            ("1", 2) => "true".into(),
                            ("0", 2) => "false".into(),
                            ("0", _) if crate::infer::reference(self.model, t) => "null".into(),
                            _ => val,
                        };
                    }
                    format!("return {val};")
                } else {
                    "return;".to_owned()
                });
                return;
            }
            Flow::Trap => {
                c.exit = Some(format!("throw Native.Trap(0x{:X}UL);", ins.pc));
                return;
            }
            Flow::Jump(_) => return,
            Flow::Call(addr) => return self.call(s, Some(addr), c),
            Flow::CallIndirect => return self.call(s, None, c),
            Flow::JumpIndirect => {
                if let Some((pc, ty, result)) = self.analysis.runtime_invoke
                    && pc == s.ins.pc
                    && let Some(branch) = s.ins.operands.first().and_then(|x| reg(x))
                {
                    let t = self.model.ty(ty);
                    let target = self.get(s, branch);
                    let code = self.get(s, 0);
                    let method = self.get(s, 2);
                    c.exit = Some(if result {
                        format!(
                            "return Native.InvokeDelegateResult<{t}>({target}, {code}, {method});"
                        )
                    } else {
                        let value = self.get(s, 1);
                        format!(
                            "Native.InvokeDelegateArgument<{t}>({target}, {code}, {value}, {method}); return;"
                        )
                    });
                    return;
                }
                if let Some(&id) = self.analysis.calls.get(&s.ins.pc) {
                    let inv = self.invocation(s, id);
                    c.exit = Some(if ret.is_some() {
                        format!("return {inv};")
                    } else {
                        format!("{inv}; return;")
                    });
                    return;
                }
                c.exit = Some(self.unresolved_jump(s, false));
                return;
            }
            Flow::Conditional(_) => {
                if matches!(op, "tbz" | "tbnz")
                    && !self.parts.is_empty()
                    && ins.operands.get(1).and_then(|v| imm(v)) == Some(0)
                    && let Some(field) = self.boolean_member(s)
                {
                    c.condition = Some(if op == "tbz" {
                        format!("!({field})")
                    } else {
                        field
                    });
                    return;
                }
                // Managed Boolean returns and live Boolean formals are
                // already C# bool expressions. A byte load, pointer or a
                // recycled argument register is not a Boolean formal.
                if matches!(op, "tbz" | "tbnz")
                    && ins.operands.get(1).and_then(|v| imm(v)) == Some(0)
                    && ins
                        .operands
                        .first()
                        .and_then(|v| reg(v))
                        .and_then(|r| s.read(r))
                        .is_some_and(|v| {
                            self.managed_bools.contains(&self.analysis.root(v))
                                || v < 8
                                    && self.live_in[v as usize]
                                    && (v != 0 || self.model.md.methods[self.id].flags & 16 != 0)
                                    && self.managed_bool(v)
                        })
                {
                    let value = self.arg(s, 0);
                    c.condition = Some(if op == "tbz" {
                        format!("!({value})")
                    } else {
                        value
                    });
                    return;
                }
                let test = if matches!(op, "tbz" | "cbz") {
                    "=="
                } else {
                    "!="
                };
                if matches!(op, "cbz" | "cbnz")
                    && let Some(id) = ins
                        .operands
                        .first()
                        .and_then(|a| reg(a))
                        .and_then(|r| s.read(r))
                {
                    let t = self
                        .analysis
                        .ty(id)
                        .and_then(|ty| self.model.info(ty as u32));
                    if t.is_some_and(|t| t.kind == 2 && !t.by_ref)
                        || self.managed_bools.contains(&self.analysis.root(id))
                    {
                        c.condition = Some(if op == "cbz" {
                            format!("!({})", self.arg(s, 0))
                        } else {
                            self.arg(s, 0)
                        });
                        return;
                    }
                    if ins.operands[0].starts_with('x')
                        && self.projection.is_some()
                        && let Some((_, 8, member)) = self.input_member(id, false)
                    {
                        c.condition = Some(format!(
                            "{} is {}null",
                            member,
                            if op == "cbz" { "" } else { "not " }
                        ));
                        return;
                    }
                    if ins.operands[0].starts_with('x')
                        && (self.analysis.inferred_vector(id)
                            || self.metadata.reference(&self.facts, self.analysis.root(id))
                            || self.selected_references.contains(&self.analysis.root(id))
                            || self
                                .analysis
                                .equality_tails
                                .iter()
                                .any(|&(_, receiver)| receiver == id)
                            || !self.analysis.current_tails.is_empty()
                                && self
                                    .argument_types
                                    .get(self.analysis.root(id) as usize)
                                    .copied()
                                    .flatten()
                                    .and_then(|ty| self.model.info(ty as u32))
                                    .is_some_and(|t| t.kind == 0x13 && !t.by_ref)
                            || t.is_some_and(|t| {
                                crate::infer::reference(self.model, t)
                                    || self.analysis.shared_variable(self.model, t)
                            })
                            || (!self.stack.reference_loads.is_empty()
                                && self.stack.reference_loads.contains(&self.analysis.root(id))))
                    {
                        c.condition = Some(format!(
                            "{} is {}null",
                            self.arg(s, 0),
                            if op == "cbz" { "" } else { "not " }
                        ));
                        return;
                    }
                }
                c.condition = Some(match op {
                    "cbz" | "cbnz" => {
                        let a = self.arg(s, 0);
                        let a = self.enum_comparison(s, &a).unwrap_or(a);
                        format!("{a} {test} 0")
                    }
                    "tbz" | "tbnz" => format!(
                        "(unchecked((ulong)({})) & (1UL << {})) {test} 0",
                        self.arg(s, 0),
                        self.arg(s, 1)
                    ),
                    _ => self.branch(s),
                });
                return;
            }
            Flow::Next => {}
        }
        if ins.op == Op::Nop || (matches!(ins.op, Op::Load | Op::Store) && self.memory(s, c)) {
            return;
        }
        if matches!(op, "ccmp" | "ccmn" | "fccmp" | "fccmpe")
            && self.conditional_compare(s, c).is_some()
        {
            return;
        }
        // BICS with ZR destination is purely a flags definition. A shifted
        // operand or live integer result still needs the full operation.
        if op == "bics"
            && ins.word & 31 == 31
            && ins.operands.len() == 3
            && ins.word & 0x00c0_fc00 == 0
        {
            self.record_condition(s, 1, c);
            return;
        }
        if matches!(
            op,
            "cmp" | "cmn" | "tst" | "fcmp" | "fcmpe" | "adds" | "subs" | "ands"
        ) {
            let n = usize::from(matches!(op, "adds" | "subs" | "ands"));
            self.record_condition(s, n, c);
            if n == 0 {
                return;
            }
        }
        let dest = ins.operands.first().map_or("", String::as_str);
        if let Some(r) = reg(dest)
            && s.written(r).is_some()
        {
            if r < crate::graph::SP && op == "mov" {
                self.track_integer_move(s, r);
            }
            if r < crate::graph::SP && matches!(op, "mov" | "and") && self.copy_word(s, r).is_some()
            {
                return;
            }
            if !self.parts.is_empty() {
                if op == "fmov"
                    && let Some(value) = self.moved_float(s, self.at)
                {
                    self.assign(s, r, value, false, c);
                    return;
                }
                if op == "lsr"
                    && ins.word & 0xffff_fc00 == 0xd360_fc00
                    && let Some(next) = self.g.steps.get(self.at + 1)
                    && let Some(src) = next.ins.operands.get(1).and_then(|name| reg(name))
                    && next.read(src) == s.written(r)
                    && self.g.uses[s.written(r).unwrap() as usize] == 1
                    && self.moved_float(next, self.at + 1).is_some()
                {
                    return;
                }
            }
            if ins.word & 0xffff_fc00 == 0xd360_fc00
                && self.projection.is_some()
                && let Some(source) = ins.operands.get(1).and_then(|a| reg(a))
                && let Some(field) = self.integer_input(s, source, true)
                && let Some(dst) = s.written(r)
            {
                self.raw_integers.insert(dst);
                self.arithmetic_types.insert(dst, 8);
                self.assign(s, r, field, false, c);
                return;
            }
            if !self.parts.is_empty()
                && matches!(op, "lsr" | "and" | "mov")
                && r < crate::graph::SP
                && let Some(field) = self.extract_field(s)
            {
                if let Some(id) = s.written(r) {
                    self.raw_integers.insert(id);
                }
                self.assign(s, r, field, false, c);
                return;
            }
            if r < crate::graph::SP
                && (matches!(op, "and" | "orr" | "eor") && self.accumulate(s, r, c).is_some()
                    || op == "mvn" && self.invert_accumulator(s, r, c).is_some())
            {
                return;
            }
            if matches!(op, "and" | "orr" | "eor")
                && r < crate::graph::SP
                && s.written(r)
                    .is_some_and(|id| self.bool_outputs.contains(&id))
                && let Some(expr) = self.returned_logic(s)
            {
                self.assign(s, r, expr, false, c);
                return;
            }
            if matches!(op, "and" | "bic" | "eor" | "orr")
                && r < crate::graph::SP
                && let Some(dst) = s.written(r)
                && let Some(expr) = self.boolean_mask(s)
            {
                self.assign_bit(s, r, dst, expr, c);
                return;
            }
            // No arithmetic consumer can observe the changed representation.
            // Keep the existing predicate when a stronger type proof succeeded.
            if op == "and"
                && r == 0
                && let Some(dst) = s.written(r)
                && self.bool_outputs.contains(&dst)
                && let Some(src) = s.read(((ins.word >> 5) & 31) as Reg)
                && let Some(expr) = scalar::returned_bit(ins.word, &self.values[src as usize])
            {
                self.values[dst as usize] = expr;
                return;
            }
            // A full register move changes no bits. A scalar field, HFA
            // part or argument carried through it remains a scalar value.
            if dest.starts_with('v')
                && let Some(id) = s.written(r)
                && (!(op == "mov" && dest.ends_with(".16b") && ins.operands.len() == 2)
                    || reg(&ins.operands[1])
                        .and_then(|src| s.read(src))
                        .is_some_and(|v| self.vector_defs.contains(&v)))
            {
                self.vector_defs.insert(id);
            }
            if dest.ends_with(".2s")
                && let Some(id) = s.written(r)
                && let Some(expr) = self.float_pair(s, r, id)
            {
                self.float_pairs.insert(id);
                self.vector_defs.remove(&id);
                self.assign(s, r, expr, true, c);
                return;
            }
            // An indexed FMUL multiplies each element independently.
            // Only the low product is live if every user reads S or D of
            // that exact width. Require an already captured left operand.
            if op == "fmul"
                && dest.starts_with('v')
                && let [_, x, y] = ins.operands.as_slice()
                && let Some((_, layout)) = dest.split_once('.')
                && matches!(layout, "2s" | "4s" | "2d")
                && x.split_once('.').is_some_and(|(_, shape)| shape == layout)
                && let Some((_, element)) = y.split_once('.')
                && element.starts_with(&layout[1..])
                && element.ends_with(']')
                && let Some(id) = s.written(r)
                && self.g.uses[id as usize] > 1
                && let Some(lhs) = reg(x)
                && let Some(input) = s.read(lhs)
                && self.vector_defs.contains(&input)
                && self.get(s, lhs) == ident_of(lhs, input)
                && let Some(&bits) = self
                    .scalar_views
                    .get_or_init(|| scalar::scalar_views(self.g, self.model, self.id))
                    .get(&id)
                && bits == if layout == "2d" { 64 } else { 32 }
            {
                let ty = if bits == 64 { "double" } else { "float" };
                let low = format!("Native.Lane_{}({}, 0)", &layout[1..], self.get(s, lhs));
                let rhs = self.arg(s, 2);
                self.vector_defs.remove(&id);
                self.assign(s, r, format!("(({ty})({low}) * ({ty})({rhs}))"), false, c);
                return;
            }
            let mut folded = self.constants.fold(s, r);
            if op == "fmov"
                && (folded.is_some() || self.constants.stored_bits(s, 1).is_some())
                && dest.starts_with(['s', 'd'])
                && let Some(id) = s.written(r)
            {
                let written = if dest.starts_with('s') { 32 } else { 64 };
                // Propagate a single agreed view back through phis. When
                // readers disagree, select their literal individually.
                match self
                    .scalar_views
                    .get_or_init(|| scalar::scalar_views(self.g, self.model, self.id))
                    .get(&id)
                {
                    Some(&width) if width != written => {
                        folded = self.constants.crossed_literal(id, width)
                    }
                    None => {
                        self.mixed_fmoves.insert(id, written);
                    }
                    _ => {}
                }
            }
            if op == "movi"
                && let Some(id) = s.written(r)
                && self.g.uses[id as usize] > 0
                && let Some(&width) = self
                    .scalar_views
                    .get_or_init(|| scalar::scalar_views(self.g, self.model, self.id))
                    .get(&id)
                && let Some(literal) = self.constants.scalar_float(id, width)
            {
                self.vector_defs.remove(&id);
                self.assign(s, r, literal, false, c);
                return;
            }
            if let Some(value) = folded {
                self.assign(s, r, value, false, c);
                return;
            }
            if matches!(op, "sdiv" | "udiv" | "msub") && self.integer_divide(s, r, c) {
                return;
            }
            let a = self.arg(s, 1);
            if op == "bfi"
                && let Some(expr) = self.inserted_array_length(s, r, &a)
            {
                self.assign(s, r, expr, false, c);
                return;
            }
            if op == "ubfx"
                && let Some(expr) = self.unsigned_extract(s, &a)
                && let Some(id) = s.written(r)
            {
                self.raw_integers.insert(id);
                if dest.starts_with('x') {
                    self.wide_results.insert(id);
                }
                self.assign(s, r, expr, false, c);
                return;
            }
            let b = self.arg(s, 2);
            let third = || self.arg(s, 3);

            let returns_bool = || {
                s.written(r)
                    .is_some_and(|id| self.bool_outputs.contains(&id))
            };
            let long_product = dest.starts_with('x')
                && matches!(
                    op,
                    "smull"
                        | "umull"
                        | "smnegl"
                        | "umnegl"
                        | "smaddl"
                        | "umaddl"
                        | "smsubl"
                        | "umsubl"
                );
            let val = if matches!(op, "fmin" | "fmax" | "fminnm" | "fmaxnm")
                && dest.starts_with(['s', 'd'])
            {
                scalar::extrema(ins, &a, &b, self.math_api())
            } else if (op.starts_with("frint") || op.starts_with("fcvt") && op != "fcvt")
                && ins.op == Op::Float
                && let Some(expr) = scalar::rounding(ins, &a, self.math_api())
            {
                Some(expr)
            } else if ins.op == Op::Float
                && matches!(op, "scvtf" | "ucvtf" | "fcvtzs" | "fcvtzu")
                && ins.operands.len() == 3
            {
                arithmetic::fixed(ins, &a)
            } else if ins.op == Op::Float
                && matches!(
                    op,
                    "fsqrt" | "fabd" | "fnmul" | "fmadd" | "fmsub" | "fnmadd" | "fnmsub"
                )
            {
                arithmetic::floating(ins, &a, &b, third, self.math_api())
            } else if long_product {
                Some(scalar::long_product(op, &a, &b, third))
            } else if op == "mul" && dest.starts_with('x') && self.wide_product_read(s, r) {
                Some(self.wide_product(s, &a, &b))
            } else if matches!(ins.op, Op::Vector | Op::VectorShift)
                || matches!(op, "addv" | "saddlv" | "uaddlv" | "movi" | "mvni")
            {
                self.vector(s, r)
            } else {
                let sign = match op {
                    "add" | "adds" | "fadd" => "+",
                    "sub" | "subs" | "fsub" => "-",
                    "mul" | "fmul" => "*",
                    "fdiv" => "/",
                    "and" | "ands" => "&",
                    "orr" => "|",
                    "eor" => "^",
                    "lsl" => "<<",
                    "lsr" => ">>",
                    "asr" => ">>",
                    _ => "",
                };
                if !sign.is_empty() {
                    let expr = if op == "lsl"
                        && dest.starts_with('x')
                        && imm(&b).is_some_and(|n| (32..64).contains(&n))
                    {
                        // C# masks the shift by the left operand width.
                        // At these distances only the low 32 input bits survive.
                        format!("(unchecked((ulong)(uint)({a})) << {b})")
                    } else if op == "lsl"
                        && dest.starts_with(['x', 'w'])
                        && ins.operands.get(2).and_then(|v| reg(v)).is_some()
                        && let Some(value @ 0..=0xffff_ffff) = imm(&a)
                    {
                        // A W constant consumed by LSLV X still needs a
                        // 64-bit left operand. C# masks an int count by 31.
                        if let Some(suffix) = self.unsigned_mask(s, dest.starts_with('x')) {
                            format!("unchecked({value}{suffix} << (int)(long)({b}))")
                        } else if dest.starts_with('x') {
                            format!("unchecked({value}L << (int)(long)({b}))")
                        } else {
                            format!("({a} << {})", self.shifted(s, 2))
                        }
                    } else if op == "orr"
                        && dest.starts_with('x')
                        && let Some(n) = ins
                            .operands
                            .get(3)
                            .and_then(|x| x.strip_prefix("lsl "))
                            .and_then(imm)
                        && (32..64).contains(&n)
                    {
                        let low = if reg(&ins.operands[1])
                            .and_then(|r| s.read(r))
                            .is_some_and(|id| self.low_word(id))
                        {
                            format!("unchecked((ulong)(uint)({a}))")
                        } else {
                            format!("unchecked((ulong)({a}))")
                        };
                        format!("({low} | (unchecked((ulong)(uint)({b})) << {n}))")
                    } else if matches!(op, "lsr" | "asr") {
                        scalar::right_shift(&a, &b, dest.starts_with('x'), op == "asr")
                    } else {
                        format!("({a} {sign} {})", self.shifted(s, 2))
                    };
                    Some(if op == "lsr" && returns_bool() {
                        format!("({expr} != 0)")
                    } else {
                        expr
                    })
                } else {
                    match op {
                        "scvtf" | "ucvtf" | "fcvt" if ins.operands.len() == 2 => {
                            let kind = if dest.starts_with('d') {
                                "double"
                            } else {
                                "float"
                            };
                            let sign = if op == "ucvtf" {
                                if ins.operands[1].starts_with('w') {
                                    "(uint)"
                                } else {
                                    "(ulong)"
                                }
                            } else {
                                ""
                            };
                            Some(format!("({kind}){sign}({a})"))
                        }
                        "fcvtzs" | "fcvtzu" if ins.operands.len() == 2 => Some(format!(
                            "Native.{op}{}({a})",
                            if dest.starts_with('x') { 64 } else { 32 }
                        )),
                        "fmov"
                            if ins.operands.get(1).is_some_and(|src| {
                                src.starts_with(['x', 'w']) != dest.starts_with(['x', 'w'])
                                    && !src.starts_with('#')
                            }) =>
                        {
                            Some(format!("Native.Bitcast_{}({a})", &dest[..1]))
                        }
                        "dup" if ins.operands.get(1).is_some_and(|name| name.contains('[')) => {
                            Some(a)
                        }
                        "fmov"
                            if dest.starts_with('s')
                                && ins.operands.get(1).is_some_and(|src| src.starts_with('#'))
                                && a.parse::<f32>().is_ok() =>
                        {
                            Some(format!("{a}F"))
                        }
                        "mov" | "fmov" => {
                            if op == "fmov"
                                && let Some(dst) = s.written(r)
                                && let Some(src) = ins.operands.get(1)
                                && let Some(id) = reg(src).and_then(|r| s.read(r))
                                && let Some(&(group, n)) = self.parts.get(&id)
                                && let Some((ty, _)) = self.aggregates.get(&group)
                                && let Some((bits, _)) = self.model.hfa(*ty)
                                && [src.as_str(), dest]
                                    .iter()
                                    .all(|v| v.starts_with(if bits == 32 { 's' } else { 'd' }))
                            {
                                self.parts.insert(dst, (group, n));
                            }
                            Some(a)
                        }
                        "movz" => Some(self.shifted(s, 1)),
                        "movn" | "mvn" => Some(format!("(~{})", self.shifted(s, 1))),
                        "movk" => {
                            let prev = self.get(s, r);
                            let n = ins
                                .operands
                                .get(2)
                                .and_then(|v| v.split_once(' '))
                                .and_then(|(_, v)| imm(v))
                                .unwrap_or(0);
                            Some(format!(
                                "(({prev} & ~(0xffffUL << {n})) | (0x{0:x}UL << {n}))",
                                imm(&a).unwrap_or(0)
                            ))
                        }
                        "adr" | "adrp" => Some(format!("{a}UL")),
                        "bic" | "orn" | "eon" => Some(format!(
                            "({a} {} ~{})",
                            match op {
                                "bic" => "&",
                                "orn" => "|",
                                _ => "^",
                            },
                            self.shifted(s, 2)
                        )),
                        "ror" => Some(format!(
                            "Native.{op}({}, {a}, {b})",
                            if dest.starts_with('w') { 32 } else { 64 }
                        )),
                        "madd" | "msub" => Some(format!(
                            "({} {} {a} * {b})",
                            third(),
                            if op == "madd" { "+" } else { "-" }
                        )),
                        "neg" | "fneg" => Some(format!("(-{})", self.shifted(s, 1))),
                        "fabs" => Some(format!("global::System.Math.Abs({a})")),
                        "sxtb" | "uxtb" | "sxth" | "uxth" | "sxtw" | "uxtw" => Some(format!(
                            "({})({a})",
                            match op {
                                "sxtb" => "sbyte",
                                "uxtb" => "byte",
                                "sxth" => "short",
                                "uxth" => "ushort",
                                "sxtw" => "int",
                                _ => "uint",
                            }
                        )),
                        "cset" if returns_bool() => Some(format!("({})", self.branch(s))),
                        "cset" => {
                            let dst = s.written(r).expect("CSET destination");
                            self.assign_bit(s, r, dst, self.branch(s), c);
                            return;
                        }
                        "csetm" => Some(format!("({} ? -1 : 0)", self.branch(s))),
                        "csel" | "fcsel" => {
                            if op == "fcsel"
                                && let Some(expr) = self.clamp(s)
                            {
                                Some(expr)
                            } else if op == "csel"
                                && let Some(expr) = self
                                    .converted_select(s, &a, &b)
                                    .or_else(|| self.borrowed_select(s, &a, &b))
                            {
                                Some(expr)
                            } else {
                                Some(format!("({} ? {a} : {b})", self.branch(s)))
                            }
                        }
                        "csinc" | "csneg" | "csinv" | "cinc" | "cneg" | "cinv" => {
                            if let Some(expr) = self.enum_increment(s, r) {
                                self.assign(s, r, expr, false, c);
                                return;
                            }
                            let unary = op.starts_with("cs");
                            let other = if unary { &b } else { &a };
                            let expr = if op.ends_with("inc") {
                                format!("{other} + 1")
                            } else if op.ends_with("neg") {
                                format!("-{other}")
                            } else {
                                format!("~{other}")
                            };
                            let cond = self.branch(s);
                            Some(if unary {
                                format!("({cond} ? {a} : {expr})")
                            } else {
                                format!("({cond} ? {expr} : {a})")
                            })
                        }
                        "sbfx" | "ubfx" | "sbfiz" | "ubfiz" => {
                            Some(format!("Native.{op}({a}, {b}, {})", third()))
                        }
                        "bfi" | "bfxil" => Some(format!(
                            "Native.{op}({}, {a}, {b}, {})",
                            self.get(s, r),
                            third()
                        )),
                        _ => None,
                    }
                }
            };
            if let Some(expr) = val {
                let widened = dest.starts_with('x')
                    && matches!(op, "lsl" | "add" | "sub" | "mul")
                    && !self.arithmetic_types.is_empty()
                    && s.inputs
                        .iter()
                        .any(|(_, v)| self.arithmetic_types.contains_key(v));
                if (long_product
                    || widened
                    || matches!(op, "lsr" | "asr")
                    || op.starts_with("fcvt"))
                    && r < crate::graph::SP
                    && !(op == "lsr" && returns_bool())
                    && let Some(id) = s.written(r)
                {
                    self.raw_integers.insert(id);
                    if dest.starts_with('x') {
                        self.wide_results.insert(id);
                    }
                    if matches!(op, "fcvtzs" | "fcvtzu") && ins.operands.len() == 3 {
                        self.arithmetic_types.insert(
                            id,
                            8 + 2 * u8::from(dest.starts_with('x')) + u8::from(op == "fcvtzu"),
                        );
                    }
                }
                self.assign(s, r, expr, false, c);
                return;
            }
        }
        self.opaque += 1;
        let mut args = String::new();
        for &(r, id) in &s.inputs {
            if r != MEM {
                let _ = write!(args, ", {}", self.values[id as usize]);
            }
        }
        c.body.push(format!(
            "Native.Execute(0x{:X}UL, \"{}\"{args});",
            ins.pc,
            ins.asm()
        ));
    }
}
