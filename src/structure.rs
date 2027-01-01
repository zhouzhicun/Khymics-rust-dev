//! Structure only single-entry regions. Keep edge-specific parallel copies
//! on the original path, including branches that become breaks or continues.
mod cascade;
pub(crate) mod cleanup;
mod converge;
use converge::CaseLayout;
mod diamonds;
mod edges;
mod islands;
mod schedule;
mod skip;
use crate::graph::{Block, Graph};
use std::collections::HashMap;

type Labels = dyn std::ops::Index<usize, Output = String>;

/// Key by original predecessor address and destination SSA id. Both
/// survive block renumbering when a lookup region is projected away.
pub(crate) type EdgeValues = HashMap<(u64, crate::graph::Id), String>;

struct View<'a> {
    edge_values: &'a EdgeValues,
    blocks: &'a [Block],
    index: &'a HashMap<u64, usize>,
}
use std::fmt::Write;

#[derive(Default, Clone)]
pub(crate) struct Code {
    /// Only for a proven metadata guard with a private initialization block
    /// and no live non-memory values escaping that block.
    pub metadata_guard: bool,
    /// One verified runtime throw, including its optional private factory.
    /// None of the component calls has a local handler.
    pub direct_throw: bool,
    /// Managed type of a result returned directly from a single-use X0 phi.
    pub return_kind: Option<u8>,
    pub shared_publication: bool,
    pub class_guard: bool,
    pub reload_guard: bool,
    pub indexed_marks: u8,
    /// Flexible layout credit from an inferred array store or a private
    /// dispatch read. Compare early and late spending on guard expansion.
    pub vector_savings: u16,
    /// Lower bound on removed text available for spelling out short exits.
    pub folded_bytes: u16,
    /// Bytes freed by eliminating proven static-area address copies.
    pub area_copies: u16,
    pub body: Vec<String>,
    pub switch: Option<String>,
    pub switch_default: Option<String>,
    pub condition: Option<String>,
    pub exit: Option<String>,
    pub external: Vec<(u64, String)>,
}
impl Code {
    // An ordinary call to a nonreturning native helper still has a
    // syntactic successor in C#. Alternatives must preserve that edge.
    fn open_exit(&self) -> bool {
        self.exit
            .as_deref()
            .is_some_and(|s| s.ends_with("// does not return"))
    }
}

// Most lines fit in the existing output buffer. Avoid a separate String for
// their indentation, including deeply nested switch arms.
fn indent(dst: &mut String, depth: usize) {
    const SPACES: &str = "                                ";
    let mut n = depth * 4;
    while n > SPACES.len() {
        dst.push_str(SPACES);
        n -= SPACES.len();
    }
    dst.push_str(&SPACES[..n]);
}
// Widths in UTF-8 bytes, excluding indentation. Only the label
// includes a newline because a transfer can share a line with a test.
fn jump_width(pc: u64) -> usize {
    "goto L_;".len() + (u64::BITS - pc.leading_zeros()).div_ceil(4).max(1) as usize
}
fn label_width(pc: u64) -> usize {
    jump_width(pc) - "goto L_;".len() + "L_:\n".len()
}

fn line(dst: &mut String, depth: usize, text: &str) {
    dst.reserve(depth * 4 + text.len() + 1);
    indent(dst, depth);
    dst.push_str(text);
    dst.push('\n');
}
#[derive(Clone, Copy)]
struct Guard<'a> {
    cond: &'a str,
    reverse: bool,
}

impl Guard<'_> {
    // Only remove a negation on a single Boolean leaf or invert a null
    // pattern. Relational opposites would mishandle unordered FP operands.
    fn predicate(self, dst: &mut String) {
        if !self.reverse {
            dst.push_str(self.cond);
            return;
        }
        let leaf = |x: &str| {
            !x.is_empty()
                && x.bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'@'))
        };
        if let Some(inner) = self
            .cond
            .strip_prefix("!(")
            .and_then(|s| s.strip_suffix(')'))
            .filter(|x| leaf(x))
        {
            dst.push_str(inner);
            return;
        }
        // Only the two bare operands of a statically bound identity test.
        // A compound expression beginning with the same call cannot be flipped.
        if let Some(test) = self.cond.strip_prefix('!')
            && let Some(args) = test
                .strip_prefix("object.ReferenceEquals(")
                .and_then(|s| s.strip_suffix(')'))
            && let Some((left, right)) = args.split_once(", ")
            && leaf(left)
            && leaf(right)
        {
            dst.push_str(test);
            return;
        }
        for (suffix, opposite) in [(" is not null", " is null"), (" is null", " is not null")] {
            if let Some(x) = self.cond.strip_suffix(suffix).filter(|x| leaf(x)) {
                dst.push_str(x);
                dst.push_str(opposite);
                return;
            }
        }
        dst.push_str("!(");
        dst.push_str(self.cond);
        dst.push(')');
    }

    fn emit(self, dst: &mut String, depth: usize, exit: Option<&str>) {
        dst.reserve(depth * 4 + self.cond.len() + 9 + exit.map_or(0, |s| s.len() + 1));
        indent(dst, depth);
        dst.push_str("if (");
        self.predicate(dst);
        dst.push(')');
        if let Some(exit) = exit {
            dst.push(' ');
            dst.push_str(exit);
        }
        dst.push('\n');
    }
}

fn statements(dst: &mut String, depth: usize, code: &Code) {
    for s in &code.body {
        line(dst, depth, s)
    }
    if let Some(s) = &code.exit {
        line(dst, depth, s)
    }
}

// Bound both nesting and lookahead. In particular, a series of forward jumps
// cannot turn a large method into quadratic searches or a deep call stack.
const MAX_DEPTH: usize = 4;
const MAX_ARM: usize = 12;
const MAX_LOOP: usize = 256;
const MAX_RETRY_BLOCKS: usize = 4096;
const DEFER_BLOCKS: usize = 16;

#[derive(Clone, Copy)]
struct Loop {
    header: usize,
    after: Option<usize>,
    through_inline: Option<usize>,
}

#[derive(Clone, Copy)]
struct Region {
    end: usize,
    // Control after the final statement. This differs from the physical
    // successor at the end of a diamond arm or inside a loop.
    then: Option<usize>,
    enclosing: Option<Loop>,
    depth: usize,
}
impl Region {
    // Relocating a protected exit can leave private throws and
    // suspensions between a guard and its continuation. Inlined blocks
    // have no text at their old positions. Stop at the region boundary
    // so an enclosing loop or arm still controls the continuation.
    fn next_visible(self, i: usize, inline: &[bool]) -> Option<usize> {
        let mut j = i + 1;
        while j < self.end && inline[j] {
            j += 1;
        }
        self.next(j)
    }

    fn next(self, end: usize) -> Option<usize> {
        if end == self.end {
            self.then
        } else {
            Some(end)
        }
    }
}

// Consider the usual layout first, then compact exits, then moving
// private blocks. The last candidate tightens remaining short transfers
// while sharing high-fanout throws. All choices keep the same CFG.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Style {
    Original,
    Cases, // Private switch arms with case labels aligned to the switch.
    Returns,
    Relocate,
    CompactArms,
    Guarded, // Compact branch braces and inline shared throw guards.
    Tight,
    Forward, // Tight guards and private arms, with cold blocks shared.
    Diamonds,
    Cascade,
    Brief, // A single guarded operation can share the test line.
}

// Only the first line of each statement gets the layout indentation.
// A pre-rendered nested region can contain additional lines of its own.
#[derive(Default)]
struct BodySize {
    bytes: usize,
    lines: usize,
    leading: usize,
    continued: usize,
    labels: usize,
}

fn indent_width(line: &str) -> usize {
    line.as_bytes().iter().take_while(|&&c| c == b' ').count()
}

fn measure_body(code: &Code) -> BodySize {
    let mut size = BodySize::default();
    for line in &code.body {
        size.bytes += line.len() + 1;
        size.lines += 1;
        size.leading = size.leading.max(indent_width(line));
        if line.as_bytes().contains(&b'\n') {
            for part in line.split('\n').skip(1) {
                size.lines += 1;
                size.labels += usize::from(is_label(part));
                size.continued = size.continued.max(indent_width(part));
            }
        }
    }
    size
}

#[derive(Clone, Copy)]
enum Mark {
    Label(usize),
    Skip {
        owner: usize,
        depth: u8,
        reverse: bool,
    },
    // End of a single-line test and start of its sole transfer. A guard
    // marker never spans a copy, a label, a loop transfer or a stop.
    // Absolute text positions and block indices stay full width.
    // Only indentation (bounded by the region depth) is stored inline.
    Guard {
        target: usize,
        padding: u8,
    },
    Body {
        index: usize,
        depth: u8,
    },
}
struct Writer<'a> {
    graph: &'a View<'a>,
    codes: &'a [Code],
    values: &'a Labels,
    edges: Option<&'a edges::Plan>,
    loop_ends: &'a [usize],
    inline: Vec<bool>,
    cleanup: bool,
    style: Style,
    track_guards: bool,
    initial_credit: usize,
    final_credit: usize,
    out: String,
    marks: Vec<(usize, Mark)>,
    sizes: &'a [BodySize],
    extra_bytes: usize,
    extra_lines: usize,
    embedded_labels: usize,
    deepest: usize,
    publication_depth: usize,
    labels: Vec<usize>,
    stops: Vec<schedule::Stop>,
    layout: Option<schedule::Layout>,
    // Do not change the scoring of candidate layouts when a jump over
    // inlined exits can be written as a break in the selected layout.
    breaks: Vec<usize>,
    // Only credit fallthroughs whose continuation is fixed by the CFG.
    // Private exits are inlined at their unique predecessor in every layout.
    // All other open exits must remain in their original outer sequence.
    pinned: usize,
    // Retry with parameter and cast guards only when a candidate
    // encountered a pair the ordinary guard merger left separate.
    extended: bool,
    compact: bool,
    cases: CaseLayout,
    more_cascades: bool,
}

impl Writer<'_> {
    // Keep a nonempty body as one newline in the layout buffer. Its
    // position is identified by a typed mark, never by parsing text.
    // This preserves both ordering and equality of all offsets used by
    // the scheduler, including labels next to a removable jump. The
    // actual statements are copied only when the winning layout is known.
    fn write_block(&mut self, i: usize, depth: usize) {
        let code = &self.codes[i];
        if code.shared_publication {
            self.publication_depth = self.publication_depth.max(4 * depth);
        }
        if self.sizes.is_empty() || code.body.is_empty() {
            statements(&mut self.out, depth, code);
            return;
        }
        let size = &self.sizes[i];
        self.extra_bytes += size.bytes + 4 * depth * code.body.len() - 1;
        self.extra_lines += size.lines - 1;
        self.embedded_labels += size.labels;
        self.deepest = self
            .deepest
            .max(size.leading + 4 * depth)
            .max(size.continued);
        self.marks.push((
            self.out.len(),
            Mark::Body {
                index: i,
                depth: u8::try_from(depth).expect("bounded region depth"),
            },
        ));
        self.out.push('\n');
        if let Some(s) = &code.exit {
            line(&mut self.out, depth, s);
        }
    }

    fn indentation(&self) -> usize {
        self.out
            .split_terminator('\n')
            .map(indent_width)
            .max()
            .unwrap_or_default()
            .max(self.deepest)
    }

    // Only allow incoming edges from the owning branch and the region itself.
    // For a loop, the header is outside this check and may have many entries.
    fn closed(&self, owner: usize, start: usize, end: usize) -> bool {
        self.graph.blocks[start..end].iter().all(|block| {
            block
                .preds
                .iter()
                .all(|&p| p == owner || (start..end).contains(&p))
        })
    }

    // An outlined arm can follow the final latch and still jump into
    // the body of a protected loop. Close the interval over predecessors,
    // never over an entry from before the header or outside the region.
    fn loop_end(&self, head: usize, limit: usize) -> Option<usize> {
        let mut end = self.loop_ends[head];
        if end <= head {
            return None;
        }
        // The extra candidate already runs on bounded graphs. Give
        // longer natural loops a chance without changing the closure test.
        let span = if self.style >= Style::Diamonds {
            4 * MAX_LOOP
        } else {
            MAX_LOOP
        };
        let mut i = head + 1;
        while i < end {
            if end > limit || end - head > span {
                return None;
            }
            for &p in &self.graph.blocks[i].preds {
                if p < head || p >= end && !(self.cleanup || self.style >= Style::Tight) {
                    return None;
                }
                end = end.max(p + 1);
            }
            i += 1;
        }
        (end <= limit).then_some(end)
    }

    fn edge(
        &mut self,
        from: usize,
        to: u64,
        depth: usize,
        next: Option<usize>,
        enclosing: Option<Loop>,
    ) {
        if let Some(index) = next
            .filter(|&i| self.graph.blocks[i].start == to)
            .or_else(|| {
                if self.graph.blocks[from].edges.first() == Some(&to) {
                    self.first_target(from)
                } else {
                    self.graph.index.get(&to).copied()
                }
            })
        {
            self.local_edge(from, index, depth, next, enclosing);
        } else {
            let exit = self.codes[from]
                .external
                .iter()
                .find(|(pc, _)| *pc == to)
                .expect("missing external transfer");
            line(&mut self.out, depth, &exit.1);
        }
    }

    // True only for a real goto, never a provisional break charge.
    fn local_edge(
        &mut self,
        from: usize,
        index: usize,
        depth: usize,
        next: Option<usize>,
        enclosing: Option<Loop>,
    ) -> bool {
        self.copies(depth, from, index);
        if self.inline[index] {
            self.write_block(index, depth);
            self.exit(depth, self.codes[index].exit.as_deref());
        } else if next != Some(index) {
            match enclosing {
                Some(l) if index == l.header => line(&mut self.out, depth, "continue;"),
                Some(l) if Some(index) == l.after => line(&mut self.out, depth, "break;"),
                Some(l) if l.after.is_some() && Some(index) == l.through_inline => {
                    line(&mut self.out, depth, "break;");
                    if !(self.cleanup || self.style >= Style::Tight) {
                        self.breaks.push(index);
                        self.labels[index] += 1;
                    }
                }
                _ => {
                    self.jump(depth, index);
                    return true;
                }
            }
        }
        false
    }

    // Return whether a closing brace can be joined to a following else.
    fn arm(&mut self, owner: usize, start: usize, end: usize, region: Region) -> bool {
        let d = region.depth;
        if self.style == Style::Brief && self.copy_arm(owner, start, end, region) {
            return false;
        }
        if self.embedded_arm(owner, start, end, region) {
            let mut depth = d + 1;
            if self.style == Style::Brief
                && self.fits_guard(self.out.len(), self.codes[start].body[0].len())
            {
                self.out.pop();
                self.out.push(' ');
                depth = 0;
            }
            self.write_block(start, depth);
            return false;
        }
        // arm() always immediately follows its own guard or else.
        // Join their opening brace without touching user statements.
        if matches!(
            self.style,
            Style::CompactArms
                | Style::Forward
                | Style::Guarded
                | Style::Diamonds
                | Style::Cascade
                | Style::Brief
        ) {
            let newline = self.out.pop();
            debug_assert_eq!(newline, Some('\n'));
            self.out.push_str(" {\n");
        } else {
            line(&mut self.out, d, "{");
        }
        self.copies(d + 1, owner, start);
        self.region(
            start,
            Region {
                end,
                depth: d + 1,
                ..region
            },
        );
        line(&mut self.out, d, "}");
        true
    }

    fn branch(&mut self, i: usize, cond: &str, t: usize, fall: u64, r: Region) -> Option<usize> {
        let g = self.graph;
        let taken = g.blocks[t].start;
        if self.compact
            && let Some(k) = self.outlined_diamond(i, t, fall, cond, r)
        {
            return Some(k);
        }
        if self.style >= Style::Cascade
            && let Some(k) = self.cascade(i, cond, t, fall, r)
        {
            return Some(k);
        }
        if self.style >= Style::Diamonds {
            if let Some(end) = self.short_tail(i, t, fall, cond, r) {
                return Some(end);
            }
            if let Some(end) = self.separated_diamond(i, t, fall, cond, r) {
                return Some(end);
            }
            // A guard can jump to a common throw instead of nesting
            // the entire remaining region under its inverse condition.
            if g.blocks[t].preds.len() >= 2
                && g.blocks[t].edges.is_empty()
                && self.codes[t].body.is_empty()
                && matches!(
                    self.codes[t].exit.as_deref(),
                    Some(NULL_THROW | ARRAY_THROW | RANGE_THROW)
                )
            {
                return None;
            }
        }
        // Longer arms can enclose an entire sequence of independent checks.
        // Try a flatter alternative before spending those indentation bytes
        // on the actual throw sites. The measured method remains the gate.
        let span = match (self.style, self.track_guards) {
            (Style::Cascade, true) => MAX_ARM / 3,
            (Style::Brief, _) if self.compact => 1,
            (Style::Brief, true) => MAX_ARM * 2 / 3,
            _ => MAX_ARM,
        };
        let a = i + 1;
        if r.depth >= MAX_DEPTH
            || t <= a
            || t > r.end
            // A complete private table can be longer than an ordinary
            // arm. Preserve the range check when the dispatched selector
            // is a reload and must not execute on the default path.
            || t - a > span && !(t - a <= MAX_LOOP && r.depth + 2 <= MAX_DEPTH
                && g.blocks[a].switch.is_some()
                && self.table_regions(a,r,true).is_some_and(|(join,_)|join==t))
            || g.blocks[a].start != fall
            || self.inline[t]
            || self.inline[a]
            || r.next(t) != Some(t)
            || !self.closed(i, a, t)
        {
            return None;
        }
        let d = r.depth;
        // A branch over a second private arm to a common successor.
        // The second arm cannot have an entrance from inside the first.
        if g.blocks[t - 1].edges.len() == 1
            && let Some(join) = self.first_target(t - 1)
            && join > t
            && join <= r.end
            && join - t <= span
            && r.next(join) == Some(join)
            && self.closed(i, t, join)
        {
            let arms = Region {
                then: Some(join),
                ..r
            };
            Guard {
                cond,
                reverse: false,
            }
            .emit(&mut self.out, d, None);
            let braced = self.arm(i, t, join, arms);
            if braced
                && matches!(
                    self.style,
                    Style::Forward
                        | Style::Guarded
                        | Style::Diamonds
                        | Style::Cascade
                        | Style::Brief
                )
            {
                self.out.pop();
                self.out.push_str(" else\n");
            } else {
                line(&mut self.out, d, "else");
            }
            self.arm(i, a, t, arms);
            return Some(join);
        }

        // A direct path to the join may have its own copies. Keep the
        // original positive condition for this single (tuple) assignment.
        // If the private arm always exits, emit those copies after the guard.
        let has_phis = g.blocks[t].phis.iter().any(|p| p.reg != crate::graph::MEM);
        let reaches_join = has_phis && g.blocks[a..t].iter().any(|b| b.edges.contains(&taken));
        let arm = Region { then: Some(t), ..r };
        if reaches_join {
            let position = self.out.len();
            Guard {
                cond,
                reverse: false,
            }
            .emit(&mut self.out, d, None);
            let body = self.out.len();
            self.copies(d + 1, i, t);
            if self.out.len() != body {
                if self.style == Style::Brief {
                    self.join_copy(body, d + 1);
                }
                line(&mut self.out, d, "else");
                self.arm(i, a, t, arm);
                return Some(t);
            }
            self.out.truncate(position);
        }
        Guard {
            cond,
            reverse: true,
        }
        .emit(&mut self.out, d, None);
        self.arm(i, a, t, arm);
        if has_phis && !reaches_join {
            self.copies(d, i, t);
        }
        Some(t)
    }

    // Layout alone is not evidence for a common continuation. Every case
    // must own a forward region with one entry, and every final edge must
    // agree on the same continuation. Never consume a loop or another table.
    fn switch_arms(&self, i: usize, r: Region) -> Option<(usize, HashMap<usize, usize>)> {
        self.table_regions(i, r, false)
    }

    fn table_regions(
        &self,
        i: usize,
        r: Region,
        shared: bool,
    ) -> Option<(usize, HashMap<usize, usize>)> {
        let g = self.graph;
        let sw = g.blocks[i].switch.as_ref()?;
        if r.depth + if shared { 1 } else { 2 } > MAX_DEPTH
            || sw.residual
            || !(2..=MAX_LOOP).contains(&sw.cases.len())
        {
            return None;
        }
        let mut starts = sw
            .cases
            .iter()
            .map(|(pc, _)| g.index.get(pc).copied())
            .collect::<Option<Vec<_>>>()?;
        starts.sort_unstable();
        if starts.first().copied()? != i + 1 || starts[1] > r.end {
            return None;
        }
        let &[pc] = g.blocks[starts[1] - 1].edges.as_slice() else {
            return None;
        };
        let join = *g.index.get(&pc)?;
        if join <= starts[1]
            || join > r.end
            || r.next(join) != Some(join)
            || join - i > MAX_LOOP
            || self.inline[join]
            || *starts.last()? > join
        {
            return None;
        }
        if starts.last() == Some(&join) {
            starts.pop();
        }
        let suffix = join - 1;
        if shared {
            // Some case paths share the final assignment block. Its only
            // incoming edges must be the final edges of private arms. Do
            // not replicate labels, declarations or nested control flow.
            let tail = &g.blocks[suffix];
            let code = &self.codes[suffix];
            if *starts.last()? >= suffix
                || tail.edges != [pc]
                || tail.switch.is_some()
                || !(2..=4).contains(&tail.preds.len())
                || self.inline[suffix]
                || self.labels[suffix] != 0
                || code.class_guard
                || code.metadata_guard
                || code.shared_publication
                || code.exit.is_some()
                || code.condition.is_some()
                || code.switch.is_some()
                || !code.external.is_empty()
                || code.body.len() > 2
                || code.body.iter().any(|s| {
                    s.len() > 160
                        || s.contains(['{', '}', '\n'])
                        || !s.ends_with(';')
                        || !s.split_once(" = ").is_some_and(|(lhs, _)| {
                            lhs.starts_with("__") && !lhs.contains(' ')
                                || lhs.starts_with('(') && lhs.contains(").")
                        })
                })
            {
                return None;
            }
            starts.push(suffix);
        } else {
            starts.push(join);
        }
        let mut arms = HashMap::with_capacity(starts.len() - 1);
        for pair in starts.windows(2) {
            let [a, end] = [pair[0], pair[1]];
            if end - a > MAX_ARM
                || (g.blocks[end - 1].edges != [pc]
                    && !(shared && g.blocks[end - 1].edges == [g.blocks[suffix].start]))
            {
                return None;
            }
            for k in a..end {
                let b = &g.blocks[k];
                if self.inline[k]
                    || b.switch.is_some()
                    || self.codes[k].exit.is_some()
                    || b.preds
                        .iter()
                        .any(|&p| if k == a { p != i } else { p < a || p >= k })
                {
                    return None;
                }
                if k + 1 == end {
                    continue;
                }
                if b.edges.last() != Some(&g.blocks[k + 1].start) {
                    return None;
                }
                if self.codes[k].class_guard || self.codes[k].metadata_guard {
                    if k + 2 >= end || b.edges[0] != g.blocks[k + 2].start {
                        return None;
                    }
                } else if let [out, _] = b.edges.as_slice()
                    && g.index.get(out).is_some_and(|t| {
                        (i..=join).contains(t) || r.enclosing.is_some_and(|l| l.after == Some(*t))
                    })
                {
                    return None;
                }
            }
            arms.insert(a, end);
        }
        if shared
            && !g.blocks[suffix]
                .preds
                .iter()
                .all(|p| arms.values().any(|end| *end == p + 1))
        {
            return None;
        }
        Some((join, arms))
    }

    // Instruction scheduling may place an unrelated block between cases
    // (e.g. the resume path of an async method). Claim just the single-block
    // arms owned by this switch, without moving that other path or the join.
    fn scattered_arms(&self, i: usize, r: Region) -> Option<(usize, HashMap<usize, usize>)> {
        let g = self.graph;
        let sw = g.blocks[i].switch.as_ref()?;
        if r.depth + 2 > MAX_DEPTH
            || r.enclosing.is_some()
            || sw.residual
            || !(2..=MAX_LOOP).contains(&sw.cases.len())
        {
            return None;
        }
        let [target] = g.blocks.get(i + 1)?.edges.as_slice() else {
            return None;
        };
        let join = *g.index.get(target)?;
        // A gap must separate at least two private destinations. Use the
        // existing region rule for a contiguous run ending at its join.
        // Unlike a contiguous switch, this emits an explicit jump to
        // the join. The enclosing guard may end at the start of the gap.
        // Only claim blocks with no predecessors outside this dispatch.
        if join <= i || join - i > MAX_LOOP || join - i <= sw.cases.len() + 1 || self.inline[join] {
            return None;
        }
        let mut arms = HashMap::with_capacity(sw.cases.len());
        for (pc, _) in &sw.cases {
            let a = *g.index.get(pc)?;
            let b = &g.blocks[a];
            let code = &self.codes[a];
            if !(i + 1..join).contains(&a)
                || b.edges != [*target]
                || self.inline[a]
                || b.preds != [i]
                || b.switch.is_some()
                || code.exit.is_some()
                || code.condition.is_some()
                || code.metadata_guard
                || code.class_guard
            {
                return None;
            }
            arms.insert(a, a + 1);
        }
        if !arms.contains_key(&(i + 1)) || arms.len() != sw.cases.len() {
            return None;
        }
        Some((join, arms))
    }

    // A non-adjacent private case can be spliced into the switch even
    // when other arms have different continuations. Keep its explicit
    // outgoing jump and the copies from that exact predecessor. The
    // last candidate also handles an outlined private block beyond an
    // if arm. A loop, secondary entry or fallthrough still blocks motion.
    // Reaching the physical arm end never implies a shared continuation.
    fn private_case(&mut self, i: usize, pc: u64, r: Region) -> Option<()> {
        let g = self.graph;
        let a = *g.index.get(&pc)?;
        let compact = matches!(
            self.style,
            Style::Cases | Style::Forward | Style::Diamonds | Style::Cascade | Style::Brief
        );
        let depth = r.depth + if compact { 1 } else { 2 };
        if depth > MAX_DEPTH
            || r.enclosing.is_some()
            || a <= i + 1
            || a >= r.end && self.style < Style::Diamonds
            || self.inline[a]
            || self.labels[a] != 0
        {
            return None;
        }
        let b = &g.blocks[a];
        let code = &self.codes[a];
        let &[target] = b.edges.as_slice() else {
            return None;
        };
        let end = *g.index.get(&target)?;
        if end <= i
            || end == a
            || end == a + 1
            || (!compact && end < a)
            || end >= r.end && self.style < Style::Diamonds
            || self.inline[end]
            || b.preds != [i]
            || !b.phis.is_empty() && (!compact || b.phis.iter().any(|p| p.reg != crate::graph::MEM))
            || b.switch.is_some()
            || code.exit.is_some()
            || code.condition.is_some()
            || code.class_guard
            || code.metadata_guard
        {
            return None;
        }
        // A compact case moves by one indent instead of two. Keep
        // room for the outgoing copy and a label. The final check
        // accounts for the entire rendered method, including switches.
        let lines = code.body.len()
            + 1
            + usize::from(
                g.blocks[end]
                    .phis
                    .iter()
                    .any(|p| p.reg != crate::graph::MEM),
            );
        let digits = (u64::BITS - pc.leading_zeros()).div_ceil(4) as usize;
        let (cost, credit) = if compact {
            (4, 4 * r.depth)
        } else {
            (8, 4 * depth)
        };
        if cost * lines > credit + 13 + 2 * digits
            && !(self.style >= Style::Cascade
                && lines <= 16
                && g.blocks[i]
                    .switch
                    .as_ref()
                    .is_some_and(|t| t.cases.len() >= 4))
        {
            return None;
        }
        self.write_block(a, depth);
        if compact && r.next(i + 1) == Some(end) {
            self.copies(depth, a, end);
            line(&mut self.out, depth, "break;");
        } else {
            self.edge(a, target, depth, None, None);
        }
        self.inline[a] = true;
        Some(())
    }

    // The range test and dispatch can become a single switch only if
    // selecting the default never runs any part of the dispatch block.
    // Keep its predecessor identity for all default-side parallel copies.
    fn switch_default(&self, i: usize, r: Region) -> Option<u64> {
        let g = self.graph;
        let a = i + 1;
        let [taken, fall] = g.blocks[i].edges.as_slice() else {
            return None;
        };
        if a >= r.end || self.codes[i].condition.is_none() || self.codes[i].class_guard {
            return None;
        }
        let b = &g.blocks[a];
        let dispatch = b.switch.as_ref()?;
        let code = &self.codes[a];
        if !dispatch.direct_guard
            || dispatch.residual
            || *fall != b.start
            || b.preds != [i]
            || !b.phis.is_empty()
            || !code.body.is_empty()
            || code.exit.is_some()
            || code.class_guard
            || code.metadata_guard
            || code.condition.is_some()
        {
            return None;
        }
        // A previously structured short branch can already reach its join
        // with no goto. Do not make its default jump over an arm.
        if let Some(&t) = g.index.get(taken)
            && t > a + 1
            && t <= r.end
            && t - a <= MAX_ARM
            && !self.inline[t]
            && r.next(t) == Some(t)
            && self.closed(i, a, t)
            && !self.switch_arms(a, r).is_some_and(|(join, _)| join == t)
        {
            return None;
        }
        if r.enclosing
            .is_some_and(|l| l.after.is_some() && l.after.as_ref() == g.index.get(taken))
        {
            return None;
        }
        Some(*taken)
    }

    // A pure header whose two edges need no copies can become the
    // loop condition. Back-edge assignments still happen at the latch.
    fn pretest(&self, head: usize, end: usize, limit: usize) -> Option<Guard<'_>> {
        if head + 1 >= end || end >= limit || self.inline[head + 1] || self.inline[end] {
            return None;
        }
        let code = &self.codes[head];
        if !code.body.is_empty()
            || code.exit.is_some()
            || code.switch.is_some()
            || !code.external.is_empty()
            || code.metadata_guard
            || code.class_guard
            || code.reload_guard
        {
            return None;
        }
        let blocks = self.graph.blocks;
        let [yes, no] = blocks[head].edges.as_slice() else {
            return None;
        };
        let body = &blocks[head + 1];
        let after = &blocks[end];
        if body
            .phis
            .iter()
            .chain(&after.phis)
            .any(|p| p.reg != crate::graph::MEM)
        {
            return None;
        }
        let reverse = if *yes == body.start && *no == after.start {
            false
        } else if *no == body.start && *yes == after.start {
            true
        } else {
            return None;
        };
        Some(Guard {
            cond: code.condition.as_deref()?,
            reverse,
        })
    }

    fn region(&mut self, mut i: usize, r: Region) {
        let d = r.depth;
        let g = self.graph;
        while i < r.end {
            if self.inline[i] {
                i += 1;
                continue;
            }
            if !r.enclosing.is_some_and(|l| l.header == i) {
                self.marks.push((self.out.len(), Mark::Label(i)));
                if d < MAX_DEPTH
                    && let Some(end) = self.loop_end(i, r.end)
                {
                    // Private cold throws may be placed between the latch
                    // and its normal continuation. They only exist at their
                    // uses. A break falls through to the next emitted block.
                    let mut after = end;
                    while after < r.end && self.inline[after] {
                        after += 1;
                    }
                    let mut opening = String::from("while (");
                    // An intervening private throw/return already inlined at
                    // its uses is not the physical post-loop continuation.
                    let start = if i + 1 < end
                        && let Some(guard) = self.pretest(i, after, r.end)
                    {
                        guard.predicate(&mut opening);
                        i + 1
                    } else {
                        opening.push_str("true");
                        i
                    };
                    opening.push(')');
                    if matches!(
                        self.style,
                        Style::Guarded | Style::Forward | Style::Cascade | Style::Brief
                    ) {
                        opening.push_str(" {");
                        line(&mut self.out, d, &opening);
                    } else {
                        line(&mut self.out, d, &opening);
                        line(&mut self.out, d, "{");
                    }
                    self.region(
                        start,
                        Region {
                            end,
                            then: Some(i),
                            enclosing: Some(Loop {
                                header: i,
                                after: r.next(end),
                                through_inline: if after > end { r.next(after) } else { None },
                            }),
                            depth: d + 1,
                        },
                    );
                    line(&mut self.out, d, "}");
                    i = end;
                    continue;
                }
            }
            let code = &self.codes[i];
            self.write_block(i, d);
            self.exit(d, code.exit.as_deref());
            // No method-level stop can split this pair. Keep the original
            // successor (or the open method tail) physically adjacent.
            if d == 1
                && code.open_exit()
                && g.blocks[i].edges.is_empty()
                && (i + 1 == r.end || !self.inline[i + 1])
            {
                self.pinned += 1;
            }
            if code.metadata_guard {
                // Preserve the original block distances for region selection.
                // The arm is private and has no live register outputs. At a
                // region boundary still transfer to the actual continuation.
                let join = i + 2;
                debug_assert_eq!(g.blocks[i].edges[0], g.blocks[join].start);
                // The join may be a shared return emitted only at its uses.
                // Route it through edge() even when physically adjacent.
                let next = if join <= r.end { r.next(join) } else { None };
                self.edge(i, g.blocks[join].start, d, next, r.enclosing);
                i = join;
                continue;
            }
            let default = self.switch_default(i, r);
            if default.is_some() {
                i += 1;
            }
            let code = &self.codes[i];
            let next = r.next(i + 1);
            if code.class_guard {
                // Enter the verified idempotent init helper on either path.
                self.edge(i, g.blocks[i].edges[1], d, next, r.enclosing);
            } else if let Some(dispatch) = &g.blocks[i].switch {
                let value = code.switch.as_deref().expect("missing jump table selector");
                indent(&mut self.out, d);
                if self.style == Style::Brief {
                    let _ = writeln!(self.out, "switch (unchecked((uint)({value}))) {{");
                } else {
                    let _ = writeln!(self.out, "switch (unchecked((uint)({value})))");
                    line(&mut self.out, d, "{");
                }
                let chains = self.copy_arms(i, r);
                let mut suffix = None;
                let contiguous = self.switch_arms(i, r).or_else(|| {
                    let (join, arms) = self.table_regions(i, r, true)?;
                    suffix = Some(join - 1);
                    Some((join, arms))
                });
                let scattered = contiguous.is_none();
                let regular = contiguous.or_else(|| self.scattered_arms(i, r));
                let arms = if regular.is_none() && self.cases != CaseLayout::Standard {
                    self.converging_cases(i, r)
                } else {
                    regular
                };
                let grouped = scattered && self.cases != CaseLayout::Standard;
                let next = chains
                    .as_ref()
                    .map(|a| a.join)
                    .or_else(|| arms.as_ref().map(|(j, _)| *j))
                    .or(next);
                // The unsigned range check remains in the predecessor. Shared
                // labels run exactly one set of copies per distinct edge.
                let label_depth = if suffix.is_some()
                    || self.style == Style::Brief
                    || arms.is_none()
                        && matches!(
                            self.style,
                            Style::Cases | Style::Forward | Style::Diamonds | Style::Cascade
                        ) {
                    d
                } else {
                    d + 1
                };
                let body_depth = label_depth + 1;
                for (pc, labels) in &dispatch.cases {
                    for case in labels {
                        indent(&mut self.out, label_depth);
                        let _ = writeln!(self.out, "case {case}:");
                    }
                    if let Some(arms) = &chains {
                        self.out.pop();
                        self.out.push(' ');
                        line(&mut self.out, 0, &arms.transfers[pc]);
                        continue;
                    }
                    // A break here exits the switch, never the enclosing loop.
                    let enclosing = r.enclosing.map(|l| Loop { after: None, ..l });
                    if let Some((_, ends)) = &arms
                        && let Some(&start) = g.index.get(pc)
                        && let Some(&end) = ends.get(&start)
                    {
                        self.copies(body_depth, i, start);
                        let tail = suffix.filter(|&k| self.first_target(end - 1) == Some(k));
                        self.region(
                            start,
                            Region {
                                end,
                                then: tail.or(next),
                                enclosing,
                                depth: body_depth,
                            },
                        );
                        if let Some(k) = tail {
                            // Each selected arm has executed its own phi
                            // transfers. Execute the short shared suffix once
                            // and only then transfer the suffix's outgoing edge.
                            self.write_block(k, body_depth);
                            self.copies(body_depth, k, k + 1);
                        }
                        // A private terminal arm may have returned through
                        // the ordinary inline-exit machinery.
                        if !grouped || self.first_target(end - 1) == next {
                            line(&mut self.out, body_depth, "break;");
                        }
                        continue;
                    }
                    if arms.is_none()
                        && !dispatch.residual
                        && self.private_case(i, *pc, r).is_some()
                    {
                        continue;
                    }
                    // Keep a case containing only a transfer on one line.
                    // The switch still owns break, even inside a loop.
                    if self.style == Style::Brief
                        && !labels.is_empty()
                        && let Some(&j) = g.index.get(pc)
                        && !self.inline[j]
                        && Some(j) != next
                        && g.blocks[j].phis.iter().all(|p| p.reg == crate::graph::MEM)
                    {
                        self.out.pop();
                        self.out.push(' ');
                        self.local_edge(i, j, 0, None, enclosing);
                        continue;
                    }
                    self.edge(i, *pc, body_depth, next, enclosing);
                    if let Some(j) = next
                        && g.blocks[j].start == *pc
                        && !self.inline[j]
                    {
                        line(&mut self.out, body_depth, "break;");
                    }
                }
                if let Some(target) = default {
                    line(&mut self.out, label_depth, "default:");
                    let enclosing = r.enclosing.map(|l| Loop { after: None, ..l });
                    self.edge(i - 1, target, body_depth, next, enclosing);
                    if let Some(j) = next
                        && g.blocks[j].start == target
                        && !self.inline[j]
                    {
                        line(&mut self.out, body_depth, "break;");
                    }
                } else if dispatch.residual {
                    line(&mut self.out, label_depth, "default:");
                    line(
                        &mut self.out,
                        body_depth,
                        code.switch_default
                            .as_deref()
                            .expect("missing residual jump"),
                    );
                } else {
                    // Only a proven range guard makes the default impossible.
                    line(
                        &mut self.out,
                        label_depth,
                        "default: throw new System.InvalidOperationException(); // unreachable after range check",
                    );
                }
                line(&mut self.out, d, "}");
                if let Some(arms) = chains {
                    self.cases = CaseLayout::Joined;
                    self.inline[i + 1..arms.join].fill(true);
                    i = arms.join;
                    continue;
                }
                if let Some((join, ends)) = arms {
                    if scattered {
                        // Per-edge copies are already in each case. Transfer
                        // directly to the join without re-running any copy.
                        for (start, end) in ends {
                            self.inline[start..end].fill(true);
                        }
                        if !grouped || r.next_visible(i, &self.inline) != Some(join) {
                            self.jump(d, join);
                        }
                        i += 1;
                    } else {
                        i = join;
                    }
                    continue;
                }
            } else if let (Some(cond), [taken, fall]) =
                (&code.condition, g.blocks[i].edges.as_slice())
            {
                // Reuse this lookup for region discovery, motion, compact
                // guards and edge copies. A reversed guard uses the other arm.
                let target = self.first_target(i);
                if let Some(t) = target
                    && let Some(end) = self.branch(i, cond, t, *fall, r)
                {
                    i = end;
                    continue;
                }
                // A back edge from the latch can fall through the closing
                // brace. Test the exit first, keeping each set of copies local.
                let reverse = next.is_some_and(|n| g.blocks[n].start == *taken);
                let guard = Guard { cond, reverse };
                let next = if self.cleanup {
                    r.next_visible(i, &self.inline)
                } else {
                    next
                };
                let (yes, no, arm) = if reverse {
                    (*fall, *taken, g.index.get(fall).copied())
                } else {
                    (*taken, *fall, target)
                };
                if self.style >= Style::Relocate
                    && let Some(t) = arm
                    && self.move_guard(i, guard, t, no, r).is_some()
                {
                    i += 1;
                    continue;
                }
                if let Some(t) = arm
                    && self.inline[t]
                    && let Some(exit) = self.codes[t].exit.as_deref()
                    && (exit == NULL_THROW
                        || self.style >= Style::Returns && exit == "return;"
                        || self.style == Style::Brief
                            && !cond.contains("//")
                            && !cond.contains('\n')
                            && d * 4 + cond.len() + 10 + exit.len() <= 120
                            && plain_return(exit)
                        || self.style >= Style::Relocate
                            && matches!(exit, RANGE_THROW | ARRAY_THROW))
                    && self.codes[t].body.is_empty()
                    && g.blocks[t].phis.iter().all(|p| p.reg == crate::graph::MEM)
                {
                    guard.emit(&mut self.out, d, Some(exit));
                    self.edge(i, no, d, next, r.enclosing);
                    i += 1;
                    continue;
                }
                // A bare local transfer is one statement. Keep braces around
                // copies, external tails, and moved terminals (possibly many
                // statements even when their text occupies a single line).
                let bare = arm.is_some_and(|j| {
                    !self.inline[j] && g.blocks[j].phis.iter().all(|p| p.reg == crate::graph::MEM)
                });
                let start = self.out.len();
                guard.emit(&mut self.out, d, None);
                // Only join a guard to a single jump with no copies. Leave
                // space for the longest label, indentation and negation.
                let short = (self.style >= Style::Guarded || self.track_guards)
                    && bare
                    && d * 4 + cond.len() <= 86
                    && !cond.contains('\n')
                    && !cond.contains("//");
                let compact = self.style >= Style::Guarded && short;
                if compact {
                    self.out.pop();
                    self.out.push(' ');
                }
                if !bare {
                    if matches!(
                        self.style,
                        Style::Forward
                            | Style::Guarded
                            | Style::Diamonds
                            | Style::Cascade
                            | Style::Brief
                    ) {
                        self.out.pop();
                        self.out.push_str(" {\n");
                    } else {
                        line(&mut self.out, d, "{");
                    }
                }
                if let Some(j) = arm {
                    // The private terminal is the guarded arm. If its
                    // native call were to return, it would take exactly the
                    // other edge below, including that edge's phi copies.
                    if self.inline[j]
                        && self.codes[j].open_exit()
                        && g.blocks[j].edges.is_empty()
                        && g.blocks[j].preds == [i]
                        && yes != no
                    {
                        self.pinned += 1;
                    }
                    let split = self.out.len() - 1;
                    let depth = if compact { 0 } else { d + 1 };
                    let jump = self.local_edge(i, j, depth, None, r.enclosing);
                    if jump
                        && cond.len() <= 100
                        && !cond.contains(['\n', '\r'])
                        && !cond.contains("//")
                    {
                        self.marks.push((
                            start,
                            Mark::Skip {
                                owner: i,
                                depth: d as u8,
                                reverse,
                            },
                        ));
                    }
                    if self.track_guards
                        && short
                        && jump
                        && self.codes[j]
                            .exit
                            .as_ref()
                            .is_none_or(|exit| d * 4 + cond.len() + 10 + exit.len() <= 120)
                    {
                        self.marks.push((
                            split,
                            Mark::Guard {
                                target: j,
                                padding: u8::try_from(depth * 4).expect("bounded guard padding"),
                            },
                        ));
                    }
                } else {
                    self.edge(i, yes, d + 1, None, r.enclosing);
                }
                if !bare {
                    line(&mut self.out, d, "}");
                }
                self.edge(i, no, d, next, r.enclosing);
            } else if let [t] = g.blocks[i].edges.as_slice()
                && (self.style < Style::Relocate || self.move_jump(i, r).is_none())
            {
                let next = if self.cleanup || self.style >= Style::Tight {
                    r.next_visible(i, &self.inline)
                } else {
                    next
                };
                self.edge(i, *t, d, next, r.enclosing);
            }
            i += 1;
        }
    }

    fn cost(&self) -> (usize, usize) {
        // Use control-flow events, not substrings in arbitrary literals.
        let mut bytes =
            self.out.len() + self.extra_bytes - self.layout.as_ref().map_or(0, |p| p.removed_bytes);
        for &i in &self.breaks {
            // Keep the old selection score until the layout wins.
            // actual_size removes these provisional charges before any
            // guard can spend real bytes saved by joining two lines.
            bytes += jump_width(self.graph.blocks[i].start) - "break;".len();
        }
        let mut jumps = 0;
        for (i, &n) in self.labels.iter().enumerate() {
            if n != 0 {
                bytes += label_width(self.graph.blocks[i].start);
                jumps += n;
            }
        }
        (jumps, bytes)
    }

    fn lines(&self) -> usize {
        self.extra_lines + self.out.bytes().filter(|&b| b == b'\n').count()
            - self.layout.as_ref().map_or(0, |p| p.removed_lines)
            + self.labels.iter().filter(|&&n| n > 0).count()
    }
}

#[cfg(test)]
pub(crate) fn structure(graph: &Graph, codes: &[Code], values: &Labels) -> String {
    render(
        &View {
            blocks: &graph.blocks,
            index: &graph.index,
            edge_values: &EdgeValues::new(),
        },
        codes,
        values,
    )
    .finish()
}

pub(crate) fn original(
    g: &Graph,
    codes: &[Code],
    values: &Labels,
    edge_values: &EdgeValues,
) -> skip::Scheduled {
    render(
        &View {
            blocks: &g.blocks,
            index: &g.index,
            edge_values,
        },
        codes,
        values,
    )
}

// Removing impossible edges changes the set of available regions.
// Keep the previous layout if the new nesting or transfers cost more.
pub(crate) fn compact_body(old: &str, new: &str, saved: usize) -> bool {
    if new.len() > old.len() + saved {
        return false;
    }
    let measure = |text: &str| (Shape::text(text), text.matches("goto L_").count());
    let (a, x) = measure(old);
    let (b, y) = measure(new);
    b.depth <= a.depth && b.lines <= a.lines && y <= x
}

/// Only the rendering view changes. Original instruction ranges, SSA, and
/// branch addresses are retained for dumps and recovery metrics.
pub(crate) fn projected(
    g: &Graph,
    codes: Vec<Code>,
    values: &Labels,
    plan: &crate::infer::lookup::LookupPlan,
    edge_values: &EdgeValues,
) -> String {
    prepare(g, codes, values, plan, edge_values).finish()
}

pub(crate) fn prepare(
    g: &Graph,
    codes: Vec<Code>,
    values: &Labels,
    plan: &crate::infer::lookup::LookupPlan,
    edge_values: &EdgeValues,
) -> skip::Scheduled {
    if plan.redirect.is_empty() && plan.fallthrough.is_empty() {
        return original(g, &codes, values, edge_values);
    }
    let mut remap = vec![usize::MAX; g.blocks.len()];
    let mut blocks = Vec::new();
    let mut kept = Vec::new();
    for (i, code) in codes.into_iter().enumerate() {
        if !plan.skip[i] {
            remap[i] = blocks.len();
            let mut b = g.blocks[i].clone();
            if !plan.fallthrough.is_empty() {
                if plan.fallthrough[i] {
                    b.edges.remove(0);
                }
                let keep = |p: usize| !plan.fallthrough[p] || g.blocks[p].edges[0] != b.start;
                b.preds.retain(|&p| keep(p));
                for phi in &mut b.phis {
                    phi.args.retain(|(p, _)| p.is_none_or(keep));
                }
            }
            blocks.push(b);
            kept.push(code);
        }
    }
    for (&head, &join) in &plan.redirect {
        blocks[remap[head]].edges = vec![g.blocks[join].start];
        let target = &mut blocks[remap[join]];
        target.preds = vec![head];
        target.phis.clear();
    }
    let mut index = HashMap::with_capacity(blocks.len());
    for (i, b) in blocks.iter_mut().enumerate() {
        index.insert(b.start, i);
        for p in &mut b.preds {
            *p = remap[*p];
            debug_assert_ne!(*p, usize::MAX);
        }
        for phi in &mut b.phis {
            for (pred, _) in &mut phi.args {
                if let Some(p) = pred {
                    *p = remap[*p];
                }
            }
        }
    }
    render(
        &View {
            blocks: &blocks,
            index: &index,
            edge_values,
        },
        &kept,
        values,
    )
}

pub(crate) const RANGE_THROW: &str = "throw new System.IndexOutOfRangeException();";
pub(crate) const ARRAY_THROW: &str = "throw new global::System.ArrayTypeMismatchException();";
const NULL_THROW: &str = "throw new System.NullReferenceException();";
fn bare_null_throw(code: &Code, b: &Block) -> bool {
    code.exit.as_deref() == Some(NULL_THROW)
        && code.body.is_empty()
        && b.phis.iter().all(|p| p.reg == crate::graph::MEM)
}

fn render(graph: &View<'_>, codes: &[Code], values: &Labels) -> skip::Scheduled {
    render_region(graph, codes, values, false)
}

fn render_region(
    graph: &View<'_>,
    codes: &[Code],
    values: &Labels,
    cleanup: bool,
) -> skip::Scheduled {
    // Small regions often need just one layout. Avoid a second table
    // and an extra copy into the final buffer in this common case.
    render_layout(
        graph,
        codes,
        values,
        cleanup,
        graph.blocks.len() >= DEFER_BLOCKS,
    )
}

fn plain_return(exit: &str) -> bool {
    if exit == "return;" {
        return true;
    }
    let Some(value) = exit
        .strip_prefix("return ")
        .and_then(|v| v.strip_suffix(';'))
    else {
        return false;
    };
    let word = |v: &str| {
        !v.is_empty() && v.len() <= 40 && v.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
    };
    if word(value) {
        return true;
    }
    // Only the exact narrow conversion emitted for one register. Reject
    // calls, field accesses and any embedded expression or side effect.
    value.len() <= 40
        && value
            .strip_prefix("unchecked((")
            .and_then(|s| s.strip_suffix("))"))
            .and_then(|s| s.split_once(")("))
            .is_some_and(|(ty, v)| {
                matches!(ty, "char" | "sbyte" | "byte" | "short" | "ushort") && word(v)
            })
}

#[derive(Default, Clone, Copy)]
struct GuardBudget {
    early: usize,
    late: usize,
    vectors: usize,
}
impl GuardBudget {
    fn include(&mut self, c: &Code) {
        // A shared publication or reload removes a pair of edges. For
        // an indexed barrier count only the helper, never its argument.
        self.early += usize::from(c.reload_guard || c.shared_publication) * 2 * NULL_THROW.len()
            + usize::from(c.indexed_marks) * "Native.il2cpp_codegen_write_barrier_dirty();".len()
            + usize::from(c.folded_bytes);
        self.late += usize::from(c.area_copies);
        self.vectors += usize::from(c.vector_savings);
    }
    fn may_retry(self, track_guards: bool, n: usize) -> bool {
        track_guards && self.vectors != 0 && (2..=MAX_RETRY_BLOCKS).contains(&n)
    }
    fn credits(self, early_vectors: bool) -> (usize, usize) {
        if early_vectors {
            (self.early + self.vectors, self.late)
        } else {
            (self.early, self.late + self.vectors)
        }
    }
}
// Both timings of the guard budget use the same graph and body text.
// Only the mutable selections need private storage during a retry.
struct LayoutInputs<'a> {
    graph: &'a View<'a>,
    codes: &'a [Code],
    values: &'a Labels,
    cleanup: bool,
    defer: bool,
    may_relocate: bool,
    track_guards: bool,
    conditions: usize,
    mark_capacity: usize,
    loop_ends: &'a [usize],
    edges: Option<&'a edges::Plan>,
    throws: &'a [usize],
    sizes: &'a [BodySize],
}
fn prefer_vector_layout(late: &str, early: &str, saved: usize) -> bool {
    early.matches("goto L_").count() < late.matches("goto L_").count()
        && compact_body(late, early, saved)
}

fn render_layout(
    graph: &View<'_>,
    codes: &[Code],
    values: &Labels,
    cleanup: bool,
    defer: bool,
) -> skip::Scheduled {
    // A single terminal block has no transfers, labels or scheduling
    // decisions. Avoid constructing a writer and all per-block vectors.
    if let [b] = graph.blocks
        && b.edges.is_empty()
        && b.preds.is_empty()
        && b.switch.is_none()
        && !codes[0].metadata_guard
        && !codes[0].class_guard
    {
        let mut out = String::new();
        statements(&mut out, 1, &codes[0]);
        return out.into();
    }
    let n = graph.blocks.len();
    let mut loop_ends = vec![0; n];
    let mut inline = vec![false; n];
    let mut throws = Vec::new();
    let mut shared = Vec::new();
    let mut may_relocate = false;
    let mut track_guards = false;
    let mut conditions = 0;
    let mut bodies = 0;
    let mut budget = GuardBudget::default();
    for (i, block) in graph.blocks.iter().enumerate() {
        budget.include(&codes[i]);
        conditions += usize::from(codes[i].condition.is_some());
        bodies += usize::from(defer && !codes[i].body.is_empty());
        // Guard padding from other targets also contributes to the
        // budget. Skip bookkeeping only if no terminal can use it.
        if !track_guards
            && block.edges.is_empty()
            && codes[i].body.is_empty()
            && matches!(
                codes[i].exit.as_deref(),
                Some(NULL_THROW | RANGE_THROW | ARRAY_THROW)
            )
            && block.phis.iter().all(|p| p.reg == crate::graph::MEM)
        {
            track_guards = true;
        }
        // A private side path needs a non-adjacent forward predecessor
        // and one successor. Compaction of an already-inline exit changes
        // only guard text, never jumps or top-level sequence boundaries.
        if block.edges.len() == 1 && matches!(block.preds.as_slice(), [p] if *p + 1 < i) {
            may_relocate = true;
        }
        // The last latch sets the interval. Check closure only when entering it.
        if let Some(last) = block.preds.iter().copied().max().filter(|&p| p >= i) {
            loop_ends[i] = last + 1;
        }
        if i > 0
            && block.edges.is_empty()
            && let Some(exit) = &codes[i].exit
        {
            // A shared terminal can repeat a single register read, including
            // its ABI conversion. Edge copies still precede that conversion.
            let private = matches!(block.preds.as_slice(), [p] if *p+1 != i
                && graph.blocks[*p].edges.iter().filter(|&&pc| pc==block.start).count()==1);
            let plain = codes[i].body.is_empty() && plain_return(exit);
            // A shared bare null throw has no arguments or other effects.
            // Evaluate its cost only for bounded regions, keeping the
            // shared exit when duplication makes the source longer.
            if n <= MAX_LOOP
                && (2..=MAX_ARM).contains(&block.preds.len())
                && bare_null_throw(&codes[i], block)
            {
                throws.push(i);
            }
            if block.preds.len() >= 2
                && matches!(exit.as_str(), NULL_THROW | RANGE_THROW)
                && codes[i].body.is_empty()
                && block.phis.iter().all(|p| p.reg == crate::graph::MEM)
            {
                shared.push(i);
            }
            inline[i] = private || (plain && block.preds.len() > 1);
        }
    }
    // Repeated layouts use the same branch targets and the same
    // parallel assignment for each original incoming edge. Avoid
    // retaining extra text on graphs too large for the retry search.
    let edges = (defer && n <= MAX_RETRY_BLOCKS).then(|| edges::Plan::new(graph, values));
    let sizes = if defer {
        codes.iter().map(measure_body).collect::<Vec<_>>()
    } else {
        Vec::new()
    };
    track_guards &= conditions != 0;
    // One label per block plus any deferred body and potential transfer.
    // Private and inlined blocks may emit fewer marks.
    let mark_capacity = n + bodies + if track_guards { conditions } else { 0 };
    let input = LayoutInputs {
        graph,
        codes,
        values,
        cleanup,
        defer,
        may_relocate,
        track_guards,
        conditions,
        mark_capacity,
        loop_ends: &loop_ends,
        edges: edges.as_ref(),
        throws: &throws,
        sizes: &sizes,
    };
    // Both uses of the vector credit require guard tracking. An
    // ordinary branch cannot change which layout wins on its own.
    if !budget.may_retry(track_guards, n) {
        return select_layout(&input, inline, shared, budget.credits(false));
    }
    let late = select_layout(
        &input,
        inline.clone(),
        shared.clone(),
        budget.credits(false),
    );
    if !late.text.contains("goto L_") {
        return late;
    }
    let early = select_layout(&input, inline, shared, budget.credits(true));
    if prefer_vector_layout(&late.text, &early.text, budget.vectors) {
        early
    } else {
        late
    }
}

fn select_layout(
    input: &LayoutInputs<'_>,
    mut inline: Vec<bool>,
    mut shared: Vec<usize>,
    (initial_credit, final_credit): (usize, usize),
) -> skip::Scheduled {
    let LayoutInputs {
        graph,
        codes,
        values,
        cleanup,
        defer,
        may_relocate,
        track_guards,
        conditions,
        mark_capacity,
        loop_ends,
        edges,
        throws,
        sizes,
    } = *input;
    let n = graph.blocks.len();
    let render = |inline, style, capacity: usize, extended, compact, cases| {
        let mut writer = Writer {
            graph,
            codes,
            values,
            loop_ends,
            edges,
            inline,
            cleanup,
            style,
            track_guards,
            initial_credit,
            final_credit,
            out: String::with_capacity(if defer {
                capacity.min(n * 64)
            } else {
                capacity
            }),
            layout: None,
            breaks: Vec::new(),
            pinned: 0,
            extended,
            compact,
            cases,
            more_cascades: false,
            labels: vec![0; n],
            stops: Vec::new(),
            marks: Vec::with_capacity(mark_capacity),
            sizes,
            extra_bytes: 0,
            extra_lines: 0,
            embedded_labels: 0,
            deepest: 0,
            publication_depth: 0,
        };
        writer.region(
            0,
            Region {
                end: n,
                then: None,
                enclosing: None,
                depth: 1,
            },
        );
        writer
    };
    let write = |inline, style, capacity| {
        render(inline, style, capacity, false, false, CaseLayout::Standard)
    };
    // A cleanup splits one layout decision in two. A compact guarded
    // throw can cost more bytes than a shared cold block in one half.
    // Bound the allowance by one throw expression per removed jump.
    let fits = |size: usize, limit: usize, removed: usize| {
        size <= limit || cleanup && size - limit <= removed * NULL_THROW.len()
    };
    let mut best = write(inline.clone(), Style::Original, n.saturating_mul(64));
    let (mut count, mut budget) = best.cost();
    if count == 0 {
        return best.finish(budget);
    }
    if !throws.is_empty() {
        let mut subset = inline.clone();
        for &i in throws {
            subset[i] = true;
        }
        let guards = write(subset, Style::Returns, best.out.len());
        let (jumps, bytes) = guards.cost();
        if jumps < count && fits(bytes, budget, count - jumps) {
            best = guards;
            count = jumps;
            budget = bytes;
        }
    }
    if count == 0 {
        return best.finish(budget);
    }
    best.schedule();
    let (count, size) = best.cost();
    if count == 0 {
        return best.finish(size);
    }
    // An open exit in a switch, loop or nested arm can run into a
    // different continuation if that region is moved. Retry only if
    // every open exit has the same provable successor on both sides.
    let open = codes.iter().filter(|c| c.open_exit()).count();
    if open != best.pinned {
        return best.finish(size);
    }
    let mut alternative = None;
    let mut baseline_bytes = size;
    let mut baseline_jumps = count;
    if open == 0 && (may_relocate || !shared.is_empty()) {
        let mut moved = inline.clone();
        for &i in &shared {
            moved[i] = true;
        }
        let mut alt = write(moved, Style::Relocate, budget);
        alt.schedule();
        let (jumps, bytes) = alt.cost();
        // The class exporter prefixes each line with four spaces.
        // If every remaining jump disappears, spend at most three of
        // these saved spaces per line on making the guards explicit. Compare
        // with the scheduled baseline, including its remaining labels.
        if jumps < count {
            let fits_budget = fits(bytes, budget, count - jumps);
            let complete = jumps == 0 && best.breaks.is_empty();
            if !fits_budget
                && !complete
                && n <= MAX_LOOP
                && !shared.is_empty()
                && bytes > size
                && bytes - size <= 3 * best.lines().saturating_sub(alt.lines())
            {
                // A high fanout throw may only just miss the budget,
                // keeping several nested tests for its shared label.
                // Retry this bounded case with compact branch braces.
                // Rebuild the initial selection, as motion mutates it.
                drop(alt);
                let mut moved = inline.clone();
                for &i in &shared {
                    moved[i] = true;
                }
                let mut compact = write(moved, Style::CompactArms, budget);
                compact.schedule();
                let (_, limit) = compact.cost();
                if limit <= size {
                    alternative = Some(compact.measured(limit, true));
                }
            } else if fits_budget || complete {
                let before = best.lines();
                let after = alt.lines();
                if after <= before
                    && (fits_budget || bytes.saturating_sub(size) <= 3 * (before - after))
                {
                    best = alt;
                    baseline_bytes = bytes;
                    baseline_jumps = jumps;
                }
            }
        }
    }
    // Never explore more layouts in a huge graph. Only the private
    // switch and guard candidates need snapshots of the unmoved blocks.
    let cases = baseline_jumps > 1
        && n <= MAX_RETRY_BLOCKS
        && graph
            .blocks
            .iter()
            .any(|b| b.switch.as_ref().is_some_and(|s| !s.residual));
    let guards = (!shared.is_empty() && baseline_jumps > 1 && n <= MAX_LOOP).then(|| {
        let mut any = inline.clone();
        for &i in &shared {
            any[i] = true;
        }
        any
    });
    // Keep the established switch-only layout when there is no
    // conditional chain to flatten around the dispatch.
    let compact = baseline_jumps > 0 && n <= MAX_RETRY_BLOCKS && conditions > usize::from(cases);
    let retry =
        baseline_jumps > 1 && n <= MAX_RETRY_BLOCKS && (may_relocate || track_guards || cases);
    let initial = (compact || retry).then(|| inline.clone());
    // Compare the actual final texts after all guard and label savings.
    // Jump counts come from live edges, never from strings or comments.
    let choose = |writer: Writer<'_>, bytes: usize| {
        if alternative.is_none() && initial.is_none() {
            return writer.finish(bytes);
        }
        let mut winner = writer.measured(bytes, true);
        if let Some(other) = alternative {
            winner = choose_compact(winner, other);
        }
        if retry
            && winner.1 > 0
            && let Some(selection) = initial.as_ref()
        {
            // Keep a tie separate: spending bytes on a shorter source too
            // soon could disqualify a later layout with fewer jumps.
            let mut tie = None;
            let mut compare = |blocks, style, extended: bool| {
                if winner.1 == 0 {
                    return false;
                }
                // Adding a short-circuit test changes the width available
                // for other exits. Compare that last retry against the
                // actual previous result, including any shorter tied layout.
                if extended && let Some(previous) = tie.take() {
                    winner = previous;
                }
                let limit = winner.0.len();
                let mut next = render(blocks, style, limit, extended, false, CaseLayout::Standard);
                let more = next.more_cascades;
                if next.pinned != open {
                    return more;
                }
                next.schedule();
                let (_, cost) = next.cost();
                let allow_tie = matches!(style, Style::Guarded | Style::Brief);
                if let Some(other) = next.with_limit(cost, true, Some((limit, winner.1, allow_tie)))
                {
                    if (better(&winner, &other, false)
                        || winner.0.reuses_publication_arm(&other.0, winner.1, other.1))
                        && (style < Style::Cascade && open == 0
                            || other.0.shape().labels <= winner.0.shape().labels)
                    {
                        winner = other;
                        tie = None;
                    } else if allow_tie
                        && other.1 == winner.1
                        && shorter(tie.as_ref().unwrap_or(&winner), &other)
                    {
                        tie = Some(other);
                    }
                }
                more
            };
            if let Some(expand) = &guards {
                compare(expand.clone(), Style::Guarded, false);
            }
            // In large methods with open native calls, try only the
            // compact layout before any eligible predicate pairs.
            if open == 0 || n <= MAX_LOOP {
                if cases {
                    compare(selection.clone(), Style::Cases, false);
                }
                compare(selection.clone(), Style::Forward, false);
                compare(selection.clone(), Style::Diamonds, false);
                if let Some(expand) = guards {
                    compare(expand, Style::Diamonds, false);
                }
                compare(selection.clone(), Style::Cascade, false);
            }
            if (conditions > 1 || cases) && compare(selection.clone(), Style::Brief, false) {
                compare(selection.clone(), Style::Brief, true);
            }
            if let Some(other) = tie {
                winner = other;
            }
        }
        // Taking only one-block conventional arms leaves more room for
        // private out-of-line joins. Measure after guard and label cleanup.
        if compact
            && winner.1 > 0
            && let Some(selection) = initial.as_ref()
        {
            let limit = winner.0.len();
            let mut next = render(
                selection.clone(),
                Style::Brief,
                limit,
                true,
                true,
                CaseLayout::Standard,
            );
            if next.pinned == open {
                next.schedule();
                let (_, cost) = next.cost();
                // For a final lone transfer, keep the existing target
                // unless we can remove the transfer altogether.
                let tied = retry && winner.1 > 1;
                if let Some(other) = next.with_limit(cost, true, Some((limit, winner.1, tied)))
                    && (better(&winner, &other, false) || (tied && shorter(&winner, &other)))
                    && other.0.shape().labels <= winner.0.shape().labels
                {
                    winner = other;
                }
            }
        }
        // Compare these cases only after both candidates have applied
        // their local skip and shared throw rewrites. Keep the old text
        // until bounds pruning and declaration selection have finished.
        let mut selected = winner.0.render();
        if cases
            && winner.1 > 0
            && open == 0
            && let Some(selection) = initial
        {
            let mut next = render(
                selection,
                Style::Brief,
                selected.text.len(),
                true,
                false,
                CaseLayout::Search,
            );
            if next.cases == CaseLayout::Joined {
                next.schedule();
                let (_, cost) = next.cost();
                selected.plan.alternative = Some(next.finish(cost).finish());
            }
        }
        selected
    };
    if open != 0 {
        // Only the measured retries compare the fully compacted winner.
        return choose(best, baseline_bytes);
    }
    // Give preference to low fanout
    // exceptions. The saved label and shared exit usually pay for two
    // throws. A further copy costs roughly three saved indents on short
    // transfers. This heuristic chooses a subset, not the winning layout.
    let count = baseline_jumps - best.breaks.len();
    if count == 0 || !may_relocate && shared.is_empty() && !loop_ends.iter().any(|&v| v != 0) {
        return choose(best, baseline_bytes);
    }
    let mut credit = count / 3;
    shared.sort_unstable_by_key(|&i| (graph.blocks[i].preds.len(), i));
    let mut next_throw = None;
    for (rank, i) in shared.into_iter().enumerate() {
        let cost = graph.blocks[i].preds.len().saturating_sub(2);
        if cost > credit {
            if rank > 0 && n <= MAX_LOOP {
                next_throw = Some(i);
            }
            break;
        }
        inline[i] = true;
        credit -= cost;
    }
    // Rendering marks moved blocks as inline. Snapshot only the original
    // selections so a later layout cannot inherit those mutations.
    let expanded = next_throw.map(|i| {
        let mut expanded = inline.clone();
        expanded[i] = true;
        expanded
    });
    let mut alt = write(inline, Style::Tight, baseline_bytes);
    alt.schedule();
    let (jumps, bytes) = alt.cost();
    // Count the actual breaks and emitted labels, not their historical
    // cost for layout selection. Compare rendered indentation including
    // guard arms, switch cases and parallel copies in both candidates.
    if jumps >= count || bytes > baseline_bytes {
        drop(alt);
        return choose(best, baseline_bytes);
    }
    let actual = best.actual_size(baseline_bytes);
    // A label starts at column zero. Scheduling removes only outer
    // goto lines at depth one. The incumbent still has a real transfer,
    // hence depth >= 1, so its maximum indentation cannot have changed.
    // There is no need to materialize the incumbent just to compare it.
    if bytes > actual || alt.lines() > best.lines() || alt.indentation() > best.indentation() {
        drop(alt);
        return choose(best, actual);
    }
    drop(best);
    // Once short transfers and cheap guards have paid for themselves,
    // try one more shared exit under the same original size limit.
    // Never trade more lines or deeper nesting for the extra guards.
    if let Some(expanded) = expanded
        && jumps > 0
        && bytes < actual
    {
        let mut more = write(expanded, Style::Tight, actual);
        more.schedule();
        let (left, size) = more.cost();
        if left < jumps
            && size <= actual
            && more.lines() <= alt.lines()
            && more.indentation() <= alt.indentation()
        {
            return choose(more, size);
        }
    }
    choose(alt, bytes)
}

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
struct Shape {
    lines: usize,
    depth: usize,
    labels: usize,
}
fn is_label(s: &str) -> bool {
    s.starts_with("L_") && s.strip_suffix('\r').unwrap_or(s).ends_with(':')
}
impl Shape {
    fn add(&mut self, line: &str) {
        self.lines += 1;
        self.depth = self.depth.max(indent_width(line));
        self.labels += usize::from(is_label(line));
    }
    fn text(text: &str) -> Self {
        let mut result = Self::default();
        for line in text.lines() {
            result.add(line);
        }
        result
    }
}
trait LayoutScore {
    fn len(&self) -> usize;
    fn shape(&self) -> Shape;
}
#[cfg(test)]
impl LayoutScore for String {
    fn len(&self) -> usize {
        self.len()
    }
    fn shape(&self) -> Shape {
        Shape::text(self)
    }
}
// Tied jump counts should buy both fewer lines and fewer bytes.
fn shorter<T: LayoutScore>((current, jumps): &(T, usize), (other, left): &(T, usize)) -> bool {
    if jumps != left || other.len() >= current.len() {
        return false;
    }
    let (a, b) = (current.shape(), other.shape());
    b.lines < a.lines && b.depth <= a.depth && b.labels <= a.labels
}
fn better<T: LayoutScore>(
    (current, jumps): &(T, usize),
    (other, left): &(T, usize),
    strict: bool,
) -> bool {
    if left >= jumps || other.len() > current.len() {
        return false;
    }
    let (a, b) = (current.shape(), other.shape());
    b.lines + usize::from(strict) <= a.lines && b.depth + usize::from(strict) <= a.depth
}
fn choose_compact<T: LayoutScore>(a: (T, usize), b: (T, usize)) -> (T, usize) {
    if better(&a, &b, true) { b } else { a }
}

#[cfg(test)]
mod tests;
