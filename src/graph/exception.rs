//! Exceptional transfers start at a particular call, not necessarily
//! the end of a normal basic block. Keep them separate from register SSA:
//! a landing pad takes the unwinder's inputs, not the call's normal result.
mod dispatch;
mod dispose;
pub(crate) use dispose::Dispose;
mod wrapper;
use super::Graph;
use crate::{
    arm64::Flow,
    native::{ExceptionError, ExceptionSite, FunctionFrame, Native},
};
pub(crate) use dispatch::Detached;
pub use dispatch::Dispatch;
use std::fmt::Write;
pub(crate) use wrapper::Wrapper;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExceptionEdge {
    pub call: u64,
    pub landing_pad: u64,
    /// Index into the unmerged call-site table, preserving action order.
    pub site: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Handler {
    Catch,
    Finally,
}

impl Handler {
    pub fn name(self) -> &'static str {
        match self {
            Self::Catch => "catch",
            Self::Finally => "finally",
        }
    }
}

#[derive(Debug)]
pub enum ExceptionGraph {
    MissingFrame,
    NoTable,
    Malformed,
    Decoded {
        sites: Vec<ExceptionSite>,
        edges: Vec<ExceptionEdge>,
        dispatches: Vec<Dispatch>,
        handler: Option<Handler>,
    },
}

impl ExceptionGraph {
    pub(crate) fn build(
        image: &Native<'_>,
        start: u64,
        bytes: &[u8],
        frame: Result<FunctionFrame, ExceptionError>,
        g: &Graph,
    ) -> Self {
        let frame = match frame {
            Ok(f) if f.start == start => f,
            Err(ExceptionError::Malformed) => return Self::Malformed,
            _ => return Self::MissingFrame,
        };
        match image.frame_exception_sites(&frame) {
            Err(_) => Self::Malformed,
            Ok(None) => Self::NoTable,
            Ok(Some(sites)) => {
                let mut graph = Self::link(sites, g);
                if let Self::Decoded {
                    sites,
                    edges,
                    dispatches,
                    ..
                } = &mut graph
                    && !edges.is_empty()
                {
                    *dispatches = Detached::new(start, bytes, g).analyze(sites, edges);
                }
                graph
            }
        }
    }

    fn link(sites: Vec<ExceptionSite>, g: &Graph) -> Self {
        let mut edges = Vec::new();
        // The reader proves sorted disjoint intervals. Outlined blocks
        // can be visited out of address order, so query each actual call.
        for step in &g.steps {
            if !matches!(step.ins.flow, Flow::Call(_) | Flow::CallIndirect) {
                continue;
            }
            let call = step.ins.pc;
            let site = sites.partition_point(|s| s.end <= call);
            if let Some(s) = sites.get(site)
                && s.covers(call)
                && let Some(landing_pad) = s.landing_pad
            {
                edges.push(ExceptionEdge {
                    call,
                    landing_pad,
                    site,
                });
            }
        }
        Self::Decoded {
            sites,
            edges,
            dispatches: Vec::new(),
            handler: None,
        }
    }

    pub fn edges(&self) -> &[ExceptionEdge] {
        match self {
            Self::Decoded { edges, .. } => edges,
            _ => &[],
        }
    }

    pub fn dispatches(&self) -> &[Dispatch] {
        match self {
            Self::Decoded { dispatches, .. } => dispatches,
            _ => &[],
        }
    }
    pub fn handler(&self) -> Option<Handler> {
        match self {
            Self::Decoded { handler, .. } => *handler,
            _ => None,
        }
    }

    pub fn recovered(&self) -> bool {
        self.handler().is_some()
    }

    // A single managed construct can cover all call sites only if each
    // attachment agrees on the action chain, both targets and exception
    // aliases. A recognized selector alone never licenses removing effects.
    pub(crate) fn shared_dispatch(&self) -> Option<Dispatch> {
        let Self::Decoded {
            sites,
            edges,
            dispatches,
            ..
        } = self
        else {
            return None;
        };
        let mut d = *dispatches.first()?;
        let actions = &sites[edges.first()?.site].actions;
        for e in edges {
            let other = &dispatches[dispatches
                .binary_search_by_key(&e.landing_pad, |a| a.landing_pad)
                .ok()?];
            if other.requires_replay
                || &sites[e.site].actions != actions
                || (d.matched, d.unmatched, d.exception_regs)
                    != (other.matched, other.unmatched, other.exception_regs)
            {
                return None;
            }
            d.writes |= other.writes;
        }
        Some(d)
    }

    /// A normal-path rendering alone does not implement a local handler.
    pub fn diagnostic(&self) -> Option<String> {
        match self {
            Self::Malformed => Some("unreadable unwind or exception data".to_owned()),
            Self::Decoded {
                edges,
                handler: None,
                ..
            } if !edges.is_empty() => Some(format!(
                "{} exceptional call edges pending handler recovery",
                edges.len()
            )),
            _ => None,
        }
    }

    pub(crate) fn append_to(&self, out: &mut String) {
        match self {
            Self::Decoded {
                sites,
                edges,
                dispatches,
                handler,
            } => {
                for (i, s) in sites.iter().enumerate() {
                    let _ = write!(out, "// EH site {i} [0x{:X},0x{:X})", s.start, s.end);
                    if let Some(pad) = s.landing_pad {
                        let _ = writeln!(
                            out,
                            " landing 0x{pad:X} action {} {:?}",
                            s.action_offset, s.actions
                        );
                    } else {
                        out.push_str(" no local handler\n");
                    }
                }
                for e in edges {
                    let _ = writeln!(
                        out,
                        "// EH call 0x{:X} -> 0x{:X} site {}",
                        e.call, e.landing_pad, e.site
                    );
                }
                for d in dispatches {
                    let _ = writeln!(
                        out,
                        "// EH dispatch 0x{:X} branch 0x{:X} filter {} matched 0x{:X} unmatched 0x{:X}{}",
                        d.landing_pad,
                        d.branch,
                        d.filter,
                        d.matched,
                        d.unmatched,
                        if d.requires_replay {
                            " requires replay"
                        } else {
                            ""
                        }
                    );
                }
                if let Some(h) = handler {
                    let _ = writeln!(out, "// EH managed {} recovered", h.name());
                }
            }
            Self::Malformed => out.push_str("// EH unreadable unwind or exception data\n"),
            _ => (),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::ExceptionAction;

    fn method(ops: &[u32]) -> Graph {
        let bytes = ops
            .iter()
            .copied()
            .flat_map(u32::to_le_bytes)
            .collect::<Vec<_>>();
        Graph::build(0x1000, &bytes, |_| 0, 0).unwrap()
    }
    fn site(start: u64, end: u64, landing_pad: Option<u64>) -> ExceptionSite {
        ExceptionSite {
            start,
            end,
            landing_pad,
            action_offset: 0,
            actions: landing_pad
                .map(|_| ExceptionAction::Cleanup)
                .into_iter()
                .collect(),
        }
    }
    const CALL: u32 = 0x94000400;
    const BLR: u32 = 0xd63f0100;
    const RET: u32 = 0xd65f03c0;
    #[test]
    fn preserve_gaps_exclusive_boundaries_and_indirect_calls() {
        let g = method(&[CALL, BLR, CALL, BLR, 0xd503201f, CALL, RET]);
        let sites = vec![
            site(0x1000, 0x1004, Some(0x1024)),
            site(0x1008, 0x100c, None),
            site(0x100c, 0x1014, Some(0x1024)),
            site(0x1014, 0x1018, Some(0x1030)),
        ];
        let graph = ExceptionGraph::link(sites, &g);
        assert_eq!(
            graph.edges(),
            [
                ExceptionEdge {
                    call: 0x1000,
                    landing_pad: 0x1024,
                    site: 0
                },
                ExceptionEdge {
                    call: 0x100c,
                    landing_pad: 0x1024,
                    site: 2
                },
                ExceptionEdge {
                    call: 0x1014,
                    landing_pad: 0x1030,
                    site: 3
                },
            ]
        );
        assert!(graph.diagnostic().is_some());
        let mut text = String::new();
        graph.append_to(&mut text);
        assert!(text.contains("site 1 [0x1008,0x100C) no local handler"));
        assert!(text.contains("call 0x100C -> 0x1024 site 2"));
    }
    #[test]
    fn skip_dead_calls_and_never_inherit_an_unrelated_pad() {
        let g = method(&[0x14000002, CALL, BLR, RET]);
        let graph = ExceptionGraph::link(vec![site(0x1000, 0x1008, Some(0x1010))], &g);
        assert!(graph.edges().is_empty());
        assert!(graph.diagnostic().is_none());
        assert!(ExceptionGraph::Malformed.diagnostic().is_some());
        assert!(ExceptionGraph::MissingFrame.diagnostic().is_none());
        assert!(ExceptionGraph::NoTable.diagnostic().is_none());
    }
}
