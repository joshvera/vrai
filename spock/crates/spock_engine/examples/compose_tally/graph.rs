//! Enumerate in breadth-first order. Only the expansion queue is heap-local.
use crate::tally::{EXACT, Event, TallyState};
use crate::{Backend, Options, Outcome, check_on, compile, report, rt, store, vm};
use spock_ir::Program;
use std::collections::{HashMap, VecDeque};

#[derive(Debug)]
pub struct Node {
    pub state: TallyState,
    pub exact: bool,
    pub edges: Vec<(Event, usize)>,
    parent: Option<(usize, Event)>,
}

#[derive(Default)]
pub struct Graph {
    pub nodes: Vec<Node>,
    pub ids: HashMap<TallyState, usize>,
    pub starts: usize,
    emitted: usize,
    loops: usize,
}

impl Graph {
    pub fn prefix(&self, mut id: usize) -> Vec<Event> {
        let mut path = Vec::new();
        while let Some((prev, event)) = self.nodes[id].parent {
            path.push(event);
            id = prev;
        }
        path.reverse();
        path
    }

    pub fn verdict(&self, p: &Program, limit: usize) -> Result<String, String> {
        let options =
            Options { workers: 1, max_distinct: Some(limit as u64 + 1), ..Default::default() };
        let r = check_on(p, &options, Backend::Vm);
        let name = &p.model.name;
        if r.outcome != Outcome::Ok || !r.unchecked.is_empty() {
            return Err(format!(
                "{name} model check failed: {:?}, unchecked {:?}",
                r.outcome, r.unchecked
            ));
        }
        if r.distinct != self.nodes.len() as u64 || r.generated != self.emitted as u64 {
            return Err(format!(
                "incomplete: {name} graph disagrees with check ({}/{}, expected {}/{})",
                self.nodes.len(),
                self.emitted,
                r.distinct,
                r.generated
            ));
        }
        let edges: usize = self.nodes.iter().map(|node| node.edges.len()).sum();
        Ok(format!(
            "{name} check=Ok starts={} states={} edges={edges} self-loops={}",
            self.starts,
            self.nodes.len(),
            self.loops
        ))
    }
}

pub fn collect(p: &Program, limit: usize) -> Result<Graph, String> {
    let name = &p.model.name;
    let graph = enumerate(p, limit).map_err(|e| {
        let kind = match e.kind {
            rt::ErrorKind::Limit | rt::ErrorKind::Budget => "incomplete",
            _ => e.kind.name(),
        };
        format!("{name} {kind}: {e}")
    })?;
    if graph.starts == 0 {
        return Err(format!("{name} start failure: no initial state"));
    }
    Ok(graph)
}

fn enumerate(p: &Program, limit: usize) -> rt::Result<Graph> {
    let store = store::Store::try_new(12, 1).map_err(|e| rt::Error::limit(e.to_string()))?;
    let mut heap = rt::Heap::new(store.writer(0));
    let compiled = compile::compile(p, &[], &[], &mut heap, Backend::Vm, Default::default())?;
    let exact = compiled
        .invariants
        .iter()
        .find(|pred| pred.name == EXACT)
        .ok_or_else(|| rt::Error::new("missing State::exact_tally"))?;
    let mut vm = vm::Vm::new(&compiled.code, compiled.vars);
    let mut graph = Graph::default();
    // None runs init once, then each distinct state runs next exactly once.
    let mut queue = VecDeque::from([(None, Vec::new())]);
    while let Some((from, slots)) = queue.pop_front() {
        let entry = if let Some(id) = from {
            let node: &mut Node = &mut graph.nodes[id];
            node.exact = vm.holds(&mut heap, &exact.entry, &slots, None)?;
            &compiled.next
        } else {
            &compiled.init
        };
        let complete = vm.run(&mut heap, entry, &slots, &mut |h, s, e| {
            if e.overflow.is_some() || !e.notes.is_empty() {
                return Err(rt::Error::new("unsupported overflowing state or split action"));
            }
            let event = from
                .map(|_| Event::decode(p, &compiled.code.sites[e.site as usize], e, h))
                .transpose()?;
            let fields = report::decode_fields(p, &compiled.code.layout, h.store, s);
            let state = TallyState::decode(&fields)?;
            let to = if let Some(id) = graph.ids.get(&state) {
                *id
            } else {
                let id = graph.nodes.len();
                if id >= limit {
                    return Err(rt::Error::limit(format!("state limit {limit}")));
                }
                graph.ids.insert(state.clone(), id);
                graph.nodes.push(Node {
                    state,
                    exact: false,
                    edges: vec![],
                    parent: from.zip(event),
                });
                queue.push_back((Some(id), s.to_vec()));
                id
            };
            graph.emitted += 1;
            // Deduplicate states only. A second outcome, or even an unchanged
            // state with a different label, is a separate obligation.
            if let (Some(id), Some(event)) = (from, event) {
                graph.nodes[id].edges.push((event, to));
                graph.loops += usize::from(id == to);
            }
            Ok(true)
        })?;
        if !complete {
            return Err(rt::Error::limit("VM stopped before closure"));
        }
        if from.is_none() {
            graph.starts = graph.nodes.len();
        }
    }
    Ok(graph)
}
