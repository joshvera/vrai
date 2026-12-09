//! Certificates for refinement (F0014): the graph the search found, with what the Lean
//! whole-certificate checker (`formal/Cert`, `CertOracle.check`, `ProgressOracle.lexCheck`)
//! needs to replay it.
//!
//! The search hands over a [`Raw`] certificate: the states, their images under the
//! refinement mapping, the steps, and for each fairness instance of the spec (`Q`, `C`) and
//! of the model (the helpful actions) which states enable it and which steps take it. This
//! module ranks each spec instance's region and writes the file. Nothing here is trusted: the
//! Lean checker recomputes every state's successors and every predicate.

use std::{io::Write, sync::Mutex};

use serde::{Serialize, Serializer, ser::SerializeSeq};
use spock_ir::{Value, value_bytes::Table};

/// What [`crate::certify`] is asked for, and where it leaves the result.
pub struct Request {
    /// The refinement's index in the model's `refinements`.
    pub refinement: usize,
    /// The certificate, or why there is none, once the check passed.
    pub found: Mutex<Option<Result<Certificate, String>>>,
}

impl Request {
    pub fn new(refinement: usize) -> Self {
        Self { refinement, found: Mutex::new(None) }
    }
}

/// One instance of a fairness condition (one combination of its binders), evaluated on the
/// graph.
pub(crate) struct Instance {
    /// The condition's index in its list (the spec's fairness, or the model's).
    pub fairness: usize,
    pub strong: bool,
    pub binders: Vec<Value>,
    /// Per state: `<a>` enabled (at the state's image, for the spec's).
    pub enabled: Vec<bool>,
    /// Per state, per step in [`Raw::succ`] order: the step is an `<a>` step.
    pub taken: Vec<Vec<bool>>,
}

/// The graph, as the search found it, with every predicate evaluated.
pub(crate) struct Raw {
    pub refinement: usize,
    /// Each state, as a struct value.
    pub states: Nodes,
    /// States `0..initial` are the initial states.
    pub initial: usize,
    /// Each state's successors, without itself.
    pub succ: Vec<Vec<u32>>,
    pub spec: Vec<Instance>,
    pub helpers: Vec<Instance>,
    /// Under a symmetry (F0015), the quotient's renamings; `succ` is then unused.
    pub sym: Option<SymRaw>,
}

/// A quotient graph (F0015 §4): its nodes are representatives, one per orbit.
pub(crate) struct SymRaw {
    /// The renamings besides the identity; renaming `g` of the file is `group[g - 1]`, and
    /// `0` is the identity.
    pub group: Vec<Vec<(u32, Vec<u32>)>>,
    /// Each initial node with each renaming of it: `(node, g)`.
    pub init: Vec<(u32, u32)>,
    /// Per node, each successor `u` that isn't the node: the node `m` holding `u`'s orbit,
    /// and the renaming `g` with `g • u = st m`.
    pub edges: Vec<Vec<(u32, u32)>>,
}

/// A certificate file (version 3, F0014 §2: the `LCert` of `formal/Cert/Cert/NodeCert.lean`;
/// version 4 under a symmetry, F0015 §4: the `QFile` of `formal/Cert/Cert/SpockSym.lean`,
/// whose nodes are orbit representatives).
#[derive(Debug, Clone, Serialize)]
pub struct Certificate {
    pub version: u32,
    pub refinement: usize,
    /// Each node's state. Its image under the mapping, and each edge's two-state segment,
    /// are the checker's to compute (version 3): the file carries no `rep`, `seg` or `wit`.
    pub nodes: Nodes,
    pub init: Vec<u32>,
    /// Each node's successors, by node (version 4: the node holding each successor's orbit).
    pub edges: Edges,
    /// Version 4: per edge, the renaming `g` with `g • successor = the target's state`;
    /// `0` is the identity, `g` is `group[g - 1]`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pis: Option<Vec<Vec<u32>>>,
    /// Version 4: the renamings besides the identity, each as `[type id, images]` pairs.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub group: Option<Vec<Vec<(u32, Vec<u32>)>>>,
    /// Version 4: `[node, g]` pairs; renaming `g` of the node is an initial state.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub inits: Option<Vec<(u32, u32)>>,
    pub fairness: Vec<Fairness>,
    pub helpers: Vec<Helper>,
    /// The most levels any node's ranking has.
    pub depth: u32,
}

/// `[rank, helper]` (`helper` indexes `helpers`, or is null at a component without `Q`).
/// Nodes the check doesn't rank (outside `Q`, for a weak instance) have `[]`.
#[derive(Debug, Clone, Serialize)]
pub struct Fairness {
    pub fairness: usize,
    pub binders: Vec<Value>,
    pub strong: bool,
    pub q: Vec<bool>,
    pub levels: Vec<Vec<Level>>,
}

/// One level of a ranking: a rank and the helpful action that holds at it.
pub type Level = (u32, Option<u32>);

#[derive(Debug, Clone, Serialize)]
pub struct Helper {
    pub fairness: usize,
    pub binders: Vec<Value>,
    pub strong: bool,
}

/// Builds the certificate, or says why there is none.
pub(crate) fn build(raw: Raw) -> Result<Certificate, String> {
    if raw.sym.is_some() && (!raw.spec.is_empty() || !raw.helpers.is_empty()) {
        return Err("fairness under a symmetry needs the annotated ranking (F0015 §4), which \
                    isn't built yet"
            .to_owned());
    }
    let mut fairness = Vec::new();
    for inst in &raw.spec {
        let levels = Ranker::new(&raw, inst).levels()?;
        fairness.push(Fairness {
            fairness: inst.fairness,
            binders: inst.binders.clone(),
            strong: inst.strong,
            q: inst.enabled.clone(),
            levels,
        });
    }
    let depth = fairness.iter().flat_map(|f| &f.levels).map(|l| l.len() as u32).max();
    let (edges, pis, group, inits) = match raw.sym {
        None => (Edges::new(&raw.succ), None, None, None),
        Some(sym) => {
            let to: Vec<Vec<u32>> =
                sym.edges.iter().map(|es| es.iter().map(|e| e.0).collect()).collect();
            let pis = sym.edges.iter().map(|es| es.iter().map(|e| e.1).collect()).collect();
            (Edges::new(&to), Some(pis), Some(sym.group), Some(sym.init))
        }
    };
    let helpers = raw
        .helpers
        .iter()
        .map(|h| Helper { fairness: h.fairness, binders: h.binders.clone(), strong: h.strong })
        .collect();
    Ok(Certificate {
        version: if group.is_some() { 4 } else { 3 },
        refinement: raw.refinement,
        init: (0..raw.initial as u32).collect(),
        edges,
        pis,
        group,
        inits,
        fairness,
        helpers,
        depth: depth.unwrap_or(0),
        nodes: {
            let mut nodes = raw.states;
            nodes.table.freeze();
            nodes
        },
    })
}

/// The states, as entries of one [`Table`]: a sub-value many states share (a node's whole
/// record, a message) is stored once. Serialized as the list of values.
#[derive(Debug, Clone, Default)]
pub struct Nodes {
    table: Table,
    /// Node `i` is entry `ids[i]`.
    ids: Vec<u32>,
}

impl Nodes {
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds a state; a state is a struct, so a table entry.
    pub fn push(&mut self, v: &Value) {
        self.ids.push(self.table.intern(v));
    }

    pub fn len(&self) -> usize {
        self.ids.len()
    }

    pub fn is_empty(&self) -> bool {
        self.ids.is_empty()
    }

    pub fn get(&self, i: usize) -> Value {
        self.table.get(self.ids[i])
    }
}

impl FromIterator<Value> for Nodes {
    fn from_iter<I: IntoIterator<Item = Value>>(values: I) -> Self {
        let mut nodes = Nodes::new();
        for v in values {
            nodes.push(&v);
        }
        nodes
    }
}

impl Serialize for Nodes {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let mut seq = s.serialize_seq(Some(self.len()))?;
        for i in 0..self.len() {
            seq.serialize_element(&self.get(i))?;
        }
        seq.end()
    }
}

/// Each node's successors, flat: node `i`'s are `targets[offsets[i]..offsets[i + 1]]`.
/// Serialized as a list of lists.
#[derive(Debug, Clone)]
pub struct Edges {
    offsets: Vec<u64>,
    targets: Vec<u32>,
}

impl Edges {
    pub fn new(succ: &[Vec<u32>]) -> Self {
        let mut offsets = Vec::with_capacity(succ.len() + 1);
        offsets.push(0);
        let mut targets = Vec::with_capacity(succ.iter().map(Vec::len).sum());
        for out in succ {
            targets.extend_from_slice(out);
            offsets.push(targets.len() as u64);
        }
        Edges { offsets, targets }
    }

    pub fn of(&self, i: usize) -> &[u32] {
        &self.targets[self.offsets[i] as usize..self.offsets[i + 1] as usize]
    }

    /// How many edges in all.
    pub fn count(&self) -> usize {
        self.targets.len()
    }
}

impl Serialize for Edges {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let n = self.offsets.len() - 1;
        let mut seq = s.serialize_seq(Some(n))?;
        for i in 0..n {
            seq.serialize_element(self.of(i))?;
        }
        seq.end()
    }
}

/// The start of a binary certificate file.
pub const MAGIC: &[u8; 8] = b"SPOCKCRT";

/// What a binary certificate's JSON header holds: everything but the nodes and edges.
#[derive(Serialize)]
struct Header<'c, E: Serialize> {
    #[serde(flatten)]
    extra: &'c E,
    version: u32,
    refinement: usize,
    init: &'c [u32],
    fairness: &'c [Fairness],
    helpers: &'c [Helper],
    depth: u32,
}

impl Certificate {
    /// Writes the certificate in the binary layout (F0014 §2, binary certificates), all
    /// integers little-endian:
    ///
    /// ```text
    /// "SPOCKCRT"  u32 version  u32 0
    /// u64 h  header: h bytes of JSON (`extra`'s fields, then everything but nodes and edges)
    /// u64 t  u64 entry_end[t]  entry bytes   a value_bytes::Table: entry i = bytes[end[i-1]..end[i]]
    /// u64 n  u32 node[n]                     node i is entry node[i]
    /// u64 edge_end[n]  u64 m  u32 target[m]  node i's successors = target[edge_end[i-1]..edge_end[i]]
    /// ```
    pub fn write_binary(&self, extra: &impl Serialize, w: &mut impl Write) -> std::io::Result<()> {
        if self.group.is_some() {
            return Err(std::io::Error::other(
                "a symmetric certificate (version 4) has no binary layout yet; write JSON",
            ));
        }
        let header = Header {
            extra,
            version: self.version,
            refinement: self.refinement,
            init: &self.init,
            fairness: &self.fairness,
            helpers: &self.helpers,
            depth: self.depth,
        };
        let header = serde_json::to_vec(&header).map_err(std::io::Error::other)?;
        let u64s = |w: &mut dyn Write, xs: &[u64]| -> std::io::Result<()> {
            for x in xs {
                w.write_all(&x.to_le_bytes())?;
            }
            Ok(())
        };
        w.write_all(MAGIC)?;
        w.write_all(&self.version.to_le_bytes())?;
        w.write_all(&0u32.to_le_bytes())?;
        u64s(w, &[header.len() as u64])?;
        w.write_all(&header)?;
        let table = &self.nodes.table;
        u64s(w, &[table.len() as u64])?;
        u64s(w, table.ends())?;
        w.write_all(table.bytes())?;
        u64s(w, &[self.nodes.len() as u64])?;
        for id in &self.nodes.ids {
            w.write_all(&id.to_le_bytes())?;
        }
        u64s(w, &self.edges.offsets[1..])?;
        u64s(w, &[self.edges.targets.len() as u64])?;
        for t in &self.edges.targets {
            w.write_all(&t.to_le_bytes())?;
        }
        Ok(())
    }
}

/// The ranking of one spec fairness instance for `LGraph.check` (`formal/Cert`), built as the
/// completeness proof builds it (`LGraph.lvD`): the nodes to rank are `Q`'s, or all for a
/// strong instance; in each strongly connected component of them, over edges that aren't `C`
/// steps, one level names a helper enabled throughout and never taken inside, or none when the
/// component has no `Q` node and the instance is strong, or a strongly fair helper enabled
/// somewhere and never taken inside, with the component's nodes where it is disabled ranked
/// again below it. Ranks are the components' positions in a reverse topological order, so
/// they fall along every edge between components. When no level fits, a fair path of the
/// model avoids the spec's step forever, and there is no certificate.
struct Ranker<'r> {
    raw: &'r Raw,
    inst: &'r Instance,
    out: Vec<Vec<Level>>,
}

impl<'r> Ranker<'r> {
    fn new(raw: &'r Raw, inst: &'r Instance) -> Self {
        Ranker { raw, inst, out: vec![Vec::new(); raw.states.len()] }
    }

    fn levels(mut self) -> Result<Vec<Vec<Level>>, String> {
        let nodes: Vec<usize> = (0..self.raw.states.len())
            .filter(|&n| self.inst.strong || self.inst.enabled[n])
            .collect();
        self.rank(&nodes)?;
        Ok(self.out)
    }

    /// Ranks `nodes`, appending a level to each.
    fn rank(&mut self, nodes: &[usize]) -> Result<(), String> {
        let (raw, inst) = (self.raw, self.inst);
        for (r, scc) in components(raw, inst, nodes).into_iter().enumerate() {
            let r = r as u32;
            let mut inside = vec![false; raw.states.len()];
            for &m in &scc {
                inside[m] = true;
            }
            // No unflagged step inside the component is a step of `h`.
            let never_taken = |h: &Instance| {
                scc.iter().all(|&m| {
                    raw.succ[m]
                        .iter()
                        .enumerate()
                        .all(|(e, &t)| inst.taken[m][e] || !inside[t as usize] || !h.taken[m][e])
                })
            };
            let helpers = || raw.helpers.iter().enumerate();
            if let Some((k, _)) =
                helpers().find(|(_, h)| scc.iter().all(|&m| h.enabled[m]) && never_taken(h))
            {
                scc.iter().for_each(|&m| self.out[m].push((r, Some(k as u32))));
            } else if inst.strong && scc.iter().all(|&m| !inst.enabled[m]) {
                scc.iter().for_each(|&m| self.out[m].push((r, None)));
            } else if let Some((k, h)) = helpers()
                .find(|(_, h)| h.strong && scc.iter().any(|&m| h.enabled[m]) && never_taken(h))
            {
                scc.iter().for_each(|&m| self.out[m].push((r, Some(k as u32))));
                let off: Vec<usize> = scc.iter().copied().filter(|&m| !h.enabled[m]).collect();
                self.rank(&off)?;
            } else {
                return Err(format!(
                    "no ranking for the spec's fairness condition {} at state {}: a fair path \
                     of the model can avoid its step forever. The check passed, so the engine \
                     and the certificate's fairness disagree",
                    inst.fairness + 1,
                    scc[0]
                ));
            }
        }
        Ok(())
    }
}

/// The strongly connected components of `nodes`, over the steps between them that aren't
/// `inst`'s `C` steps, sinks first (Tarjan's algorithm, without recursion).
fn components(raw: &Raw, inst: &Instance, nodes: &[usize]) -> Vec<Vec<usize>> {
    const NONE: u32 = u32::MAX;
    let n = raw.states.len();
    let mut member = vec![false; n];
    for &m in nodes {
        member[m] = true;
    }
    let member = &member;
    let edges = |m: usize| {
        raw.succ[m]
            .iter()
            .enumerate()
            .filter(move |&(e, &t)| member[t as usize] && !inst.taken[m][e])
            .map(|(_, &t)| t as usize)
    };
    let (mut index, mut low, mut on) = (vec![NONE; n], vec![0u32; n], vec![false; n]);
    let (mut stack, mut out, mut next) = (Vec::new(), Vec::new(), 0u32);
    for &root in nodes {
        if index[root] != NONE {
            continue;
        }
        // Each frame: a node and how many of its edges are done.
        let mut frames: Vec<(usize, usize)> = vec![(root, 0)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on[root] = true;
        while let Some(&mut (v, ref mut done)) = frames.last_mut() {
            if let Some(w) = edges(v).nth(*done) {
                *done += 1;
                if index[w] == NONE {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on[w] = true;
                    frames.push((w, 0));
                } else if on[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            frames.pop();
            if let Some(&(u, _)) = frames.last() {
                low[u] = low[u].min(low[v]);
            }
            if low[v] == index[v] {
                let mut scc = Vec::new();
                loop {
                    let w = stack.pop().expect("v is on the stack");
                    on[w] = false;
                    scc.push(w);
                    if w == v {
                        break;
                    }
                }
                scc.sort_unstable();
                out.push(scc);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn inst(enabled: Vec<bool>, taken: Vec<Vec<bool>>) -> Instance {
        Instance { fairness: 0, strong: false, binders: Vec::new(), enabled, taken }
    }

    /// Two-phase counter, 0 -> 1 -> 2 -> 0, where the step out of 2 is the `C` step and one
    /// helper takes every step: ranks fall towards 2.
    #[test]
    fn ranks_fall_towards_the_c_step() {
        let raw = Raw {
            refinement: 0,
            states: [Value::Int(0), Value::Int(1), Value::Int(2)].into_iter().collect(),
            initial: 1,
            succ: vec![vec![1], vec![2], vec![0]],
            spec: Vec::new(),
            helpers: vec![inst(vec![true; 3], vec![vec![true]; 3])],
            sym: None,
        };
        let spec = inst(vec![true; 3], vec![vec![false], vec![false], vec![true]]);
        let levels = Ranker::new(&raw, &spec).levels().unwrap();
        assert_eq!(levels, vec![vec![(2, Some(0))], vec![(1, Some(0))], vec![(0, Some(0))]]);
    }

    /// A cycle with no `C` step and a helper always enabled: no ranking.
    #[test]
    fn a_fair_cycle_without_c_has_no_ranking() {
        let raw = Raw {
            refinement: 0,
            states: [Value::Int(0), Value::Int(1)].into_iter().collect(),
            initial: 1,
            succ: vec![vec![1], vec![0]],
            spec: Vec::new(),
            helpers: vec![inst(vec![true; 2], vec![vec![true]; 2])],
            sym: None,
        };
        let spec = inst(vec![true; 2], vec![vec![false], vec![false]]);
        assert!(Ranker::new(&raw, &spec).levels().is_err());
    }

    /// The same cycle with a strongly fair helper enabled only at 1 that the cycle never
    /// takes, and another weakly fair one enabled at 0: two levels at 0, one at 1.
    #[test]
    fn a_strongly_fair_helper_ranks_where_it_is_disabled_below_it() {
        let mut sf = inst(vec![false, true], vec![vec![false]; 2]);
        sf.strong = true;
        let raw = Raw {
            refinement: 0,
            states: [Value::Int(0), Value::Int(1)].into_iter().collect(),
            initial: 1,
            succ: vec![vec![1], vec![0]],
            spec: Vec::new(),
            helpers: vec![sf, inst(vec![true, false], vec![vec![false]; 2])],
            sym: None,
        };
        let spec = inst(vec![true; 2], vec![vec![false], vec![false]]);
        let levels = Ranker::new(&raw, &spec).levels().unwrap();
        assert_eq!(levels, vec![vec![(0, Some(0)), (0, Some(1))], vec![(0, Some(0))]]);
    }

    /// A strong instance ranks every node; a component without `Q` gets a level with no
    /// helper.
    #[test]
    fn a_strong_instance_ranks_every_node() {
        let raw = Raw {
            refinement: 0,
            states: [Value::Int(0), Value::Int(1)].into_iter().collect(),
            initial: 1,
            succ: vec![vec![1], vec![]],
            spec: Vec::new(),
            helpers: vec![inst(vec![true, false], vec![vec![true], vec![]])],
            sym: None,
        };
        let mut spec = inst(vec![true, false], vec![vec![false], vec![]]);
        spec.strong = true;
        let levels = Ranker::new(&raw, &spec).levels().unwrap();
        assert_eq!(levels, vec![vec![(1, Some(0))], vec![(0, None)]]);
    }

    /// The binary layout reads back to the same nodes and edges (pins `write_binary`'s
    /// arithmetic; `formal/Cert` reads the same layout).
    #[test]
    fn the_binary_layout_reads_back() {
        let s = |x: i64| Value::Struct(spock_ir::TypeId(0), vec![Value::Int(x), Value::Seq(vec![Value::Bool(true)])]);
        let values = [s(-3), s(4), s(-3)];
        let raw = Raw {
            refinement: 1,
            states: values.iter().cloned().collect(),
            initial: 1,
            succ: vec![vec![1, 2], vec![], vec![0]],
            spec: Vec::new(),
            helpers: Vec::new(),
            sym: None,
        };
        let cert = build(raw).unwrap();
        let mut out = Vec::new();
        cert.write_binary(&serde_json::json!({"spec": "s"}), &mut out).unwrap();
        let u64_at = |p: usize| u64::from_le_bytes(out[p..p + 8].try_into().unwrap()) as usize;
        assert_eq!(&out[..8], MAGIC);
        assert_eq!(u32::from_le_bytes(out[8..12].try_into().unwrap()), 3);
        let h = u64_at(16);
        let header: serde_json::Value = serde_json::from_slice(&out[24..24 + h]).unwrap();
        assert_eq!((header["spec"].as_str(), header["refinement"].as_u64()), (Some("s"), Some(1)));
        assert_eq!(header["init"], serde_json::json!([0]));
        let mut p = 24 + h;
        let t = u64_at(p);
        p += 8;
        let ends: Vec<usize> = (0..t).map(|i| u64_at(p + 8 * i)).collect();
        p += 8 * t + ends.last().copied().unwrap_or(0);
        let n = u64_at(p);
        p += 8;
        let u32_at = |p: usize| u32::from_le_bytes(out[p..p + 4].try_into().unwrap());
        let ids: Vec<u32> = (0..n).map(|i| u32_at(p + 4 * i)).collect();
        p += 4 * n;
        for (i, id) in ids.iter().enumerate() {
            assert_eq!(cert.nodes.table.get(*id), values[i]);
        }
        assert_eq!(t, cert.nodes.table.len());
        let edge_ends: Vec<usize> = (0..n).map(|i| u64_at(p + 8 * i)).collect();
        p += 8 * n;
        let m = u64_at(p);
        p += 8;
        let targets: Vec<u32> =
            (0..m).map(|i| u32::from_le_bytes(out[p + 4 * i..p + 4 * i + 4].try_into().unwrap())).collect();
        assert_eq!((edge_ends, targets), (vec![2, 2, 3], vec![1, 2, 0]));
        assert_eq!(p + 4 * m, out.len());
    }
}