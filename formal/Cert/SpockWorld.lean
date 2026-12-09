import Cert.SpockLoad
import Std.Data.HashMap

/-!
`spockworld CERT.json OUT.json`: writes the explicit `TlcCert.World` (F0016) of a certificate
that `spock check --certificate` wrote, for the Spock/TLC differential (`tlc/differential.py`).

The concrete graph is the certificate's states with the model's steps (`World.succL`), as
`spockcert` aligns them. Each state's image is `World.f`, evaluated here by the Lean IR
evaluator; the abstract graph is every state reachable from the spec's initial states
(`absInits`, `absSucc`), plus a fresh node with no steps for an image that is none of them,
as `tlc/dump.py` does. Edge labels: 0 for a step, and one label per fairness instance on
the edges where its `angleB` holds. An instance enabled at a state (`enabledB`) must have a
labelled edge there, else the translation would change what the instance means, and the
program refuses.
-/

open Lean (Json toJson)
open SpockIR SpockCert

/-- Graph nodes for values, interned by their JSON encoding. -/
structure Interned where
  ids : Std.HashMap String Nat := {}
  vals : Array Val := #[]

def Interned.get (t : Interned) (v : Val) : Option Nat := t.ids.get? (encodeVal v).compress

def Interned.add (t : Interned) (v : Val) : Interned × Nat :=
  let k := (encodeVal v).compress
  match t.ids.get? k with
  | some n => (t, n)
  | none => ({ ids := t.ids.insert k t.vals.size, vals := t.vals.push v }, t.vals.size)

/-- The abstract states reachable from the spec's initial states. -/
def abstractStates (w : World) : Interned := Id.run do
  let mut t : Interned := {}
  for a in w.absInits do
    t := (t.add a).1
  let mut i := 0
  -- Each pass of the loop visits one state; `vals` grows by its new successors.
  for _ in [0:1000000000] do
    if h : i < t.vals.size then
      for b in w.absSucc t.vals[i] do
        t := (t.add b).1
      i := i + 1
    else break
  return t

def edgeJson (t l : Nat) : Json := Json.arr #[t, l]

/-- One row of `succ`: label 0 for each step, and the instance's label where its `<A>` holds.
    Fails at the first instance enabled at `x` without a labelled edge. -/
def row (w : World) (insts : Array Inst) (base : Nat) (x : Val) (succ : List (Val × Nat)) :
    Except String (Array Json) := do
  let mut out := #[]
  for (y, t) in succ do
    out := out.push (edgeJson t 0)
    for h : k in [0:insts.size] do
      if w.angleB insts[k] x y then out := out.push (edgeJson t (base + k))
  for h : k in [0:insts.size] do
    let labelled := succ.any fun (y, _) => w.angleB insts[k] x y
    if w.enabledB insts[k] x && !labelled then
      throw s!"instance {k} is enabled off the graph's steps"
  return out

def instName (kind : String) (i : Inst) : String :=
  s!"{kind}{i.fairness}{(i.binders.map fun b => (encodeVal b).compress)}"

def main (args : List String) : IO UInt32 := do
  let [inp, outp] := args | do IO.eprintln "usage: spockworld CERT.json OUT.json"; return 2
  let l ← load inp
  let w := l.w
  let st := l.F.st
  -- The translation must be of exactly Spock's graph: every model step the evaluator
  -- generates is a certificate edge (`load` marks a missing one with `st.size`), every
  -- certificate edge between distinct states is a model step (`load` drops others), every
  -- initial state is a certificate node, and no evaluator call the World reads failed
  -- (`World.total`; an error would read as "no steps").
  let doc ← readJson inp
  let ejs := (← liftD "edges" (do arr (← field (← field doc "certificate") "edges"))).toArray
  let fail (msg : String) : IO UInt32 := do IO.eprintln s!"{inp}: {msg}"; return 1
  for h : n in [0:st.size] do
    let tgt := l.F.tgt.getD n #[]
    if tgt.contains st.size then return ← fail s!"state {n}: a model step that is no certificate node"
    let raw ← liftD "edges" (do (← arr (ejs.getD n Json.null)).mapM nat)
    let raw := (raw.filter (· ≠ n)).eraseDups
    unless raw.length == tgt.toList.eraseDups.length && raw.all tgt.contains do
      return ← fail s!"state {n}: the certificate's edges are not the model's steps"
  if l.F.ini.contains st.size then return ← fail "an initial state that is no certificate node"
  unless w.total l.F do return ← fail "an evaluator call failed (World.total)"
  -- Abstract nodes: the reachable abstract states, then the unreached images.
  let mut a := abstractStates w
  let reachable := a.vals.size
  let mut map := #[]
  for s in st do
    let (a', n) := a.add (w.f s)
    a := a'
    map := map.push n
  let ns := w.spec.size
  let labels := #["step"] ++ w.spec.map (instName "spec") ++ w.helpers.map (instName "helper")
  let mut csucc := #[]
  for h : n in [0:st.size] do
    let targets := (l.F.tgt.getD n #[]).toList
    let succ := targets.map fun t => (st.getD t default, t)
    match row w w.helpers (1 + ns) st[n] succ with
    | .ok r => csucc := csucc.push (Json.arr r)
    | .error e => do IO.eprintln s!"concrete state {n}: {e}"; return 1
  let mut asucc := #[]
  for h : n in [0:a.vals.size] do
    let succ := if n < reachable then
      ((w.absSucc a.vals[n]).filter (· ≠ a.vals[n])).eraseDups.map fun b => (b, (a.get b).getD 0)
    else []
    match row w w.spec 1 a.vals[n] succ with
    | .ok r => asucc := asucc.push (Json.arr r)
    | .error e => do IO.eprintln s!"abstract state {n}: {e}"; return 1
  let ainit := (w.absInits.filterMap a.get).eraseDups
  let cinit := l.F.ini.toList.filter (· < st.size)
  let insts (kind : String) (xs : Array Inst) (base : Nat) := Json.arr <| xs.mapIdx fun k i =>
    Json.mkObj [("name", instName kind i), ("labels", Json.arr #[base + k]), ("strong", i.strong),
      ("fairness", i.fairness), ("binders", Json.arr (i.binders.toArray.map encodeVal))]
  let world := Json.mkObj [
    ("version", (1 : Nat)),
    ("name", s!"spock {inp}"),
    ("stats", Json.mkObj [("unreachable_images", a.vals.size - reachable)]),
    ("labels", Json.arr (labels.map Json.str)),
    ("concrete", Json.mkObj [("init", Json.arr (cinit.toArray.map toJson)), ("succ", Json.arr csucc)]),
    ("abstract", Json.mkObj [("init", Json.arr (ainit.toArray.map toJson)), ("succ", Json.arr asucc)]),
    ("map", Json.arr (map.map toJson)),
    ("spec", insts "spec" w.spec 1),
    ("helpers", insts "helper" w.helpers (1 + ns))]
  IO.FS.writeFile outp world.compress
  IO.println s!"{inp}: concrete {st.size} states, abstract {reachable} states \
    (+{a.vals.size - reachable} unreached images), {ns} spec instances, {w.helpers.size} helpers"
  return 0
