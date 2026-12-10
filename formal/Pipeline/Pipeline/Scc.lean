/-!
# Ranks for `ExitRep`, computed and not trusted

A graph on `0 .. n-1` with, per node, whether it is `Rec` and which fairness conditions are
enabled, and per edge the conditions whose action takes it. `ranks` returns for each node the
rank that `Pipeline.ExitRep` asks for, when one exists: level by level, the strongly connected
components of the nodes still alive (Tarjan, reverse topological numbers, so no edge rises),
and for each component a tag:

* `dead` if no node of it is `Rec`;
* else a weak condition enabled at all its nodes with no edge of its action inside;
* else a strong condition enabled at some node with no edge of its action inside: the nodes
  that do not enable it stay alive for the next level;
* else `dead`, which the check rejects: the component is a fair cycle through a `Rec` node.

A rank position is `component * (nf + 1) + tag`, with tag `0` for `dead` and `i + 1` for
condition `i` (`Pipeline.tagOf` reads it back).

Nothing here is proved: `Pipeline.checkRefine` checks the ranks. Every function is structural
on fuel or a list, and arrays are read and written by index only, so that the kernel reduces
them.
-/

namespace Pipeline.Scc

/-- Tarjan's state. `idx` is `0` for an unvisited node. `call` is the recursion: a node and
its successors not yet looked at. -/
structure St where
  idx : Array Nat
  low : Array Nat
  on : Array Bool
  stk : List Nat := []
  comp : Array Nat
  next : Nat := 0
  ncomp : Nat := 0
  call : List (Nat × List Nat) := []

/-- Pop the stack down to `v`: the popped nodes are component `c`. -/
def popTo (v c : Nat) : List Nat → Array Bool → Array Nat → List Nat × Array Bool × Array Nat
  | [], on, comp => ([], on, comp)
  | w :: stk, on, comp =>
    let on := on.setIfInBounds w false
    let comp := comp.setIfInBounds w c
    if w == v then (stk, on, comp) else popTo v c stk on comp

def visit (succ : Nat → List Nat) (v : Nat) (st : St) : St :=
  { st with idx := st.idx.setIfInBounds v (st.next + 1), low := st.low.setIfInBounds v (st.next + 1),
            on := st.on.setIfInBounds v true, stk := v :: st.stk, next := st.next + 1,
            call := (v, succ v) :: st.call }

/-- Tarjan's algorithm with an explicit stack, one step per unit of fuel. -/
def run (succ : Nat → List Nat) (alive : Nat → Bool) : Nat → List Nat → St → St
  | 0, _, st => st
  | fuel + 1, roots, st =>
    match st.call with
    | [] => match roots with
      | [] => st
      | r :: roots =>
        if alive r && st.idx.getD r 0 == 0 then run succ alive fuel roots (visit succ r st)
        else run succ alive fuel roots st
    | (v, []) :: rest =>
      let lv := st.low.getD v 0
      let st := if lv == st.idx.getD v 0 then
          match popTo v st.ncomp st.stk st.on st.comp with
          | (stk, on, comp) => { st with stk, on, comp, ncomp := st.ncomp + 1 }
        else st
      match rest with
      | (p, ws) :: rest' =>
        run succ alive fuel roots
          { st with low := st.low.setIfInBounds p (min (st.low.getD p 0) lv), call := (p, ws) :: rest' }
      | [] => run succ alive fuel roots { st with call := [] }
    | (v, w :: ws) :: rest =>
      let st := { st with call := (v, ws) :: rest }
      if !alive w then run succ alive fuel roots st
      else
        let iw := st.idx.getD w 0
        if iw == 0 then run succ alive fuel roots (visit succ w st)
        else if st.on.getD w false then
          run succ alive fuel roots { st with low := st.low.setIfInBounds v (min (st.low.getD v 0) iw) }
        else run succ alive fuel roots st

/-- The component of each alive node, numbered so that no edge goes to a higher number. -/
def components (n : Nat) (succ : Nat → List Nat) (alive : Nat → Bool) (edges : Nat) : Array Nat × Nat :=
  let st := run succ alive (3 * n + edges + 8) (List.range n)
    { idx := Array.replicate n 0, low := Array.replicate n 0, on := Array.replicate n false,
      comp := Array.replicate n 0 }
  (st.comp, st.ncomp)

/-- The graph of one obligation. -/
structure Graph where
  /-- The number of the model's fairness conditions, and which are strong. -/
  strong : List Bool
  /-- Per node: its edges, each with the conditions whose action takes it. -/
  edges : Array (List (Nat × List Nat))
  /-- Per node: which conditions are enabled. -/
  enabled : Array (List Bool)
  /-- Per node: whether it is `Rec`. -/
  recs : Array Bool

/-- What a level knows of a component. -/
structure Agg where
  noRec : Bool := true
  enAll : List Bool
  enSome : List Bool
  inside : List Bool

def orAt (l : List Bool) (is : List Nat) : List Bool :=
  l.zipIdx.map fun (b, i) => b || is.contains i

/-- The first condition that `p` accepts, as a tag (`0` if none). -/
def pick (p : Nat → Bool) (nf : Nat) : Nat :=
  match (List.range nf).find? p with
  | some i => i + 1
  | none => 0

def Agg.tag (strong : List Bool) (a : Agg) : Nat :=
  if a.noRec then 0 else
  let nf := strong.length
  match pick (fun i => !strong.getD i false && a.enAll.getD i false && !a.inside.getD i true) nf with
  | 0 => pick (fun i => strong.getD i false && a.enSome.getD i false && !a.inside.getD i true) nf
  | t => t

/-- One level: the alive nodes get one more rank position; those that stay alive are returned. -/
def level (g : Graph) (alive : Array Bool) (rk : Array (List Nat)) : Array Bool × Array (List Nat) :=
  let n := alive.size
  let nf := g.strong.length
  let isAlive (x : Nat) : Bool := alive.getD x false
  let succ (x : Nat) : List Nat := (g.edges.getD x []).map (·.1)
  let m := (List.range n).foldl (fun k x => k + (g.edges.getD x []).length) 0
  let (comp, nc) := components n succ isAlive m
  let empty : Agg := { enAll := List.replicate nf true, enSome := List.replicate nf false,
                       inside := List.replicate nf false }
  let aggs : Array Agg := (List.range n).foldl (fun aggs x =>
    if !isAlive x then aggs else
      let c := comp.getD x 0
      let a := aggs.getD c empty
      let en := g.enabled.getD x []
      let ins := (g.edges.getD x []).foldl (fun ins (y, ls) =>
        if isAlive y && comp.getD y 0 == c then orAt ins ls else ins) a.inside
      aggs.setIfInBounds c
        { noRec := a.noRec && !g.recs.getD x true,
          enAll := List.zipWith (· && ·) a.enAll en, enSome := List.zipWith (· || ·) a.enSome en,
          inside := ins }) (Array.replicate nc empty)
  let tags : Array Nat := (aggs.toList.map (Agg.tag g.strong)).toArray
  (List.range n).foldl (fun (alive', rk') x =>
    if !isAlive x then (alive', rk') else
      let c := comp.getD x 0
      let t := tags.getD c 0
      let stays := t != 0 && g.strong.getD (t - 1) false && !(g.enabled.getD x []).getD (t - 1) true
      (alive'.setIfInBounds x stays, rk'.setIfInBounds x (rk'.getD x [] ++ [c * (nf + 1) + t])))
    (Array.replicate n false, rk)

def levels (g : Graph) : Nat → Array Bool → Array (List Nat) → Array (List Nat)
  | 0, _, rk => rk
  | fuel + 1, alive, rk =>
    if alive.toList.any id then
      match level g alive rk with
      | (alive', rk') => levels g fuel alive' rk'
    else rk

/-- The rank of every node of `inU`, the others' empty. At most one level per strong
condition, and one more. -/
def ranks (g : Graph) (inU : Array Bool) : Array (List Nat) :=
  levels g (g.strong.length + 1) inU (Array.replicate inU.size [])

end Pipeline.Scc
