import Pipeline.Refine
import Pipeline.Scc

/-!
# `verifyRefine`: search, ranks and the refinement check in one closed term

`hints` computes what `checkRefine` takes and does not trust: the mapping's values, where
`A`'s fairness conditions are enabled, and for each of them the ranks of `Pipeline.Scc`, on the
graph of the model's states (`stateGraph`, `obGraph`, which the search for a violation,
`Pipeline/FindLasso.lean`, reads too). `verifyRefineK` is for `decide +kernel`, `verifyRefineN` for
`native_decide`; their soundness is `checkRefine_sound`.
-/

namespace Pipeline

open TypedTLA

/-- What `hints` keeps of a state. An edge is a state-changing successor's index, the model's
fairness conditions whose action takes it, and for each condition of `A` whether its image is
a step of that condition. -/
structure StateInfo where
  en : List Bool
  enabled : List Bool
  edges : List (Nat × List Nat × List Bool)

/-- The indices of the lists that hold `x`. -/
def holders (x : Val) (ls : List (List Val)) : List Nat :=
  ls.zipIdx.filterMap fun (l, i) => if memB x l then some i else none

/-- The model's states in `Val.cmp` order, as a graph: each state's index, the mapping's value
at each state, and each state's `StateInfo`. -/
structure StateGraph where
  /-- The index of a state, the number of states for a value that is none of them. -/
  ix : Val → Nat
  maps : Array Val
  infos : Array StateInfo

def stateGraph (M A : Model) (f : Expr) (S : List Val) : StateGraph :=
  let n := S.length
  let ixT : Tree (Val × Nat) := (Tree.build (n + 1) n S.zipIdx).1
  let ix (s : Val) : Nat := (ixT.lookup Val.cmp s).getD n
  let maps : Array Val := (S.map (mapAt f)).toArray
  let infos : Array StateInfo := (S.map fun s =>
    let u := mapAt f s
    let cs := M.fairness.map fun a => succs a.act s
    let bs := A.fairness.map fun b => succs b.act u
    { en := bs.map (enabledIn · u)
      enabled := cs.map (enabledIn · s)
      edges := ((succs M.next s).filter fun s' => !eqB s' s).map fun s' =>
        let u' := maps.getD (ix s') default
        (ix s', holders s' cs, bs.map fun bl => memB u' bl && !eqB u' u) }).toArray
  { ix, maps, infos }

/-- The graph for fair cycles of the model among the states `inU` that visit `recs`, on the
steps whose image `takes` accepts (given, per fairness condition of `A`, whether the image is
a step of it). -/
def graphOf (M : Model) (infos : Array StateInfo) (inU recs : Array Bool)
    (takes : List Bool → Bool) : Scc.Graph where
  strong := M.fairness.map (·.strong)
  edges := (infos.toList.map fun i => i.edges.filterMap fun (y, ls, steps) =>
    if inU.getD y false && takes steps then some (y, ls) else none).toArray
  enabled := (infos.toList.map (·.enabled)).toArray
  recs := recs

/-- The graph of the obligation of `A`'s fairness condition `j`, `b`: the states a violation
stays in, the steps it takes among them (those whose image is not a step of `b`), and the
states it visits infinitely often. -/
def obGraph (M : Model) (infos : Array StateInfo) (b : Fair) (j : Nat) : Scc.Graph × Array Bool :=
  let inU : Array Bool := (infos.toList.map fun i => b.strong || i.en.getD j false).toArray
  (graphOf M infos inU (infos.toList.map fun i => !b.strong || i.en.getD j false).toArray
    (fun steps => !steps.getD j true), inU)

/-- The hints of a refinement check, from the model's states in `Val.cmp` order. -/
def hints (M A : Model) (f : Expr) (S : List Val) : Hints :=
  let sg := stateGraph M A f S
  let rks : Array (Array (List Nat)) := (A.fairness.zipIdx.map fun (b, j) =>
    match obGraph M sg.infos b j with
    | (g, inU) => Scc.ranks g inU).toArray
  { map := fun s => sg.maps.getD (sg.ix s) default
    en := fun s => match sg.infos[sg.ix s]? with
      | some i => i.en
      | none => []
    rk := fun j s => (rks.getD j #[]).getD (sg.ix s) []
    depth := M.fairness.length + 1 }

/-- `checkRefine` on a tree, with the hints computed from its states. -/
def refineOn (M A : Model) (f : Expr) (S : List Val) (t : VTree) : Bool :=
  checkRefine M A f t (hints M A f S)

/-- Refinement for the kernel. `fuel` bounds the search's depth. -/
def verifyRefineK (M A : Model) (f : Expr) (fuel : Nat := 1000) : Bool :=
  let t := SearchK.search M fuel
  refineOn M A f t.toList t

/-- Refinement for the compiler. -/
def verifyRefineN (M A : Model) (f : Expr) : Bool :=
  match searchSorted M with
  | .ok S => refineOn M A f S (Tree.ofList S)
  | .error _ => false

theorem verifyRefineK_sound {M A : Model} {f : Expr} {fuel : Nat}
    (h : verifyRefineK M A f fuel = true) : ClosedRefines M A f := checkRefine_sound h

theorem verifyRefineN_sound {M A : Model} {f : Expr} (h : verifyRefineN M A f = true) :
    ClosedRefines M A f := by
  unfold verifyRefineN at h
  split at h
  · exact checkRefine_sound h
  · cases h

end Pipeline
