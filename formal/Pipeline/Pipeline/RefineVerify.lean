import Pipeline.Refine
import Pipeline.Scc

/-!
# `verifyRefine`: search, ranks and the refinement check in one closed term

`hints` computes what `checkRefine` takes and does not trust: the mapping's values, where
`A`'s fairness conditions are enabled, and for each of them the ranks of `Pipeline.Scc`, on the
graph of the model's states. `verifyRefineK` is for `decide +kernel`, `verifyRefineN` for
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

/-- The positions of the states of `S`, which is in `Val.cmp` order, as a search tree. -/
def indexTree (S : List Val) : Tree (Val × Nat) := (Tree.build (S.length + 1) S.length S.zipIdx).1

/-- The position of a state in the list of `n` states that `T` indexes (`n` for another).
`T` is an argument so that a caller builds it once. -/
def indexIn (T : Tree (Val × Nat)) (n : Nat) (s : Val) : Nat := (T.lookup Val.cmp s).getD n

/-- The hints of a refinement check, from the model's states in `Val.cmp` order. -/
def hints (M A : Model) (f : Expr) (S : List Val) : Hints :=
  let n := S.length
  let ixT := indexTree S
  let ix := indexIn ixT n
  let maps : Array Val := (S.map (mapAt M f)).toArray
  let infos : Array StateInfo := (S.map fun s =>
    let u := mapAt M f s
    let cs := M.fairness.map fun a => succs M a.act s
    let bs := A.fairness.map fun b => succs A b.act u
    { en := bs.map (enabledIn · u)
      enabled := cs.map (enabledIn · s)
      edges := ((succs M M.next s).filter fun s' => !eqB s' s).map fun s' =>
        let u' := maps.getD (ix s') default
        (ix s', holders s' cs, bs.map fun bl => memB u' bl && !eqB u' u) }).toArray
  let rks : Array (Array (List Nat)) := (A.fairness.zipIdx.map fun (b, j) =>
    let inU : Array Bool := (infos.toList.map fun i => b.strong || i.en.getD j false).toArray
    Scc.ranks
      { strong := M.fairness.map (·.strong)
        edges := (infos.toList.map fun i => i.edges.filterMap fun (y, ls, steps) =>
          if inU.getD y false && !steps.getD j true then some (y, ls) else none).toArray
        enabled := (infos.toList.map (·.enabled)).toArray
        recs := (infos.toList.map fun i => !b.strong || i.en.getD j false).toArray }
      inU).toArray
  { map := fun s => maps.getD (ix s) default
    en := fun s => match infos[ix s]? with
      | some i => i.en
      | none => []
    rk := fun j s => (rks.getD j #[]).getD (ix s) []
    depth := M.fairness.length + 1
    ix := ix }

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
