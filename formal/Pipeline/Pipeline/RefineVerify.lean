import Pipeline.Refine
import Pipeline.Scc

/-!
# `verifyRefine`: search, ranks and the refinement check in one closed term

`View.hints` computes what the refinement check takes and does not trust: the mapping's
values, where the spec's fairness conditions are enabled, and for each of them the ranks of
`Pipeline.Scc`, on the graph of the model's states. It is written on views, so the same hints
serve Typed TLA values and IR values. `verifyRefineK` is for `decide +kernel`, `verifyRefineN` for
`native_decide`; their soundness is `checkRefine_sound`.
-/

namespace Pipeline

open TypedTLA

/-- What `hints` keeps of a state. An edge is a state-changing successor's index, the model's
fairness conditions whose action takes it, and for each condition of the spec whether its
image is a step of that condition. -/
structure StateInfo where
  en : List Bool
  enabled : List Bool
  edges : List (Nat × List Nat × List Bool)

namespace View

variable {X Xa : Type} [Inhabited Xa] (V : View X) (W : View Xa)

/-- The indices of the lists that hold `x`. -/
def holders (x : X) (ls : List (List X)) : List Nat :=
  ls.zipIdx.filterMap fun (l, i) => if memBy V.cmp x l then some i else none

/-- The hints of a refinement check, from the model's states in the view's order. Where the
view errs they hold defaults, and the check fails there. -/
def hints (mapv : X → Option Xa) (S : List X) : Hints X Xa :=
  let n := S.length
  let ixT : Tree (X × Nat) := (Tree.build (n + 1) n S.zipIdx).1
  let ix (s : X) : Nat := (ixT.lookup V.cmp s).getD n
  let mapD (s : X) : Xa := (mapv s).getD default
  let maps : Array Xa := (S.map mapD).toArray
  let infos : Array StateInfo := (S.map fun s =>
    let u := mapD s
    let cs := (V.fairSuccs s).getD []
    let bs := (W.fairSuccs u).getD []
    { en := bs.map (W.enabledIn · u)
      enabled := cs.map (V.enabledIn · s)
      edges := (V.movesOr s).map fun s' =>
        let u' := maps.getD (ix s') default
        (ix s', V.holders s' cs, bs.map fun bl => memBy W.cmp u' bl && !W.eq u' u) }).toArray
  let rks : Array (Array (List Nat)) := (W.fair.zipIdx.map fun (b, j) =>
    let inU : Array Bool := (infos.toList.map fun i => b.1 || i.en.getD j false).toArray
    Scc.ranks
      { strong := V.fair.map (·.1)
        edges := (infos.toList.map fun i => i.edges.filterMap fun (y, ls, steps) =>
          if inU.getD y false && !steps.getD j true then some (y, ls) else none).toArray
        enabled := (infos.toList.map (·.enabled)).toArray
        recs := (infos.toList.map fun i => !b.1 || i.en.getD j false).toArray }
      inU).toArray
  { map := fun s => maps.getD (ix s) default
    en := fun s => match infos[ix s]? with
      | some i => i.en
      | none => []
    rk := fun j s => (rks.getD j #[]).getD (ix s) []
    depth := V.fair.length + 1 }

end View

/-- `checkRefine` on a tree, with the hints computed from its states. -/
def refineOn (M A : Model) (f : Expr) (S : List Val) (t : VTree) : Bool :=
  checkRefine M A f t (M.view.hints A.view (mapOf f) S)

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
