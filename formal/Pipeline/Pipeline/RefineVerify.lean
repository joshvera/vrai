import Pipeline.Refine
import Pipeline.Scc

/-!
# `verifyRefine`: search, ranks and the refinement check in one closed term

`View.hints` computes what the refinement check takes and does not trust: the mapping's
values, where the spec's fairness conditions are enabled, and for each of them the ranks of
`Pipeline.Scc`, on the graph of the model's states. It is written on views, so the same hints
serve Typed TLA values and IR values. The graph is built once (`View.stateGraph`, and per
fairness condition of the spec `obGraph`): the hints read it, and so does the search for a
violation (`Pipeline/FindLasso.lean`). `verifyRefineK` is for `decide +kernel`, `verifyRefineN`
for `native_decide`; their soundness is `checkRefine_sound`.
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

/-- The indices of the lists that hold `x`, for states that are not read through a `View`
(`Pipeline.IR.RefineSymVerify`); `View.holders` is the same on a view. -/
def holders {V : Type} [StateEq V] (x : V) (ls : List (List V)) : List Nat :=
  ls.zipIdx.filterMap fun (l, i) => if StateEq.mem x l then some i else none

/-- The positions of the states of `S`, which is in the order of the comparison `indexIn`
reads it by, as a search tree. -/
def indexTree {X : Type} (S : List X) : Tree (X × Nat) :=
  (Tree.build (S.length + 1) S.length S.zipIdx).1

/-- The position of a state in the list of `n` states that `T` indexes (`n` for another).
`T` is an argument so that a caller builds it once. -/
def indexIn {X : Type} (cmp : X → X → Ordering) (T : Tree (X × Nat)) (n : Nat) (s : X) : Nat :=
  (T.lookup cmp s).getD n

/-- The graph for fair cycles, under the fairness conditions `strongM` of the model, among the
states `inU` of `infos` that visit `recs`, on the steps whose image `takes` accepts (given, per
fairness condition of the spec, whether the image is a step of it). -/
def graphOf (strongM : List Bool) (infos : Array StateInfo) (inU recs : Array Bool)
    (takes : List Bool → Bool) : Scc.Graph where
  strong := strongM
  edges := (infos.toList.map fun i => i.edges.filterMap fun (y, ls, steps) =>
    if inU.getD y false && takes steps then some (y, ls) else none).toArray
  enabled := (infos.toList.map (·.enabled)).toArray
  recs := recs

/-- The graph of the obligation of the spec's fairness condition `j` (`strong`: whether it is
strong): the states a violation stays in, the steps it takes among them (those whose image is
not a step of the condition), and the states it visits infinitely often. -/
def obGraph (strongM : List Bool) (infos : Array StateInfo) (strong : Bool) (j : Nat) :
    Scc.Graph × Array Bool :=
  let inU : Array Bool := (infos.toList.map fun i => strong || i.en.getD j false).toArray
  (graphOf strongM infos inU (infos.toList.map fun i => !strong || i.en.getD j false).toArray
    (fun steps => !steps.getD j true), inU)

/-- The ranks of `Pipeline.Scc` for each fairness condition of the spec (`strongA`: which are
strong), on the graph `infos` of a model whose fairness conditions are `strongM`. -/
def ranksOf (strongM strongA : List Bool) (infos : Array StateInfo) :
    Array (Array (List Nat)) :=
  (strongA.zipIdx.map fun (strong, j) =>
    match obGraph strongM infos strong j with
    | (g, inU) => Scc.ranks g inU).toArray

/-- The model's states in the view's order, as a graph: each state's index, the mapping's
value at each state, and each state's `StateInfo`. -/
structure StateGraph (X Xa : Type) where
  /-- The index of a state, the number of states for a value that is none of them. -/
  ix : X → Nat
  maps : Array Xa
  infos : Array StateInfo

namespace View

variable {X Xa : Type} [Inhabited Xa] (V : View X) (W : View Xa)

/-- The indices of the lists that hold `x`. -/
def holders (x : X) (ls : List (List X)) : List Nat :=
  ls.zipIdx.filterMap fun (l, i) => if memBy V.cmp x l then some i else none

/-- The graph of the model's states `S`, in the view's order, under the mapping `mapv` into
the spec `W`. Where the view errs it holds defaults. -/
def stateGraph (mapv : X → Option Xa) (S : List X) : StateGraph X Xa :=
  let n := S.length
  let ixT := indexTree S
  let ix := indexIn V.cmp ixT n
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
  { ix, maps, infos }

/-- The fairness conditions of the view: which are strong. -/
def strongs : List Bool := V.fair.map (·.1)

/-- The hints of a refinement check, from the model's states in the view's order. Where the
view errs they hold defaults, and the check fails there. -/
def hints (mapv : X → Option Xa) (S : List X) : Hints X Xa :=
  let sg := V.stateGraph W mapv S
  let rks := ranksOf V.strongs W.strongs sg.infos
  { map := fun s => sg.maps.getD (sg.ix s) default
    en := fun s => match sg.infos[sg.ix s]? with
      | some i => i.en
      | none => []
    rk := fun j s => (rks.getD j #[]).getD (sg.ix s) []
    depth := V.fair.length + 1
    ix := sg.ix }

end View

/-- `checkRefine` on a tree, with the hints computed from its states. -/
def refineOn (M A : Model) (f : Expr) (S : List Val) (t : VTree) : Bool :=
  checkRefine M A f t (M.view.hints A.view (mapOf M f) S)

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

theorem verifyRefineK_imagesOk {M A : Model} {f : Expr} {fuel : Nat}
    (h : verifyRefineK M A f fuel = true) : ImagesOk M A f := checkRefine_imagesOk h

theorem verifyRefineN_imagesOk {M A : Model} {f : Expr} (h : verifyRefineN M A f = true) :
    ImagesOk M A f := by
  unfold verifyRefineN at h
  split at h
  · exact checkRefine_imagesOk h
  · cases h

end Pipeline
