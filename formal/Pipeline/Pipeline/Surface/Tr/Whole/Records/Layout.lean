import Pipeline.Surface.Tr.Whole.Records.Model
import Pipeline.Surface.Tr.Whole2.Initial

/-! State selection uses the checked type id. Unrelated records can precede
or follow it. Reuse mixed layouts, and include a generated Nat check. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface TypedTLA
open Preservation
open Preservation.Extension (Pred)

abbrev PairTy := Ty.pair .int .bool

structure Counter (st : Check.St) (id u : Nat) (owner x y : String) : Prop where
  slot : st.types[id]? = some ⟨owner,.struct [⟨x,.nat⟩,⟨y,.bool⟩]⟩
  state : st.stateTy = some (.def_ id)
  home : st.typeUnits[id]? = some u
  clear : st.opaqueTys = []

def nonnegative : Pred PairTy :=
  Tm.le (Tm.intLit 0) (Tm.fst (⟨.var "self",.var rfl⟩ :
    Tm .empty (Model.selfTy PairTy) PairTy))

variable {st : Check.St} {id u : Nat} {owner x y : String} {p : Input}

theorem Counter.lay (h : Counter st id u owner x y) :
    Front.lay st Front.layDepth (.def_ id) = some PairTy := by
  rw [Front.layDepth,Front.lay]
  simp only [h.clear,h.slot]
  rfl

theorem Counter.generated (h : Counter st id u owner x y) :
    typeOkOf st (.def_ id) PairTy u = .ok (some nonnegative) := by
  dsimp only [typeOkOf]
  rw [tyOk]
  simp only [h.clear,h.slot,h.home,bne_self_eq_false]
  rfl

inductive Layout (p : Input) : Prop where
  | mixed {σ ks s} (installed : MixedLayout.Layout σ ks s (Whole2.typeCx p.st p.init.unit) p.id)
      (state : p.st.stateTy = some (.def_ p.id)) (home : p.st.typeUnits[p.id]? = some p.init.unit)
      (shape : p.S = MixedLayout.shape σ ks)
  | counter {o x y} (installed : Counter p.st p.id p.init.unit o x y) (shape : p.S = PairTy)

theorem Layout.sound (h : Layout p) : ∃ gen, LayoutResult p gen := by
  unfold LayoutResult
  cases h with
  | mixed l state home shape =>
    rw [shape]
    exact ⟨none,Whole2.state l state,Whole2.noBounds l home⟩
  | counter l shape =>
    rw [shape]
    refine ⟨some nonnegative,?_,l.generated⟩
    simp only [stateOf,l.state,l.lay]; rfl

/-- Adapter for a single checked spec lookup. It consumes the checker's
chosen entries and makes no uniqueness assumption about the source graph. -/
def FromSpec (_ : _root_.Surface.Graph) (_ : String) (p : Input) : Prop :=
  ∃ q loc s, p.st.model.entries = .spec q loc :: p.requests ∧
    (Check.findSpec q).run { p.st with cur := 0 } =
      .ok ((s,p.unit),{ p.st with cur := 0 }) ∧ s.entries = p.actions

theorem fromSpec : FrameSound FromSpec := by
  constructor
  · rintro g m p ⟨q,loc,s,entries,lookup,acts⟩
    rw [entriesIn,entries]
    dsimp only
    rw [List.forIn_cons]
    dsimp only
    rw [lookup]
    simp only [Except.mapError,Bind.bind,Except.bind,pure,Except.pure,acts]
    unfold Input.entries Input.requests Input.actions
    cases p.constraints <;> cases p.invariants <;> cases p.flag <;> rfl
  · rintro g m p ⟨_,_,_,entries,_⟩
    rw [stateless,entries]; rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records
