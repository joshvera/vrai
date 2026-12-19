import FiniteVerdict
import ModelConstraints

/- The filtered trace must follow admitted steps. The plain checker
independently binds the reported occurrence and checks fault priority. -/
namespace F0029.Finite.Filtered
open Machine Pipeline TypedTLA
variable {g : _root_.Surface.Graph} {name : String} (c : Constrained g name)

def acceptsFiltered : Candidate → Bool
  | .closure t => checkTreeC c.model t
  | .failure f tr =>
    checkGlobalC c.model (Tree.ofList (sortVals (initsC c.model))) &&
    replayC c.model tr && tr.tail.all (localCB c.model) && accepts c.base (.failure f tr)

def MeaningFiltered : Candidate → Prop
  | .closure t => checkTreeC c.model t = true ∧ SafeC c.model ∧ c.source.safe
  | .failure f tr =>
    c.model.GlobalC ∧ IsTraceC c.model tr ∧ tr.tail.all (localCB c.model) = true ∧
    Certified c.base (.failure f tr) ∧ ¬ SafeC c.model ∧ ¬ c.source.safe

structure CertifiedFiltered (p : Candidate) : Prop where
  input : produceConstrained g name = some c
  typed : c.model.Typed c.source.base.plan.state.core
  loaded : c.base.load = .ready ∧ c.source.base.load = .ready
  result : MeaningFiltered c p

theorem certifyFiltered (p : Candidate) (hr : ready c.base = true)
    (h : acceptsFiltered c p = true) : CertifiedFiltered c p := by
  have load : c.base.load = .ready := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hr).1).1
  refine ⟨constrained_complete c,c.typed,⟨load,c.base.load_eq.symm.trans load⟩,?_⟩
  cases p with
  | closure t =>
    have ok := checkTreeC_sound c.model t h
    exact ⟨h,ok,c.safe_iff.mp ok⟩
  | failure f tr =>
    simp only [acceptsFiltered, Bool.and_eq_true] at h
    obtain ⟨⟨⟨init,bad⟩,earlier⟩,cause⟩ := h
    have path := isTraceCB_sound (Bool.and_eq_true_iff.mp bad).1
    have fail := replayC_refutes bad
    exact ⟨(checkGlobalC_sound init).1,path,earlier,certify c.base _ hr cause,
      fail,fun ok => fail (c.safe_iff.mpr ok)⟩

#print axioms certifyFiltered
end F0029.Finite.Filtered
