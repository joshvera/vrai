import ModelLoad
import CertificateChunks

/- The result is indexed by the actual graph and selection. Search,
printing and serialization are outside the trusted checking path. -/
namespace F0029.Finite
open Machine Pipeline TypedTLA

inductive Failure where
  | invariant (occurrence slot : Nat) (owner member : String)
  | generated
  | deadlock
  | stepFault
  | predicateFault (slot : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr, Lean.ToJson, Lean.FromJson

inductive Candidate where
  | closure (tree : VTree)
  | failure (reason : Failure) (trace : List Val)
  deriving Lean.ToExpr

variable {g : _root_.Surface.Graph} {name : String} (c : Checked g name)

/-- Check all results for faults before crediting a false predicate.
Among false predicates the earliest occurrence determines the report. -/
def diagnose (v : Val) : Option Failure := do
  let r := c.model.evA (Model.env v) c.model.next
  if r.2 then return .stepFault
  let tests := c.model.invs.map (c.model.ev (Model.env v))
  if let some i := tests.findIdx? (fun | .ok (.bool _) => false | _ => true) then
    return .predicateFault i
  if let some i := tests.findIdx? (!isTrue ·) then
    if i < c.source.index 0 then return .generated
    let k := i - c.source.index 0
    let ref ← c.source.frame.header.invs[k]?
    return .invariant k i ref.owner.text ref.member.text
  if c.model.deadlock && r.1.isEmpty then return .deadlock
  none

def replay (tr : List Val) : Failure → Bool
  | .invariant i slot owner member =>
    decide (c.source.frame.header.invs[i]?.map Frame.Ref.key = some (owner,member)) &&
    decide (c.source.index i = slot) && replayInv c.model tr (c.source.index i) && c.clean tr
  | .generated => c.source.plan.generated.isSome && replayInv c.model tr 0 && c.clean tr
  | .deadlock => replayDead c.model tr && c.clean tr
  | .stepFault | .predicateFault _ => replayErr c.model tr

def accepts : Candidate → Bool
  | .closure t => checkTree c.model t
  | .failure why tr =>
    isTraceB c.model tr && tr.tail.all (fun s => !badAt c.model s) &&
    decide (tr.head?.bind (diagnose c) = some why) && replay c tr why

def Explains (tr : List Val) : Failure → Prop
  | .invariant i slot owner member =>
    c.source.frame.header.invs[i]?.map Frame.Ref.key = some (owner,member) ∧
    c.source.index i = slot ∧ c.Violation tr i
  | .generated => c.source.plan.generated.isSome = true ∧ replayInv c.model tr 0 = true ∧ c.Clean tr
  | .deadlock => replayDead c.model tr = true ∧ c.Clean tr
  | .stepFault | .predicateFault _ => replayErr c.model tr = true

theorem replay_sound (tr : List Val) (why : Failure) (h : replay c tr why = true) :
    Explains c tr why ∧ ¬ Safe c.model := by
  cases why <;> simp only [replay, Explains, Bool.and_eq_true, decide_eq_true_eq] at *
  · obtain ⟨⟨⟨key,index⟩,bad⟩,clean⟩ := h
    have fail := c.violation bad clean
    exact ⟨⟨key,index,fail⟩,fail.unsafeCore⟩
  · exact ⟨⟨h.1.1,h.1.2,c.clean_sound h.2⟩,replay_refutes (tr := tr) (.inl ⟨0,h.1.2⟩)⟩
  · exact ⟨⟨h.1,c.clean_sound h.2⟩,replay_refutes (tr := tr) (.inr (.inr h.1))⟩
  · exact ⟨h,replay_refutes (tr := tr) (.inr (.inl h))⟩
  · exact ⟨h,replay_refutes (tr := tr) (.inr (.inl h))⟩

def Meaning : Candidate → Prop
  | .closure t => checkTree c.model t = true ∧ Safe c.model ∧ c.source.safe
  | .failure why tr =>
    IsTrace c.model tr ∧ c.source.trace tr ∧ tr.tail.all (fun s => !badAt c.model s) = true ∧
    tr.head?.bind (diagnose c) = some why ∧ Explains c tr why ∧
    ¬ Safe c.model ∧ ¬ c.source.safe

structure Certified (candidate : Candidate) : Prop where
  input : produce g name = some c
  typed : c.model.Typed c.source.plan.state.core
  loaded : c.load = .ready ∧ c.source.load = .ready
  initialized : c.source.initial.2 = false ∧ c.source.initial.1 ≠ []
  result : Meaning c candidate

def ready := decide (c.load = .ready) && !(c.model.evA (fun _ => none) c.model.init).2 &&
    !(c.model.evA (fun _ => none) c.model.init).1.isEmpty

theorem certify (candidate : Candidate) (hr : ready c = true)
    (h : accepts c candidate = true) : Certified c candidate := by
  simp only [ready, c.initial, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hr
  have loaded : c.load = .ready := of_decide_eq_true hr.1.1
  refine ⟨produce_complete c,c.typed,⟨loaded,c.load_eq.symm.trans loaded⟩,⟨hr.1.2,hr.2⟩,?_⟩
  cases candidate with
  | closure t =>
    have safe := checkTree_sound c.model t h
    exact ⟨h,safe,c.safe_iff.mp safe⟩
  | failure why tr =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
    have path := isTraceB_sound h.1.1.1
    obtain ⟨cause,fail⟩ := replay_sound c tr why h.2
    exact ⟨path,(c.trace_iff tr).mp path,h.1.1.2,h.1.2,cause,fail,fun s => fail (c.safe_iff.mpr s)⟩

#print axioms certify
end F0029.Finite
