import NbaccTree
import CertificateControls
import LostUpdateControls

namespace F0029.Cohort.Nbacc
open Machine Machine.Controls Pipeline TypedTLA

-- The first Yes response now names a process outside 1..=2.
def badSender := LostUpdate.Controls.changeRecord nbacc_ray97 "upon_yes" "sent" fun
  | .mk (.binary .union sent (.mk (.set [.mk (.call ctor [.mk none (.mk _ p)]) c]) s)) b =>
    .mk (.binary .union sent (.mk (.set [.mk (.call ctor [.mk none (.mk (.int 3) p)]) c]) s)) b
  | e => e

-- Removing the final unchanged-state alternative leaves no step when
-- both processes have crashed.
def noStutter := change nbacc_ray97 "step" fun f =>
  match f.body with
  | .mk [] (.mk (.any bs (.block (.mk ss (.mk (.any [] (.arms arms)) a) b))) e) t =>
    let tail := Surface.Expr.mk (.any [] (.arms arms.dropLast)) a
    {f with body := .mk [] (.mk (.any bs (.block (.mk ss tail b))) e) t}
  | _ => f

set_option maxHeartbeats 48000000
set_option maxRecDepth 32768

def malformed : Checked badSender "two" := (produce badSender "two").get (by decide +kernel)
def stuck : Checked noStutter "two" := (produce noStutter "two").get (by decide +kernel)

elab "sender_trace%" : term => return Lean.toExpr (findBad malformed.model 2)
elab "crash_trace%" : term => return Lean.toExpr (findBad stuck.model 3)
def senderTrace : List Val := sender_trace%
def crashTrace : List Val := crash_trace%

def Refuted (c : Checked g name) : Prop :=
  ¬ Safe c.model ∧ ¬ c.source.safe ∧ ∀ t, checkTree c.model t ≠ true

theorem refuted {c : Checked g name} (bad : ¬ Safe c.model) : Refuted c :=
  ⟨bad,fun ok => bad (c.safe_iff.mpr ok),fun t ok => bad (checkTree_sound _ t ok)⟩

theorem sender_failure :
    produce badSender "two" = some malformed ∧
    malformed.source.frame.header.invs.length = 0 ∧ malformed.source.index 0 = 1 ∧
    senderTrace.length = 2 ∧ replayInv malformed.model senderTrace 0 = true ∧
    replayErr malformed.model senderTrace = false ∧ malformed.Clean senderTrace ∧
    malformed.source.trace senderTrace ∧ Refuted malformed := by
  have h : replayInv malformed.model senderTrace 0 = true := by decide +kernel
  have bad : ¬ Safe malformed.model := replay_refutes (tr := senderTrace) (.inl ⟨0,h⟩)
  exact ⟨produce_complete _,by decide +kernel,by decide +kernel,by decide +kernel,h,
    by decide +kernel,malformed.clean_sound (by decide +kernel),
    (malformed.trace_iff _).mp (replay_violation h).1,refuted bad⟩

theorem crash_deadlock :
    produce noStutter "two" = some stuck ∧
    crashTrace.length = 3 ∧ replayDead stuck.model crashTrace = true ∧
    replayErr stuck.model crashTrace = false ∧ stuck.Clean crashTrace ∧
    stuck.source.trace crashTrace ∧ Refuted stuck ∧
    nbacc.source.trace crashTrace ∧ replayDead nbacc.model crashTrace = false := by
  have h : replayDead stuck.model crashTrace = true := by decide +kernel
  have bad : ¬ Safe stuck.model := replay_refutes (tr := crashTrace) (.inr (.inr h))
  exact ⟨produce_complete _,by decide +kernel,h,by decide +kernel,stuck.clean_sound (by decide +kernel),
    (stuck.trace_iff _).mp (isTraceB_sound (by decide +kernel)),refuted bad,
    (nbacc.trace_iff _).mp (isTraceB_sound (by decide +kernel)),by decide +kernel⟩

-- Size of the cover, without a minimality assertion.
theorem cover_size : nbaccTree.toList.length = 3016 := by decide +kernel

#guard (Certificate.plan nbacc.model nbaccTree).size == 116
-- This also removes a cross-chunk target and checks rejection.
#guard Certificate.inspectPlan nbacc.model nbaccTree == some (48280,33384)
#guard !isTraceB nbacc.model senderTrace

#print axioms sender_failure
#print axioms crash_deadlock
#print axioms cover_size
end F0029.Cohort.Nbacc
