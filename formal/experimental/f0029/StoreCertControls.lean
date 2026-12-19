import StoreChunks
import StoreControls
import CertificateControls

namespace F0029.Stores
open Machine Pipeline TypedTLA

#guard Certificate.inspectPlan requests.model certificate == some (28584,27813)
#guard match searchSorted requests.model 2640 with
  | .error e => e == "more than 2640 states"
  | .ok _ => false

set_option maxHeartbeats 24000000

-- Cardinality of the supplied cover. Closure does not assert minimality.
theorem cover_size : certificate.toList.length = 2641 := by decide +kernel

-- Replay a real deadlock with get responses disabled. The search for
-- the trace is untrusted. Check every step and rule out action errors.
def disabled : Checked blocked "three_keys" :=
  (produce blocked "three_keys").get (by decide +kernel)
elab "stuck_trace%" : term => return Lean.toExpr (findBad disabled.model 4)
def stuck : List Val := stuck_trace%

theorem deadlock :
    produce blocked "three_keys" = some disabled ∧
    replayDead disabled.model stuck = true ∧ replayErr disabled.model stuck = false ∧
    disabled.Clean stuck ∧ disabled.source.trace stuck ∧
    ¬ Safe disabled.model ∧ ¬ disabled.source.safe ∧
    checkTree disabled.model certificate ≠ true := by
  have h : replayDead disabled.model stuck = true := by decide +kernel
  have bad : ¬ Safe disabled.model := replay_refutes (tr := stuck) (.inr (.inr h))
  exact ⟨produce_complete _,h,by decide +kernel,disabled.clean_sound (by decide +kernel),
    (disabled.trace_iff _).mp (isTraceB_sound (by decide +kernel)),
    bad,fun ok => bad (disabled.safe_iff.mpr ok),fun ok => bad (checkTree_sound _ _ ok)⟩

#print axioms cover_size
#print axioms deadlock
end F0029.Stores
