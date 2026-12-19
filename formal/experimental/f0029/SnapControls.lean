import SnapSafety
import StoreControls

namespace F0029.Stores.Snapshot
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

-- Omit the new writes from the other open transactions' missed sets.
def silent := LostUpdate.Controls.changeRecord snapshot "close_tx" "missed" fun
  | .mk (.mapOf k (.mk (.if_ g (.mk [] (.mk (.binary .union old _) _) a) f) b) bs) c =>
    .mk (.mapOf k (.mk (.if_ g (.mk [] old a) f) b) bs) c
  | e => e

def stale : Checked dirty "small" := (produce dirty "small").get (by decide +kernel)
def quiet : Checked silent "small" := (produce silent "small").get (by decide +kernel)

def first := Val.atom 0
def second := Val.atom 1
def added (s : World) := write s first (.atom 0) (.inr (.atom 0))
def single := beginTx start first
def double := beginTx single second
def live := added double

def staleTrace := [enc {rollback (added single) first with written := (added single).written},
  enc (added single),enc single,enc start]
def silentTrace := [enc {commit live first with missed := live.missed},
  enc live,enc double,enc single,enc start]
def notifiedTrace := enc (commit live first) :: silentTrace.tail

theorem rollback_failure : produce dirty "small" = some stale ∧ stale.Violation staleTrace 0 ∧
    replayErr stale.model staleTrace = false ∧ isTraceB transactions.model staleTrace = false := by
  exact ⟨produce_complete _,stale.violation (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

theorem notification_failure : produce silent "small" = some quiet ∧ quiet.Violation silentTrace 0 ∧
    replayErr quiet.model silentTrace = false ∧ isTraceB transactions.model silentTrace = false ∧
    transactions.source.trace notifiedTrace ∧ isTraceB quiet.model notifiedTrace = false := by
  exact ⟨produce_complete _,quiet.violation (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel,(transactions.trace_iff _).mp (isTraceB_sound (by decide +kernel)),
    by decide +kernel⟩

#print axioms rollback_failure
#print axioms notification_failure
end F0029.Stores.Snapshot
