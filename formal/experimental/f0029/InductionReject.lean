import InductionSelect

/- A failed positive phase supplies no evidence here. Only a loaded model,
a first false declared observation and clean replay warrant rejection. -/
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

def starts := checked.source.initial.1
def rowIndex := starts.findIdx (fun v => !observed checked v)
def badStart := starts[rowIndex]?.get (by decide +kernel)
def checks := checked.source.observations badStart
def slot := checks.findIdx (fun r => !isTrue r)
def occurrence := slot - checked.source.index 0

theorem firstFailure :
    checked.load = .ready ∧ starts[rowIndex]? = some badStart ∧
    (starts.take rowIndex).all (observed checked) = true ∧
    (checks.take slot).all isTrue = true ∧
    slot = checked.source.index occurrence ∧
    checks[slot]? = some (.ok (.bool false)) ∧ startsOK checked = false := by
  decide +kernel

theorem rejected (repr : Val → Prop) : ¬ Initialization checked repr := by
  intro ok
  obtain ⟨_, _, _, _, _, _, bad⟩ := firstFailure
  exact Bool.noConfusion (ok.1.symm.trans bad)

theorem violation : checked.Violation [badStart] occurrence :=
  checked.violation (by decide +kernel) (by decide +kernel)

#eval (rowIndex, occurrence, checked.source.frame.header.invs[occurrence]?.map Frame.Ref.key)
#print axioms rejected
run_cmd audit ``rejected
#print axioms violation
run_cmd audit ``violation
end F0029.Induction.Run
