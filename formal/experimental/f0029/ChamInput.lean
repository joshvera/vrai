import CohortPrepared

namespace F0029.Cohort.Cham
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def game : Checked chameneos "four" := (produce chameneos "four").get (by decide +kernel)

theorem prepared : Prepared game ["N","M"] ["n_and_m_are_positive"] ["sum_met"] 1 false :=
  prepare _ (by decide +kernel)

def recursionKey : Machine.Term → Option String
  | .recursive k .. => some k
  | _ => none

theorem recursive_method :
    game.source.plan.methods.map (fun f => (f.key,recursionKey f.body)) =
      [("total_met",some "State::total_met"),("sum_met",none)] ∧
    game.model.cfg = Pipeline.Surface.elabCfg := by decide +kernel

#print axioms prepared
#print axioms recursive_method
end F0029.Cohort.Cham
