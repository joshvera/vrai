import Composed.Act
import Composed.System
import Composed.Lentil
import Composed.TypedTLA
import Composed.Examples.Net
import Composed.Effects
import Composed.Examples.NetEffect
import Composed.EffectTheorems

/-!
# Composed semantics for Spock (F0013)

A monadic step layer (`Composed.Act`) under Typed TLA's temporal layer, with the bridge between
them proved, and embeddings of Typed TLA's actions and Lentil's (Veil's) temporal operators.
-/

#print axioms Composed.Act.run_bind
#print axioms Composed.Act.mem_enum
#print axioms Composed.Act.wp_bind
#print axioms Composed.Act.wpA_bind
#print axioms Composed.Act.wp_iff_not_wpA
#print axioms Composed.Act.toTransition_iff_wpA
#print axioms Composed.Act.triple_preserves
#print axioms Composed.Act.triple_noErr
#print axioms Composed.Spec.inv_rule
#print axioms Composed.Spec.isBehavior_stutter
#print axioms Composed.weak_fairness_iff
#print axioms Composed.strong_fairness_iff
#print axioms Composed.lentil_leads_to_iff
#print axioms Composed.weak_fairness_stutter_counterexample
#print axioms Composed.denote_ok
#print axioms Composed.denote_err
#print axioms Composed.toTransition_ofAction
#print axioms Composed.errs_ofAction
#print axioms Composed.toTransition_ofAction_sem
#print axioms Composed.Examples.Net.safe
#print axioms Composed.Examples.Net.delivered
#print axioms Composed.Prog.handle_bind
#print axioms Composed.Prog.soundness
#print axioms Composed.Prog.wp_specOf
#print axioms Composed.Prog.run_handle
#print axioms Composed.Examples.NetEffect.pass_safe
#print axioms Composed.Examples.NetEffect.deliver_safe
#print axioms Composed.Prog.refines_specOf_iff
#print axioms Composed.Prog.runL_mono
#print axioms Composed.Prog.wp_mono
#print axioms Composed.Prog.wpA_specAOf
#print axioms Composed.Prog.wpA_handle
#print axioms Composed.Prog.mem_enumL
#print axioms Composed.Prog.runL_bind
#print axioms Composed.Prog.steps_iff
#print axioms Composed.Prog.steps_mono
#print axioms Composed.Prog.refinesOn_iff
#print axioms Composed.Prog.soundnessOn
#print axioms Composed.Prog.refinesOn_specOf_iff
#print axioms Composed.Prog.runL_congr
#print axioms Composed.Prog.live_within_not_enough
#print axioms Composed.Act.run_zoom
#print axioms Composed.Act.wp_zoom
#print axioms Composed.Act.zoom_frame
#print axioms Composed.Handler.at_frame
#print axioms Composed.Prog.mem_stepL
#print axioms Composed.Prog.mem_checkSteps
#print axioms Composed.Prog.countHeads_log
#print axioms Composed.Prog.runL_monoOn
#print axioms Composed.Prog.steps_monoOn
#print axioms Composed.Prog.runL_ok_covers
#print axioms Composed.Prog.toTransition_covers
#print axioms Composed.Handler.within_at
#print axioms Composed.Handler.covers_at
