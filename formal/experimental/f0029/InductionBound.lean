import InductionSafety

namespace F0029.Induction.Run
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

-- Same single substitution as InductionRefute. With no declarations,
-- slot zero must be a generated predicate, never a surface occurrence.
def first : Val := checked.source.initial.1.headD (.bool false)
def post : Val := (checked.source.successors first).1.headD (.bool false)

theorem broken :
    checked.source.index 0 = 1 ∧ checked.source.frame.header.invs = [] ∧
    checked.source.starts first ∧ observed checked first = true ∧
    checked.source.follows first post ∧
    checked.source.observations post = [.ok (.bool false)] := by
  unfold Source.starts Source.follows
  decide +kernel

theorem rejected : ¬ Preservation checked cols.rep := by
  obtain ⟨_,_,startHere,ok,step,fail⟩ := broken
  intro preserve
  have holds := (preserve first ⟨base.2 first startHere,ok⟩ post step).2
  simp [observed, fail, Pipeline.isTrue] at holds

theorem violation :
    replayInv checked.model [post,first] 0 = true ∧
    replayErr checked.model [post,first] = false ∧
    checked.Clean [post,first] ∧ checked.source.trace [post,first] ∧
    ¬ Safe checked.model ∧ ¬ checked.source.safe := by
  have h : replayInv checked.model [post,first] 0 = true := by decide +kernel
  have bad : ¬ Safe checked.model := replay_refutes (tr := [post,first]) (.inl ⟨0,h⟩)
  exact ⟨h,by decide +kernel,checked.clean_sound (by decide +kernel),
    (checked.trace_iff _).mp (replay_violation h).1,bad,fun ok => bad (checked.safe_iff.mpr ok)⟩

#print axioms rejected
run_cmd audit ``rejected
#print axioms violation
run_cmd audit ``violation
end F0029.Induction.Run
