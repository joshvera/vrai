import Pipeline.Surface.Tr.Preservation.ScalarInvariance

/-! # Experimental #249, deadlock before constraint filtering

An empty complete expansion is a deadlock for these requests. The typed
quietness obligation alone cannot distinguish it from an empty error.
Conversely, a surviving raw candidate can satisfy quietness on error.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface
open Pipeline (Model localCB replayC SafeC)

variable {src : Source} {m : Model} {g : Graph} {ps : TypeWrites} {t : TFull}

/-- Separate the two clauses of LocalC that concern expansion. -/
structure ExpansionAgreement (src : Source) (m : Model) : Prop where
  checks : m.deadlock = true
  terminal : m.terminal = none
  failed : ∀ n, expansion (successors src (row "n" n)) = none ↔
    (m.evA (targetEnv n) m.next).2 = true
  quiet : ∀ n, m.Quiet (.int n) ↔ (successors src (row "n" n)).1 ≠ []

private theorem retained_expansion {st} (kept : Retains src st t)
    (agree : ∀ n, Same "n" (successors src (row "n" n)) (t.model.M.evA (targetEnv n) t.model.M.next)) :
    ExpansionAgreement src t.model.M := by
  obtain ⟨_,_,_,_,_,_,_,_,model,_⟩ := kept
  have on : t.model.M.deadlock = true := by rw [model]
  have term : t.model.M.terminal = none := by rw [model]
  refine ⟨on,term,fun n => ?_,fun n => ?_⟩
  · obtain ⟨_,_,_,err⟩ := agree n
    simp [expansion,err]
  · obtain ⟨_,rows,values,_⟩ := agree n
    unfold targetEnv at values
    simp [Model.Quiet,on,term,values,rows]

theorem Corresponds.expansion_agreement {key : String} (c : Corresponds (name := key) g src ps t) :
    ExpansionAgreement src t.model.M := by
  obtain ⟨_,_,_,_,_,_,_,_,_,kept,_,agree⟩ := c
  exact retained_expansion kept agree

theorem BlockAt.MethodSites.CorrespondsIn.expansion_agreement {region} {key : String}
    (c : BlockAt.MethodSites.CorrespondsIn region g src ps t key) :
    ExpansionAgreement src t.model.M := by
  obtain ⟨_,_,_,_,_,_,_,_,_,kept,_,agree⟩ := c
  exact retained_expansion kept agree

theorem ExpansionAgreement.deadlock (h : ExpansionAgreement src m) (n : Int) :
    expansion (successors src (row "n" n)) = some [] ↔
      (m.evA (targetEnv n) m.next).2 = false ∧ ¬ m.Quiet (.int n) := by
  rw [h.quiet, ← Bool.not_eq_true, ← h.failed]
  unfold expansion
  split <;> simp

theorem ExpansionAgreement.enabled (h : ExpansionAgreement src m) (n : Int) :
    (∃ rows, expansion (successors src (row "n" n)) = some rows ∧ rows ≠ []) ↔
      (m.evA (targetEnv n) m.next).2 = false ∧ m.Quiet (.int n) := by
  rw [h.quiet, ← Bool.not_eq_true, ← h.failed]
  unfold expansion
  split <;> simp

/-- Factor the local obligations through the retained scalar model.
No grammar assumption on the step is needed here. -/
theorem Corresponds.local_iff {req : InputFile} {ss e next}
    (c : Corresponds (name := req.key) (graphAt req ss e) src ps t) (v : Valid (graphAt req ss e) req.key src)
    (model : t.model.M = Capture.target next) (n : Int) :
    let ok := predicate src.layout src.invariant (row "n" n) = some true ∧
      ∃ rows, expansion (successors src (row "n" n)) = some rows ∧ rows ≠ []
    (t.model.M.LocalC (.int n) ↔ ok) ∧ (localCB t.model.M (.int n) = true ↔ ok) := by
  have h := c.expansion_agreement
  obtain ⟨_,_,_,preds⟩ := ScalarDemo.fixed (ss := ss) (e := e) v
  dsimp only
  rw [h.enabled, (preds n).2]
  have holds : t.model.M.Holds (.int n) ↔ some (decide (n < 2)) = some true := by
    rw [model]
    change (∀ φ ∈ [Capture.safeTerm.e], (Capture.target next).ev (targetEnv n) φ = _) ↔ _
    rw [List.forall_mem_singleton]
    change TypedTLA.EvalRes.ok (TypedTLA.Val.bool (decide (n < 2))) = _ ↔ _
    simp
  have step : ∀ s, t.model.M.StepOk (.int n) s := by
    rw [model]
    intro s
    have keep : (Capture.target next).inModel (.int n) s = some true := rfl
    simp only [Model.StepOk,keep]
    exact ⟨by decide,(fun nope => by cases nope),fun _ φ mem => by cases mem⟩
  have logic : t.model.M.LocalC (.int n) ↔ some (decide (n < 2)) = some true ∧
      (t.model.M.evA (targetEnv n) t.model.M.next).2 = false ∧ t.model.M.Quiet (.int n) :=
    ⟨fun a => ⟨holds.mp a.2.1,a.1,a.2.2.1⟩,
     fun a => ⟨a.2.1,holds.mpr a.1,a.2.2,fun s _ => step s⟩⟩
  refine ⟨logic,fun checked => ?_,fun a => Pipeline.localCB_complete (logic.mpr a)⟩
  simp only [localCB, h.checks, h.terminal, Bool.and_eq_true, Bool.not_eq_true',
    Bool.not_true, Bool.false_or, Bool.or_false, List.all_eq_true, Pipeline.isTrue_iff] at checked
  obtain ⟨⟨⟨err,inv⟩,nonempty⟩,_⟩ := checked
  refine ⟨holds.mp inv,err,fun _ empty => ?_⟩
  simp [empty] at nonempty

/-- The scalar constraint is true and there are no step properties.
Check both the logical and executable verdicts at every integer state,
without assuming a successful expansion or a true invariant. -/
theorem Trace.deadlock {req : InputFile} {ss e xs} (trace : Trace ss e ps xs)
    (v : Valid (graphAt req ss e) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req ss e) src ps t ∧ ExpansionAgreement src t.model.M ∧
      ScalarDemo.admitted src (initial src) (row "n" 0) ∧ Pipeline.isTraceCB t.model.M [.int 0] = true ∧
      ∀ n, let ok := predicate src.layout src.invariant (row "n" n) = some true ∧
          ∃ rows, expansion (successors src (row "n" n)) = some rows ∧ rows ≠ []
        (t.model.M.LocalC (.int n) ↔ ok) ∧ (localCB t.model.M (.int n) = true ↔ ok) := by
  obtain ⟨t,next,c,_,model⟩ := trace.replay_model v
  have h := c.expansion_agreement
  obtain ⟨reset,_,_,preds⟩ := ScalarDemo.fixed (ss := ss) (e := e) v
  refine ⟨t,c,h,?_,?_,c.local_iff v model⟩
  · rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
  · rw [model]
    rfl

/-- At the admitted reset the invariant holds. Ordinary replay detects
either a failed expansion or a deadlock, even when a candidate survives. -/
theorem Trace.reset_failure {req : InputFile} {ss e xs} (trace : Trace ss e ps xs)
    (v : Valid (graphAt req ss e) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req ss e) src ps t ∧ ExpansionAgreement src t.model.M ∧
      ScalarDemo.admitted src (initial src) (row "n" 0) ∧
      (replayC t.model.M [.int 0] = true ↔
        expansion (successors src (row "n" 0)) = none ∨
        expansion (successors src (row "n" 0)) = some []) := by
  obtain ⟨t,c,h,start,path,atState⟩ := trace.deadlock v
  have inv := (ScalarDemo.fixed (ss := ss) (e := e) v).2.2.2 0
  refine ⟨t,c,h,start,?_⟩
  simp only [replayC,path,List.head?_cons,Bool.true_and,Bool.not_eq_true',
    ← Bool.not_eq_true,(atState 0).2,inv.2]
  cases expansion (successors src (row "n" 0)) with
  | none => simp
  | some rows => simp

/-- The strict guard disables every branch at reset. This accepted
request actually refutes SafeC without a failed expansion. -/
theorem strict_deadlock (req : InputFile) :
    ∃ src t, Valid (guardedFor req strict) req.key src ∧ Corresponds (name := req.key) (guardedFor req strict) src strictWrites t ∧
      ScalarDemo.admitted src (initial src) (row "n" 0) ∧
      predicate src.layout src.invariant (row "n" 0) = some true ∧
      expansion (successors src (row "n" 0)) = some [] ∧
      (t.model.M.evA (targetEnv 0) t.model.M.next).2 = false ∧ ¬ t.model.M.Quiet (.int 0) ∧
      replayC t.model.M [.int 0] = true ∧ ¬ SafeC t.model.M := by
  obtain ⟨src,v,raw⟩ := strict_boundary.1
  have v := reselect req v
  obtain ⟨t,c,h,start,replay⟩ := strict_trace.reset_failure v
  have empty : expansion (successors src (row "n" 0)) = some [] := by rw [raw]; rfl
  have hit := replay.mpr (.inr empty)
  have typed := (h.deadlock 0).mp empty
  have inv := (ScalarDemo.fixed (ss := [.require strict ⟨119,178⟩]) (e := result 185 1) v).2.2.2 0
  exact ⟨src,t,v,c,start,inv.2,empty,typed.1,typed.2,hit,Pipeline.replayC_refutes hit⟩

/-- A surviving candidate satisfies Quiet, but ordinary replay still
refutes safety because the other branch failed. -/
theorem mixed_failure (req : InputFile) :
    ∃ src t, Valid (graphAt req [] mixed) req.key src ∧ Corresponds (name := req.key) (graphAt req [] mixed) src mixedWrites t ∧
      expansion (successors src (row "n" 0)) = none ∧
      t.model.M.evA (targetEnv 0) t.model.M.next = ([.int 1],true) ∧
      t.model.M.Quiet (.int 0) ∧ replayC t.model.M [.int 0] = true ∧ ¬ SafeC t.model.M := by
  obtain ⟨src,v,raw⟩ := mixed_error
  have v := reselect req v
  obtain ⟨t,c,h,_,replay⟩ := mixed_trace.reset_failure v
  have failed : expansion (successors src (row "n" 0)) = none := by rw [raw]; rfl
  have hit := replay.mpr (.inl failed)
  exact ⟨src,t,v,c,failed,c.outcome (ns := [1]) raw,(h.quiet 0).mpr (by simp [raw]),
    hit,Pipeline.replayC_refutes hit⟩

namespace ScalarDemo.Sites

/-- In the relocated literal family, every complete expansion returns
one candidate. An overflow can leave no candidates but is never a deadlock. -/
theorem PreservedFile.no_deadlock {a d o p sites b q} (h : PreservedFile a d o p sites b q src t)
    (n : Int) :
    expansion (successors src (row "n" n)) ≠ some [] ∧
    ((t.model.M.evA (targetEnv n) t.model.M.next).2 = false → t.model.M.Quiet (.int n)) := by
  have policy := h.translated.expansion_agreement
  obtain ⟨_,_,_,_,_,_,raw,_⟩ := h.all n
  have nonempty : expansion (successors src (row "n" n)) ≠ some [] := by
    rw [raw,Order.raw]
    split <;> simp [expansion]
  refine ⟨nonempty,fun clean => ?_⟩
  exact Classical.byContradiction fun bad => nonempty ((policy.deadlock n).mpr ⟨clean,bad⟩)

end ScalarDemo.Sites
end Pipeline.Surface.Tr.Fragment.Preservation.Cases
