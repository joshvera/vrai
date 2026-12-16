import Pipeline.Surface.Tr.Preservation.Deadlock
import Pipeline.Surface.Tr.Preservation.NamedReflection

/-! # Experimental #249, constrained replay at a supplied endpoint

A surviving candidate at a failed origin can pass constrained membership.
Require cleanliness only through the traversed origins. The endpoint can
itself fail to expand, deadlock, or violate the invariant.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface
open TypedTLA (Val)
open Pipeline (Model isTraceCB localCB replayC succsC)
open Pipeline.Witness (clean)
open ScalarDemo (admitted)

variable {src : Source} {m : Model}

/-- Newest first on input, chronological destination labels on the source. -/
def SourceEnd (src : Source) (tr : List Val) (P : Record → Prop) : Prop :=
  admitted src (initial src) (row "n" 0) ∧
    ∃ ls r, tr.reverse = .int 0 :: ls ∧
      Composed.Prog.Steps (sourceLine src) (row "n" 0) ls r ∧ P r

def CheckedEnd (m : Model) (tr : List Val) (Q : Val → Prop) : Prop :=
  clean m tr = true ∧ isTraceCB m tr = true ∧ ∃ s, tr.head? = some s ∧ Q s

private theorem last_step (ls : List Val) (x : Val) (a b : Record) :
    Composed.Prog.Steps (sourceLine src) a (ls ++ [x]) b ↔
      ∃ r, Composed.Prog.Steps (sourceLine src) a ls r ∧ sourceLine src r x b := by
  induction ls generalizing a with
  | nil =>
    constructor
    · intro h
      cases h with
      | step edge rest => cases rest; exact ⟨_, .refl _, edge⟩
    · rintro ⟨_, h, edge⟩
      cases h
      exact .step edge (.refl _)
  | cons y ys ih =>
    constructor
    · intro h
      cases h with
      | step edge rest =>
        obtain ⟨r, p, last⟩ := (ih _).mp rest
        exact ⟨r, .step edge p, last⟩
    · rintro ⟨r, p, last⟩
      cases p with
      | step edge rest => exact .step edge ((ih _).mpr ⟨r, rest, last⟩)

private theorem source_push (x y : Val) (ys : List Val) (P : Record → Prop) :
    SourceEnd src (x :: y :: ys) P ↔
      SourceEnd src (y :: ys) (fun r => ∃ b, sourceLine src r x b ∧ P b) := by
  unfold SourceEnd
  apply and_congr_right
  intro _
  rw [List.reverse_cons]
  cases rev : (y :: ys).reverse with
  | nil => simp at rev
  | cons z zs =>
    simp only [List.cons_append, List.cons.injEq]
    constructor
    · rintro ⟨_, b, ⟨eq, rfl⟩, p, good⟩
      obtain ⟨r, path, last⟩ := (last_step _ _ _ _).mp p
      exact ⟨_, r, ⟨eq, rfl⟩, path, b, last, good⟩
    · rintro ⟨_, r, ⟨eq, rfl⟩, p, b, last, good⟩
      exact ⟨_, b, ⟨eq, rfl⟩, (last_step _ _ _ _).mpr ⟨r, p, last⟩, good⟩

/-- The same induction handles invalid input, successful endpoints and failures.
At each step membership tests the filtered successors and the error bit
tests the *origin* of this very edge, including repeated labels. -/
private theorem transfer
    (start : admitted src (initial src) (row "n" 0))
    (reset : Pipeline.initsC m = [.int 0]) (initOK : clean m [.int 0] = true)
    (agree : ∀ n, Same "n" (successors src (row "n" n)) (m.evA (targetEnv n) m.next))
    (allow : ∀ n, predicate src.layout src.constraint (row "n" n) = some true)
    (keep : ∀ n k, m.inModel (.int n) (.int k) = some true)
    (tr : List Val) (P : Record → Prop) (Q : Val → Prop)
    (related : ∀ n, P (row "n" n) ↔ Q (.int n)) :
    SourceEnd src tr P ↔ CheckedEnd m tr Q := by
  induction tr generalizing P Q with
  | nil => simp [SourceEnd, CheckedEnd]
  | cons x past ih =>
    cases past with
    | nil =>
      simp only [SourceEnd, start, true_and, List.reverse_singleton, List.cons.injEq,
        CheckedEnd, isTraceCB, Pipeline.memB_iff, reset, List.mem_singleton,
        List.head?_cons, Option.some.injEq]
      constructor
      · rintro ⟨_, r, ⟨rfl, rfl⟩, p, good⟩
        cases p
        exact ⟨initOK, rfl, _, rfl, (related 0).mp good⟩
      · rintro ⟨_, rfl, _, rfl, good⟩
        exact ⟨[], _, ⟨rfl, rfl⟩, .refl _, (related 0).mpr good⟩
    | cons y ys =>
      rw [source_push]
      let pre := fun s => (m.evA (Model.env s) m.next).2 = false ∧ x ∈ succsC m s ∧ Q x
      rw [ih _ pre]
      · simp only [CheckedEnd, clean, List.tail_cons, List.all_cons, isTraceCB, Pipeline.memB_iff,
          Bool.and_eq_true, Bool.not_eq_true', List.head?_cons, Option.some.injEq, pre]
        constructor
        · rintro ⟨⟨init, cleanPast⟩, path, _, rfl, ok, mem, good⟩
          exact ⟨⟨init, ok, cleanPast⟩, ⟨path, mem⟩, _, rfl, good⟩
        · rintro ⟨⟨init, ok, cleanPast⟩, ⟨path, mem⟩, _, rfl, good⟩
          exact ⟨⟨init, cleanPast⟩, path, _, rfl, ok, mem, good⟩
      · intro n
        obtain ⟨ns, rows, values, err⟩ := agree n
        unfold targetEnv at values err
        constructor
        · rintro ⟨_, ⟨⟨⟨rs, expanded, mem⟩, _⟩, k, rfl, rfl⟩, good⟩
          unfold expansion at expanded
          split at expanded
          · contradiction
          next ok =>
            rw [← Option.some.inj expanded, rows, List.mem_map] at mem
            obtain ⟨j, inside, eq⟩ := mem
            have : j = k := by simpa [row] using eq
            subst j
            refine ⟨err.symm.trans (Bool.eq_false_iff.mpr ok), ?_, (related k).mp good⟩
            rw [succsC, List.mem_filter, values]
            exact ⟨List.mem_map_of_mem inside, beq_iff_eq.mpr (keep n k)⟩
        · rintro ⟨ok, mem, good⟩
          rw [succsC, List.mem_filter, values, List.mem_map] at mem
          obtain ⟨⟨k, inside, rfl⟩, _⟩ := mem
          exact ⟨_, ⟨⟨⟨_, by simp [expansion, err, ok, rows], List.mem_map_of_mem inside⟩,
            allow k⟩, k, rfl, rfl⟩, (related k).mpr good⟩

/-- Exact results for every supplied trace on the same accepted model.
Bare replay can follow a survivor through an error. The last equivalence
therefore tests cleanliness as well. Invariant and expansion failures
at the endpoint need not be mutually exclusive. -/
structure EndAgreement (src : Source) (m : Model) : Prop where
  valid : ∀ tr, SourceEnd src tr (fun _ => True) ↔
    clean m tr = true ∧ isTraceCB m tr = true
  dead : ∀ tr, SourceEnd src tr (fun r => expansion (successors src r) = some []) ↔
    CheckedEnd m tr (fun s => (m.evA (Model.env s) m.next).2 = false ∧ ¬ m.Quiet s)
  failed : ∀ tr, SourceEnd src tr (fun r => expansion (successors src r) = none) ↔
    CheckedEnd m tr (fun s => (m.evA (Model.env s) m.next).2 = true)
  replay : ∀ tr, SourceEnd src tr (fun r =>
    predicate src.layout src.invariant r = some false ∨
    expansion (successors src r) = none ∨ expansion (successors src r) = some []) ↔
    clean m tr = true ∧ replayC m tr = true

theorem Trace.finite_deadlock {req : InputFile} {ss e ps xs} (trace : Trace ss e ps xs)
    (v : Valid (graphAt req ss e) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req ss e) src ps t ∧ ExpansionAgreement src t.model.M ∧
      EndAgreement src t.model.M := by
  obtain ⟨t,c,h,start,_,atState⟩ := trace.deadlock v
  obtain ⟨u,next,d,_,model⟩ := trace.replay_model v
  have eq : t = u := by
    obtain ⟨_,_,_,_,_,_,_,a,_⟩ := c
    obtain ⟨_,_,_,_,_,_,_,b,_⟩ := d
    exact Except.ok.inj (a.symm.trans b)
  subst u
  refine ⟨t,c,h,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,agree⟩ := c
  obtain ⟨_,_,_,preds⟩ := ScalarDemo.fixed (ss := ss) (e := e) v
  have lift := transfer (m := t.model.M) start (by rw [model]; rfl)
    (by rw [model]; rfl) agree (fun n => (preds n).1) (by rw [model]; intros; rfl)
  refine ⟨fun tr => ?_, fun tr => lift tr _ _ h.deadlock, fun tr => lift tr _ _ h.failed,
    fun tr => ?_⟩
  · rw [lift tr _ (fun _ => True) (fun _ => Iff.rfl)]
    cases tr with
    | nil => simp [CheckedEnd, isTraceCB]
    | cons => simp [CheckedEnd]
  · rw [lift tr _ (fun s => localCB t.model.M s = false)]
    · cases tr <;> simp [CheckedEnd, replayC]
    · intro n
      rw [← Bool.not_eq_true, (atState n).2, (preds n).2]
      cases expansion (successors src (row "n" n)) with
      | none => simp
      | some rows => cases rows <;> simp

/-- Any admitted execution ending in a complete empty expansion
refutes constrained safety, even if its invariant also fails. -/
theorem EndAgreement.refutes (h : EndAgreement src m) {tr}
    (dead : SourceEnd src tr (fun r => expansion (successors src r) = some [])) :
    ¬ Pipeline.SafeC m := by
  obtain ⟨start,ls,r,rev,path,empty⟩ := dead
  exact Pipeline.replayC_refutes ((h.replay tr).mp
    ⟨start,ls,r,rev,path,.inr (.inr empty)⟩).2

/-- Changing the strict cutoff to 1 enables exactly the first edge. -/
def untilOne := ({boundary with value := 1} : FieldLt).term .selfValue

private theorem once_trace : Trace [.require untilOne ⟨119,178⟩] (result 185 1) strictWrites := by
  refine ⟨strict_trace.positions, strict_trace.paths, ?_, ?_⟩
  · intro s id st a
    refine Recording.require_result 99977 _ _ _ _ _ a ?_
    intro t b
    have f := b.ready.fresh
    exact ({boundary with value := 1} : FieldLt).expr_ok (99977+8) (b.ready.self rfl)
      (b.ready.scalar.slot b.fields) rfl
      ⟨f _ (.tail _ (.tail _ (.tail _ (.head _)))), f _ (.tail _ (.tail _ (.head _))),
       f _ (.tail _ (.head _)), f _ (.head _), by decide, by decide, by decide, by decide⟩
  · intro id st hits dispatch _
    have record := hits _ (.head _)
    have base := hits (⟨128,132⟩,.state) (by simp [strictWrites,returned,FieldLt.marks,boundary])
    refine .require _ (.lt _ (.field (Δ := Γ) (Witness.ident "n" 133) rfl rfl base) (.lit 1 ?_) ?_ ?_)
      (.ret _ _ rfl record (.lit 1 ?_))
    all_goals apply dispatch; unfold Syntax.Inside; decide

/-- A non-reset deadlock with a true invariant. A second copy of 1
cannot be justified by a stutter at this deadlocked endpoint. -/
theorem one_edge_deadlock (req : InputFile) :
    ∃ src t, Valid (guardedFor req untilOne) req.key src ∧ Corresponds (name := req.key) (guardedFor req untilOne) src strictWrites t ∧
      SourceEnd src [.int 1,.int 0] (fun r => expansion (successors src r) = some [] ∧
        predicate src.layout src.invariant r = some true) ∧
      clean t.model.M [.int 1,.int 0] = true ∧ replayC t.model.M [.int 1,.int 0] = true ∧
      ¬ SourceEnd src [.int 1,.int 1,.int 0] (fun _ => True) ∧ ¬ Pipeline.SafeC t.model.M := by
  have first : observed (guarded untilOne) 0 ([row "n" 1], false) := by
    rw [observed_iff]
    decide +kernel
  have last : observed (guarded untilOne) 1 ([], false) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,firstRaw⟩ := first
  obtain ⟨other,v',lastRaw⟩ := last
  have same := Option.some.inj ((bounded_iff.mpr v).symm.trans (bounded_iff.mpr v'))
  subst other
  have v := reselect req v
  obtain ⟨t,c,_,h⟩ := once_trace.finite_deadlock v
  obtain ⟨reset,_,_,preds⟩ := ScalarDemo.fixed
    (ss := [.require untilOne ⟨119,178⟩]) (e := result 185 1) v
  have raw : expansion (successors src (row "n" 0)) = some [row "n" 1] ∧
      expansion (successors src (row "n" 1)) = some [] := by
    rw [firstRaw,lastRaw]
    exact ⟨rfl,rfl⟩
  have start : admitted src (initial src) (row "n" 0) := by
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
  have edge : sourceLine src (row "n" 0) (.int 1) (row "n" 1) :=
    ⟨⟨⟨_,raw.1,.head _⟩,(preds 1).1⟩,1,rfl,rfl⟩
  have path := Composed.Prog.Steps.step edge (.refl _)
  have replay := (h.replay [.int 1,.int 0]).mp ⟨start,_,_,rfl,path,.inr (.inr raw.2)⟩
  refine ⟨src,t,v,c,⟨start,_,_,rfl,path,raw.2,(preds 1).2⟩,replay.1,replay.2,?_,
    Pipeline.replayC_refutes replay.2⟩
  rintro ⟨_,_,_,rev,p,_⟩
  change [Val.int 0, .int 1, .int 1] = _ at rev
  cases rev
  cases p with
  | step first rest =>
    obtain ⟨_,k,eq,rfl⟩ := first
    cases eq
    cases rest with
    | step second _ =>
      obtain ⟨⟨⟨_,expanded,mem⟩,_⟩,_⟩ := second
      rw [raw.2] at expanded
      cases expanded
      cases mem

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
