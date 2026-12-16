import Pipeline.Surface.Tr.Preservation.ReplayModel
import Pipeline.Witness

/-!
# Experimental #249, generation failure and replay

A raw candidate can be a constrained successor even when generation
fails. Full expansion and named invariant replay both check the origin.
Traces in the replay API put the newest state first.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface TypedTLA
open Pipeline (isTraceCB replayC SafeC)
open Pipeline.Witness (clean replayNamedInvC)

variable {g : Graph} {src : Source} {ps : TypeWrites} {t : TFull}

/-- Preserve even the ordered partial list. A trace ending at the failed
origin refutes safety. Traversing it disqualifies every named witness,
regardless of the failing state's position or the index requested. -/
theorem Corresponds.failed_origin {key : String} (c : Corresponds (name := key) g src ps t) {n : Int} {ns : List Int}
    (raw : successors src (row "n" n) = (ns.map (row "n"), true)) :
    t.model.M.evA (targetEnv n) t.model.M.next = (ns.map Val.int, true) ∧
    expansion (successors src (row "n" n)) = none ∧
    (∀ past, isTraceCB t.model.M (.int n :: past) = true →
      replayC t.model.M (.int n :: past) = true ∧ ¬ SafeC t.model.M) ∧
    ∀ tr : List Val, .int n ∈ tr.tail →
      clean t.model.M tr = false ∧ ∀ i, replayNamedInvC t.model.M tr i = false := by
  have out := c.outcome raw
  unfold targetEnv at out
  refine ⟨out, by rw [raw]; rfl, ?_, ?_⟩
  · intro past path
    have failure : replayC t.model.M (.int n :: past) = true := by
      simp [replayC, path, Pipeline.localCB, out]
    exact ⟨failure, Pipeline.replayC_refutes failure⟩
  · intro tr mem
    have dirty : clean t.model.M tr = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [clean, Bool.and_eq_true] at h
      have step := List.all_eq_true.mp h.2 _ mem
      simp [out] at step
    exact ⟨dirty, fun i => by simp [replayNamedInvC, dirty]⟩

/-- Each edge of a successful named replay comes from a complete
source expansion. This direction concerns next actions only. -/
theorem Corresponds.named_edge {key : String} (c : Corresponds (name := key) g src ps t) {newer older : List Val}
    {a b : Int} {i : Nat}
    (hit : replayNamedInvC t.model.M (newer ++ .int a :: .int b :: older) i = true) :
    ∃ rows, expansion (successors src (row "n" b)) = some rows ∧ row "n" a ∈ rows := by
  obtain ⟨ok, path, violation⟩ := Pipeline.Witness.replayNamedInvC_sound hit
  have edge : t.model.M.NextC (.int b) (.int a) := by
    clear hit ok violation
    induction newer with
    | nil => exact path.2
    | cons x xs ih =>
      apply ih
      cases xs <;> exact path.1
  have present : Val.int a ∈ (t.model.M.evA (targetEnv b) t.model.M.next).1 := edge.1
  simp only [clean, Bool.and_eq_true] at ok
  have mem : Val.int b ∈ (newer ++ .int a :: .int b :: older).tail := by
    cases newer <;> simp
  have good : (t.model.M.evA (targetEnv b) t.model.M.next).2 = false :=
    Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp ok.2 _ mem)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,agree⟩ := c
  obtain ⟨ns, rows, values, err⟩ := agree b
  rw [values, List.mem_map] at present
  obtain ⟨x, inside, eq⟩ := present
  cases eq
  exact ⟨_, by simp [expansion, err, good, rows], List.mem_map_of_mem inside⟩

/-- In the fixed method family, 2 is allowed but violates safe. The
ordinary replay can flag the destination even when the origin errs.
Named replay must account for the complete generation at 0. -/
def ReplayAtTwo (m : Pipeline.Model) (ns : List Int) (err : Bool) : Prop :=
  m.evA (fun _ => none) m.init = ([.int 0], false) ∧
  m.evA (targetEnv 0) m.next = (ns.map Val.int, err) ∧
  Pipeline.succsC m (.int 0) = ns.map Val.int ∧
  m.invs.map (m.ev (targetEnv 2)) = [.ok (.bool false)] ∧
  isTraceCB m [.int 2,.int 0] = true ∧
  replayC m [.int 0] = err ∧ replayC m [.int 2,.int 0] = true ∧
  clean m [.int 2,.int 0] = (!err) ∧
  replayNamedInvC m [.int 2,.int 0] 0 = (!err) ∧ ¬ SafeC m

private theorem replay_at_two {next : Witness.StepTerm} {ns : List Int} {err : Bool}
    (out : (Capture.target next).evA (targetEnv 0) (Capture.target next).next = (ns.map Val.int,err))
    (hit : 2 ∈ ns) : ReplayAtTwo (Capture.target next) ns err := by
  let m := Capture.target next
  change m.evA (Pipeline.Model.env (.int 0)) m.next = _ at out
  have succ : Pipeline.succsC m (.int 0) = ns.map Val.int := by
    rw [Pipeline.succsC,out]
    exact List.filter_eq_self.mpr (fun _ _ => rfl)
  have path : isTraceCB m [.int 2,.int 0] = true := by
    rw [isTraceCB,succ,Bool.and_eq_true]
    exact ⟨rfl,Pipeline.memB_iff.mpr (List.mem_map_of_mem hit)⟩
  have bad : m.invs.all (fun φ => isTrue (m.ev (Pipeline.Model.env (.int 2)) φ)) = false := rfl
  have edge : replayC m [.int 2,.int 0] = true := by
    simp [replayC, path, Pipeline.localCB, bad]
  have good : clean m [.int 2,.int 0] = (!err) := by
    simp only [clean, List.tail_cons, List.all_cons, out]
    cases err <;> rfl
  refine ⟨rfl,out,succ,rfl,path,?_,edge,good,?_,Pipeline.replayC_refutes edge⟩
  · have checks : (ns.map Val.int).all (Pipeline.stepOkB m (.int 0)) = true := by
      apply List.all_eq_true.mpr
      intro x _
      simp [Pipeline.stepOkB, show m.inModel (.int 0) x = some true from rfl,
        show m.stepProps = [] from rfl]
    have nonempty : (ns.map Val.int).isEmpty = false := by
      cases ns <;> first | contradiction | rfl
    change replayC m _ = _
    simp only [replayC, List.head?_cons, Pipeline.localCB, out, nonempty, checks]
    cases err <;> rfl
  · change replayNamedInvC m _ _ = _
    rw [replayNamedInvC, path, good]
    cases err <;> rfl

/-- Preserve the entire list, including duplicates and other candidates.
No hypothesis on the error flag or the relative position of 2. -/
theorem Trace.replay_two {req : InputFile} {ss e xs ns err} (trace : Trace ss e ps xs)
    (v : Valid (graphAt req ss e) req.key src)
    (raw : successors src (row "n" 0) = (List.map (row "n") ns, err)) (hit : 2 ∈ ns) :
    ∃ t, Corresponds (name := req.key) (graphAt req ss e) src ps t ∧ t.invNames = ["safe"] ∧
      ReplayAtTwo t.model.M ns err ∧
      (replayNamedInvC t.model.M [.int 2,.int 0] 0 = true ↔
        ∃ rows, expansion (successors src (row "n" 0)) = some rows ∧ row "n" 2 ∈ rows) := by
  obtain ⟨t,next,c,names,model⟩ := trace.replay_model v
  have out := c.outcome raw
  have replay : ReplayAtTwo t.model.M ns err := by
    rw [model] at out ⊢
    exact replay_at_two out hit
  refine ⟨t,c,names,replay,fun h => c.named_edge (newer := []) (older := []) h,?_⟩
  rintro ⟨rows,expanded,_⟩
  obtain ⟨_,_,_,_,_,_,_,_,named,_⟩ := replay
  rw [named]
  cases err
  · rfl
  · obtain ⟨_,failed,_⟩ := c.failed_origin raw
    rw [failed] at expanded
    contradiction

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
