import Pipeline.Surface.Tr.Whole.Records.BodyStmtTransfer

/-! F0019, #440. Narrow an ordinary change to the actual owner
lookup or checked block. Scope entry, parameter binding, restoration
and the job-key query all preserve the ordinary resolution table. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory

variable {u : Nat} {sp : Span} {k : String} {s t : St} {v : Visit}

/-- Constructor and other non-function writes cannot introduce the
target, even if they overwrite an unrelated ordinary entry. -/
theorem Installs.note {atSpan tag} (change : Installs u sp k s t)
    (run : (Check.noteRes atSpan tag).run s = .ok ((),t)) :
    s.record = true ∧ s.inMono = false ∧ s.synthetic = false ∧
    s.cur = u ∧ atSpan = sp ∧ tag = .fn k := by
  obtain ⟨miss,hit⟩ := change
  unfold Check.noteRes at run
  obtain ⟨_,_,get,run⟩ := bindRun run
  cases get
  split at run
  · cases run; exact (miss hit).elim
  rename_i active
  split at run
  · split at run <;> cases run <;> exact (miss hit).elim
  rename_i plain
  cases run
  dsimp only at hit
  rw [Std.HashMap.get?_insert] at hit
  split at hit
  · rename_i same
    obtain ⟨unit,lo,hi⟩ := Prod.mk.inj (eq_of_beq same) |>.imp_right Prod.mk.inj
    exact ⟨by simpa using active,(Bool.or_eq_false_iff.mp (by simpa using plain)).1,
      (Bool.or_eq_false_iff.mp (by simpa using plain)).2,unit,
      by cases atSpan; cases sp; simp_all,Option.some.inj hit⟩
  · exact (miss hit).elim

theorem Installs.atVisit (change : Installs u sp k v.before v.after) (done : Completed v) :
    ∃ q, blockAt v = some q ∧
      ((∃ owner f ty z, v.job = .ordinary (Slots.home v.job) (some owner,f) ∧
        (Check.namedType owner).run (v.job.localState v.before) = .ok (ty,z) ∧
        Installs u sp k (v.job.localState v.before) z) ∨
       ∃ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) ∧ Installs u sp k q.start z) := by
  obtain ⟨miss,hit⟩ := change
  rcases (Log.visitLog done).dispatchTables with same | ⟨q,o,y,z,block,own,enter,run,exit⟩
  · rw [same] at hit; contradiction
  refine ⟨q,block,?_⟩
  by_cases middle : y.resAt.get? (u,sp.lo,sp.hi) = some (.fn k)
  · left
    have before : (v.job.localState v.before).resAt = v.before.resAt := by cases v.job <;> rfl
    rw [← before] at miss
    cases j : v.job with
    | instanceOf mb => rw [j] at own miss; cases own; contradiction
    | ordinary a h =>
      obtain ⟨o,f⟩ := h
      rw [j] at own miss
      cases o with
      | none => cases own; contradiction
      | some owner =>
        simp only [Job.owner,Option.mapM_some,← bind_pure_comp] at own
        obtain ⟨ty,_,lookup,last⟩ := bindRun own
        cases last
        exact ⟨owner,f,ty,_,rfl,lookup,miss,middle⟩
  · right
    rw [exit] at hit
    exact ⟨z,run,by rw [enter]; exact middle,hit⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
