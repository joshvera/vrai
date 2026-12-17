import Pipeline.Surface.Tr.Whole.Records.CheckerTables
import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogVisit

/-! F0019, #440. Follow ordinary bodies and both instance queues.
The queue pops and the intervening model pass run outside any body. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory

variable {s t z st : St} {g : Graph} {m : String} {w : BodyHistory.History g m st}
  {xs ys : List Visit} {v : Visit} {q : BodyHistory.Block}

theorem Between.refl (s) : Between s s := (Progress.refl _).between

inductive Chain : St → St → List Visit → Prop where
  | stop {s t : St} : Between s t → Chain s t []
  | next {s t : St} {v : Visit} {xs : List Visit} : Between s v.before → Chain v.after t xs → Chain s t (v :: xs)

theorem Chain.prepend (a : Between s t) (b : Chain t z xs) : Chain s z xs := by
  cases b with
  | stop h => exact .stop (a.trans h)
  | next h rest => exact .next (a.trans h) rest

theorem Chain.append (a : Chain s t xs) (b : Chain t z ys) : Chain s z (xs ++ ys) := by
  induction a with
  | stop h => exact Chain.prepend h b
  | next h _ ih => exact .next h (ih b)

theorem Chain.cut (h : Chain s t (xs ++ v :: ys)) :
    Chain s v.before xs ∧ Chain v.after t ys := by
  induction xs generalizing s with
  | nil =>
    cases h with
    | next l r => exact ⟨.stop l,r⟩
  | cons x xs ih =>
    cases h with
    | next l rest =>
      obtain ⟨p,q⟩ := ih rest
      exact ⟨.next l p,q⟩

private theorem chainHeaders {u hs} (run : (headers u hs).run s = .ok (xs,t)) : Chain s t xs := by
  unfold headers at run
  induction hs generalizing s xs with
  | nil => rw [List.mapM_nil] at run; cases run; exact .stop (.refl _)
  | cons h hs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨v,b,one,rest⟩ := bindRun run
    obtain ⟨vs,c,more,last⟩ := bindRun rest
    cases last
    unfold BodyHistory.visit at one
    rw [StateT.run_bind,StateT.run_get,pure_bind] at one
    obtain ⟨⟨⟩,z,_,last⟩ := bindRun one
    cases last
    exact .next (.refl _) (ih more)

private theorem chainDirect {us} (run : (ordinary us).run s = .ok (xs,t)) : Chain s t xs := by
  induction us generalizing s xs with
  | nil => rw [ordinary] at run; cases run; exact .stop (.refl _)
  | cons u us ih =>
    rw [ordinary,StateT.run_bind,Pass.localItems,okBind] at run
    obtain ⟨vs,c,one,h⟩ := bindRun run
    obtain ⟨more,d,rest,last⟩ := bindRun h
    cases last
    exact (chainHeaders one).append (ih rest)

theorem chainQueue {n} (run : (queue n).run s = .ok (xs,t)) : Chain s t xs := by
  suffices Chain s t ([] ++ xs) from this
  refine (drain (P := Chain s) (Q := fun _ => True) ?_ run (.stop (.refl _)) (by simp)).2
  intro b prev mb ms z _ pre _
  refine pre.append (.next ?_ (.stop (.refl _)))
  exact Progress.between (by apply sameFields <;> rfl)

theorem sequence (p : Phases w) : Chain p.declared st w.visits := by
  have model := ((show Safe (Check.inUnit 0 (Check.lowerModel false)) from fun b _ => Safe.inUnit (Safe.lowerModel _ b)).run p.model).between
  have last : Between p.drained st := by
    have eq := w.output
    rw [p.finished] at eq
    apply (show ∀ a : St, a = {p.drained with effects := st.effects} → Between p.drained a from ?_) st eq
    rintro a rfl
    exact Progress.between (by apply sameFields <;> rfl)
  rw [p.visits]
  exact ((chainDirect p.calls).append (chainQueue p.first)).append
    (.prepend model (by simpa using (chainQueue p.second).append (.stop last)))

theorem Chain.history (chain : Chain s t xs) (done : ∀ v ∈ xs, Completed v) : History true s t := by
  induction chain with
  | stop keep => exact keep.toHistory
  | next keep _ ih =>
    exact keep.toHistory.trans ((visitLog (done _ (.head _))).toHistory.trans
      (ih (fun _ h => done _ (.tail _ h))))

theorem Chain.quiet {k} (chain : Chain s t xs) (done : ∀ v ∈ xs, Completed v)
    (off : owner s = none)
    (skip : ∀ v ∈ xs, ∀ q, blockAt v = some q → owner q.start ≠ some k) :
    Unchanged k s t := by
  induction chain with
  | stop keep => exact keep.quiet off k
  | next keep _ ih =>
    have one := visitLog (done _ (.head _))
    have start := keep.idle off
    exact (keep.quiet off k).trans ((one.quiet start k (skip _ (.head _))).trans
      (ih (fun _ h => done _ (.tail _ h)) (one.idle start) (fun _ h => skip _ (.tail _ h))))

theorem initial (p : Phases w) : Progress false (BodyEntry.recordingStart st) p.declared := by
  have h := Safe.declarations _ (.refl _) p.setup
  rwa [recordingStartOfStable (w := w) (resolvedInputStability w)] at h

theorem noOperations (w : BodyHistory.History g m st) : st.fxOps = [] := by
  obtain ⟨p⟩ := phases w
  exact ((sequence p).history w.completed).ops.trans (initial p).ops

theorem afterBlock {i} (visit : At w i q) :
    ∃ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) ∧ History true z st ∧ Pass.Tables z st := by
  obtain ⟨v,pos,hit⟩ := Option.bind_eq_some_iff.mp visit.position
  obtain ⟨_,_,z,run,after,tables⟩ := (visitLog (w.completed v (List.mem_of_getElem? pos))).block q hit
  obtain ⟨p⟩ := phases w
  have later := ((Pass.intervals p).cut v (List.mem_of_getElem? pos)).2.toTables
  have all := w.completed
  have chain := sequence p
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem (List.mem_of_getElem? pos)
  rw [eq] at chain all
  exact ⟨z,run,after.trans (chain.cut.2.history (fun v h =>
    all v (List.mem_append_right _ (.tail _ h)))),tables.trans later⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
