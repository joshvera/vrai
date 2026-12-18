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
  exact ⟨⟨rfl,rfl,fun _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ h _ => ⟨_,h,rfl⟩⟩,
    id,fun _ _ _ => rfl⟩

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

/-- Cut at the first and last appearance of the selected visit. Even
if equal visits occur twice, their before and after states coincide. -/
theorem Chain.boundary {k} (chain : Chain s t xs) (done : ∀ u ∈ xs, Completed u)
    (off : owner s = none) (mem : v ∈ xs)
    (only : ∀ u ∈ xs, ∀ q, blockAt u = some q → owner q.start = some k → u = v) :
    owner v.before = none ∧ Unchanged k s v.before ∧ Unchanged k v.after t := by
  induction chain with
  | stop => contradiction
  | @next s t u xs gap rest ih =>
    have active := gap.idle off
    have log := visitLog (done u (.head _))
    have later : ∀ a ∈ xs, Completed a := fun _ h => done _ (.tail _ h)
    have unique := fun a (h : a ∈ xs) => only a (.tail _ h)
    have tail := ih later (log.idle active) (only := unique)
    by_cases same : u = v
    · subst u
      refine ⟨active,gap.quiet off k,?_⟩
      by_cases again : v ∈ xs
      · exact (tail again).2.2
      · exact rest.quiet later (log.idle active) fun a h b hit on =>
          again ((unique a h b hit on) ▸ h)
    · obtain ⟨start,left,right⟩ := tail ((List.mem_cons.mp mem).resolve_left (Ne.symm same))
      have unchanged := log.quiet active k fun b hit on => same (only u (.head _) b hit on)
      exact ⟨start,(gap.quiet off k).trans (unchanged.trans left),right⟩

theorem initial (p : Phases w) :
    Progress false {BodyEntry.recordingStart st with derived := p.declared.derived} p.declared ∧
    RegisteredFields p.declared := by
  have h := p.setup
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at h
  unfold declarations at h
  obtain ⟨⟨⟩,_,types,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,consts,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,givens,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,calls,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,derived,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,specs,finish⟩ := bindRun h
  obtain ⟨pre,rows,_⟩ := declarationLog rfl types consts givens defs calls derived specs finish
  exact ⟨pre,rows⟩

theorem registeredFields (w : BodyHistory.History g m st) : RegisteredFields st := by
  obtain ⟨p⟩ := phases w
  exact (initial p).2.later ((sequence p).history w.completed)

theorem noOperations (w : BodyHistory.History g m st) : st.fxOps = [] := by
  obtain ⟨p⟩ := phases w
  exact ((sequence p).history w.completed).ops.trans (initial p).1.ops

theorem afterBlock {i} (visit : At w i q) :
    ∃ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) ∧ History true z st ∧ Pass.During z st := by
  obtain ⟨v,pos,hit⟩ := Option.bind_eq_some_iff.mp visit.position
  have mem := List.mem_of_getElem? pos
  obtain ⟨_,_,z,run,after,_⟩ := (visitLog (w.completed v mem)).block q hit
  obtain ⟨_,_,block,tables⟩ := callableInterval (w.completed v mem) hit
  rw [run] at block
  cases block
  obtain ⟨p⟩ := phases w
  have later := ((Pass.intervals p).cut v mem).2
  have all := w.completed
  have chain := sequence p
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem (List.mem_of_getElem? pos)
  rw [eq] at chain all
  exact ⟨z,run,after.trans (chain.cut.2.history (fun v h =>
    all v (List.mem_append_right _ (.tail _ h)))),tables.trans later⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
