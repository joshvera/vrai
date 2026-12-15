import Pipeline.Surface.Tr.Preservation.ScalarIREnd

/-! # Experimental #249, which unary requests allow a finite fault witness?

A complete incoming edge bounds the next increment. This separates
guard overflow at zero adjustment from initializer underflow, and
determines the named verdict on every failing trace.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
open TypedTLA (Val)
open Pipeline (Model replayC)
open Pipeline.Lowering (IRReach)
open Pipeline.Witness (clean replayNamedInvC)
open ScalarDemo.Export (state)
open SpockIR (i64min i64max)
open Dump

variable {f : FileSites} {k : Int} {src : Source} {t : TFull}

private theorem increment (v : Valid (requestAt f k) f.exterior.selection.key src) {n : Int}
    (hit : IRReach (Unary.run k) (state n)) : i64 n = true ∧ i64 (n+1) = true := by
  obtain ⟨_,fit,neg⟩ := operand_bounds v
  cases hit with
  | init eq mem _ =>
    obtain rfl := Except.ok.inj (eq.symm.trans (Unary.start k))
    have zero : n = 0 := by simpa [state] using mem
    subst n
    decide
  | step path eq mem _ =>
    obtain ⟨m,rfl,_⟩ := ir_reflect v path
    rw [Unary.successors fit neg] at eq
    repeat' first | contradiction | split at eq
    all_goals
      cases eq
      simp [state] at mem
      rcases mem with rfl | rfl
      · decide
      · exact ⟨by assumption,by assumption⟩

/-- A reachable failure is either the final guard addition at MAX-1
or the strict initializer falling below MIN. The raw typed escape to
MAX cannot be used as a constrained origin. -/
theorem fault_origin (v : Valid (requestAt f k) f.exterior.selection.key src) {n : Int}
    (hit : IRReach (Unary.run k) (state n)) :
    faultAt (Unary.run k) (state n) ↔
      (k = 0 ∧ n = i64max - 1) ∨ (1 < k ∧ n + 1 - k < i64min) := by
  obtain ⟨lo,fit,neg⟩ := operand_bounds v
  obtain ⟨cur,inc⟩ := increment v hit
  unfold faultAt
  rw [Unary.successors fit neg,ite_eq_left inc]
  have bounds := inc
  simp [i64] at bounds cur
  unfold i64min i64max
  split
  · rename_i inner
    split
    · rename_i outer
      simp [i64] at inner outer
      simp
      omega
    · rename_i outer
      simp [i64] at inner
      have bad := Bool.eq_false_iff.mpr outer
      simp [i64] at outer
      exact ⟨fun _ => by omega,fun _ => ⟨_,bad,rfl⟩⟩
  · rename_i inner
    have bad := Bool.eq_false_iff.mpr inner
    simp [i64] at inner
    exact ⟨fun _ => by omega,fun _ => ⟨_,bad,rfl⟩⟩

/-- On every failing trace the ordinary replay fires. The named replay
fires exactly in the guard case, even though a named violation can
also have a successful expansion. -/
theorem fault_named (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) {tr : List Val}
    (h : IREnd (Unary.run k) tr (faultAt (Unary.run k))) :
    clean t.model.M tr = true ∧ replayC t.model.M tr = true ∧
    SourceEnd src tr (fun r => predicate src.layout src.invariant r = some (decide (0 < k))) ∧
    IREnd (Unary.run k) tr (fun s => (Unary.run k).predicate 1 s = .ok (decide (0 < k))) ∧
    (replayNamedInvC t.model.M tr 0 = true ↔ k = 0) := by
  obtain ⟨hc,replay,_⟩ := fault_replay v ok h
  obtain ⟨lo,fit,_⟩ := operand_bounds v
  obtain ⟨start,ls,s,rev,path,fault⟩ := h
  have hit := (finite_ir v s).mpr ⟨tr,start,ls,s,rev,path,rfl⟩
  obtain ⟨n,rfl,_⟩ := ir_reflect v hit
  have origin := (fault_origin v hit).mp fault
  have test : n < 2 ↔ 0 < k := by
    unfold i64max i64min at origin
    simp [i64] at fit
    omega
  have ir : IREnd (Unary.run k) tr (fun s => (Unary.run k).predicate 1 s = .ok (decide (0 < k))) :=
    ⟨start,ls,_,rev,path,by simp [Unary.predicate,test]⟩
  have source := (named_results v ok tr _).2.mpr ir
  refine ⟨hc,replay,source,ir,fun proof => (named_cases v ok).1.mp ⟨tr,0,proof⟩,?_⟩
  intro zero
  obtain ⟨u,accepted,_,_,_,_,_,_,check⟩ := named_iff v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans accepted)
  apply (check tr 0).1.mpr
  exact ⟨rfl,by simpa [zero] using source⟩

/-- Failure of a reachable expansion is witnessed by a finite prefix
exactly off the stuttering adjustment. This uses the actual successor
error and never infers a fault merely from a negative safety verdict. -/
theorem finite_fault (v : Valid (requestAt f k) f.exterior.selection.key src) :
    (∃ tr, IREnd (Unary.run k) tr (faultAt (Unary.run k))) ↔ k ≠ 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,safe,_,fail⟩ := classified_ir v
  constructor
  · rintro ⟨tr,start,ls,s,rev,path,_,_,err⟩ one
    have hit := (finite_ir v s).mpr ⟨tr,start,ls,s,rev,path,rfl⟩
    obtain ⟨_,done,_⟩ := (safe.mpr one).local_ _ hit
    rw [err] at done
    contradiction
  · intro ne
    obtain ⟨_,_,_,_,hit,_,_,outside,err⟩ := fail.mpr ne
    obtain ⟨tr,start,ls,d,rev,path,rfl⟩ := (finite_ir v _).mp hit
    exact ⟨tr,start,ls,_,rev,path,_,outside,err⟩

/-- Each layer admits a finite expansion failure for exactly the same
parameters. The last two equivalences require a single shared trace,
including the named result at that trace's own endpoint. -/
theorem fault_cases (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, accept (requestAt f k) f.exterior.selection.key = .ok t ∧ t.invNames = ["safe"] ∧
      Pipeline.Lowering.checkLowering (Unary.run k) t.model.M = true ∧
      let source := fun tr => SourceEnd src tr (fun r => expansion (successors src r) = none)
      let checked := fun tr => CheckedEnd t.model.M tr (fun s =>
        (t.model.M.evA (Model.env s) t.model.M.next).2 = true)
      let ir := fun tr => IREnd (Unary.run k) tr (faultAt (Unary.run k))
      let witness := fun tr => source tr ∧ checked tr ∧ ir tr ∧ replayC t.model.M tr = true
      ((∃ tr, source tr) ↔ k ≠ 1) ∧ ((∃ tr, checked tr) ↔ k ≠ 1) ∧
      ((∃ tr, ir tr) ↔ k ≠ 1) ∧
      ((∃ tr, witness tr ∧ replayNamedInvC t.model.M tr 0 = true) ↔ k = 0) ∧
      ((∃ tr, witness tr ∧ replayNamedInvC t.model.M tr 0 = false) ↔ 1 < k) := by
  obtain ⟨t,ok,label,_,pass,_⟩ := finite v
  refine ⟨t,ok,label,pass,?_⟩
  dsimp only
  have exist := finite_fault v
  have lo := (operand_bounds v).1
  refine ⟨(exists_congr fun tr => (failed_end v ok tr).1.symm).trans exist,
    (exists_congr fun tr => (failed_end v ok tr).2.1.symm).trans exist,exist,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨tr,⟨_,_,h,_⟩,named⟩
    exact (fault_named v ok h).2.2.2.2.mp named
  · intro zero
    obtain ⟨tr,h⟩ := exist.mpr (by omega)
    obtain ⟨_,replay,_,_,named⟩ := fault_named v ok h
    obtain ⟨source,checked,_⟩ := failed_end v ok tr
    exact ⟨tr,⟨source.mp h,checked.mp h,h,replay⟩,named.mpr zero⟩
  · rintro ⟨tr,⟨_,_,h,_⟩,holds⟩
    have ne := exist.mp ⟨tr,h⟩
    have nz : k ≠ 0 := fun zero => Bool.eq_false_iff.mp holds
      ((fault_named v ok h).2.2.2.2.mpr zero)
    omega
  · intro large
    obtain ⟨tr,h⟩ := exist.mpr (by omega)
    obtain ⟨_,replay,_,_,named⟩ := fault_named v ok h
    obtain ⟨source,checked,_⟩ := failed_end v ok tr
    exact ⟨tr,⟨source.mp h,checked.mp h,h,replay⟩,
      Bool.eq_false_iff.mpr fun bad => (by omega : k ≠ 0) (named.mp bad)⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
