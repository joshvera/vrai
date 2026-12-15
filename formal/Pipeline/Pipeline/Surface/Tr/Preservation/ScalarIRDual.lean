import Pipeline.Surface.Tr.Preservation.ScalarIRCover

/-! # Experimental #249, alternatives for one accepted unary request

The bound counts edges of one explicit path, excluding reset.
Small budgets can yield no evidence either way.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
open TypedTLA (Val)
open Pipeline (Model replayC SafeC)
open Pipeline.Witness (clean replayNamedInvC)
open Pipeline.Lowering (IRSafe checkLowering checkLowering_sound)
open ScalarDemo.Export (state)
open Dump

variable {f : FileSites} {k : Int} {src : Source} {t : TFull} {tr : List Val}

namespace Scan

/-- At zero, visit 1 then 2. Above one, each descending edge subtracts
k - 1. At one there is no negative witness. -/
def edgeCount (k : Int) : Nat :=
  if k = 0 then 2 else if 1 < k then 9223372036854775808 / (k-1).toNat else 0

private def level (k : Int) (i : Nat) : Int := -((i * (k-1).toNat : Nat) : Int)

/-- Newest-first labels for d descending edges, including reset. -/
def descentPath (k : Int) (d : Nat) : List Val :=
  ((List.range (d+1)).map fun i => Val.int (level k i)).reverse

/-- Check the supplied budget before allocating the path. For example,
the descending witness for 2 would require 2^63 edges. -/
def counterPath (k : Int) (budget : Nat) : Option (List Val) :=
  if k = 1 ∨ budget < edgeCount k then none
  else if k = 0 then some [.int 2,.int 1,.int 0]
  else some (descentPath k (edgeCount k))

private theorem lower (large : 1 < k) (i : Nat) :
    level k (i+1) = level k i + 1 + -k := by
  simp only [level,Nat.succ_mul,Int.natCast_add]
  omega

private theorem down_edge (v : Valid (requestAt f k) f.exterior.selection.key src) (large : 1 < k) (i : Nat)
    (inside : (i+1) * (k-1).toNat ≤ 9223372036854775808) :
    irLine (Unary.run k) (state (level k i)) (.int (level k (i+1))) (state (level k (i+1))) := by
  obtain ⟨_,fit,neg⟩ := operand_bounds v
  have next : -9223372036854775808 ≤ level k (i+1) ∧ level k (i+1) ≤ 0 := by
    unfold level
    omega
  have le : level k i ≤ 0 := by unfold level; omega
  have eq := lower large i
  have a : i64 (level k i + 1) = true := by simp [i64]; omega
  have b : i64 (level k (i+1)) = true := by simp [i64]; omega
  have c : i64 (level k (i+1) + 1) = true := by simp [i64]; omega
  have good := Unary.successors fit neg (level k i)
  rw [ite_eq_left a,← eq,ite_eq_left b,ite_eq_left c,
    ite_eq_left (show level k (i+1) + 1 < 2 by omega)] at good
  refine ⟨⟨_,good,.tail _ (.head _)⟩,?_,_,rfl,rfl⟩
  rw [SpockIR.Ctx.inModel,Unary.permit]
  rfl

private theorem down_steps (v : Valid (requestAt f k) f.exterior.selection.key src) (large : 1 < k)
    (d : Nat) (inside : d * (k-1).toNat ≤ 9223372036854775808)
    {more dst} (tail : Composed.Prog.Steps (irLine (Unary.run k)) (state (level k d)) more dst) :
    Composed.Prog.Steps (irLine (Unary.run k)) (state 0)
      (((List.range d).map fun i => Val.int (level k (i+1))) ++ more) dst := by
  induction d generalizing more with
  | zero => simpa [level] using tail
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
    apply ih _ (.step (down_edge v large i inside) tail)
    rw [Nat.succ_mul] at inside
    omega

/-- After exactly the quotient many complete edges the next initializer
underflows. No intermediate origin is justified by a raw survivor. -/
theorem descent_fault (v : Valid (requestAt f k) f.exterior.selection.key src) (large : 1 < k) :
    IREnd (Unary.run k) (descentPath k (edgeCount k)) (faultAt (Unary.run k)) := by
  have d : edgeCount k = 9223372036854775808 / (k-1).toNat := by
    unfold edgeCount
    rw [ite_eq_right (by omega : k ≠ 0),ite_eq_left large]
  have inside : edgeCount k * (k-1).toNat ≤ 9223372036854775808 := by
    rw [d]; exact Nat.div_mul_le_self _ _
  have outside : 9223372036854775808 < (edgeCount k + 1) * (k-1).toNat :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < (k-1).toNat)).mp (by rw [← d]; omega)
  have steps := down_steps v large _ inside (.refl _)
  rw [List.append_nil] at steps
  refine ⟨⟨_,Unary.start k,.head _,Unary.permit _ _⟩,_,_,?_,steps,?_⟩
  · simp only [descentPath,List.reverse_reverse,List.range_succ_eq_map,List.map_cons,
      List.map_map,Function.comp_def]
    simp [level]
  · obtain ⟨_,fit,neg⟩ := operand_bounds v
    have inc : i64 (level k (edgeCount k) + 1) = true := by simp [i64]; unfold level; omega
    have bad : i64 (level k (edgeCount k+1)) = false := by simp [i64]; unfold level; omega
    refine ⟨_,bad,?_⟩
    rw [Unary.successors fit neg,ite_eq_left inc,← lower large,bad]
    rfl

/-- A budget refusal is inconclusive. The count is for this construction
and makes no assertion about shortest witnesses. -/
theorem counter_budget (k : Int) (budget : Nat) :
    edgeCount k ≤ 9223372036854775808 ∧
    ((counterPath k budget).isSome ↔ k ≠ 1 ∧ edgeCount k ≤ budget) := by
  constructor
  · unfold edgeCount
    split
    · decide
    split
    · exact Nat.div_le_self _ _
    · decide
  · unfold counterPath
    split
    · simp; omega
    · split <;> simp <;> omega

private theorem short_end {ls s}
    (rev : [Val.int 2,.int 1,.int 0].reverse = .int 0 :: ls)
    (path : Composed.Prog.Steps (irLine (Unary.run 0)) (state 0) ls s) :
    s = state 2 := by
  simp at rev
  rw [← rev] at path
  cases path with
  | step _ rest =>
    cases rest with
    | step edge last =>
      cases last
      obtain ⟨_,_,j,e,rfl⟩ := edge
      cases e
      rfl

/-- The returned list is admitted and refutes the accepted model. The
short named case has a complete expansion. In the descending case the
name holds, and it is expansion itself that fails on the same visit. -/
theorem counter_sound (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) {budget : Nat}
    (found : counterPath k budget = some tr) :
    tr.length = edgeCount k + 1 ∧ edgeCount k ≤ budget ∧
    clean t.model.M tr = true ∧ replayC t.model.M tr = true ∧
    ((k = 0 ∧ tr = [.int 2,.int 1,.int 0] ∧ replayNamedInvC t.model.M tr 0 = true ∧
      SourceEnd src tr (fun r => predicate src.layout src.invariant r = some false) ∧
      IREnd (Unary.run k) tr (fun s => (Unary.run k).predicate 1 s = .ok false ∧
        ∃ xs, (Unary.run k).successors s = .ok xs)) ∨
     (1 < k ∧ tr = descentPath k (edgeCount k) ∧ replayNamedInvC t.model.M tr 0 = false ∧
      SourceEnd src tr (fun r => predicate src.layout src.invariant r = some true) ∧
      SourceEnd src tr (fun r => expansion (successors src r) = none) ∧
      CheckedEnd t.model.M tr (fun s => (t.model.M.evA (Model.env s) t.model.M.next).2 = true) ∧
      IREnd (Unary.run k) tr (faultAt (Unary.run k)))) := by
  have lo := (operand_bounds v).1
  obtain ⟨ne,fits⟩ := (counter_budget k budget).2.mp (by rw [found]; rfl)
  unfold counterPath at found
  rw [ite_eq_right (by omega : ¬ (k = 1 ∨ budget < edgeCount k))] at found
  split at found
  · rename_i zero
    subst k
    obtain rfl := Option.some.inj found
    obtain ⟨hit,done⟩ := (named_cases v ok).2.1 rfl
    have hc := (Pipeline.Witness.replayNamedInvC_sound hit).1
    obtain ⟨u,a,_,_,_,_,_,_,check⟩ := named_iff v
    obtain rfl : t = u := Except.ok.inj (ok.symm.trans a)
    have source := ((check _ 0).1.mp hit).2
    obtain ⟨start,ls,s,rev,path,bad⟩ := (named_results v ok _ false).2.mp source
    refine ⟨rfl,fits,hc,(replay_reason v ok hc).mpr (.inl hit),
      .inl ⟨rfl,rfl,hit,source,start,ls,s,rev,path,bad,?_⟩⟩
    exact (short_end rev path).symm ▸ done
  · obtain rfl := Option.some.inj found
    have large : 1 < k := by omega
    have fault := descent_fault v large
    obtain ⟨hc,replay,holds,_,named⟩ := fault_named v ok fault
    rw [decide_eq_true (by omega : 0 < k)] at holds
    obtain ⟨source,typed,_⟩ := failed_end v ok (descentPath k (edgeCount k))
    exact ⟨by simp [descentPath],fits,hc,replay,.inr ⟨large,rfl,
      Bool.eq_false_iff.mpr fun h => (by omega : k ≠ 0) (named.mp h),holds,
      source.mp fault,typed.mp fault,fault⟩⟩

/-- A valid cover excludes any ordinary or indexed replay on this
translation, even on paths that were not submitted with the cover. -/
theorem exclusive (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) {paths : List (List Val)}
    (cert : checkCover src t.model.M k paths = true) (tr : List Val) :
    replayC t.model.M tr = false ∧ ∀ i, replayNamedInvC t.model.M tr i = false := by
  obtain ⟨u,a,_,pass,_⟩ := positive v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans a)
  have safe := checkLowering_sound pass ((cover_iff v ok paths).mp cert).2.2
  exact ⟨Bool.eq_false_iff.mpr fun h => Pipeline.replayC_refutes h safe,
    fun _ => Bool.eq_false_iff.mpr fun h =>
      (Pipeline.Witness.replayNamedInvC_sound h).2.2.2 safe⟩

/-- At a sufficient budget there is an explicit two-path cover or a
clean counterexample from reset. Only existence of a passing cover is
dual to existence of a clean replay. One rejected sample or a budget
miss does not decide safety. -/
theorem alternatives (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, accept (requestAt f k) f.exterior.selection.key = .ok t ∧ t.invNames = ["safe"] ∧
      checkLowering (Unary.run k) t.model.M = true ∧
      let m := t.model.M
      let covered := ∃ ps, checkCover src m k ps = true
      let refuted := ∃ tr, clean m tr = true ∧ replayC m tr = true
      (covered ↔ ¬ refuted) ∧
      (covered ↔ SourceSafe src ∧ SafeC m ∧ IRSafe (Unary.run k)) ∧
      (∀ budget, edgeCount k ≤ budget →
        (checkCover src m k [[.int 0],[.int 1,.int 0]] = true ∧ counterPath k budget = none) ∨
        (¬ covered ∧ ∃ tr, counterPath k budget = some tr ∧
          tr.length ≤ 9223372036854775809 ∧ clean m tr = true ∧ replayC m tr = true ∧
          (replayNamedInvC m tr 0 = true ↔ k = 0) ∧
          (IREnd (Unary.run k) tr (faultAt (Unary.run k)) ↔ 1 < k))) := by
  obtain ⟨t,ok,label,pass,safe,existsCover⟩ := positive v
  refine ⟨t,ok,label,pass,?_⟩
  intro m covered refuted
  have reject : covered → ¬ refuted := by
    rintro ⟨ps,cert⟩ ⟨tr,_,bad⟩
    exact Bool.eq_false_iff.mp (exclusive v ok cert tr).1 bad
  have make (budget) (fits : edgeCount k ≤ budget) (no : ¬ covered) :
      ∃ tr, counterPath k budget = some tr ∧
        tr.length ≤ 9223372036854775809 ∧ clean m tr = true ∧ replayC m tr = true ∧
        (replayNamedInvC m tr 0 = true ↔ k = 0) ∧
        (IREnd (Unary.run k) tr (faultAt (Unary.run k)) ↔ 1 < k) := by
    obtain ⟨bound,test⟩ := counter_budget k budget
    obtain ⟨tr,found⟩ := Option.isSome_iff_exists.mp
      (test.mpr ⟨fun e => no (existsCover.mpr e),fits⟩)
    obtain ⟨len,_,hc,bad,why⟩ := counter_sound v ok found
    refine ⟨tr,found,by omega,hc,bad,?_,?_⟩
    · rcases why with ⟨zero,_,hit,_⟩ | ⟨large,_,miss,_⟩
      · exact iff_of_true hit zero
      · exact iff_of_false (Bool.eq_false_iff.mp miss) (by omega)
    · rcases why with ⟨zero,rfl,_,_,_,_,_,rev,path,_,_,done⟩ | ⟨large,_,_,_,_,_,fault⟩
      · refine iff_of_false ?_ (by omega)
        subst k
        rw [short_end rev path] at done
        rintro ⟨_,_,_,r,p,_,_,err⟩
        rw [short_end r p,done] at err
        contradiction
      · exact iff_of_true fault large
  refine ⟨⟨reject,?_⟩,⟨?_,?_⟩,?_⟩
  · intro h
    by_cases yes : k = 1
    · exact existsCover.mpr yes
    obtain ⟨tr,_,_,hc,bad,_⟩ := make _ (Nat.le_refl _) fun cert => yes (existsCover.mp cert)
    exact (h ⟨tr,hc,bad⟩).elim
  · rintro ⟨ps,cert⟩
    obtain ⟨s,typed,ir,_⟩ := safe ps cert
    exact ⟨s,typed,ir⟩
  · rintro ⟨s,_,_⟩
    obtain ⟨_,_,_,eq,_⟩ := classified v
    exact existsCover.mpr (eq.mp s)
  · intro budget fits
    by_cases yes : k = 1
    · subst k
      exact .inl ⟨cycle v ok,by simp [counterPath]⟩
    have no : ¬ covered := fun cert => yes (existsCover.mp cert)
    exact .inr ⟨no,make budget fits no⟩

end Scan
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
