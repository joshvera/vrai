import Pipeline.Surface.Tr.Preservation.PureThreshold

/-! # Experimental #249, exact reachability for the advancing pure block

The last sibling advances by one even when the middle guard is disabled.
Positive offsets can make the guard fail before the outer increment.
Admission requires a complete expansion,
whereas NextC tests the surviving candidates and LocalC checks the error.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
open TypedTLA (Reachable Val)
open ScalarDemo (sourceReach typedReach admitted)
open SpockIR (i64max)
open ChoiceList

/-- Stuttering, a return to 1 and a unit advance generate an entire
interval. The last state has no actual outgoing edge. -/
theorem interval_reach {α : Type} {I : α → Prop} {N : α → α → Prop}
    (cell : Int → α) (stop : Int) (nonneg : 0 ≤ stop)
    (start : ∀ s, I s ↔ s = cell 0)
    (edges : ∀ n, 0 ≤ n → n ≤ stop → ∀ s,
      N (cell n) s ↔ n < stop ∧ (s = cell 1 ∨ s = cell (n+1))) (s : α) :
    Reachable I N s ↔ ∃ n, 0 ≤ n ∧ n ≤ stop ∧ s = cell n := by
  constructor
  · intro path
    induction path with
    | init h => exact ⟨0,by decide,nonneg,(start _).mp h⟩
    | step _ edge ih =>
      rcases edge with h | rfl
      · obtain ⟨n,lo,hi,rfl⟩ := ih
        obtain ⟨lt,rfl | rfl⟩ := (edges n lo hi _).mp h
        · exact ⟨1,by decide,by omega,rfl⟩
        · exact ⟨n+1,by omega,by omega,rfl⟩
      · exact ih
  · rintro ⟨n,lo,hi,rfl⟩
    suffices ∀ k : Nat, (k : Int) ≤ stop → Reachable I N (cell k) by
      simpa [Int.toNat_of_nonneg lo] using this n.toNat (by omega)
    intro k
    induction k with
    | zero => exact fun _ => .init ((start _).mpr rfl)
    | succ k ih =>
      intro lt
      exact .step (ih (by omega)) (.inl ((edges k (by omega) (by omega) _).mpr
        ⟨by omega,.inr (by simp)⟩))

namespace Returns

/-- First origin where evaluation fails. For nonpositive offsets the
outer increment fails first, so we never need to negate MIN. -/
def firstFailure (q : Int) : Int := i64max - max q 0

private theorem advance (s : Schema) (q b n : Int) (fq : i64 q = true) (fb : i64 b = true)
    (lo : 0 ≤ n) (hi : n < i64max) :
    execute {s with fields := [("n",.int)]} 16 (receiver "n" n) [bindAt (adjusted 0)]
      (choiceOf (pureArms q b)) =
    ((if n+1+q < b then [1,n+1,n+1] else [1,n+1]).map (row "n"),decide (firstFailure q ≤ n)) := by
  have fit (a : Int) (l : 0 ≤ a) (h : a ≤ i64max) :
      checked a = some (.scalar (.int a)) := by
    unfold i64max at h
    simp [checked,i64]
    omega
  let env := ("x",Value.scalar (.int (n+1))) :: receiver "n" n
  let layout := {s with fields := [("n",.int)]}
  have init : value layout true 16 (receiver "n" n) none (adjusted 0) =
      some (.scalar (.int (n+1))) := by
    change (do
      let .scalar x ← checked (n+1) | none
      applyBinary .add x (.int 0) : Option Value) = _
    rw [fit (n+1) (by omega) (by omega)]
    change checked (n+1+0) = _
    rw [Int.add_zero,fit (n+1) (by omega) (by omega)]
  have cond : value layout true 14 env (some .bool) (blockGuard q b) =
      if firstFailure q ≤ n then none else some (.scalar (.bool (decide (n+1+q < b)))) := by
    let inner := value layout true 13 env none (blockAt ⟨154,181⟩ ([bindX q],Witness.ref "x" 179))
    change (do
      let .scalar x ← inner | none
      let .scalar y ← checked b | none
      applyBinary .lt x y : Option Value) = _
    have shadow : inner = checked (n+1+q) := by
      have lit : value layout true 12 env none (sum q) = checked (n+1+q) := by
        change (do
          let .scalar y ← checked q | none
          applyBinary .add (.int (n+1)) y : Option Value) = _
        rw [show checked q = some (.scalar (.int q)) by simp [checked,fq]]
        rfl
      unfold inner blockAt bindX
      rw [value]
      simp only [pureBlock,List.foldlM_cons,List.foldlM_nil,bindLocal,Option.mapM_none,
        Option.bind_eq_bind,Option.bind_some,pure,lit]
      cases checked (n+1+q) <;> rfl
    rw [shadow,show checked b = some (.scalar (.int b)) by simp [checked,fb]]
    have ok : i64 (n+1+q) = true ↔ ¬ firstFailure q ≤ n := by
      simp [i64,firstFailure,i64max] at fq hi ⊢
      omega
    unfold checked
    split <;> rename_i h
    · rw [ite_eq_right (ok.mp h)]
      rfl
    · have bad : firstFailure q ≤ n := Int.not_lt.mp (fun lt => h (ok.mpr (Int.not_le.mpr lt)))
      rw [ite_eq_left bad]
      rfl
  change execute layout 16 (receiver "n" n) [bindAt (adjusted 0)] (choiceOf (pureArms q b)) = _
  unfold execute bindAt
  rw [statements]
  simp only [bindLocal,Option.mapM_none,Option.bind_eq_bind,Option.bind_some,pure,init]
  change action layout true 16 env (choiceOf (pureArms q b)) = _
  change combine ([row "n" 1],false) (combine
    (match value layout true 14 env (some .bool) (blockGuard q b) with
      | some (.scalar (.bool true)) => ([row "n" (n+1)],false)
      | some (.scalar (.bool false)) => ([],false)
      | _ => ([],true)) ([row "n" (n+1)],false)) = _
  rw [cond]
  by_cases bad : firstFailure q ≤ n
  · have off : ¬ n+1+q < b := by
      simp [i64,firstFailure,i64max] at fb bad hi
      omega
    rw [ite_eq_left bad,ite_eq_right off,decide_eq_true bad]
    rfl
  · rw [ite_eq_right bad,decide_eq_false bad]
    by_cases lt : n+1+q < b
    · rw [ite_eq_left lt,decide_eq_true lt]; rfl
    · rw [ite_eq_right lt,decide_eq_false lt]; rfl

open _root_.Surface in
private theorem fit_lit {s d env want k sp t}
    (run : expr s true d env false want (.mk (.int k) sp) = some t) : i64 k = true := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expr] at run
    change (do guard (i64 k); return ⟨.int,leaf⟩ : Option Typed) = some t at run
    cases hq : i64 k
    · rw [hq] at run
      contradiction
    · rfl

section Offset


variable {d : BlockAt.Outer} {o : Nat} {h : BlockAt.Surround} {m : BlockAt.MethodSites}
  {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites} {limit q b : Int} {src : Source} {t : TFull}
  (v : Valid (r.atThreshold limit d o h m u z p 0 q b) "demo" src)

include v

open _root_.Surface BlockAt in
/-- Both guard literals passed the independent reader, even when the
comparison never succeeds. -/
theorem guard_fits : i64 q = true ∧ i64 b = true := by
  have run : read (Witness.withMethods (m.threshold limit o h u [p.binding 0] (anyAt z (r.arms p q b)))) "demo" = some src :=
    (d.read_eq _).symm.trans v.1
  unfold Witness.withMethods read at run
  simp only [List.filterMap_cons,List.filterMap_nil,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,_,s,_,_,_,_,_,_,parts,rfl⟩ := run
  obtain ⟨_,impl,_⟩ := sized_member parts (.impl (m.threshold limit o h u [p.binding 0] (anyAt z (r.arms p q b))))
    (.tail _ (.tail _ (.head _)))
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at impl
  obtain ⟨_,_,_,methods,rfl⟩ := impl
  obtain ⟨_,step,_⟩ := sized_member methods (m.header u [p.binding 0] (anyAt z (r.arms p q b))).2
    (.tail _ (.head _))
  simp only [functionSize,MethodSites.header,Witness.step,Witness.receiver,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,rfl,_,_,t,loop,_,_,rfl⟩ := step
  simp only [block,ActionSites.binding,bindSite,List.forIn_cons,List.forIn_nil,
    Option.mapM_none,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at loop
  obtain ⟨_,_,_,arms,rfl⟩ := loop
  unfold anyAt Returns.arms at arms
  rw [expr] at arms
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at arms
  obtain ⟨_,_,sizes,branches,rfl⟩ := arms
  obtain ⟨_,mid,_⟩ := sized_member branches _ (.tail _ (.head _))
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at mid
  obtain ⟨_,inner,_,_,rfl⟩ := mid
  unfold blockAt at inner
  rw [expr] at inner
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at inner
  obtain ⟨_,check,rfl⟩ := inner
  simp only [block,List.forIn_cons,List.forIn_nil,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at check
  obtain ⟨_,⟨_,⟨_,_,_,test,_,_,rfl⟩,_⟩,_⟩ := check
  unfold GuardSites.condition at test
  rw [expr] at test
  simp only [show (_root_.Surface.BinaryOp.lt == _root_.Surface.BinaryOp.eq) = false from rfl,
    Bool.false_and,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff,
    pure,Option.some.injEq] at test
  obtain ⟨_,left,_,right,_⟩ := test
  refine ⟨?_,fit_lit right⟩
  unfold blockAt at left
  rw [expr] at left
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at left
  obtain ⟨_,body,rfl⟩ := left
  simp only [block,GuardSites.bindX,List.forIn_cons,List.forIn_nil,Option.mapM_none,
    Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at body
  obtain ⟨_,⟨_,⟨_,_,_,rfl,_,sum,_,_,rfl⟩,_⟩,_⟩ := body
  unfold GuardSites.sum at sum
  obtain ⟨_,_,_,_,_,arg,_⟩ := sum_input (.inl rfl) sum
  exact fit_lit arg

theorem failure_window : 0 ≤ firstFailure q ∧ firstFailure q ≤ i64max := by
  have fit := (guard_fits v).1
  simp [i64,firstFailure,i64max] at fit ⊢
  omega

/-- A disabled middle branch and a failed one have the same surviving
rows. The comparison controls duplication, the offset controls failure. -/
theorem offset_rows (n : Int) (lo : 0 ≤ n) (hi : n < i64max) :
    successors src (row "n" n) =
      ((if n+1+q < b then [1,n+1,n+1] else [1,n+1]).map (row "n"),decide (firstFailure q ≤ n)) := by
  rw [raw_threshold v]
  exact advance _ q b n (guard_fits v).1 (guard_fits v).2 lo hi

theorem offset_end : successors src (row "n" i64max) = ([].map (row "n"),true) := by
  rw [raw_threshold v]
  rfl

theorem offset_expansion (n : Int) (lo : 0 ≤ n) (hi : n ≤ i64max) :
    expansion (successors src (row "n" n)) = none ↔ firstFailure q ≤ n := by
  rcases (Int.lt_or_eq_of_le hi).symm with rfl | lt
  · rw [offset_end v]
    exact iff_of_true rfl (failure_window v).2
  · rw [offset_rows v n lo lt]
    simp [expansion]

omit v in
private theorem candidates {q b : Int} {α : Type} (f : Int → α) (n : Int) (s : α) :
    s ∈ (if n+1+q < b then [1,n+1,n+1] else [1,n+1]).map f ↔ s = f 1 ∨ s = f (n+1) := by
  split <;> simp

theorem offset_source (s : Record) :
    sourceReach src s ↔ ∃ n, 0 ≤ n ∧ n ≤ firstFailure q ∧ s = row "n" n := by
  obtain ⟨reset,_,_,preds⟩ := BlockAt.MethodSites.threshold_fixed v
  apply interval_reach (I := admitted src (initial src))
    (N := fun r => admitted src (successors src r)) (row "n") (firstFailure q) (failure_window v).1
  · intro x
    rw [reset]
    simp only [admitted,show expansion ([row "n" 0],false) = some [row "n" 0] from rfl,
      Option.some.injEq,exists_eq_left',List.mem_singleton]
    exact ⟨And.left,by rintro rfl; exact ⟨rfl,(preds 0).1⟩⟩
  · intro n lo hi y
    have top := (failure_window v).2
    rcases (Int.lt_or_eq_of_le hi).symm with rfl | lt
    · rw [admitted,(offset_expansion v _ lo top).mpr (by omega)]
      simp
    · rw [offset_rows v n lo (by omega),decide_eq_false (Int.not_le.mpr lt),and_iff_right lt]
      simp only [admitted,expansion,Bool.false_eq_true,ite_false,Option.some.injEq,
        exists_eq_left',candidates]
      refine ⟨And.left,fun edge => ⟨edge,?_⟩⟩
      rcases edge with rfl | rfl
      · exact (preds 1).1
      · exact (preds (n+1)).1

variable (a : ThresholdAgreement limit d o h m u z p.binder p.stmt p.totals (p.init 0)
    (r.arms p q b) (r.writes p) src t)

include a

theorem offset_typed (s : Val) :
    typedReach t.model.M s ↔ ∃ n, 0 ≤ n ∧ n ≤ i64max ∧ s = .int n := by
  obtain ⟨next,model⟩ := a.exactModel
  apply interval_reach (I := t.model.M.InitC) (N := t.model.M.NextC) Val.int i64max (by decide)
  · intro x
    rw [model]
    change (x ∈ [Val.int 0] ∧ _) ↔ _
    rw [List.mem_singleton]
    exact ⟨And.left,by rintro rfl; exact ⟨rfl,rfl⟩⟩
  · intro n lo hi y
    unfold Pipeline.Model.NextC Pipeline.Model.Next
    rcases (Int.lt_or_eq_of_le hi).symm with rfl | lt
    · have last := a.outcome (offset_end v)
      unfold targetEnv at last
      simp [last]
    · have raw := a.outcome (offset_rows v n lo lt)
      unfold targetEnv at raw
      rw [raw,and_iff_right lt]
      change (y ∈ _ ∧ _) ↔ _
      rw [candidates]
      refine ⟨And.left,fun edge => ⟨edge,?_⟩⟩
      rw [model]
      rcases edge with rfl | rfl <;> rfl

/-- Candidate membership can reach MAX even through failed expansions.
No representable strict bound holds at that state. -/
theorem offset_top : typedReach t.model.M (.int i64max) ∧ ¬ t.model.M.Holds (.int i64max) := by
  refine ⟨(offset_typed v a _).mpr ⟨i64max,by decide,by decide,rfl⟩,?_⟩
  intro holds
  have fit := BlockAt.MethodSites.threshold_fits v
  have le : limit ≤ i64max := by simp [i64] at fit; exact fit.2
  obtain ⟨next,model⟩ := a.exactModel
  rw [model] at holds
  have hit := holds (BlockAt.MethodSites.thresholdTerm limit).e (.head _)
  have eval := BlockAt.MethodSites.threshold_eval fit next i64max
  unfold targetEnv at eval
  rw [eval,decide_eq_false (Int.not_lt.mpr le)] at hit
  contradiction

omit a in
theorem offset_invariant :
    (∀ s, sourceReach src s → predicate src.layout src.invariant s = some true) ↔
      firstFailure q < limit := by
  obtain ⟨_,_,_,preds⟩ := BlockAt.MethodSites.threshold_fixed v
  constructor
  · intro holds
    have last := holds _ ((offset_source v _).mpr ⟨_,(failure_window v).1,Int.le_refl _,rfl⟩)
    rw [(preds _).2] at last
    simpa using last
  · intro bound s path
    obtain ⟨n,_,hi,rfl⟩ := (offset_source v s).mp path
    rw [(preds n).2,decide_eq_true (by omega)]

omit a in
/-- Independent validity supplies acceptance. Both policies reach the
first failed origin, even when every admitted row passes the predicate. -/
theorem offset_global :
    ∃ t, ThresholdAgreement limit d o h m u z p.binder p.stmt p.totals (p.init 0)
        (r.arms p q b) (r.writes p) src t ∧
      sourceReach src (row "n" (firstFailure q)) ∧ typedReach t.model.M (.int (firstFailure q)) ∧
      expansion (successors src (row "n" (firstFailure q))) = none ∧
      ¬ SourceSafe src ∧ ¬ Pipeline.SafeC t.model.M := by
  obtain ⟨t,agree⟩ := accepted_threshold v
  obtain ⟨lo,hi⟩ := failure_window v
  have path := (offset_source v _).mpr ⟨_,lo,Int.le_refl _,rfl⟩
  have fail := (offset_expansion v _ lo hi).mpr (Int.le_refl _)
  have bad : ¬ SourceSafe src := by
    intro safe
    obtain ⟨_,done,_⟩ := (safe _ path).2
    rw [fail] at done
    contradiction
  exact ⟨t,agree,path,(offset_typed v agree _).mpr ⟨_,lo,hi,rfl⟩,fail,bad,
    fun safe => bad (agree.safety.mpr safe)⟩

end Offset

variable {d : BlockAt.Outer} {o : Nat} {h : BlockAt.Surround} {m : BlockAt.MethodSites}
  {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites} {limit : Int} {src : Source} {t : TFull}
  (v : Valid (r.atThreshold limit d o h m u z p 0 1 4) "demo" src)

include v

/-- The restored x is n+1. Failure of the inner n+1+1 preserves the
outer arm results, in order. -/
theorem cross_rows (n : Int) (lo : 0 ≤ n) (hi : n ≤ i64max - 1) :
    successors src (row "n" n) =
      ((if n+1+1 < 4 then [1,n+1,n+1] else [1,n+1]).map (row "n"),decide (n = i64max-1)) := by
  have rowEq := offset_rows v n lo (by omega)
  have flag : firstFailure 1 ≤ n ↔ n = i64max-1 := by
    change i64max-1 ≤ n ↔ _
    omega
  simpa only [flag] using rowEq

theorem cross_source (s : Record) :
    sourceReach src s ↔ ∃ n, 0 ≤ n ∧ n ≤ i64max-1 ∧ s = row "n" n := by
  exact offset_source v s

variable (a : ThresholdAgreement limit d o h m u z p.binder p.stmt p.totals (p.init 0)
    (r.arms p 1 4) (r.writes p) src t)

include a

theorem cross_typed (s : Val) :
    typedReach t.model.M s ↔ ∃ n, 0 ≤ n ∧ n ≤ i64max ∧ s = .int n := by
  exact offset_typed v a s

omit a in
/-- At the largest bound every admitted source state satisfies the
invariant. The reachable error still rules out safety. -/
theorem cross_invariant :
    (∀ s, sourceReach src s → predicate src.layout src.invariant s = some true) ↔
      limit = i64max := by
  rw [offset_invariant v]
  change i64max-1 < limit ↔ _
  have fit := BlockAt.MethodSites.threshold_fits v
  simp [i64] at fit
  unfold i64max
  omega

/-- The raw outcomes agree even at the last admitted origin. Both models
reach the error, but only typed candidate membership reaches MAX. -/
theorem cross_failure :
    sourceReach src (row "n" (i64max-1)) ∧ typedReach t.model.M (.int (i64max-1)) ∧
    successors src (row "n" (i64max-1)) = ([1,i64max].map (row "n"),true) ∧
    expansion (successors src (row "n" (i64max-1))) = none ∧
    after t.model.M.cfg (i64max-1) t.model.M.next =
      some [([.int 1],false),([],true),([.int i64max],false)] ∧
    t.model.M.evA (targetEnv (i64max-1)) t.model.M.next = ([.int 1,.int i64max],true) ∧
    ¬ sourceReach src (row "n" i64max) ∧ typedReach t.model.M (.int i64max) ∧
    ¬ t.model.M.Holds (.int i64max) ∧ ¬ SourceSafe src ∧ ¬ Pipeline.SafeC t.model.M := by
  have srcEnd := (cross_source v _).mpr ⟨i64max-1,by decide,by decide,rfl⟩
  have tgtEnd := (cross_typed v a _).mpr ⟨i64max-1,by decide,by decide,rfl⟩
  have raw : successors src (row "n" (i64max-1)) = ([1,i64max].map (row "n"),true) :=
    cross_rows v _ (by decide) (by decide)
  have fail : expansion (successors src (row "n" (i64max-1))) = none := by rw [raw]; rfl
  have out := a.outcome raw
  refine ⟨srcEnd,tgtEnd,raw,fail,a.ordered.snapshot ?_,out,?_,
    (offset_top v a).1,(offset_top v a).2,?_,?_⟩
  · obtain ⟨_,f,_,_,_,_⟩ := BlockAt.MethodSites.selection_threshold v
    rw [events]
    generalize src.layout = s at f ⊢
    obtain ⟨_,_,fs⟩ := s
    change fs = _ at f
    subst fs
    exact .cons ⟨[1],rfl,rfl,rfl⟩ (.cons ⟨[],rfl,rfl,rfl⟩ (.cons ⟨[i64max],rfl,rfl,rfl⟩ .nil))
  · intro path
    obtain ⟨n,_,hi,eq⟩ := (cross_source v _).mp path
    simp [row] at eq
    omega
  · intro safe
    obtain ⟨_,done,_⟩ := (safe _ srcEnd).2
    rw [fail] at done
    contradiction
  · intro safe
    have clean := (safe.2 _ tgtEnd).1
    unfold targetEnv at out
    rw [out] at clean
    contradiction

omit a in
/-- No threshold repairs the checked addition. The two-edge replay
continues to test just the named invariant at 2. -/
theorem cross_global :
    ∃ t, ThresholdAgreement limit d o h m u z p.binder p.stmt p.totals (p.init 0)
        (r.arms p 1 4) (r.writes p) src t ∧
      ThresholdPath limit src t 2 ∧
      (Pipeline.Witness.replayNamedInvC t.model.M [.int 2,.int 1,.int 0] 0 = true ↔ limit ≤ 2) ∧
      ¬ SourceSafe src ∧ ¬ Pipeline.SafeC t.model.M := by
  obtain ⟨t,agreement,path,_⟩ := cross_threshold v
  obtain ⟨_,_,_,_,_,_,_,_,_,bad⟩ := cross_failure v agreement
  refine ⟨t,agreement,path,?_,bad⟩
  rw [path.named]
  simp

end Returns
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
