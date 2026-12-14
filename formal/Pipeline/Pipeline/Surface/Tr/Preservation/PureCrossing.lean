import Pipeline.Surface.Tr.Preservation.PureThreshold

/-! # Experimental #249, exact reachability for the advancing pure block

The last sibling advances by one even when the middle guard is disabled.
At MAX - 1 the guard errors. Admission requires a complete expansion,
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

private theorem advance (s : Schema) (n : Int) (lo : 0 ≤ n) (hi : n < i64max - 1) :
    execute {s with fields := [("n",.int)]} 16 (receiver "n" n) [bindAt (adjusted 0)]
      (choiceOf (pureArms 1 4)) =
    ((if n+1+1 < 4 then [1,n+1,n+1] else [1,n+1]).map (row "n"),false) := by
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
  have cond : value layout true 14 env (some .bool) (blockGuard 1 4) =
      some (.scalar (.bool (decide (n+1+1 < 4)))) := by
    let inner := value layout true 13 env none (blockAt ⟨154,181⟩ ([bindX 1],Witness.ref "x" 179))
    change (do
      let .scalar x ← inner | none
      applyBinary .lt x (.int 4) : Option Value) = _
    have shadow : inner = some (.scalar (.int (n+1+1))) := by
      have lit : value layout true 12 env none (sum 1) = some (.scalar (.int (n+1+1))) :=
        fit _ (by omega) (by omega)
      unfold inner blockAt bindX
      rw [value]
      simp only [pureBlock,List.foldlM_cons,List.foldlM_nil,bindLocal,Option.mapM_none,
        Option.bind_eq_bind,Option.bind_some,pure,lit]
      rfl
    rw [shadow]
    rfl
  change execute layout 16 (receiver "n" n) [bindAt (adjusted 0)] (choiceOf (pureArms 1 4)) = _
  unfold execute bindAt
  rw [statements]
  simp only [bindLocal,Option.mapM_none,Option.bind_eq_bind,Option.bind_some,pure,init]
  change action layout true 16 env (choiceOf (pureArms 1 4)) = _
  change combine ([row "n" 1],false) (combine
    (match value layout true 14 env (some .bool) (blockGuard 1 4) with
      | some (.scalar (.bool true)) => ([row "n" (n+1)],false)
      | some (.scalar (.bool false)) => ([],false)
      | _ => ([],true)) ([row "n" (n+1)],false)) = _
  rw [cond]
  by_cases lt : n+1+1 < 4
  · rw [ite_eq_left lt,decide_eq_true lt]; rfl
  · rw [ite_eq_right lt,decide_eq_false lt]; rfl

variable {d : BlockAt.Outer} {o : Nat} {h : BlockAt.Surround} {m : BlockAt.MethodSites}
  {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites} {limit : Int} {src : Source} {t : TFull}
  (v : Valid (r.atThreshold limit d o h m u z p 0 1 4) "demo" src)

include v

/-- The restored x is n+1. Failure of the inner n+1+1 preserves the
outer arm results, in order. -/
theorem cross_rows (n : Int) (lo : 0 ≤ n) (hi : n ≤ i64max - 1) :
    successors src (row "n" n) =
      ((if n+1+1 < 4 then [1,n+1,n+1] else [1,n+1]).map (row "n"),decide (n = i64max-1)) := by
  rw [raw_threshold v]
  rcases (Int.lt_or_eq_of_le hi).symm with rfl | lt
  · rfl
  · rw [decide_eq_false (Int.ne_of_lt lt)]
    exact advance _ n lo lt

omit v in
private theorem candidates {α : Type} (f : Int → α) (n : Int) (s : α) :
    s ∈ (if n+1+1 < 4 then [1,n+1,n+1] else [1,n+1]).map f ↔ s = f 1 ∨ s = f (n+1) := by
  split <;> simp

theorem cross_source (s : Record) :
    sourceReach src s ↔ ∃ n, 0 ≤ n ∧ n ≤ i64max-1 ∧ s = row "n" n := by
  obtain ⟨reset,_,_,preds⟩ := BlockAt.MethodSites.threshold_fixed v
  apply interval_reach (I := admitted src (initial src))
    (N := fun r => admitted src (successors src r)) (row "n") (i64max-1) (by decide)
  · intro x
    rw [reset]
    simp only [admitted,show expansion ([row "n" 0],false) = some [row "n" 0] from rfl,
      Option.some.injEq,exists_eq_left',List.mem_singleton]
    exact ⟨And.left,by rintro rfl; exact ⟨rfl,(preds 0).1⟩⟩
  · intro n lo hi y
    rw [cross_rows v n lo hi]
    rcases (Int.lt_or_eq_of_le hi).symm with rfl | lt
    · simp [admitted,expansion]
    · rw [decide_eq_false (Int.ne_of_lt lt),and_iff_right lt]
      simp only [admitted,expansion,Bool.false_eq_true,ite_false,Option.some.injEq,
        exists_eq_left',candidates]
      refine ⟨And.left,fun edge => ⟨edge,?_⟩⟩
      rcases edge with rfl | rfl
      · exact (preds 1).1
      · exact (preds (n+1)).1

variable (a : ThresholdAgreement limit d o h m u z p.binder p.stmt p.totals (p.init 0)
    (r.arms p 1 4) (r.writes p) src t)

include a

theorem cross_typed (s : Val) :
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
    · have endAt : successors src (row "n" i64max) = ([].map (row "n"),true) := by
        rw [raw_threshold v]
        rfl
      have last := a.outcome endAt
      unfold targetEnv at last
      simp [last]
    · have raw := a.outcome (cross_rows v n lo (by omega))
      unfold targetEnv at raw
      rw [raw,and_iff_right lt]
      change (y ∈ _ ∧ _) ↔ _
      rw [candidates]
      refine ⟨And.left,fun edge => ⟨edge,?_⟩⟩
      rw [model]
      rcases edge with rfl | rfl <;> rfl

omit a in
/-- At the largest bound every admitted source state satisfies the
invariant. The reachable error still rules out safety. -/
theorem cross_invariant :
    (∀ s, sourceReach src s → predicate src.layout src.invariant s = some true) ↔
      limit = i64max := by
  obtain ⟨_,_,_,preds⟩ := BlockAt.MethodSites.threshold_fixed v
  constructor
  · intro holds
    have last := holds _ ((cross_source v _).mpr ⟨i64max-1,by decide,by decide,rfl⟩)
    rw [(preds _).2] at last
    have lt : i64max-1 < limit := by simpa using last
    have fit := BlockAt.MethodSites.threshold_fits v
    simp [i64] at fit
    unfold i64max at *
    omega
  · rintro rfl s path
    obtain ⟨n,_,hi,rfl⟩ := (cross_source v s).mp path
    rw [(preds n).2,decide_eq_true (by omega)]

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
    (cross_typed v a _).mpr ⟨i64max,by decide,by decide,rfl⟩,?_,?_,?_⟩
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
  · intro holds
    have fit := BlockAt.MethodSites.threshold_fits v
    have le : limit ≤ i64max := by simp [i64] at fit; exact fit.2
    obtain ⟨next,model⟩ := a.exactModel
    rw [model] at holds
    have hit := holds (BlockAt.MethodSites.thresholdTerm limit).e (.head _)
    have eval := BlockAt.MethodSites.threshold_eval fit next i64max
    unfold targetEnv at eval
    rw [eval,decide_eq_false (Int.not_lt.mpr le)] at hit
    contradiction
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
