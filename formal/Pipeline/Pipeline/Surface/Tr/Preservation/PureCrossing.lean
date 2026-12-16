import Pipeline.Surface.Tr.Preservation.PureThreshold

/-! # Experimental #249, checked strides in the scalar pure block

The last sibling returns (n+1)+c even when the guard is disabled. A
nonzero stride cannot keep advancing inside Int64 indefinitely. Source
admission needs complete expansion. NextC tests surviving candidates
and LocalC checks the error.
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

/-- A relation containing zero cannot close under a nonzero fixed
stride with every destination inside a bounded interval. -/
theorem bounded_stride {R : Int → Prop} {lo hi step : Int}
    (start : R 0) (advance : ∀ n, R n → R (n + step) ∧ lo ≤ n + step ∧ n + step ≤ hi) :
    step = 0 := by
  have far (k : Nat) : ∃ n, R n ∧ (0 < step → (k : Int) ≤ n) ∧ (step < 0 → n ≤ -(k : Int)) := by
    induction k with
    | zero => exact ⟨0,start,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨n,reach,pos,neg⟩ := ih
      exact ⟨_,(advance n reach).1,by omega,by omega⟩
  obtain ⟨n,reach,pos,neg⟩ := far (lo.natAbs + hi.natAbs)
  obtain ⟨_,lower,upper⟩ := advance n reach
  omega

namespace Returns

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

section Adjustment

variable {d : BlockAt.Outer} {o : Nat} {h : BlockAt.Surround} {m : BlockAt.MethodSites}
  {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites} {limit c q b : Int} {src : Source} {t : TFull}
  (v : Valid (r.atThreshold limit d o h m u z p c q b) d.selection.key src)

open _root_.Surface BlockAt in
/-- Invert the independent step check before the new local is in scope.
Keep the tail inference separate, since the choice sees the pushed binding. -/
theorem inferred {e tail : SExpr} {x stmt}
    (valid : Valid (d.graph (m.threshold limit o h u [bindSite x stmt e] tail)) d.selection.key src) :
    ∃ s val env out, expr s true 16 [("self",.state)] false none e = some val ∧
      expr s true 16 env true (some .state) tail = some out := by
  have run : read (Witness.withMethods (m.threshold limit o h u [bindSite x stmt e] tail)) "demo" = some src :=
    (d.read_eq _).symm.trans valid.1
  unfold Witness.withMethods read at run
  simp only [List.filterMap_cons,List.filterMap_nil,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,_,s,_,_,_,_,_,_,parts,rfl⟩ := run
  obtain ⟨_,impl,_⟩ := sized_member parts (.impl (m.threshold limit o h u [bindSite x stmt e] tail))
    (.tail _ (.tail _ (.head _)))
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at impl
  obtain ⟨_,_,_,methods,rfl⟩ := impl
  obtain ⟨_,step,_⟩ := sized_member methods (m.header u [bindSite x stmt e] tail).2
    (.tail _ (.head _))
  simp only [functionSize,MethodSites.header,Witness.step,Witness.receiver,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,rfl,_,_,t,loop,_,_,rfl⟩ := step
  simp only [block,bindSite,List.forIn_cons,List.forIn_nil,
    Option.mapM_none,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at loop
  obtain ⟨_,⟨_,⟨_,_,_,rfl,_,init,_,_,rfl⟩,_⟩,_,arms,rfl⟩ := loop
  exact ⟨s,_,_,_,init,arms⟩

include v

open _root_.Surface BlockAt in
/-- The initializer and guard literals passed the independent reader, even when the
comparison never succeeds. -/
theorem adjusted_fits : i64 c = true ∧ i64 q = true ∧ i64 b = true := by
  obtain ⟨s,_,_,_,init,arms⟩ := inferred (d := d) (m := m) (o := o) (h := h)
    (limit := limit) (u := u) (x := p.binder) (stmt := p.stmt) (e := p.init c)
    (tail := anyAt z (r.arms p q b)) v
  unfold ActionSites.init at init
  obtain ⟨_,_,_,_,_,addend,_⟩ := sum_input (.inl rfl) init
  refine ⟨fit_lit addend,?_⟩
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

omit v in
/-- Keep both initializer checks. Even a zero net stride cannot recover
from overflow of n+1. Only a guard error preserves sibling results. -/
theorem execute_adjusted (s : Schema) (n : Int)
    (fc : i64 c = true) (fq : i64 q = true) (fb : i64 b = true) :
    execute {s with fields := [("n",.int)]} 16 (receiver "n" n) [bindAt (adjusted c)]
      (choiceOf (pureArms q b)) =
      if i64 (n+1) && i64 (n+1+c) then
        if i64 (n+1+c+q) then
          ((if n+1+c+q < b then [1,n+1+c,n+1+c] else [1,n+1+c]).map (row "n"),false)
        else ([1,n+1+c].map (row "n"),true)
      else ([],true) := by
  let layout := {s with fields := [("n",.int)]}
  have init : value layout true 16 (receiver "n" n) none (adjusted c) =
      if i64 (n+1) then checked (n+1+c) else none := by
    change (do
      let .scalar x ← checked (n+1) | none
      let .scalar y ← checked c | none
      applyBinary .add x y : Option Value) = _
    rw [show checked c = some (.scalar (.int c)) by simp [checked,fc]]
    unfold checked
    cases i64 (n+1) <;> rfl
  change execute layout 16 (receiver "n" n) [bindAt (adjusted c)] (choiceOf (pureArms q b)) = _
  unfold execute bindAt
  rw [statements]
  simp only [bindLocal,Option.mapM_none,Option.bind_eq_bind,Option.bind_some,pure,init]
  cases h : i64 (n+1)
  · rfl
  simp only [ite_true,checked,Bool.true_and]
  cases hc : i64 (n+1+c)
  · rfl
  let env := ("x",Value.scalar (.int (n+1+c))) :: receiver "n" n
  have cond : value layout true 14 env (some .bool) (blockGuard q b) =
      if i64 (n+1+c+q) then some (.scalar (.bool (decide (n+1+c+q < b)))) else none := by
    let inner := value layout true 13 env none (blockAt ⟨154,181⟩ ([bindX q],Witness.ref "x" 179))
    change (do
      let .scalar x ← inner | none
      let .scalar y ← checked b | none
      applyBinary .lt x y : Option Value) = _
    have shadow : inner = checked (n+1+c+q) := by
      have lit : value layout true 12 env none (sum q) = checked (n+1+c+q) := by
        change (do
          let .scalar y ← checked q | none
          applyBinary .add (.int (n+1+c)) y : Option Value) = _
        rw [show checked q = some (.scalar (.int q)) by simp [checked,fq]]
        rfl
      unfold inner blockAt bindX
      rw [value]
      simp only [pureBlock,List.foldlM_cons,List.foldlM_nil,bindLocal,Option.mapM_none,
        Option.bind_eq_bind,Option.bind_some,pure,lit]
      cases checked (n+1+c+q) <;> rfl
    rw [shadow,show checked b = some (.scalar (.int b)) by simp [checked,fb]]
    unfold checked
    cases i64 (n+1+c+q) <;> rfl
  simp only [ite_true]
  change action layout true 16 env (choiceOf (pureArms q b)) = _
  change combine ([row "n" 1],false) (combine
    (match value layout true 14 env (some .bool) (blockGuard q b) with
      | some (.scalar (.bool true)) => ([row "n" (n+1+c)],false)
      | some (.scalar (.bool false)) => ([],false)
      | _ => ([],true)) ([row "n" (n+1+c)],false)) = _
  rw [cond]
  cases i64 (n+1+c+q)
  · rfl
  by_cases lt : n+1+c+q < b
  · rw [ite_eq_left lt,decide_eq_true lt]; rfl
  · rw [ite_eq_right lt,decide_eq_false lt]; rfl

theorem adjusted_rows (n : Int) :
    successors src (row "n" n) =
      if i64 (n+1) && i64 (n+1+c) then
        if i64 (n+1+c+q) then
          ((if n+1+c+q < b then [1,n+1+c,n+1+c] else [1,n+1+c]).map (row "n"),false)
        else ([1,n+1+c].map (row "n"),true)
      else ([],true) := by
  obtain ⟨fc,fq,fb⟩ := adjusted_fits v
  rw [raw_threshold v]
  exact execute_adjusted src.layout n fc fq fb

/-- Reachability uses a complete expansion. The comparison can remove
a duplicate but cannot change this check or the two possible destinations. -/
theorem adjusted_complete (n : Int) :
    expansion (successors src (row "n" n)) ≠ none ↔
      i64 (n+1) = true ∧ i64 (n+1+c) = true ∧ i64 (n+1+c+q) = true := by
  rw [adjusted_rows v]
  cases i64 (n+1) <;> cases i64 (n+1+c) <;> cases i64 (n+1+c+q) <;> simp [expansion]

theorem adjusted_edge (n : Int) (s : Record) :
    admitted src (successors src (row "n" n)) s ↔
      expansion (successors src (row "n" n)) ≠ none ∧ (s = row "n" 1 ∨ s = row "n" (n+1+c)) := by
  obtain ⟨_,_,_,preds⟩ := BlockAt.MethodSites.threshold_fixed v
  have mem : (∃ rows, expansion (successors src (row "n" n)) = some rows ∧ s ∈ rows) ↔
      expansion (successors src (row "n" n)) ≠ none ∧ (s = row "n" 1 ∨ s = row "n" (n+1+c)) := by
    rw [adjusted_rows v]
    split
    · split
      · split <;> simp [expansion]
      · simp [expansion]
    · simp [expansion]
  rw [admitted,mem]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rcases h.2 with rfl | rfl
  · exact (preds 1).1
  · exact (preds (n+1+c)).1

private theorem adjusted_start : sourceReach src (row "n" 0) := by
  obtain ⟨reset,_,_,preds⟩ := BlockAt.MethodSites.threshold_fixed v
  apply Reachable.init
  rw [reset]
  exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩

/-- If every reachable expansion succeeds, the last arm always supplies
a bounded next value. Both positive and negative strides contradict this. -/
theorem adjusted_stationary
    (clean : ∀ n, sourceReach src (row "n" n) → expansion (successors src (row "n" n)) ≠ none) :
    c = -1 := by
  have zero : 1 + c = 0 := by
    apply bounded_stride (lo := SpockIR.i64min) (hi := i64max)
      (R := fun n => sourceReach src (row "n" n)) (adjusted_start v)
    intro n path
    have done := clean n path
    have fit := ((adjusted_complete v n).mp done).2.1
    rw [← Int.add_assoc]
    exact ⟨.step path (.inl ((adjusted_edge v n _).mpr ⟨done,.inr rfl⟩)),by simpa [i64,SpockIR.i64min,i64max] using fit⟩
  omega

/-- The restored arm stutters, but the first arm still reaches 1.
Even q = MAX leaves reset clean and fails only at the second state. -/
theorem stationary_pair (eq : c = -1) (s : Record) :
    sourceReach src s ↔ s = row "n" 0 ∨ s = row "n" 1 := by
  subst c
  constructor
  · intro path
    induction path with
    | init h =>
      obtain ⟨reset,_,_,_⟩ := BlockAt.MethodSites.threshold_fixed v
      obtain ⟨⟨_,done,mem⟩,_⟩ := h
      rw [reset] at done
      cases done
      exact .inl (List.mem_singleton.mp mem)
    | step _ edge ih =>
      rcases edge with h | rfl
      · rcases ih with rfl | rfl
        · exact ((adjusted_edge v 0 _).mp h).2.symm
        · rcases ((adjusted_edge v 1 _).mp h).2 with rfl | rfl <;> exact .inr rfl
      · exact ih
  · rintro (rfl | rfl)
    · exact adjusted_start v
    · have done := (adjusted_complete v 0).mpr
        ⟨by decide,by decide,by simpa using (adjusted_fits v).2.1⟩
      exact .step (adjusted_start v) (.inl ((adjusted_edge v 0 _).mpr ⟨done,.inl rfl⟩))

theorem adjusted_clean :
    (∀ s, sourceReach src s → expansion (successors src s) ≠ none) ↔
      c = -1 ∧ q < i64max := by
  have fq := (adjusted_fits v).2.1
  constructor
  · intro clean
    have eq := adjusted_stationary v (fun _ => clean _)
    have one := (stationary_pair v eq _).mpr (.inr rfl)
    have fit := ((adjusted_complete v 1).mp (clean _ one)).2.2
    simp [i64] at fit
    exact ⟨eq,by unfold i64max; omega⟩
  · rintro ⟨eq,lt⟩ s path
    simp [i64] at fq
    unfold i64max at lt
    rcases (stationary_pair v eq s).mp path with rfl | rfl <;>
      rw [adjusted_complete v] <;> simp [i64] <;> omega

theorem adjusted_safe :
    SourceSafe src ↔ c = -1 ∧ q < i64max ∧ 1 < limit := by
  obtain ⟨_,_,_,preds⟩ := BlockAt.MethodSites.threshold_fixed v
  constructor
  · intro safe
    obtain ⟨eq,lt⟩ := (adjusted_clean v).mp (by
      intro s path
      obtain ⟨_,done,_⟩ := (safe s path).2
      rw [done]
      simp)
    have hit := (safe _ ((stationary_pair v eq _).mpr (.inr rfl))).1
    rw [(preds 1).2] at hit
    exact ⟨eq,lt,by simpa using hit⟩
  · rintro ⟨eq,lt,bound⟩ s path
    have done := (adjusted_clean v).mpr ⟨eq,lt⟩ s path
    have good (n : Int) (hi : n ≤ 1) (ok : expansion (successors src (row "n" n)) ≠ none) :
        predicate src.layout src.invariant (row "n" n) = some true ∧
        ∃ rows, expansion (successors src (row "n" n)) = some rows ∧ rows ≠ [] := by
      obtain ⟨⟨rows,complete,mem⟩,_⟩ := (adjusted_edge v n _).mpr ⟨ok,.inl rfl⟩
      exact ⟨by rw [(preds n).2,decide_eq_true (by omega)],rows,complete,List.ne_nil_of_mem mem⟩
    rcases (stationary_pair v eq s).mp path with rfl | rfl <;> exact good _ (by decide) done

variable (a : ThresholdAgreement limit d o h m u z p.binder p.stmt p.totals (p.init c)
    (r.arms p q b) (r.writes p) src t)

include a

/-- NextC keeps the two candidates on a guard failure, but there are
none on either initializer failure. LocalC separately tests the flag. -/
theorem adjusted_typed_edge (n : Int) (s : Val) :
    t.model.M.NextC (.int n) s ↔
      (i64 (n+1) = true ∧ i64 (n+1+c) = true) ∧ (s = .int 1 ∨ s = .int (n+1+c)) := by
  obtain ⟨next,model⟩ := a.exactModel
  have raw := adjusted_rows v n
  simp only [Bool.and_eq_true] at raw
  unfold Pipeline.Model.NextC Pipeline.Model.Next
  by_cases init : i64 (n+1) = true ∧ i64 (n+1+c) = true
  · rw [and_iff_right init]
    rw [ite_eq_left init] at raw
    have mem : s ∈ (t.model.M.evA (targetEnv n) t.model.M.next).1 ↔
        s = .int 1 ∨ s = .int (n+1+c) := by
      split at raw
      · rw [a.outcome raw]
        split <;> simp
      · rw [a.outcome raw]
        simp
    unfold targetEnv at mem
    rw [mem]
    refine ⟨And.left,fun edge => ⟨edge,?_⟩⟩
    rw [model]
    rcases edge with rfl | rfl <;> rfl
  · rw [ite_eq_right init] at raw
    have empty := a.outcome (ns := []) raw
    unfold targetEnv at empty
    simp [empty,init]

theorem stationary_typed (eq : c = -1) (s : Val) :
    typedReach t.model.M s ↔ s = .int 0 ∨ s = .int 1 := by
  subst c
  constructor
  · intro path
    induction path with
    | init h =>
      obtain ⟨next,model⟩ := a.exactModel
      rw [model] at h
      exact .inl (List.mem_singleton.mp h.1)
    | step _ edge ih =>
      rcases edge with h | rfl
      · rcases ih with rfl | rfl
        · exact ((adjusted_typed_edge v a 0 _).mp h).2.symm
        · rcases ((adjusted_typed_edge v a 1 _).mp h).2 with rfl | rfl <;> exact .inr rfl
      · exact ih
  · have zero : typedReach t.model.M (.int 0) := by
      obtain ⟨next,model⟩ := a.exactModel
      rw [model]
      exact .init ⟨.head _,rfl⟩
    rintro (rfl | rfl)
    · exact zero
    · exact .step zero (.inl ((adjusted_typed_edge v a 0 _).mpr ⟨by decide,.inl rfl⟩))

/-- The witness is reached by complete source steps. No hypothesis of
total expansion, or reflection of arbitrary typed paths, is needed. -/
theorem adjusted_failure :
    (∃ n, sourceReach src (row "n" n) ∧ typedReach t.model.M (.int n) ∧
      expansion (successors src (row "n" n)) = none ∧
      (t.model.M.evA (targetEnv n) t.model.M.next).2 = true) ↔ c ≠ -1 ∨ q = i64max := by
  have fq := (adjusted_fits v).2.1
  have hi : q ≤ i64max := by simp [i64] at fq; exact fq.2
  constructor
  · rintro ⟨n,path,_,failed,_⟩
    have bad : ¬ (c = -1 ∧ q < i64max) :=
      fun h => (adjusted_clean v).mpr h _ path failed
    omega
  · intro bad
    have witness : ∃ s, sourceReach src s ∧ expansion (successors src s) = none := by
      apply Classical.byContradiction
      intro no
      have clean := (adjusted_clean v).mp (fun s path fail => no ⟨s,path,fail⟩)
      omega
    obtain ⟨s,path,fail⟩ := witness
    obtain ⟨n,rfl,target⟩ := a.paths.forward s path
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,same⟩ := a.accepted
    obtain ⟨_,_,_,flag⟩ := same n
    refine ⟨n,path,target,fail,?_⟩
    rw [← flag]
    simpa [expansion] using fail

omit a in
theorem adjusted_global :
    ∃ t, ThresholdAgreement limit d o h m u z p.binder p.stmt p.totals (p.init c)
        (r.arms p q b) (r.writes p) src t ∧
      (SourceSafe src ↔ c = -1 ∧ q < i64max ∧ 1 < limit) ∧
      (Pipeline.SafeC t.model.M ↔ c = -1 ∧ q < i64max ∧ 1 < limit) := by
  obtain ⟨t,agree⟩ := accepted_threshold v
  exact ⟨t,agree,adjusted_safe v,agree.safety.symm.trans (adjusted_safe v)⟩

end Adjustment

/-- First origin where evaluation fails. For nonpositive offsets the
outer increment fails first, so we never need to negate MIN. -/
def firstFailure (q : Int) : Int := i64max - max q 0

section Offset

variable {d : BlockAt.Outer} {o : Nat} {h : BlockAt.Surround} {m : BlockAt.MethodSites}
  {u z : _root_.Surface.Span} {r : Returns} {p : ActionSites} {limit q b : Int} {src : Source} {t : TFull}
  (v : Valid (r.atThreshold limit d o h m u z p 0 q b) d.selection.key src)

include v

theorem guard_fits : i64 q = true ∧ i64 b = true :=
  (adjusted_fits v).2

theorem failure_window : 0 ≤ firstFailure q ∧ firstFailure q ≤ i64max := by
  have fit := (guard_fits v).1
  simp [i64,firstFailure,i64max] at fit ⊢
  omega

/-- A disabled middle branch and a failed one have the same surviving
rows. The comparison controls duplication, the offset controls failure. -/
theorem offset_rows (n : Int) (lo : 0 ≤ n) (hi : n < i64max) :
    successors src (row "n" n) =
      ((if n+1+q < b then [1,n+1,n+1] else [1,n+1]).map (row "n"),decide (firstFailure q ≤ n)) := by
  obtain ⟨fq,fb⟩ := guard_fits v
  have fit : i64 (n+1) = true := by
    simp [i64]
    unfold i64max at hi
    omega
  have ok : i64 (n+1+q) = true ↔ ¬ firstFailure q ≤ n := by
    simp [i64,firstFailure,i64max] at fq hi ⊢
    omega
  rw [adjusted_rows v]
  simp only [Int.add_zero,fit,Bool.true_and,ite_true,ok]
  by_cases bad : firstFailure q ≤ n
  · have off : ¬ n+1+q < b := by
      simp [i64,firstFailure,i64max] at fb bad hi
      omega
    simp [bad,off]
  · simp [bad]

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
    have bound := Int.le_trans hi (failure_window v).2
    rw [adjusted_edge v]
    simp only [ne_eq,offset_expansion v n lo bound,Int.not_le,Int.add_zero]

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
    have fit : i64 (n+1) = true ↔ n < i64max := by
      simp [i64,i64max]
      omega
    rw [adjusted_typed_edge v a]
    simp only [Int.add_zero,fit,and_self]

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
  (v : Valid (r.atThreshold limit d o h m u z p 0 1 4) d.selection.key src)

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
