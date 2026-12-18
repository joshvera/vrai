import Pipeline.Surface.Tr.Whole.Records.BodyStmtIfVisits

/-! F0019, #440. Conditional inference can widen Nat to Int or
normalize an entire collection. These changes preserve the layout
of the branch that supplied the type and of every sibling. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLayout.Conditions
open BodyHistory (bindRun)

variable {b u z : St} {Γ : TyEnv} {c : Cx} {d i : Nat} {v : V}
  {w : Option Check.Ty} {last : SExpr} {rows : Array Row} {sites : Array Span}
  {a out : Acc} {prior : Option V} {is : List Nat}

open BodyExpr (LayoutEq siblingLayout)
open Front (lay layDepth)

private theorem valuesLayout {t : Check.Ty} {xs tail}
    (run : (values d (some t) xs tail).run b = .ok (v,z)) : LayoutEq v.ty t := by
  induction xs generalizing b with
  | nil =>
    simp only [values,List.forIn_nil,pure_bind] at run
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
    exact fun _ _ => trace.expectedLayout
  | cons _ _ ih => exact ih (valuesCons run).choose_spec.2

theorem blockLayout {t : Check.Ty} {blk}
    (run : (Check.blockAt d blk (some t)).run b = .ok (v,z)) : LayoutEq v.ty t := by
  obtain ⟨xs,e,s⟩ := blk
  cases d with
  | zero => rw [Check.blockAt] at run; contradiction
  | succ d =>
    rw [blockRun] at run
    obtain ⟨_,_,_,body,_⟩ := BodyHistory.scopeRun run
    obtain ⟨_,_,check,ret⟩ := bindRun body
    cases ret
    have same := valuesLayout check
    split <;> exact same

def Fits (w : Option Check.Ty) (t : Check.Ty) :=
  ∃ ty, w = some ty ∧ LayoutEq t ty

structure Aligned (a : Acc) (prior : Option V) : Prop where
  first : ∀ t, a.2.1 = some t → Fits a.1 t
  alt : ∀ y, prior = some y → Fits a.1 y.ty
  slots : ∀ j, j < a.2.2.size → ∀ y, a.2.2[j]! = some y → Fits a.1 y.ty

private theorem fresh (v : V) : Fits (some (Check.siblingTy v.ty)) v.ty :=
  ⟨_,rfl,fun _ _ => siblingLayout.symm⟩

theorem Start.aligned (init : Start d b rows last w u a prior) : Aligned a prior := by
  have empty : ∀ j, j < rows.size → (blank rows)[j]! = none := by
    intro j lt
    rw [getElem!_pos _ _ (by simpa [blank] using lt)]
    simp [blank]
  cases init with
  | direct | contextual =>
    refine ⟨by simp,by simp,?_⟩
    intro j lt y hit
    rw [empty j (by simpa [blank] using lt)] at hit
    contradiction
  | @final y _ _ _ _ =>
    refine ⟨fun _ h => by cases h; exact fresh y,fun _ h => by cases h; exact fresh y,?_⟩
    intro j lt v hit
    rw [empty j (by simpa [blank] using lt)] at hit
    contradiction
  | @block i y _ _ bound _ =>
    refine ⟨fun _ h => by cases h; exact fresh y,by simp,?_⟩
    intro j lt v hit
    change ((blank rows).set! i (some y))[j]! = some v at hit
    have small : j < rows.size := by simpa [blank] using lt
    by_cases eq : i = j
    · subst j
      have same : y = v := by simpa [blank,bound] using hit
      subst v
      exact fresh y
    · simp [blank,small,eq] at hit

private theorem saved {a' : Acc} (prev : Aligned a prior) (i : Nat) (y : V)
    (vs : a'.2.2 = a.2.2.set! i (some y)) (new : Fits a'.1 y.ty)
    (carry : ∀ t, Fits a.1 t → Fits a'.1 t)
    (first : ∀ t, a'.2.1 = some t → Fits a'.1 t) : Aligned a' prior := by
  refine ⟨first,fun v hit => carry _ (prev.alt v hit),?_⟩
  intro j lt x hit
  rw [vs] at lt hit
  have bound : j < a.2.2.size := by simpa using lt
  by_cases eq : i = j
  · subst i
    have same : y = x := by simpa [bound] using hit
    exact same ▸ new
  · have same : (a.2.2.set! i (some y))[j]! = a.2.2[j]! := by simp [bound,eq]
    rw [same] at hit
    exact carry _ (prev.slots j bound x hit)

theorem Prefix.aligned (pre : Prefix d b rows last w prior is a u) : Aligned a prior := by
  induction pre with
  | first init => exact init.aligned
  | @next i is a u x m next z _ _ step ih =>
    cases step with
    | skip => exact ih
    | @block y _ _ run =>
      unfold save
      cases hint : a.1 with
      | none =>
        refine saved ih i y rfl (fresh y) ?_ ?_
        · rintro t ⟨ty,hit,_⟩
          rw [hint] at hit
          contradiction
        · intro t h
          cases h
          exact fresh y
      | some t =>
        rw [hint] at run
        refine saved ih i y rfl ⟨t,rfl,blockLayout run⟩ ?_ ?_
        · intro v h
          rw [hint] at h
          exact h
        · intro v h
          have same := ih.first v h
          rw [hint] at same
          exact same

private def broaden (vs : List V) (t : Check.Ty) : Check.M Check.Ty :=
  forIn vs t fun y a =>
    if y.ty != a && Check.isInt a && Check.isInt y.ty then pure (.yield .int)
    else pure (.yield a)

private theorem broadenLayout {vs t result}
    (run : (broaden vs t).run b = .ok (result,z)) : LayoutEq t result := by
  induction vs generalizing t with
  | nil => cases run; exact fun _ _ => rfl
  | cons y vs ih =>
    rw [broaden,List.forIn_cons] at run
    obtain ⟨_,_,step,rest⟩ := bindRun run
    split at step
    · rename_i ints
      cases step
      have int := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ints).1).2
      intro st n
      apply Eq.trans _ (ih (t := .int) rest st n)
      cases t <;> first | contradiction | cases n <;> rfl
    · cases step
      exact ih rest

private theorem joinHead {f t : Check.Ty} {y : V} (same : LayoutEq y.ty t)
    (first : LayoutEq f t) (types : List Check.Ty) :
    LayoutEq (Check.coerce y (Check.joinSiblings f types)).ty t := by
  intro st n
  have eq := (BodyExpr.joinLayout (t := f) (ts := types)).trans (first st n)
  generalize Check.joinSiblings f types = x at eq ⊢
  have original := same st n
  unfold Check.coerce
  split
  · exact original
  split
  · rename_i narrow
    unfold Check.narrowsToNat at narrow
    have := eq_of_beq (Bool.and_eq_true_iff.mp narrow).2
    subst x
    split <;> first | exact eq | split <;> exact eq
  · unfold Check.coerceTy
    repeat' first | exact original | exact eq | split | contradiction

private theorem closing {y : V} {ys : List V} {t : Check.Ty}
    (run : (close sites a.2.1 a.2.2 v).run b = .ok (y,z))
    (first : ∀ f, a.2.1 = some f → LayoutEq f t)
    (head : ∃ x, a.2.2.toList.filterMap id = x::ys ∧ LayoutEq x.ty t) :
    LayoutEq y.ty t := by
  obtain ⟨x,eq,same⟩ := head
  unfold close at run
  rw [eq] at run
  cases seed : a.2.1 <;> rw [seed] at run
  all_goals
    obtain ⟨ty,_,widen,more⟩ := bindRun run
    obtain ⟨_,_,_,post⟩ := bindRun more
    have out : y.ty = ty := by
      dsimp only at post
      split at post
      · obtain ⟨_,_,_,ret⟩ := bindRun post
        cases ret
        rfl
      · cases post
        rfl
    rw [out]
    have shape := broadenLayout widen
    intro st n
    apply Eq.trans (shape st n).symm
  · exact same st n
  · exact joinHead same (first _ seed) _ st n

private theorem firstValue {vs : Array (Option V)} {y : V}
    (lt : 0 < vs.size) (hit : vs[0]! = some y) :
    ∃ ys, vs.toList.filterMap id = y::ys := by
  have head : vs.toList[0]? = some (some y) := by
    rw [getElem!_pos vs 0 lt] at hit
    simp [lt,hit]
  generalize vs.toList = xs at *
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp at head
    subst x
    exact ⟨_,rfl⟩

private theorem fitsEq {t x : Check.Ty} (fit : Fits w x) (hint : w = some t) :
    LayoutEq x t := by
  obtain ⟨_,hit,same⟩ := fit
  cases hit.symm.trans hint
  exact same

private theorem finalLayout (h : Schedule d b rows sites last w v z)
    {t} (hint : h.out.1 = some t) : LayoutEq h.final.ty t := by
  obtain ⟨_,_,_,pre,_,_,_,_,_,alt,_⟩ := h
  cases alt with
  | early => exact fitsEq (pre.aligned.alt _ rfl) hint
  | usual run =>
    dsimp only at hint ⊢
    rw [hint] at run
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
    exact fun _ _ => trace.expectedLayout

theorem Schedule.layouts (h : Schedule d b rows sites last w v z) (nonempty : 0 < rows.size) :
    LayoutEq h.final.ty v.ty ∧ ∀ j, j < rows.size → ∀ y, h.out.2.2[j]! = some y →
      LayoutEq y.ty v.ty := by
  obtain ⟨y,slot,_⟩ := h.atRow nonempty
  have size := h.pre.pending.2.1
  have zero : 0 < h.out.2.2.size := by rwa [size]
  have align := h.pre.aligned
  obtain ⟨t,hint,same⟩ := align.slots 0 zero y slot
  obtain ⟨ys,head⟩ := firstValue zero slot
  have result := closing (a := h.out) (ys := ys) h.join
    (fun f hit => fitsEq (align.first f hit) hint) ⟨y,head,same⟩
  refine ⟨fun st n => (finalLayout h hint st n).trans (result st n).symm,?_⟩
  intro j lt x hit st n
  have fit := align.slots j (by rwa [size]) x hit
  exact (fitsEq fit hint st n).trans (result st n).symm

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional