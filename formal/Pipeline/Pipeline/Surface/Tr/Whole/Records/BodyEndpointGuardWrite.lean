import Pipeline.Surface.Tr.Whole.Records.BodyEndpointCollectionWrite

/-! F0019, #440. A guarded match can occur in a declaration checked
before a selected request. Locate the first write even in an arm
that is visited early to infer the type of its siblings. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory ValueArms
open _root_.Surface.Check (St V)
open BodyHistory.Index (extent)

variable {b a z r : St} {u d : Nat} {s t : Span} {x e : Expr} {rows : Inputs}
  {w : Option Check.Ty} {v : V} {ty : Check.Ty}

/-- The guard and result are distinct checker visits. An alias in a
pattern can force a type visit before either of them. -/
def GuardInput (u : Nat) (t : Span) (d : Nat) (r : St) (x : Expr) (rows : Inputs) : Prop :=
  Source u t r d ∨ ∃ y, (y = x ∨ ∃ p e sp g, (Arm.mk p e sp,g) ∈ rows ∧
    (g = some y ∨ e = y)) ∧ ∃ a m w v, Pass.Progress true r a ∧ Valid a ∧
      Index.Good (extent a) w ∧ (Check.exprAt d y w).run a = .ok (v,m) ∧ Written u t a m

private theorem guardTest {g : Option Expr} {p sp}
    (row : (Arm.mk p e sp,g) ∈ rows) (pre : Pass.Progress true r b)
    (ok : Valid b) (hint : Index.Good (extent b) w)
    (run : (do
      if let some y := g then discard <| Check.exprAt d y (some .bool)
      Check.exprAt d e w).run b = .ok (v,z)) :
    GuardInput u t d r x rows ∨
    (Pass.Progress true r z ∧ extent b ≤ extent z ∧ Valid z ∧ Index.Good (extent z) v ∧
      (Written u t b z → False)) := by
  cases g with
  | none =>
    dsimp only at run
    by_cases hit : Written u t b z
    · exact .inl (.inr ⟨e,.inr ⟨_,_,_,_,row,.inr rfl⟩,b,z,w,v,pre,ok,hint,run,hit⟩)
    obtain ⟨le,ready,good⟩ := (Index.step d).exprAt _ _ hint (Index.Extent.refl _) ok run
    exact .inr ⟨pre.trans (((Pass.step d).exprAt _ _).progress run),le,ready,good,hit⟩
  | some y =>
    dsimp only at run
    obtain ⟨_,a,test,body⟩ := bindRun run
    change (Check.exprAt d y (some .bool) >>= fun _ => pure ()).run b = .ok (_,a) at test
    obtain ⟨_,_,test,done⟩ := bindRun test
    cases done
    have key : Index.Good (extent b) (some Check.Ty.bool) := by checker_index
    obtain ⟨le,ready,_⟩ := (Index.step d).exprAt _ _ key (Index.Extent.refl _) ok test
    have dest := Index.Bound.more le hint
    have before := pre.trans (((Pass.step d).exprAt _ _).progress test)
    by_cases hit : Written u t b z
    · rcases hit.cut a with first | last
      · exact .inl (.inr ⟨y,.inr ⟨_,_,_,_,row,.inl rfl⟩,_,_,_,_,pre,ok,key,test,first⟩)
      exact .inl (.inr ⟨e,.inr ⟨_,_,_,_,row,.inr rfl⟩,_,_,_,_,before,ready,dest,body,last⟩)
    obtain ⟨more,after,good⟩ := (Index.step d).exprAt _ _ dest (Index.Extent.refl _) ready body
    exact .inr ⟨before.trans (((Pass.step d).exprAt _ _).progress body),
      Index.Extent.trans le more,after,good,hit⟩

private theorem guardedLoop {order : List Nat} {acc out : Acc}
    (pre : Pass.Progress true r b) (valid : Valid b)
    (field : Index.Good (extent b) ty) (dest : Index.Good (extent b) acc.1)
    (indices : ∀ i ∈ order, i < rows.length)
    (run : (ValueArms.loop d ty rows order acc).run b = .ok (out,z))
    (hit : Written u t b z) : GuardInput u t d r x rows := by
  induction order generalizing b acc with
  | nil => cases run; exact (hit.changed rfl).elim
  | cons i is ih =>
    have lt := indices i List.mem_cons_self
    have mem := List.getElem_mem (l := rows) lt
    unfold ValueArms.loop at run
    rw [List.forIn_cons] at run
    obtain ⟨_,_,head,rest⟩ := bindRun run
    rw [getElem!_pos rows i lt] at head
    obtain ⟨⟨p,e,sp⟩,g,eq⟩ : ∃ arm g, rows[i] = (arm,g) := ⟨rows[i].1,rows[i].2,rfl⟩
    rw [eq] at head mem
    dsimp only at head
    obtain ⟨⟨pv,res⟩,m,inner,last⟩ := bindRun head
    obtain ⟨a,h,en,checked,ex⟩ := scopeRun inner
    obtain ⟨_,k,pat,tail⟩ := bindRun checked
    have entry := pre.trans (Pass.Safe.enter.progress en)
    obtain ⟨l₁,s₁,_⟩ := Index.Safe.enter (Index.Extent.refl _) valid en
    have same : a.tyAt = b.tyAt := by cases en; rfl
    rcases hit.cut k with first | later
    · have write : Written u t a k := ⟨by rw [same]; exact hit.1,first.2⟩
      obtain ⟨_,le,alias⟩ := write.pattern s₁ pat
      exact .inl ((alias.source ((Environment.refl r).advance entry)).more (by omega))
    obtain ⟨l₂,s₂,_⟩ := (Index.step d).patternAt _ _ none (Index.Bound.more l₁ field)
      Index.Good.none (Index.Extent.refl _) s₁ pat
    have mid := entry.trans (((Pass.step d).patternAt _ _ _).progress pat)
    have up := Index.Extent.trans l₁ l₂
    have input : (do
        if let some y := g then discard <| Check.exprAt d y (some .bool)
        Check.exprAt d e acc.1).run k = .ok (res,h) := by
      cases g <;> dsimp only at tail ⊢
      · obtain ⟨_,_,body,done⟩ := bindRun tail
        cases done; exact body
      obtain ⟨_,_,test,more⟩ := bindRun tail
      obtain ⟨_,_,body,done⟩ := bindRun more
      cases done
      rw [StateT.run_bind,test,okBind]
      exact body
    rcases guardTest (x := x) (u := u) (t := t) mem mid s₂ (Index.Bound.more up dest) input
      with found | ⟨branch,l₃,s₃,val,clear⟩
    · exact found
    obtain ⟨l₄,s₄,_⟩ := Index.Safe.leave (Index.Extent.refl _) s₃ ex
    have after := branch.trans (Pass.Safe.leave.progress ex)
    have le := Index.Extent.trans up (Index.Extent.trans l₃ l₄)
    have next : Written u t m z := by
      rcases later.cut h with used | free
      · exact (clear used).elim
      cases ex; exact free
    have shorter := fun j h => indices j (List.mem_cons_of_mem _ h)
    split at last <;> cases last
    · exact ih after s₄ (Index.Bound.more le field)
        (Index.Good.some (Index.Good.siblingTy (Index.Bound.more l₄ (Index.Good.val val)))) shorter rest next
    refine ih after s₄ (Index.Bound.more le field) ?_ shorter rest next
    exact Index.Bound.more le dest

private theorem guardedOrder
    (body : (Check.exprBodyAt (d+1) (.mk (.guardedMatch x rows) s) w).run b = .ok (v,z)) :
    ∃ sv a order out m, (Check.exprAt d x none).run b = .ok (sv,a) ∧
      (∀ i ∈ order, i < rows.length) ∧
      (ValueArms.loop d sv.ty rows order (w,none,[])).run a = .ok (out,m) ∧ Finish m z := by
  rw [Check.exprBodyAt.eq_def] at body
  simp only [Expr.k,StateT.run_bind,StateT.run_get,pure_bind] at body
  split at body
  · contradiction
  obtain ⟨sv,a,first,rest⟩ := bindRun body
  refine ⟨sv,a,?_⟩
  cases w
  case' some ty =>
    simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte] at rest
    obtain ⟨_,_,visit,final⟩ := bindRun rest
    refine ⟨List.range rows.length,_,_,first,fun _ h => List.mem_range.mp h,visit,?_⟩
  case' none =>
    simp only [Option.isNone_none,↓reduceIte] at rest
    obtain ⟨found,_,pick,rest⟩ := bindRun rest
    obtain ⟨rfl,mem⟩ := inferRun (rows := rows) (is := List.range rows.length) pick
    cases found
    case' none =>
      obtain ⟨_,_,visit,final⟩ := bindRun rest
      refine ⟨List.range rows.length,_,_,first,fun _ h => List.mem_range.mp h,visit,?_⟩
    case' some i =>
      obtain ⟨_,_,visit,final⟩ := bindRun rest
      refine ⟨i :: (List.range rows.length).filter (· != i),_,_,first,?_,visit,?_⟩
      intro j inside
      apply List.mem_range.mp
      rcases List.mem_cons.mp inside with rfl | later
      · exact mem _ rfl
      exact (List.mem_filter.mp later).1
  all_goals
    split at final <;> obtain ⟨_,_,finish,ret⟩ := bindRun final
    all_goals
      try split at ret
      all_goals first | contradiction | (cases ret; exact ⟨_,_,_,finish⟩)

theorem Written.guardedInputs (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk (.guardedMatch x rows) s) w).run b = .ok (v,z)) :
    GuardInput u t d b x rows := by
  obtain ⟨sv,a,_,_,m,first,order,loop,_,_,_,finish⟩ := guardedOrder body
  rcases hit.cut a with early | late
  · exact .inr ⟨x,.inl rfl,_,_,_,_,.refl _,valid,Index.Good.none,first,early⟩
  obtain ⟨le,ok,val⟩ := (Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) valid first
  have same : z.tyAt = m.tyAt := Safe.exhaustive (r := m) _ _ _ rfl finish
  exact guardedLoop (((Pass.step d).exprAt _ _).progress first) ok (Index.Good.val val)
    (Index.Bound.more le good) order loop ⟨late.1,fun empty => late.2 (by rwa [same])⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
