import Pipeline.Surface.Tr.Whole.Records.BodyEndpointIfWrite

/-! F0019, #440. A match may check a later arm first. Locate a
recording in the scrutinee, the actual pattern check or the actual
body visit. Neither seed selection nor exhaustiveness writes types. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory ValueArms
open _root_.Surface.Check (St V)
open BodyHistory.Index (extent)
open BodyExpr.Lexical (Keeps)
open BodyLimits (ScanCx)

variable {b a m z : St} {u d : Nat} {s t : Span} {x : Expr}
  {w : Option Check.Ty} {v : V} {xs : List Arm} {c : ScanCx} {ty : Check.Ty}

section
variable {r : St}
local notation "Tracks" => Keeps (fun s => entries s = entries r)

theorem Safe.variantCtors a : Tracks (Check.variantCtors a) := by
  unfold Check.variantCtors; early_type_effect

theorem Safe.heads a : Tracks (Check.heads a) := by unfold Check.heads; early_type_effect

theorem Safe.uncoveredAt (n : Nat) ts rows : Tracks (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;>
    dsimp only <;> early_type_effect

theorem Safe.uncovered xs ys : Tracks (Check.uncovered xs ys) := by
  unfold Check.uncovered; early_type_effect

theorem Safe.missing a b : Tracks (Check.missing a b) := by unfold Check.missing; early_type_effect

theorem Safe.exhaustive a b c : Tracks (Check.exhaustive a b c) := by
  unfold Check.exhaustive; early_type_effect

end

theorem Written.arms (hit : Written u t b z) (steps : ValueArms.Steps c d ty b xs z) :
    ∃ ls row rs a m, xs = ls ++ row :: rs ∧ ValueArms.Steps c d ty b ls a ∧
      Scoped c d ty a row m ∧ Written u t a m ∧ ValueArms.Steps c d ty m rs z := by
  induction steps with
  | nil => exact (hit.changed rfl).elim
  | @cons row rows b a z head rest ih =>
    rcases hit.cut a with early | late
    · exact ⟨[],_,_,_,_,rfl,.nil,head,early,rest⟩
    obtain ⟨ls,q,rs,_,_,rfl,pre,scope,write,post⟩ := ih late
    exact ⟨_::ls,q,rs,_,_,rfl,.cons head pre,scope,write,post⟩

private theorem priorArms (steps : ValueArms.Steps c d ty b xs z)
    (valid : Valid b) (field : Index.Good (extent b) ty) :
    Valid z ∧ Index.Good (extent z) ty := by
  induction steps with
  | nil => exact ⟨valid,field⟩
  | cons head _ ih =>
    cases head with
    | arm enter pat body leave mid dest _ =>
      obtain ⟨lo,start,_⟩ := Index.Safe.enter (Index.Extent.refl _) valid enter
      obtain ⟨step,_,_⟩ := (Index.step d).patternAt _ _ none (Index.Bound.more lo field)
        Index.Good.none (Index.Extent.refl _) start pat
      obtain ⟨checked,after,_⟩ := (Index.step d).exprAt _ _ dest (Index.Extent.refl _) mid body
      obtain ⟨hi,next,_⟩ := Index.Safe.leave (Index.Extent.refl _) after leave
      have grow := Index.Extent.trans (Index.Extent.trans lo step) (Index.Extent.trans checked hi)
      exact ih next (Index.Bound.more grow field)

/-- Keep a separate cut inside the pattern. Resolving a qualified
constructor may force an alias before the arm expression is visited. -/
theorem Written.matching (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) w).run b = .ok (v,z)) :
    ChildWrite u t b z (.mk (.match_ x xs) s) x ∨
    ∃ q e site, Arm.mk q e site ∈ xs ∧
      (ChildWrite u t b z (.mk (.match_ x xs) s) e ∨
       ∃ a m ty p, Pass.Progress true b a ∧ Valid a ∧ Index.Good (extent a) ty ∧
         (Check.patternAt d q ty none).run a = .ok (p,m) ∧ Written u t a m) := by
  obtain ⟨sv,mid,_,_,first,_,plan,once,all,⟨last,steps,_,_,_,finish⟩,_⟩ :=
    ValueArms.ordered (c := BodyLimits.stateScope z b.cur) body valid good rfl (.refl _)
  rcases hit.cut mid with early | late
  · obtain ⟨_,visit⟩ := ValueRun.full first
    exact .inl ⟨_,_,_,_,StatementSlot.Slice.scrutinee valid body first,Index.Good.none,visit,early⟩
  cases plan.unchanged
  have same := Safe.exhaustive (r := last) _ _ _ rfl finish
  have inside : Written u t mid last := ⟨late.1,fun empty => late.2 (by
    change z.tyAt = last.tyAt at same
    rw [same]; exact empty)⟩
  obtain ⟨ls,row,rs,_,_,eq,pre,scope,write,post⟩ := inside.arms steps
  have perm := ValueArms.permuted once all
  rw [eq] at perm
  cases scope with
  | @arm entry start stop _ q e site _ _ _ enter pat expr leave ready dest _ =>
    refine .inr ⟨q,e,site,perm.mem_iff.mpr (by simp),?_⟩
    rcases write.cut start with patternHit | exprHit
    · obtain ⟨_,after,val⟩ := (Index.step d).exprAt _ none Index.Good.none
        (Index.Extent.refl _) valid first
      obtain ⟨before,field⟩ := priorArms pre after (Index.Good.val val)
      obtain ⟨lo,ok,_⟩ := Index.Safe.enter (Index.Extent.refl _) before enter
      have prior := ((Pass.step d).exprAt _ _).progress (b := true) first
      refine .inr ⟨_,_,_,_,prior.trans (pre.progress.trans (Pass.Safe.enter.progress enter)),
        ok,Index.Bound.more lo field,pat,?_⟩
      cases enter; exact patternHit
    obtain ⟨window,_⟩ := ValueArms.scopedWindow (s := s) first plan perm pre enter pat leave
      ready post finish
    obtain ⟨_,visit⟩ := ValueRun.full expr
    refine .inl ⟨_,_,_,_,window.slice,dest,visit,?_⟩
    cases leave; exact exprHit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
