import Pipeline.Surface.Tr.Whole.Records.BodyExpr
import Pipeline.Surface.Tr.Whole.Records.BodySingleSlots

/-! F0019, #440. Lift expression visits through either checker exit
while retaining one enclosing statement for all descendants. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyLimits.Occurrence
variable {st b a : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {d : Nat} {e x : SExpr} {u : St} {w : Option Check.Ty} {sp : Span} {v : V}

/-- Projections and unary operators check their operand in full even
when the enclosing expression stops just after its inner write. -/
theorem During.single {kind} (full : Bool) (form : BodyLayout.Operand.Single kind e)
    (scan : ∀ i, kind ≠ .unary .neg (.mk (.int i) e.sp))
    (p : Nested d b e none x u) :
    During b (.mk kind sp)
      (if full then Check.exprAt (d+3) (.mk kind sp) w
       else Check.exprInnerAt (d+2) (.mk kind sp) w) x u := by
  apply encloseEither full (sites := fun n => BodyLimits.Occurrence.visit n (.expr e))
    (by cases form <;> (rintro (_|i) s a miss <;> cases miss <;> rfl)) (fun _ => by cases form <;> rfl) p.cost
  intro n m y a h active room body
  obtain ⟨_,run⟩ := form.visit scan body
  exact p.keep h active room run

/-- Keep the successful run and the common root together until descent
is complete. An inner exit need not satisfy the outer expected type. -/
def Anchored (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat)
    (b : St) (e : SExpr) (w : Option Check.Ty) : Prop :=
  ∃ full : Bool,
    let check := if full then Check.exprAt d e w else Check.exprInnerAt (d-1) e w
    (∃ v z, check.run b = .ok (v,z)) ∧
    ∃ i s parent hint, CallerBoundary rs c i s parent hint ∧
      ∀ {x u}, During b e check x u → Nested i s parent hint x u

theorem Enclosed.anchored (site : Enclosed rs c d b e w) :
    Anchored rs c d b e w :=
  ⟨true,site.checked,site.lift⟩

theorem Anchored.site (anchor : Anchored rs c d b e w) :
    VisitSite rs c d b e w := by
  obtain ⟨full,run,i,s,parent,hint,root,lift⟩ := anchor
  cases full with
  | true => exact .inl ⟨run,i,s,parent,hint,root,lift⟩
  | false => exact .inr fun slot => ⟨i,s,parent,hint,root,lift slot⟩

theorem Anchored.descend {j t} (parent : Anchored rs c (d+2) b e w)
    (child : ∀ {v z}, (Check.exprBodyAt d e w).run b = .ok (v,z) →
      ∃ y s, (Check.exprAt j x t).run a = .ok (y,s))
    (keep : ∀ (full : Bool) {f u}, Nested j a x t f u →
      During b e (if full then Check.exprAt (d+2) e w else Check.exprInnerAt (d+1) e w) f u) :
    Enclosed rs c j a x t := by
  obtain ⟨full,⟨_,_,run⟩,i,s,p,hint,root,lift⟩ := parent
  refine ⟨?_,i,s,p,hint,root,fun slot => lift (keep full slot)⟩
  cases full with
  | false =>
    obtain ⟨_,body⟩ := innerRun (d := d) run
    exact child body
  | true =>
    change (Check.exprAt (d+2) e w).run b = _ at run
    rw [Check.exprAt] at run
    obtain ⟨_,_,inner,_⟩ := BodyHistory.bindRun run
    obtain ⟨_,body⟩ := innerRun inner
    exact child body

theorem Anchored.single {kind} (parent : Anchored rs c (d+3) b (.mk kind sp) w)
    (form : BodyLayout.Operand.Single kind e)
    (scan : ∀ i, kind ≠ .unary .neg (.mk (.int i) e.sp)) :
    Enclosed rs c d b e none := by
  refine parent.descend ?_ (fun full {_ _} slot => During.single full form scan slot)
  intro v z body
  obtain ⟨_,checked⟩ := form.visit scan body
  exact ⟨_,_,checked⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
