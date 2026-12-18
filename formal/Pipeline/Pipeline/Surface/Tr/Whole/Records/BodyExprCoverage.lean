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

/-- An inner-only operand may itself be a projection or unary operator.
Preserve its actual check and the parent's fixed boundary for the next step. -/
theorem Anchored.inner {j t} (parent : Anchored rs c d b e w)
    (run : (Check.exprInnerAt (j+1) x t).run a = .ok (v,u))
    (keep : ∀ (full : Bool) {f z}, InnerNested (j+1) a x t f z →
      During b e (if full then Check.exprAt d e w else Check.exprInnerAt (d-1) e w) f z) :
    Anchored rs c (j+2) a x t := by
  obtain ⟨full,_,i,s,p,hint,root,lift⟩ := parent
  exact ⟨false,⟨_,_,run⟩,i,s,p,hint,root,fun slot => lift (keep full slot)⟩

theorem Anchored.bitProbe {r}
    (outer : Anchored rs c (d+5) b (.mk (.binary .in_ x r) sp) w)
    (literal : Check.literalSet r = true)
    (inner : (Check.exprInnerAt (d+1) x (some .int)).run b = .ok (v,a))
    (bits : Check.isBv v.ty = true) :
    Anchored rs c (d+2) b x (some .int) :=
  outer.inner inner fun full {_ _} slot => During.bitProbe full literal inner bits slot

theorem Anchored.sibling {op l start y}
    (outer : Anchored rs c (d+8) start (.mk (.binary op l x) sp) w)
    (kind : UsesPair op l w) (order : LeftFirst start l x)
    (lhs : (Check.exprAt (d+2) l none).run start = .ok (y,b))
    (inner : (Check.exprInnerAt (d+1) x (some (Check.siblingTy y.ty))).run b = .ok (v,a)) :
    Anchored rs c (d+2) b x (some (Check.siblingTy y.ty)) :=
  outer.inner inner fun full {_ _} slot => During.sibling full kind order lhs inner slot

theorem Anchored.typedSibling {i op l start y}
    (outer : Anchored rs c (i+5) start (.mk (.binary op l x) sp) w)
    (kind : TypedOp op) (prev : TypedOp.Sibling op w start l x i (d+2) y b)
    (inner : (Check.exprInnerAt (d+1) x (some (Check.siblingTy y.ty))).run b = .ok (v,a)) :
    Anchored rs c (d+2) b x (some (Check.siblingTy y.ty)) :=
  outer.inner inner fun full {_ _} slot => During.typedSibling full kind prev inner slot

variable {n : Nat}

/-- A first missing visit has no gap at any strictly larger checker
depth. Quantify over scopes because binders can change the context. -/
structure VisitGap (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat)
    (b : St) (e : SExpr) (w : Option Check.Ty) : Prop where
  nested : d + 3 < checkDepth
  missing : ¬ Anchored rs c d b e w
  parents : ∀ {cx j s p t m}, d < j → ValuePath rs cx j s p t m → Anchored rs cx j s p t

/-- Induct towards the statement depth. The induction hypothesis
only concerns real value checks, never a skipped prefix. -/
theorem VisitSites.ofGaps
    (other : ∀ {cx i s p t m}, ValuePath rs cx (i+2) s p t m →
      VisitGap rs cx (i+2) s p t → False) :
    VisitSites rs c := by
  have covered (k : Nat) : ∀ {cx j s p t m}, 2 ≤ j → checkDepth ≤ j+k →
      ValuePath rs cx j s p t m → Anchored rs cx j s p t := by
    induction k with
    | zero =>
      intro cx j s p t m _ bound path
      exact False.elim (Nat.not_le_of_lt path.location.1 (by simpa using bound))
    | succ k ih =>
      intro cx j s p t m enough bound path
      obtain ⟨i,rfl⟩ : ∃ i, j = i + 2 := ⟨j-2,by omega⟩
      rcases path.location.2 rfl with ⟨root,_⟩ | nested
      · exact root.enclosed.anchored
      apply Classical.byContradiction
      intro missing
      apply other path
      refine ⟨nested,missing,?_⟩
      intro child d start x hint fuel less visit
      exact ih (by omega) (by omega) visit
  intro i s p t m path
  exact (covered checkDepth (by omega) (by omega) path).site

theorem VisitGap.single {kind t} (gap : VisitGap rs c d b e none)
    (parent : ValuePath rs c (d+3) b (.mk kind sp) t n)
    (form : BodyLayout.Operand.Single kind e)
    (scan : ∀ i, kind ≠ .unary .neg (.mk (.int i) e.sp)) : False :=
  gap.missing ((gap.parents (by omega) parent).single form scan).anchored

theorem VisitGap.component {i pos} (gap : VisitGap rs c d b e none)
    (parent : ValuePath rs c (d+3) b (.mk (.component e i pos) sp) w n) : False :=
  gap.single parent .component (by intro i eq; cases eq)

theorem VisitGap.negated (gap : VisitGap rs c d b e none)
    (parent : ValuePath rs c (d+3) b (.mk (.unary .not e) sp) w n) : False :=
  gap.single parent .unary (by intro i eq; cases eq)

theorem VisitGap.minus (gap : VisitGap rs c d b e none)
    (parent : ValuePath rs c (d+3) b (.mk (.unary .neg e) sp) w n)
    (nonliteral : ∀ k, e.k ≠ .int k) : False := by
  apply gap.single parent .unary
  intro i eq
  exact nonliteral i (congrArg _root_.Surface.Expr.k (ExprKind.unary.inj eq).2)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
