import Pipeline.Surface.Tr.Whole.Records.BodyExprArmNames
import Pipeline.Surface.Tr.Whole.Records.BodyStmtMatch

/-! F0019, #440. Allocation bounds at the checker states used by
expression matches. A type must already be allocated when it is
passed as a hint, even if a later operand extends the type table. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory
open BodyHistory.Index (extent Good Bound Extent)
open BodyStmt (RhsIndices StmtPath)
open BodyStmt.MatchRhs (ConstructorNames)
open BodyRecords (ReflectsLocals)

variable {st a b u z : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {d n k : Nat} {x e : SExpr} {w : Option Check.Ty} {g : Graph} {model : String}

/-- For an action, use the selected declaration's result at block
entry. A suffix can grow the table without invalidating that result. -/
theorem actionIndices {tail ss Γ}
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail true d b ss n Γ c) :
    Index.State (extent b) b ∧ Good (extent b) rs.state := by
  generalize act : true = step at path
  induction path with
  | root entry _ =>
    subst step
    obtain ⟨_,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,_,atQ,_,_,_,same,_,_,entered⟩ := BodyRecords.committedVisit checked selected entry hit
    obtain ⟨le,valid,_⟩ := Index.Safe.enter (Extent.refl _) (Index.stateAt atQ) entered
    refine ⟨valid,?_⟩
    have good := Bound.more le ((Index.signatureAt atQ).2)
    rw [same] at good
    rcases entry.requested with ⟨_,init,_⟩ | ⟨_,next,_⟩
    · rw [init] at hit; cases hit; exact good
    · rw [next] at hit; cases hit; exact good
  | suffix _ head _ ih =>
    subst step
    obtain ⟨valid,good⟩ := ih
    obtain ⟨le,after,_⟩ := (Index.step _).stepStmtAt _ (Extent.refl _) valid head
    exact ⟨after,Bound.more le good⟩

theorem Boundary.indices (root : Boundary rs c d b x w)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) :
    RhsIndices b w ∧ c.unit < c.st.units.size := by
  obtain ⟨history⟩ := checkedHistory checked
  cases root with
  | predicate path =>
    exact ⟨⟨path.valid history selected,Good.some (by checker_index)⟩,(path.matchBounds history selected).1⟩
  | binding path | matching path =>
    exact ⟨⟨path.valid history selected,Good.none⟩,(path.matchBounds history selected).1⟩
  | action pos =>
    cases pos with
    | guard path =>
      exact ⟨⟨path.valid history selected,Good.some (by checker_index)⟩,(path.matchBounds history selected).1⟩
    | returned path _ probe =>
      obtain ⟨valid,ty⟩ := actionIndices checked selected path
      obtain ⟨le,after,_⟩ := (Index.step d).actionCallAt _ (Extent.refl _) valid probe
      exact ⟨⟨after,Good.some (Bound.more le ty)⟩,(path.matchBounds history selected).1⟩

/-- The lexical context may have changed under an arm or let.
Only caller agreement is needed for the final unit bound. -/
theorem VisitPath.unitBound (path : ValuePath rs c (d+2) b x w n)
    (selected : BodyLimits.roots st = .ok rs) : c.unit < c.st.units.size := by
  obtain ⟨_,_,_,_,_,_,⟨outer,same,root⟩,_⟩ := path.anchored
  obtain ⟨_,_,checked⟩ := path.checkedModel
  change (BodyStmt.caller c).unit < (BodyStmt.caller c).st.units.size
  rw [same]
  exact (root.indices checked selected).2

variable {input target : Check.Ty} {arms : List _root_.Surface.Arm} {hint : Option Check.Ty}
  {y : V}

/-- The match supplies its outer hint only to arms. The scrutinee
is checked without a hint and may allocate the input type itself. -/
theorem matchIndices (valid : RhsIndices b w)
    (child : (Check.exprAt d x none).run b = .ok (y,a)) :
    RhsIndices a w ∧ Good (extent a) y.ty := by
  obtain ⟨le,state,val⟩ := (Index.step d).exprAt _ _ Good.none (Extent.refl _) valid.1 child
  exact ⟨⟨state,Bound.more le valid.2⟩,Good.val val⟩

theorem inferredIndex {i : Extent} (dest : Good i w) (val : Good i y) :
    Good i (some (inferred w y)) := by
  cases w with
  | some => exact dest
  | none => exact Good.some (Good.siblingTy (Good.val val))

/-- An existing row witness fixes the exact prefix. This includes a
seed arm checked out of source order to establish the next hint. -/
theorem Prefix.indices {pre}
    (path : Prefix d arms input b pre w a hint) (valid : RhsIndices b w)
    (ty : Good (extent b) input) : RhsIndices a hint ∧ Good (extent a) input := by
  induction path with
  | nil => exact ⟨valid,ty⟩
  | cons enter pattern body leave _ ih =>
    obtain ⟨l₁,s₁,_⟩ := Index.Safe.enter (Extent.refl _) valid.1 enter
    obtain ⟨l₂,s₂,_⟩ := (Index.step d).patternAt _ _ none (Bound.more l₁ ty) Good.none
      (Extent.refl _) s₁ pattern
    have dest := Bound.more l₂ (Bound.more l₁ valid.2)
    obtain ⟨l₃,s₃,val⟩ := (Index.step d).exprAt _ _ dest (Extent.refl _) s₂ body
    obtain ⟨l₄,s₄,_⟩ := Index.Safe.leave (Extent.refl _) s₃ leave
    exact ih ⟨s₄,Bound.more l₄ (inferredIndex (Bound.more l₃ dest) val)⟩
      (Bound.more l₄ (Bound.more l₃ (Bound.more l₂ (Bound.more l₁ ty))))

theorem RowAt.indices {pat m}
    (row : RowAt d arms y.ty target a w pat e u m hint)
    (valid : RhsIndices b w) (child : (Check.exprAt d x none).run b = .ok (y,a)) :
    RhsIndices m hint := by
  obtain ⟨first,ty⟩ := matchIndices valid child
  obtain ⟨_,_,_,_,_,_,pre,_,enter⟩ := row.start
  obtain ⟨before,arg⟩ := pre.indices first ty
  obtain ⟨l₁,s₁,_⟩ := Index.Safe.enter (Extent.refl _) before.1 enter
  obtain ⟨_,pat⟩ := row.pattern
  obtain ⟨l₂,s₂,_⟩ := (Index.step d).patternAt _ _ none (Bound.more l₁ arg) Good.none
    (Extent.refl _) s₁ pat
  exact ⟨s₂,Bound.more l₂ (Bound.more l₁ before.2)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
