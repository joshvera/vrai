import Pipeline.Surface.Tr.Whole.Records.BodyExprCoverage

/-! F0019, #440. A direct trAt literal has no recursive value visit.
Recover its width from the enclosing check and its magnitude from the scan. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {st b a z : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {d j n : Nat} {e x : SExpr} {sp : Span} {w : Option Check.Ty} {v y : V} {τ : Ty}

/-- A full check can change the source type at expectedV. Compatibility
still gives exactly the layout used by bvAt, including its signedness. -/
theorem Enclosed.immediateLayout {g model}
    (site : Enclosed rs c d b e w)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (run : (Check.exprAt d e w).run b = .ok (v,z))
    (layout : Front.lay st Front.layDepth v.ty = some τ) :
    RecordedLayout c e.sp τ := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory checked
  obtain ⟨_,_,_,_,root,lift⟩ := site.lift
  obtain ⟨state,_,q,_,saved⟩ := root.committed history selected (lift (.here run))
  obtain ⟨_,cur,key,record,_⟩ := exprPreserves run
  have same := Option.some.inj ((key.trans owner).symm.trans saved.owner)
  have keep := (saved.full run).survives state (cur.trans unit).symm same
  obtain ⟨_,read,compat,_⟩ := BodyStmt.TypeWrite.agreement run (record.symm.trans saved.active) keep
  unfold RecordedLayout
  rw [read,state]
  exact (compatibleLayout compat).trans layout

theorem BVLiteral.scanned (lit : BVLiteral τ e) (read : RecordedLayout c e.sp τ)
    (scan : BodyLimits.AtTypeScan j c n e) : FitsLiteral τ e := by
  have digits := ScanTrace.literalAt lit scan
  cases lit <;> simp only [RecordedLayout,_root_.Surface.Expr.sp] at read <;>
    simpa only [FitsLiteral,_root_.Surface.Expr.k,_root_.Surface.Expr.sp,BodyLimits.validLiteral,
      BodyLimits.fitsMagnitude,bvAt,read,Bool.and_eq_true,Bool.false_eq_true,↓reduceIte] using digits

/-- The arm body can be checked out of source order. Use the prefix
that actually ran, then enter its pattern scope before reading the slot. -/
theorem VisitPath.armDigits {arms target p u m hint fuel}
    (path : ValuePath rs c (d+3) b (.mk (.match_ x arms) sp) w (n+1))
    (selected : BodyLimits.roots st = .ok rs)
    (child : (Check.exprAt d x none).run b = .ok (y,a))
    (row : RowAt d arms y.ty target a w p e u m hint)
    (scan : BodyLimits.AtTypeScan j c fuel e)
    (run : (Check.exprAt d e hint).run m = .ok (v,z))
    (layout : Front.lay st Front.layDepth v.ty = some τ)
    (lit : BVLiteral τ e) : FitsLiteral τ e := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  refine lit.scanned ((path.anchored.arm child row).immediateLayout checked selected ?_ ?_
    run layout) scan
  all_goals
    obtain ⟨_,_,_,_,_,_,pre,_,enter⟩ := row.start
    obtain ⟨_,pat⟩ := row.pattern
    cases enter
  · have cur := (((BodyHistory.Pass.step d).patternAt _ _ _).progress (b := true) pat).cur
    exact cur.trans (pre.restore.2.1.trans ((exprPreserves child).2.1.trans (path.facts selected).caller))
  · have owner := ((Lexical.step d).patternAt _ _ _ _ ⟨rfl,rfl⟩ pat).owner
    exact owner.trans (pre.restore.2.2.1.trans ((exprPreserves child).2.2.1.trans path.owner))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
