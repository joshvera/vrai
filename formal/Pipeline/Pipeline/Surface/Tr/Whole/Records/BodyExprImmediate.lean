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

/-- The key has the domain layout after expectedV, even if the
intrinsic result needed a coercion. -/
theorem VisitPath.indexDigits {t k}
    (path : ValuePath rs c (d+3) b (.mk (.index x e) sp) w (n+1))
    (selected : BodyLimits.roots st = .ok rs) (trace : ScanTrace rs c)
    (base : (Check.exprAt d x none).run b = .ok (y,a))
    (dom : Domain t y.ty k) (layout : Front.lay st Front.layDepth k = some τ)
    (run : (Check.exprAt d e (some k)).run a = .ok (v,z))
    (lit : BVLiteral τ e) : FitsLiteral τ e := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨_,seen⟩ := trace.composite path (by intro h; cases h)
  obtain ⟨_,arg⟩ := ScanTrace.indexScan seen
  obtain ⟨_,_,_,_,checkedKey⟩ := traceExpr run
  obtain ⟨_,cur,owner,_⟩ := exprPreserves base
  exact lit.scanned ((path.anchored.indexKey base dom).immediateLayout checked selected
    (cur.trans (path.facts selected).caller) (owner.trans path.owner) run
    (checkedKey.expectedLayout.trans layout)) arg

/-- With no binders the scanner reaches the value before the filter.
The checker reaches it after the filter in the newly entered scope. -/
theorem VisitPath.seqDigits {filter u}
    (path : ValuePath rs c (d+3) b (.mk (.seqOf e [] filter) sp) w (n+3))
    (selected : BodyLimits.roots st = .ok rs) (trace : ScanTrace rs c)
    (enter : Check.enter.run b = .ok ((),a)) (guard : FilterRun d a filter u)
    (run : (Check.exprAt d e (seqWant w)).run u = .ok (v,z))
    (layout : Front.lay st Front.layDepth v.ty = some τ)
    (lit : BVLiteral τ e) : FitsLiteral τ e := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨_,seen⟩ := trace.composite path (by intro h; cases h)
  obtain ⟨_,_,arg⟩ := ScanTrace.seqLeafScan seen
  have address : u.cur = c.unit ∧ u.within = some c.key := by
    cases enter
    cases guard with
    | absent => exact ⟨(path.facts selected).caller,path.owner⟩
    | present test =>
      obtain ⟨_,cur,owner,_⟩ := exprPreserves test
      exact ⟨cur.trans (path.facts selected).caller,owner.trans path.owner⟩
  have site := (path.anchored.seqValue enter guard).scope (child := c) rfl
  exact lit.scanned (site.immediateLayout checked selected address.1 address.2 run layout) arg

/-- The checker visits all seven slot forms, including an initializer
whose value the translator can emit directly. -/
theorem Slot.enclosed {i kind t m}
    (pos : Slot c sp i b kind w n d a e t m)
    (parent : ValuePath rs c i b (.mk kind sp) w (n+1))
    (run : (Check.exprAt d e t).run a = .ok (v,z)) :
    Enclosed rs c d a e t := by
  cases pos with
  | initializer body start term pre _ checked post =>
    exact parent.anchored.initializer body start term pre checked post
  | spread body start term => exact parent.anchored.spread body start term
  | fallback first last pos =>
    have site := parent.anchored.terminalElse first last.1 pos
    rwa [last.2] at site
  | entry pos => exact parent.anchored.mapElement pos
  | seq pos => exact parent.anchored.seqElement pos run
  | set pos _ => exact parent.anchored.setElement pos run
  | member order _ pos => exact parent.anchored.memberElement order pos run

theorem SlotPath.immediateLayout (slot : SlotPath rs c d a e w n)
    (selected : BodyLimits.roots st = .ok rs)
    (run : (Check.exprAt d e w).run a = .ok (v,z))
    (layout : Front.lay st Front.layDepth v.ty = some τ) :
    RecordedLayout c e.sp τ := by
  obtain ⟨_,_,_,_,_,_,parent,_,pos⟩ := slot
  obtain ⟨_,_,checked⟩ := parent.checkedModel
  exact (pos.enclosed parent run).immediateLayout checked selected
    (pos.progress.cur.trans (parent.facts selected).caller)
    ((Prod.mk.inj pos.lexicalEq).2.trans parent.owner) run layout

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
