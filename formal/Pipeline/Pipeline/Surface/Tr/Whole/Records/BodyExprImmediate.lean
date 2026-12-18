import Pipeline.Surface.Tr.Whole.Records.BodyExprCoverage
import Pipeline.Surface.Tr.Whole.Records.BodyRecordLocalScan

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

/-- The expected-type shortcut reads the width at the assignment
span. Its success is independent of the scanner's source thunk. -/
theorem immediateBits {q : BodyLimits.ScanCx}
    (scan : BodyLimits.Failure.expected j q (n+1) e = .ok ())
    (imm : BodyLimits.Failure.immediate q e = true)
    (read : RecordedLayout q e.sp τ) :
    BVLiteral τ e ∧ FitsLiteral τ e := by
  have expected : BodyLimits.AtTypeScan j q (n+1) e := by
    obtain ⟨a,same,_,atType,_⟩ := BodyRecords.contextOf q
    apply (atType _ _ _).mp
    rw [BodyLimits.Failure.expectedSucc,imm,ite_eq_left rfl] at scan
    rw [BodyLimits.Failure.expectedSucc,same,imm]
    exact scan
  have lit : BVLiteral τ e := by
    obtain ⟨t,slot,layout⟩ := Option.bind_eq_some_iff.mp read
    cases e with
    | mk kind sp =>
      simp only [BodyLimits.Failure.immediate,BodyLimits.typed,slot,_root_.Surface.Expr.k] at imm
      split at imm <;> first | contradiction | skip
      all_goals
        obtain ⟨_,_,rfl⟩ := bitsLayout layout (Option.some.inj (by assumption))
        constructor
  exact ⟨lit,lit.scanned read expected⟩

/-- At the minimum destination budget the value itself is never
visited. A bit-vector layout also rules out a nested Nat check,
including when a singleton tuple has the same scalar layout. -/
theorem immediateDestination {Φ : FnTyEnv} {Γ : TyEnv} {q : BodyLimits.ScanCx} {t}
    (scan : BodyLimits.Failure.destination j q n t e = .ok ())
    (imm : BodyLimits.Failure.immediate q e = true)
    (read : RecordedLayout q e.sp τ) (layout : Front.lay q.st Front.layDepth t = some τ) :
    ∃ tm, trDest n Φ Γ c t τ e = .ok tm := by
  have passed := BodyRecords.destinationExpected scan
  have room : n-1 ≠ 0 := by
    intro short
    obtain ⟨_,spent⟩ := BodyLimits.Failure.expectedZero (d := j) (c := q) (e := e)
    rw [short,spent] at passed
    contradiction
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  obtain ⟨lit,fits⟩ := immediateBits (n := k) passed imm read
  obtain ⟨tm,ok⟩ := lit.argument (n := k) (Φ := Φ) (Γ := Γ) (cx := c) fits
  have noNat : mentionsNat t = false := by
    cases lit <;> exact Bool.eq_false_iff.mpr (bitLayoutNoNat layout)
  have other : t ≠ .nat := by intro eq; subst t; contradiction
  refine ⟨tm,?_⟩
  rw [trDest]
  cases c.wantAtRec c.unit e.sp <;>
    simp [natNested,noNat,natDest,other,ok,Bind.bind,Except.bind,pure,Except.pure]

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

/-- The checker visits every slot form, including an initializer
whose value the translator can emit directly. -/
theorem Slot.enclosed {i kind t m}
    (pos : Slot c sp i b kind w n d a e t m)
    (parent : ValuePath rs c i b (.mk kind sp) w (n+1))
    (run : (Check.exprAt d e t).run a = .ok (v,z)) :
    Enclosed rs c d a e t := by
  cases pos with
  | written field => exact parent.anchored.written field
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

section
open BodyLimits (Scanned AtTypeScan ScanCx)
open BodyLayout (CollectionLiteral valueBudget)

/-- Select the actual child scan at the source index. Its depth is
the parent's remaining depth, independent of checker evaluation order. -/
theorem collectionExpected {items : CollectionLiteral} {i}
    (seen : Scanned (j+1) c (n+1) (.value (.mk items.kind sp)))
    (plain : c.wantAtRec c.unit sp = none)
    (pos : ∀ q, CollectionLiteral.Entry q n items (.expected q (n-1-i) e)) :
    AtTypeScan j c (n-1-i) e := by
  obtain ⟨q,same,job,atType,_⟩ := BodyRecords.contextOf c
  have edge := pos q
  rw [← show valueBudget q (n+1) sp = n by simp [valueBudget,BodyLimits.Failure.charge,same,plain]]
    at edge ⊢
  exact (atType _ _ _).mp (edge.passes ((job _ _ _).mpr seen))

theorem RowPosition.expected {xs kw vw i t}
    (pos : RowPosition d b xs kw vw i a e t) (q : ScanCx) :
    CollectionLiteral.Entry q n (.pairs xs) (.expected q (n-1-i) e) := by
  suffices ∃ k v, xs[i]? = some (k,v) ∧ (e = k ∨ e = v) by
    obtain ⟨k,v,hit,rfl | rfl⟩ := this
    · exact .key (List.mem_zipIdx_iff_getElem?.mpr hit)
    · exact .value (List.mem_zipIdx_iff_getElem?.mpr hit)
  induction pos with
  | key => exact ⟨_,_,rfl,.inl rfl⟩
  | value => exact ⟨_,_,rfl,.inr rfl⟩
  | later _ _ _ ih => exact ih

theorem ListPosition.zipped {xs i t}
    (pos : ListPosition d xs b w i a t) : (xs[i]!,i) ∈ xs.zipIdx := by
  have lt := List.mem_range.mp pos.index
  apply List.mem_zipIdx_iff_getElem?.mpr
  rw [getElem!_pos xs i lt,List.getElem?_eq_getElem lt]

/-- A bit-vector probe selects the element walk directly. Account for
the binary operator, the expected set and the element's source index. -/
theorem membershipExpected {l xs p i}
    (seen : Scanned (j+1) c (n+1) (.value (.mk (.binary .in_ l (.mk (.set (x::xs)) p)) sp)))
    (plain : c.wantAtRec c.unit sp = none) (bits : bvAt c l.sp ≠ none)
    (mem : (e,i) ∈ (x::xs).zipIdx) : AtTypeScan j c (n-1-1-1-i) e := by
  obtain ⟨q,same,job,atType,_⟩ := BodyRecords.contextOf c
  let rhs := Expr.mk (.set (x::xs)) p
  have bit : BodyLayout.ValueOperands.bits q l rhs = true := by
    unfold bvAt at bits
    split at bits
    · rename_i read
      simp only [BodyLayout.ValueOperands.bits,List.any_cons,BodyLimits.typed,same,read]
      rfl
    contradiction
  have edge : BodyLayout.MemberVisit.Edge q (n-1) l (BodyLayout.MemberVisit.right q l rhs)
      (.expected q (n-1-1-1-i) e) := by
    simp only [BodyLayout.MemberVisit.right,bit,↓reduceIte,rhs,_root_.Surface.Expr.k]
    exact .entry (CollectionLiteral.Entry.item (shape := .set) mem)
  rw [← show valueBudget q (n+1) sp = n by simp [valueBudget,BodyLimits.Failure.charge,same,plain]]
    at edge ⊢
  exact (atType _ _ _).mp (edge.passes ((job _ _ _).mpr seen))

open BodyLayout.RecordVisit in
/-- The actual field table may come from a struct or a variant. Only
existence of the scanned field is needed for its literal bounds. -/
theorem initializerExpected {p args gs base} {name : Ident}
    (seen : Scanned (j+1) c (n+1) (.value (.mk (.struct p args gs base) sp)))
    (plain : c.wantAtRec c.unit sp = none)
    (mem : (name,some e) ∈ gs) : AtTypeScan j c (n-2) e := by
  obtain ⟨q,same,job,atType,_⟩ := BodyRecords.contextOf c
  have ok := (job _ _ _).mpr seen
  cases read : BodyLimits.typed q sp with
  | none => exact (Issue.rejects (.absent read) ok).elim
  | some t =>
    cases found : BodyLimits.fields q t p with
    | error err => exact (Issue.rejects (.lookup read (lookupFailure found).2) ok).elim
    | ok fs =>
      cases hit : fs.find? (·.name == name.text) with
      | none => exact (Issue.rejects (.field read found mem (.absent hit)) ok).elim
      | some f =>
        have req := Edge.passes (.field read found mem (.explicit hit)) ok
        have pass := (atType _ _ _).mp (BodyRecords.destinationExpected
          (n := valueBudget q (n+1) sp - 1) (t := f.ty) req)
        rw [show valueBudget q (n+1) sp - 1 - 1 = n-2 by
          simp [valueBudget,BodyLimits.Failure.charge,same,plain]; omega] at pass
        exact pass

theorem Slot.nonliteral {kind i t m} (pos : Slot c sp i b kind w n d a e t m) :
    ¬ ScanLiteral kind := by
  cases pos <;> intro lit <;> cases lit

/-- The ordinary set walk has one fewer step than the direct trListAt
walk. Every other argument uses the scanner's exact expected fuel. -/
theorem Slot.scanBudget {kind i t m} (pos : Slot c sp i b kind w n d a e t m)
    (plain : c.wantAtRec c.unit sp = none)
    (seen : Scanned (j+1) c (n+1) (.value (.mk kind sp))) :
    ∃ k, AtTypeScan j c k e ∧ k ≤ m ∧ m ≤ k+1 := by
  cases pos with
  | written field =>
    obtain ⟨_,_,_,rfl,_,_,_,_⟩ := field
    exact ⟨_,initializerExpected seen plain (List.mem_append_right _ List.mem_cons_self),
      Nat.le_refl _,Nat.le_succ _⟩
  | initializer =>
    exact ⟨_,initializerExpected seen plain (List.mem_append_right _ List.mem_cons_self),
      Nat.le_refl _,Nat.le_succ _⟩
  | spread =>
    obtain ⟨q,same,job,atType,_⟩ := BodyRecords.contextOf c
    refine ⟨n,?_,Nat.le_refl _,Nat.le_succ _⟩
    have ok := (atType _ _ _).mp (BodyLayout.RecordVisit.Edge.passes .spread
      ((job _ _ _).mpr seen))
    rwa [show valueBudget q (n+1) sp = n by simp [valueBudget,BodyLimits.Failure.charge,same,plain]] at ok
  | fallback =>
    obtain ⟨_,eq,steps⟩ := ScanTrace.valueBranches seen
    cases eq
    exact ⟨n,(steps plain).tail,Nat.le_refl _,Nat.le_succ _⟩
  | entry pos =>
    exact ⟨_,collectionExpected (items := .pairs _) seen plain pos.expected,Nat.le_refl _,Nat.le_succ _⟩
  | seq pos =>
    exact ⟨_,collectionExpected (items := .values .seq _) seen plain
      (fun _ => CollectionLiteral.Entry.item (shape := .seq) pos.zipped),Nat.le_refl _,Nat.le_succ _⟩
  | set pos budget =>
    exact ⟨_,collectionExpected (items := .values .set _) seen plain
      (fun _ => CollectionLiteral.Entry.item (shape := .set) pos.zipped),by omega,by omega⟩
  | member _ bits pos =>
    exact ⟨_,membershipExpected seen plain bits pos.zipped,Nat.le_refl _,Nat.le_succ _⟩

theorem SlotPath.expected (slot : SlotPath rs c d a e w n) (trace : ScanTrace rs c) :
    ∃ h m, AtTypeScan h c m e := by
  obtain ⟨_,_,_,_,_,_,parent,plain,pos⟩ := slot
  obtain ⟨h,seen⟩ := trace.composite parent pos.nonliteral
  obtain ⟨m,ok,_⟩ := pos.scanBudget plain seen
  exact ⟨h,m,ok⟩

theorem SlotPath.digits (slot : SlotPath rs c d a e w n)
    (selected : BodyLimits.roots st = .ok rs) (trace : ScanTrace rs c)
    (run : (Check.exprAt d e w).run a = .ok (v,z))
    (layout : Front.lay st Front.layDepth v.ty = some τ)
    (lit : BVLiteral τ e) : FitsLiteral τ e := by
  obtain ⟨_,_,scan⟩ := slot.expected trace
  exact lit.scanned (slot.immediateLayout selected run layout) scan

end

/-- Supplying an expected element type rules out the seed pass and
keeps the same hint through the entire source-order loop. -/
theorem ListPosition.fixedHint {xs i t hint}
    (pos : ListPosition d xs b (some t) i a hint) : hint = some t := by
  cases pos with
  | direct _ step =>
    suffices ∀ {u is first}, StepPosition d xs none u is first i a hint →
        first = some t → hint = some t from this step rfl
    clear step
    intro u is first h
    induction h with
    | here => exact id
    | next _ _ _ ih => intro eq; apply ih; rw [eq]; rfl
    | skip hit => contradiction

/-- The layout alone could also describe a one-field record. An
untyped literal checked with this hint forces a scalar source type. -/
theorem literalWidth {t sign width}
    (lit : Check.untypedLiteral e = true)
    (run : (Check.exprAt d e (some t)).run a = .ok (y,z))
    (layout : Front.lay st Front.layDepth t = some (.bv sign width)) :
    Check.isBv t = true := by
  obtain ⟨i,raw,_,_,trace⟩ := traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt.eq_def] at body; contradiction
  | succ i =>
    obtain ⟨kind,p⟩ := e
    have num : NumericSite kind := by
      rw [Check.untypedLiteral.eq_def] at lit
      split at lit <;> first | contradiction | (rename_i eq; cases eq; exact True.intro)
    obtain ⟨u,scalarTy⟩ := numericScalar num body
    rw [← trace.scalarEq,trace.scalarExpected] at scalarTy
    cases t <;> first | rfl | cases scalarTy <;> cases layout

/-- In the literal-set fast path, recover the supplied width from
the selected element check and the probe's recording from type history.
This is a slot even when trAt translates the element immediately. -/
theorem VisitPath.memberDigits {l xs p sign width}
    (path : ValuePath rs c (d+4) b (.mk (.binary .in_ l (.mk (.set (x::xs)) p)) sp) w n)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.scan st = .ok ()) (scans : ScanTrace rs c)
    (plain : c.wantAtRec c.unit sp = none)
    (inner : (Check.exprInnerAt d l (some .int)).run b = .ok (v,a))
    (rhs : (Check.exprAt d (.mk (.set (x::xs)) p) (some (.set v.ty))).run a = .ok (y,z))
    (layout : Front.lay st Front.layDepth v.ty = some (.bv sign width))
    (all : ∀ e ∈ x::xs, Check.untypedLiteral e = true) :
    ∀ e ∈ x::xs, FitsLiteral (.bv sign width) e := by
  intro item mem
  have lit := all item mem
  have arg : BVLiteral (.bv sign width) item := by
    rw [Check.untypedLiteral.eq_def] at lit
    split at lit <;> first | constructor | contradiction
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  rw [← getElem!_pos (x::xs) i lt] at lit arg ⊢
  obtain ⟨h,raw,_,rfl,trace⟩ := traceExpr rhs
  cases h with
  | zero => have bad := trace.body; rw [Check.exprBodyAt.eq_def] at bad; contradiction
  | succ h =>
    obtain ⟨k,_,rfl,_,schedule⟩ := setRun trace.body
    obtain ⟨u,hint,res,out,pos,run,_⟩ := schedule.element i lt
    change ListPosition k _ a (some v.ty) i u hint at pos
    have eq := pos.fixedHint
    subst hint
    have literal : Check.literalSet (.mk (.set (x::xs)) p) = true := by
      simpa [Check.literalSet,List.all_eq_true] using all
    have order := MemberOrder.bits literal inner (literalWidth lit run layout) rhs
    have site := path.anchored.memberElement order pos run
    obtain ⟨_,_,checked⟩ := path.checkedModel
    obtain ⟨history⟩ := BodyHistory.checkedHistory checked
    obtain ⟨_,_,_,_,root,lift⟩ := site.lift
    have state := (root.committed history selected (lift (.here run))).1
    have recording : LayoutRecording rs c :=
      TypeHistory.layouts (typeHistory selected scan c) selected scans.budgetAt
    obtain ⟨_,read,same⟩ := recording (.probe path plain order) inner
    have bits : bvAt c l.sp ≠ none := by
      have saved : RecordedLayout c l.sp (.bv sign width) := by
        unfold RecordedLayout
        rw [read,state]
        exact same.trans layout
      unfold RecordedLayout at saved
      simp only [bvAt,saved,ne_eq,reduceCtorEq,not_false_eq_true]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (scans.budgetAt path).2.1)
    obtain ⟨_,_,_,_,element⟩ := traceExpr run
    exact SlotPath.digits ⟨_,_,_,_,_,_,path,plain,.member order bits pos⟩ selected scans
      run (element.expectedLayout.trans layout) arg

/-- Direct literals need no child translation premise. Each bound comes
from its own checked position and the scanner's expected-type visit. -/
theorem directLiteralBounds (selected : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.scan st = .ok ()) (scans : ScanTrace rs c) :
    DirectLiteralBounds rs c where
  slot slot := slot.digits selected scans
  index path _ := path.indexDigits selected scans
  arm path _ child _ _ _ row _ := path.armDigits selected child row
  seqValue path _ := path.seqDigits selected scans
  member path := path.memberDigits selected scan scans

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
