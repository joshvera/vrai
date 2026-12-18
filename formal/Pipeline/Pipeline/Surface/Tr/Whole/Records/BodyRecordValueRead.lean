import Pipeline.Surface.Tr.Whole.Records.BodyTailSlot
import Pipeline.Surface.Tr.Whole.Records.BodyExprRegistry
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueSlot
import Pipeline.Surface.Tr.Whole.Records.BodyExprPairs

/-! F0019, #440. Follow a value path to the committed block that
recorded its scrutinee. The actual head and suffix determine the
states on both sides of the selected expression. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open BodyHistory.Slots
open BodyLimits.Occurrence
open BodyStmt (Suffixes StmtReached)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {x e tail : SExpr} {u b a st : St} {d n : Nat} {s : Span}
  {ss : List SStmt} {act : Bool} {ret : Check.Ty} {w : Option Check.Ty}
  {rs : BodyLimits.RequestRoots st} {Γ : TyEnv} {c : Cx}

private structure SuffixSlot (x : SExpr) (u : St) (ret : Check.Ty) (tail : SExpr)
    (act : Bool) (d : Nat) (b : St) (ss : List SStmt) : Prop where
  cost : ∀ n, Cost x.sp (suffixSites n ss tail) 1
  protect : ∀ {mode n z out}, let k := focus mode x.sp
    State k b → b.record = true → Room x.sp (suffixSites n ss tail) 1 →
    Suffixes d ret tail z act out b ss → State (save k u) z ∧ Recorded k x u

private theorem SuffixSlot.next {stmt : SStmt}
    (slot : SuffixSlot x u ret tail act d a ss)
    (head : (if act then Check.stepStmtAt d stmt else BodyStmt.binding d stmt).run b =
      .ok ((),a)) : SuffixSlot x u ret tail act d b (stmt :: ss) := by
  constructor
  · intro n
    rw [suffixCons]
    exact Cost.seq growsStmt (slot.cost n)
  intro mode n z out k initial active room trace
  rw [suffixCons] at room
  obtain ⟨first,later⟩ := room.split growsStmt (slot.cost n)
  have good := child.stmt (k := k) (fun _ => first.none growsStmt)
  obtain ⟨prior,record⟩ := afterHead good initial head
  cases trace with
  | cons run _ more =>
    rw [head] at run
    cases run
    exact slot.protect prior (record.trans active) later more

private theorem SuffixSlot.predicate (slot : ValueSlot x u d b e (some ret)) :
    SuffixSlot x u ret e false d b [] := by
  constructor
  · intro n; rw [suffixNil]; exact slot.cost n
  intro mode n z out k initial active room trace
  rw [suffixNil] at room
  cases trace with
  | value run => exact slot.protect initial active room run

private theorem SuffixSlot.guard (slot : ValueSlot x u d b e (some .bool)) :
    SuffixSlot x u ret tail true (d+1) b (.require e s :: ss) := by
  constructor
  · intro n; rw [suffixCons,statements]; exact Cost.seq (slot.cost n) growsSuffix
  intro mode n z out k initial active room trace
  rw [suffixCons,statements] at room
  obtain ⟨one,rest⟩ := room.split (slot.cost n) growsSuffix
  cases trace with
  | cons _ head later =>
    cases head with
    | guard expr =>
      obtain ⟨h,saved⟩ := slot.protect initial active one expr
      exact ⟨afterSuffix later (rest.none growsSuffix) h,saved⟩

private theorem SuffixSlot.rhs {p : Pattern} {ann : BodyStmt.Ann}
    (slot : ValueSlot x u d a e w)
    (annotation : (ann.mapM (Check.tyAt d)).run b = .ok (w,a)) :
    SuffixSlot x u ret tail false d b (.let_ p ann e s :: ss) := by
  constructor
  · intro n
    rw [suffixCons,statements]
    exact Cost.seq (Cost.seq growsVisit
      (Cost.seq (growsOpt fun _ => growsVisit) (slot.cost n))) growsSuffix
  intro mode n z out k initial active room trace
  rw [suffixCons,statements] at room
  have types := growsOpt (sp := x.sp) (o := ann) (f := fun t => visit n (.ty t))
    fun _ => growsVisit
  obtain ⟨first,rest⟩ := room.split
    (Cost.seq growsVisit (Cost.seq types (slot.cost n))) growsSuffix
  have pair := (first.split growsVisit (Cost.seq types (slot.cost n))).2
  obtain ⟨before,one⟩ := pair.split types (slot.cost n)
  have good : Good k ann := fun _ mem => child.ty (fun _ => (before.none types).opt _ mem)
  have start := (optMap good (fun t ok => (step d).tyAt t ok) initial annotation).1
  have record : a.record = true := by
    cases ann with
    | none => cases annotation; exact active
    | some te =>
      rw [Option.mapM_some,← bind_pure_comp] at annotation
      obtain ⟨_,_,ty,last⟩ := bindRun annotation
      cases last
      exact (((BodyHistory.Pass.step d).tyAt te).run (b := true) ty).record.trans active
  cases trace with
  | cons _ head later =>
    cases head with
    | value read expr pat _ _ =>
      rw [annotation] at read
      cases read
      obtain ⟨h,saved⟩ := slot.protect start record one expr
      have last := ((step d).letPatternAt _ _ _ h pat).1
      exact ⟨afterSuffix later (rest.none growsSuffix) last,saved⟩

-- These forms can be returned through an ordinary value check.
-- A path can be the operand itself. None of these is a call probe.
def Enclosing : ExprKind → Prop
  | .match_ .. | .field .. | .component .. | .tuple .. | .struct .. | .path .. | .genericPath .. => True
  | _ => False

private theorem SuffixSlot.returned (slot : ValueSlot x u d a e (some ret))
    (kind : Enclosing e.k)
    (ordinary : match e.k with
      | .any .. | .block .. | .if_ .. | .match_ .. | .random .. => False
      | _ => True)
    (probe : (Check.actionCallAt d e).run b = .ok (none,a)) :
    SuffixSlot x u ret e true (d+1) b [] := by
  have facts : BodyExpr.Ordinary e ∧ b = a := by
    rw [Check.actionCallAt.eq_def] at probe
    cases d with
    | zero => contradiction
    | succ d =>
      unfold BodyExpr.Ordinary
      cases eq : e.k <;> rw [eq] at kind ordinary probe <;> try contradiction
      all_goals exact ⟨trivial,by cases probe; rfl⟩
  obtain ⟨ok,rfl⟩ := facts
  constructor
  · intro n; rw [suffixNil]; exact slot.cost n
  intro mode n z out k initial active room trace
  rw [suffixNil] at room
  cases trace with
  | action run =>
    rcases BodyExpr.stepValue run ok with ⟨_,_,other⟩ | ⟨_,_,first,_,_,_,rfl,traced⟩
    · rw [probe] at other; cases other
    rw [probe] at first
    cases first
    obtain ⟨_,_,_,expr⟩ := traced.continuation
    exact slot.protect initial active room expr

-- A type is protected at its own span. Ordinary resolution keys
-- are protected at every name span in the visit.
private def Retained (c : Cx) (u : St) (sp : Span) : Prop :=
  BodyStmt.TypeWrite.Survives c u sp ∧
  ((u.inMono || u.synthetic) = false → ∀ site, c.st.monoRes.get? (c.key,site) = none) ∧
  ((u.inMono || u.synthetic) = false → u.within = some c.key ∧
    ∀ site, c.st.monoPat.get? (c.key,site) = none) ∧
  (c.st.monoTy.get? (c.key,c.unit,sp.lo,sp.hi) ≠ none →
    c.st.tyAt.get? (c.unit,sp.lo,sp.hi) ≠ none →
    BodyExpr.Registry.FormulaOverlap c.st c.key c.unit sp)

private theorem SuffixSlot.survives {g model}
    (selected : BodyLimits.roots st = .ok rs)
    (hc : Check.checkModel g model true = .ok st)
    (path : BodyStmt.StmtPath rs tail act d b ss n Γ c)
    (slot : SuffixSlot x u (if act then rs.state else .bool) tail act d b ss) :
    Retained c u x.sp := by
  induction path with
  | root entry body =>
    obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨w,i,q,atQ,key,item,home,same,_,_,entered⟩ := committedVisit hc selected entry hit
    rw [← item] at body
    have signature : q.sig.action = act ∧
        q.sig.result = (if act then rs.state else .bool) := by
      rw [same]
      have req := entry.requested
      cases act with
      | true =>
        rcases req with ⟨_,init,_⟩ | ⟨_,next,_⟩
        · rw [init] at hit; cases hit; exact ⟨rfl,rfl⟩
        · rw [next] at hit; cases hit; exact ⟨rfl,rfl⟩
      | false =>
        obtain ⟨⟨_,test,_,rfl⟩,_⟩ := req
        have call := test.property
        unfold BodyLimits.BooleanAt at call
        rw [call] at hit
        cases hit
        exact ⟨rfl,rfl⟩
    have ordinary : q.sig.action = true ∨ q.sig.result = .bool := by
      rw [signature.1,signature.2]
      cases act <;> simp
    rw [← signature.2,← signature.1] at slot
    obtain ⟨cost,protect⟩ := fromOrdinarySuffix (BodyStmt.plainAt atQ) (ordinaryRoot ordinary)
      body entered (slot.cost _) (fun _ h flag room {_ _} run => slot.protect h flag room run)
    obtain ⟨saved,empty⟩ := committedWithTables selected atQ cost protect
    have address := BodyExpr.savedAddress selected atQ cost (u := u) (by
      intro mode k input active room z run
      obtain ⟨last,recorded⟩ := protect mode input active room z run
      exact ⟨last,recorded.atNode,recorded.checked.active⟩)
    obtain ⟨state,unit,owner,_⟩ := BodySound.requestedContext entry.requested
    refine ⟨saved.survives state (unit.trans (saved.unit.trans home).symm) (owner.trans key.symm),?_⟩
    refine ⟨?_,?_,?_⟩
    · rw [state,owner,← key]
      exact saved.noShadow
    · rw [state,owner,← key]
      exact fun off => ⟨saved.owner,(empty off).patterns⟩
    rw [state,owner,← key,unit,← home,← address.unit]
    intro specific ordinary
    cases on : (u.inMono || u.synthetic) with
    | false => exact (specific (address.plain on).1).elim
    | true =>
      cases inst : u.inMono with
      | false => exact (ordinary (address.fallback inst on)).elim
      | true => exact BodyExpr.Registry.formulaOnly selected (address.overlap inst ordinary)
  | suffix _ head move ih =>
    change Retained (BodyStmt.caller _) u x.sp
    rw [BodyStmt.moveCaller move]
    exact ih (slot.next head)

private theorem fromSite (selected : BodyLimits.roots st = .ok rs)
    (site : StmtReached rs act d b ss tail n Γ c)
    (slot : SuffixSlot x u (if act then rs.state else .bool) tail act d b ss) :
    Retained c u x.sp := by
  obtain ⟨_,_,hc⟩ := site.checked
  exact slot.survives selected hc site.path

private theorem throughPath (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs Γ c d b e w n) (kind : Enclosing e.k)
    (slot : ValueSlot x u d b e w) : Retained c u x.sp := by
  induction path with
  | predicate site => exact fromSite selected site (.predicate slot)
  | returned site ordinary probe => exact fromSite selected site (.returned slot kind ordinary probe)
  | rhs site annotation => exact fromSite selected site (.rhs slot annotation)
  | guard site => exact fromSite selected site (.guard slot)
  | scrutinee _ _ ih => exact ih trivial slot.scrutinee
  | field _ _ _ ih | markedField _ _ _ ih
  | getter _ _ _ ih | markedGetter _ _ _ ih => exact ih trivial slot.field
  | component _ _ ih | markedComponent _ _ ih => exact ih trivial slot.component
  | spread _ _ last ih => exact ih trivial (slot.spread last)
  | written _ _ field ih | computed _ _ field _ ih => exact ih trivial (slot.written field)
  | firstField _ _ record resolved lookup ih =>
    exact ih trivial (slot.firstField record resolved lookup)
  | element _ _ position earlier ih => exact ih trivial (slot.element position earlier)

/-- Read a descendant's final type at its checked exit, including
any narrowing performed by its own expected-value check. -/
theorem ValuePath.slotAgreement {i m hint y}
    (path : ValuePath rs Γ c d b e w n)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (slot : ValueSlot x u d b e w)
    (run : (Check.exprAt i x hint).run m = .ok (y,u)) (record : m.record = true) :
    ∃ t, c.tyAtRec c.unit x.sp = some t ∧ Check.compatible t y.ty = true ∧
      (hint = none → t = y.ty) :=
  BodyStmt.TypeWrite.agreement run record (throughPath selected path kind slot).1

/-- A checked operand with no expected type has its exact type in
the recorded slot. The enclosing check protects it through its tail. -/
theorem Visit.operandRead {v raw result : V} {mid after : St} {τ : Ty}
    (here : Visit rs (d+1) b x w raw mid result after n Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing x.k)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (edge : ValueSlot e u d b e none → ValueSlot e u (d+3) b x w) :
    c.tyAtRec c.unit e.sp = some v.ty := by
  have keep := throughPath selected here.path kind (edge (ValueSlot.here expr))
  obtain ⟨_,read,_,same⟩ := BodyStmt.TypeWrite.agreement expr here.frame.recording keep.1
  exact read.trans (congrArg some (same rfl))

/-- The checker checked this scrutinee without an expected type.
The same type is still stored at the caller's key in the final model. -/
theorem valueScrutineeRead {xs : Arms} {v raw result : V} {mid after : St} {τ : Ty}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after n Γ c τ)
    (expr : (Check.exprAt d e none).run b = .ok (v,u)) :
    c.checkTy e.sp = .ok v.ty := by
  rw [Cx.checkTy,here.operandRead selected trivial expr (fun slot => slot.scrutinee)]
  rfl

theorem Visit.survives {raw result : V} {mid after : St} {τ : Ty}
    (here : Visit rs d b e w raw mid result after n Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k) :
    BodyStmt.TypeWrite.Survives c after e.sp :=
  (throughPath selected here.path kind (ValueSlot.here here.effective)).1

theorem Visit.noShadow {raw result : V} {mid after : St} {τ : Ty}
    (here : Visit rs d b e w raw mid result after n Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (ordinary : (after.inMono || after.synthetic) = false) :
    ∀ site, c.st.monoRes.get? (c.key,site) = none :=
  (throughPath selected here.path kind (ValueSlot.here here.effective)).2.1 ordinary

/-- Keep both lookup addresses for a child through its enclosing
visit. This also applies when translation has marked the parent. -/
theorem ValuePath.slotOverlap (path : ValuePath rs Γ c d b e w n)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (slot : ValueSlot x u d b e w)
    (specific : c.st.monoTy.get? (c.key,c.unit,x.sp.lo,x.sp.hi) ≠ none)
    (ordinary : c.st.tyAt.get? (c.unit,x.sp.lo,x.sp.hi) ≠ none) :
    BodyExpr.Registry.FormulaOverlap c.st c.key c.unit x.sp :=
  (throughPath selected path kind slot).2.2.2 specific ordinary

/-- A specialized type can mask an ordinary type only in the queued
formula case. This is the overlap relevant to a conversion lookup,
which can fall back independently of the type lookup. -/
theorem Visit.typeOverlap {raw result : V} {mid after : St} {τ : Ty}
    (here : Visit rs d b e w raw mid result after n Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (specific : c.st.monoTy.get? (c.key,c.unit,e.sp.lo,e.sp.hi) ≠ none)
    (ordinary : c.st.tyAt.get? (c.unit,e.sp.lo,e.sp.hi) ≠ none) :
    BodyExpr.Registry.FormulaOverlap c.st c.key c.unit e.sp :=
  here.path.slotOverlap selected kind (ValueSlot.here here.effective) specific ordinary

/-- Expected-value conversion can change the type slot. Compatibility
keeps its layout equal to the checked result at the selected node. -/
theorem Visit.target {raw result : V} {mid after : St} {τ : Ty}
    (here : Visit rs d b e w raw mid result after n Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k) :
    c.tyAt e.sp = .ok τ := by
  have keep := here.survives selected kind
  obtain ⟨t,read,compatible,_⟩ :=
    BodyStmt.TypeWrite.agreement here.effective here.frame.recording keep
  have layout : Front.lay c.st Front.layDepth t = some τ := by
    rw [here.finalState,BodyExpr.compatibleLayout compatible,here.layout]
  simp only [Cx.tyAt,Cx.checkTy,read,pure_bind,Cx.lay,layout]
  rfl

open ValueScan (scanCx)

theorem Visit.saved {raw result : V} {mid after : St} {τ : Ty} {sc : BodyLimits.ScanCx}
    (here : Visit rs d b e w raw mid result after n Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (same : sc.toCx = scanCx c) : BodyLayout.Saved sc after e.sp := by
  have kept := throughPath selected here.path kind (ValueSlot.here here.effective)
  have active := ((BodyHistory.Pass.step (d+2)).exprAt _ _).progress (b := true) here.effective
  refine ⟨active.record.trans here.frame.recording,?_,?_,?_⟩
  · rw [same]; exact kept.1
  · intro off p _; rw [same]; exact kept.2.1 off p
  intro off
  right
  rw [same]
  exact kept.2.2.1 off

private theorem sameConversion : BodyLimits.conversion (scanCx c) s n =
    BodyLimits.conversion c s n := by
  induction n with
  | zero => funext t w; rw [BodyLimits.conversion,BodyLimits.conversion]; rfl
  | succ n ih =>
    funext t w
    rw [BodyLimits.conversion.eq_def,BodyLimits.conversion.eq_def]
    dsimp only
    rw [ih]

theorem scannedValueSite {sc : BodyLimits.ScanCx} (same : sc.toCx = scanCx c)
    (scan : BodyLimits.Failure.visit d sc n (.value e) = .ok ()) :
    BodyLimits.site c e.sp = .ok () := by
  cases d with
  | zero => contradiction
  | succ d =>
    have site := (BodyLimits.Failure.valueSite scan).1
    rw [same] at site
    cases typed : c.tyAtRec c.unit e.sp with
    | none =>
      have raw : (scanCx c).tyAtRec (scanCx c).unit e.sp = none := typed
      simp only [BodyLimits.site,BodyLimits.typed,typed,raw] at site ⊢
      exact site
    | some t =>
      have raw : (scanCx c).tyAtRec (scanCx c).unit e.sp = some t := typed
      obtain ⟨σ,layout⟩ := BodyExpr.siteLayout site raw
      have lay : Front.lay c.st Front.layDepth t = some σ := layout
      simp only [BodyLimits.site,BodyLimits.typed,typed,raw,BodyLimits.layout,layout,lay,
        Option.isNone_some,Bool.false_eq_true,↓reduceIte,sameConversion] at site ⊢
      exact site

/-- Recover the layout and the checked source site with the translator's
locals restored. Conversion limits depend only on types and the caller. -/
theorem scannedSiteLayout {t : Check.Ty} {sc : BodyLimits.ScanCx}
    (same : sc.toCx = scanCx c)
    (scan : BodyLimits.Failure.visit d sc n (.value e) = .ok ())
    (read : c.checkTy e.sp = .ok t) :
    BodyLimits.site c e.sp = .ok () ∧ ∃ σ, Front.lay c.st Front.layDepth t = some σ := by
  have site := scannedValueSite same scan
  have typed : c.tyAtRec c.unit e.sp = some t := by
    rw [Cx.checkTy] at read
    split at read <;> cases read
    assumption
  exact ⟨site,BodyExpr.siteLayout site typed⟩

/-- Both a projection and a match check their operand at the original
scope with no expected type. Retain its path budget separately. -/
theorem Visit.operand {mark : Option (Nat × Nat × Nat)} {depth k fuel : Nat} {v raw result : V}
    {mid after : St} {τ : Ty}
    (here : Visit rs (d+1) b x w raw mid result after n Γ c τ)
    (path : ValuePath rs Γ {c with met := mark} d b e none fuel)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (read : c.checkTy e.sp = .ok v.ty)
    (scan : BodyLimits.Scanned depth (scanCx c) k (.value e)) :
    ∃ i p m σ, d = i+2 ∧ Visit rs i b e none p m v u fuel Γ {c with met := mark} σ := by
  have opened : ∃ sc : BodyLimits.ScanCx, sc.toCx = scanCx c ∧
      BodyLimits.Failure.visit depth sc k (.value e) = .ok () := ⟨_,rfl,scan⟩
  obtain ⟨sc,same,test⟩ := opened
  obtain ⟨site,σ,layout⟩ := scannedSiteLayout (c := {c with met := mark}) same test read
  change Front.lay c.st Front.layDepth v.ty = some σ at layout
  rw [here.finalState] at layout
  obtain ⟨i,p,m,rfl,trace⟩ := BodyExpr.traceExpr expr
  obtain ⟨q,inside,expected,_⟩ := trace.continuation
  exact ⟨i,p,m,σ,rfl,here.checked,here.clear,path,
    ⟨here.frame.unit,here.frame.owner,here.frame.active,here.frame.recording,
      ⟨here.frame.scope.receiver,here.frame.scope.visible⟩⟩,
    here.finalState,site,trace.body,⟨q,inside,expected⟩,expr,layout⟩

/-- Use the same checker input, output and path when handing the
scrutinee to the induction. The scan may have a smaller budget. -/
theorem Visit.scrutinee {mark fee} {depth k : Nat} {xs : Arms} {v raw result : V}
    {mid after : St} {τ : Ty}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after n Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (entry : ValueEntry c s mark fee)
    (room : 1+fee ≤ n)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (scan : BodyLimits.Scanned depth (scanCx c) k (.value e)) :
    c.checkTy e.sp = .ok v.ty ∧ ∃ i p m σ, d = i+2 ∧
      Visit rs i b e none p m v u (n-(1+fee)) Γ {c with met := mark} σ := by
  have read := valueScrutineeRead selected here expr
  refine ⟨read,here.operand (mark := mark)
    (.scrutinee (as_ := xs) (w := w) (fee := fee) ?_ entry) expr read scan⟩
  rw [Nat.sub_add_cancel room]
  exact here.path

/-- The enclosing struct protects the base recording even when
the base itself has no descendants. -/
theorem ValuePath.spreadSurvives {p args gs m id v}
    (path : ValuePath rs Γ c (d+4) b (.mk (.struct p args gs (some e)) s) w n)
    (selected : BodyLimits.roots st = .ok rs)
    (last : CheckedSpread d b p args gs s w m e id)
    (run : (Check.exprAt d e (some (.def_ id))).run m = .ok (v,u)) :
    BodyStmt.TypeWrite.Survives c u e.sp :=
  (throughPath selected path trivial ((ValueSlot.here run).spread last)).1

/-- The parent slot also protects a written literal, even when the
destination scan bypasses its value visit. -/
theorem ValuePath.writtenSurvives {p args gs base z key g v}
    (path : ValuePath rs Γ c (d+4) b (.mk (.struct p args gs base) s) w n)
    (selected : BodyLimits.roots st = .ok rs)
    (field : WrittenField d b p args gs base s w z key e g)
    (run : (Check.exprAt d e (some g.ty)).run z = .ok (v,u)) :
    BodyStmt.TypeWrite.Survives c u e.sp :=
  (throughPath selected path trivial ((ValueSlot.here run).written field)).1

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
