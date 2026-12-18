import Pipeline.Surface.Tr.Whole.Records.BodyStmtUnary

/-! F0019, #440. The scanner checks the base at its recorded type.
The checker fixes which component is selected. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands
open Front (lay layDepth)

variable {st b z : St} {Γ : TyEnv} {c : Cx} {depth d n j : Nat} {x : SExpr}
  {v : V} {σ : Ty} {w : Option Check.Ty} {s js : Span}
  {mark : Option (Nat × Nat × Nat)}

theorem expectedSite {q : ScanCx} {i : Nat} (ok : expected i q n x = .ok ()) :
    BodyLimits.site q x.sp = .ok () := by
  cases n with
  | zero =>
    obtain ⟨_,bad⟩ := BodyLimits.Failure.expectedZero (d := i) (c := q) (e := x)
    rw [bad] at ok
    contradiction
  | succ n =>
    rw [BodyLimits.Failure.expectedSucc] at ok
    split at ok
    · unfold BodyLimits.immediateCheck at ok
      obtain ⟨⟨⟩,site,_⟩ := BodyLimits.splitRun ok
      exact site
    · cases i with
      | zero => contradiction
      | succ => exact (valueSite ok).1

/-- Projection needs the base's exact tuple type, including the
component index. It never inspects the caller's lexical scope. -/
theorem checkedComponent {base cs t}
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (child : (Check.exprAt d x none).run b = .ok (base,z))
    (ty : base.ty = .tuple cs) (item : cs[j]? = some t)
    (active : b.record = true) (slot : TypeWrite.Survives c z x.sp)
    (site : BodyLimits.site (scanCx c) x.sp = .ok ())
    (layout : lay c.st layDepth t = some σ)
    (term : ∀ {ρ}, lay c.st layDepth base.ty = some ρ →
      ∃ a, trAt n .empty Γ { c with met := mark } ρ x = .ok a) :
    ∃ r, tr (n+1) .empty Γ { c with met := mark } (.mk (.component x j js) s) = .ok ⟨σ,r⟩ := by
  let a := { c with met := mark }
  obtain ⟨_,read,_,exactType⟩ := TypeWrite.agreement child active slot
  rw [exactType rfl,ty] at read
  obtain ⟨ρ,baseLayout⟩ := BodyExpr.siteLayout (c := scanCx c) site read
  change lay a.st layDepth (.tuple cs) = some ρ at baseLayout
  obtain ⟨ts,τ,rfl,mapped,atIndex,field⟩ := BodyExpr.projectionLayout (c := a) baseLayout item
  cases Option.some.inj (field.symm.trans layout)
  obtain ⟨u,term⟩ := term (ty.symm ▸ baseLayout)
  change trAt _ .empty Γ a (Front.tupTy ts) x = .ok u at term
  change a.tyAtRec a.unit x.sp = some (.tuple cs) at read
  change ∃ r, tr _ .empty Γ a _ = .ok ⟨_,r⟩
  have bypass : a.wantAtRec a.unit s = none ∨
      ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
    skipMeeting skip
  rcases bypass with eq | ⟨_,eq,off⟩
  · exact BodyExpr.componentValue eq read mapped atIndex term
  · rw [tr,eq]
    simp only [off,Bool.false_eq_true,↓reduceIte,Cx.checkTy,read,Bind.bind,Except.bind,
      Pure.pure,Except.pure,mapped,term]
    exact BodyExpr.fieldAt atIndex u

theorem rhsComponent (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.component x j js) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (slots : RhsSlots c b z (.mk (.component x j js) s))
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.component x j js) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : EntryChild { c with met := mark } Γ (n - charge c s - 1) (d-3) b x none depth) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.component x j js) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,room,q,scanner,budget,ok⟩ := operandScan mark fresh frame seen
  have checked : expected depth q (valueBudget q n s) x = .ok () :=
    Edge.passes (d := depth) .projection (.one (atType := true)) ok
  rw [budget] at checked
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨base,cs,child,ty,item⟩ := BodyExpr.componentRun body
    have slot := slots.onlyChild trivial run body
      (fun _ => by rw [BodyLimits.Occurrence.visit.eq_def]; rfl) (.here child)
    have site := expectedSite checked
    rw [scanner] at site
    change BodyLimits.site (scanCx { c with met := none }) x.sp = .ok () at site
    rw [← fresh] at site
    rw [← frame.finalState] at intrinsic
    rw [show n - charge c s = (n - charge c s - 1)+1 by omega]
    exact checkedComponent skip child ty item frame.recording slot site intrinsic
      (fun baseLayout => children caller child scanner checked baseLayout)

/-- The base is translated directly. The domain determines the key
check, and that check starts in the state returned by the base. -/
def IndexChildren (depth : Nat) (a : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (x key : SExpr) : Prop :=
  ∀ {base u result k}, (Check.exprAt d x none).run b = .ok (base,u) →
    BodyExpr.Domain result base.ty k →
    (∀ {σ q}, BodyExpr.Frame a.st b Γ a → ScanCx.toCx q = scanCx { a with met := none } →
      visit depth q n (.value x) = .ok () → lay a.st layDepth base.ty = some σ →
      ∃ t, tr n .empty Γ a x = .ok ⟨σ,t⟩) ∧
    EntryChild a Γ n d u key (some k) depth

/-- The checker finishes the key before it records the indexed result.
Protect a write anywhere in the base through both operations. -/
theorem indexBase {key mid raw u k arg y post}
    (run : (Check.exprAt (d+3) (.mk (.index x key) s) w).run b = .ok (v,z))
    (body : (Check.exprBodyAt (d+1) (.mk (.index x key) s) w).run b = .ok (raw,mid))
    (check : (Check.exprAt d key (some k)).run u = .ok (arg,mid))
    (site : InsideValue b u x y post) : InsideValue b z (.mk (.index x key) s) y post :=
  RhsSlots.insideFirst (rest := fun n => BodyLimits.Occurrence.visit n (.expr key)) run body
    (fun _ => by rw [BodyLimits.Occurrence.visit.eq_def]; rfl)
    (fun _ => BodyHistory.Slots.growsVisit)
    (((BodyHistory.Pass.step d).exprAt _ _).progress (b := true) check).during
    (fun apart h => ((BodyHistory.Slots.step d).exprAt _ _
      (BodyHistory.Slots.child.expr fun _ => apart) h check).1) site

/-- Use the recorded base layout to choose sequence or map indexing.
Only the key receives an expected type. -/
theorem checkedIndex {base k arg key mid t}
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (child : (Check.exprAt d x none).run b = .ok (base,mid))
    (dom : BodyExpr.Domain t base.ty k)
    (check : (Check.exprAt d key (some k)).run mid = .ok (arg,z))
    (active : b.record = true) (slot : TypeWrite.Survives c mid x.sp)
    (site : BodyLimits.site (scanCx c) x.sp = .ok ())
    (layout : lay c.st layDepth t = some σ)
    (baseTerm : ∀ {ρ}, lay c.st layDepth base.ty = some ρ →
      ∃ a, tr n .empty Γ { c with met := mark } x = .ok ⟨ρ,a⟩)
    (keyTerm : ∀ {κ}, lay c.st layDepth arg.ty = some κ →
      ∃ a, trAt n .empty Γ { c with met := mark } κ key = .ok a) :
    ∃ r, tr (n+1) .empty Γ { c with met := mark } (.mk (.index x key) s) = .ok ⟨σ,r⟩ := by
  let a := { c with met := mark }
  obtain ⟨_,read,_,eq⟩ := TypeWrite.agreement child active slot
  rw [eq rfl] at read
  obtain ⟨ρ,baseLayout⟩ := BodyExpr.siteLayout (c := scanCx c) site read
  change lay a.st layDepth base.ty = some ρ at baseLayout
  obtain ⟨κ,keyLayout,kind⟩ := dom.layout baseLayout layout
  obtain ⟨t,first⟩ := baseTerm baseLayout
  obtain ⟨_,_,_,_,argTrace⟩ := BodyExpr.traceExpr check
  obtain ⟨l,last⟩ := keyTerm (argTrace.expectedLayout.trans keyLayout)
  change tr _ .empty Γ a x = .ok ⟨ρ,t⟩ at first
  change trAt _ .empty Γ a κ key = .ok l at last
  change ∃ u, tr _ .empty Γ a _ = .ok ⟨_,u⟩
  have bypass : a.wantAtRec a.unit s = none ∨
      ∃ dst, a.wantAtRec a.unit s = some dst ∧ (a.met != some (a.unit,s.lo,s.hi)) = false :=
    skipMeeting skip
  rcases bypass with plain | ⟨_,hit,off⟩
  · exact BodyExpr.indexValue plain kind first last
  · rw [tr,hit]
    cases kind <;> simp [off,first,last,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]

theorem rhsIndex {key : SExpr} (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.index x key) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (slots : RhsSlots c b z (.mk (.index x key) s))
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.index x key) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : IndexChildren depth { c with met := mark } Γ (n - charge c s - 1) (d-3) b x key) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.index x key) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,room,q,scanner,budget,ok⟩ := operandScan mark fresh frame seen
  have left : visit depth q (valueBudget q n s) (.value x) = .ok () :=
    Edge.passes (d := depth) (child := .job q (valueBudget q n s) (.value x))
      .index (.left (atType := false)) ok
  have right : expected depth q (valueBudget q n s) key = .ok () :=
    Edge.passes (d := depth) .index (.right (atType := false)) ok
  rw [budget] at left right
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨base,u,k,arg,child,dom,check⟩ := BodyExpr.indexRun body
    obtain ⟨baseTerm,keyTerm⟩ := children child dom
    have slot := slots trivial (indexBase run body check (.here child))
    have site : BodyLimits.site q.toCx x.sp = .ok () := by
      cases depth with
      | zero => contradiction
      | succ i => exact (valueSite (d := i) left).1
    rw [scanner] at site
    change BodyLimits.site (scanCx { c with met := none }) x.sp = .ok () at site
    rw [← fresh] at site
    rw [← frame.finalState] at intrinsic
    rw [show n - charge c s = (n - charge c s - 1)+1 by omega]
    exact checkedIndex skip child dom check frame.recording slot site intrinsic
      (fun ly => baseTerm caller scanner left ly)
      (fun ly => keyTerm (caller.transport (BodyExpr.exprPreserves child)) check scanner right ly)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
