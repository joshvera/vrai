import Pipeline.Surface.Tr.Whole.Records.JointTrace
import Pipeline.Surface.Tr.Whole.Records.BodyQuantParent
import Pipeline.Surface.Tr.Whole.Records.BodyQuantLiterals
import Pipeline.Surface.Tr.Whole.Records.BodyQuantProbe
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutSound

/-! F0019, #440. Assemble the quantified action children at the
statement family's reached tails and draws. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyStmt (Separate)
open BodyLimits (RequestRoots)

variable {st : St} {rs : RequestRoots st} {S : Ty}

/-- A domain in the pending queue has no single-visit certificate.
In particular a zero candidate here does not establish BodyFuel. -/
theorem domainInconclusive {w : Joint.Work} {b : SBinder} (site : w.part = .domain b) :
    Joint.problem st w = some (.inconclusive w.pos) ∧
      ∀ ws n xs, ¬ Joint.Visits st (w :: ws) n xs := by
  have hazard : Joint.singleVisit st w = false := by
    simp [Joint.singleVisit, site]
  exact ⟨by simp [Joint.problem, hazard], fun _ _ _ h => h.noUnsafe (.here hazard)⟩

structure RandomInputs (d l k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (state : Check.Ty)
    (before after : St) (x : _root_.Surface.Ident) (set : SExpr)
    (ss : List SStmt) (tail : SExpr) (bsp : Span) (τ : Ty) : Prop where
  domain : ∀ i a m t, d = i+1 → (Check.exprAt i set none).run before = .ok (a,m) →
    a.ty = .set t → BodyLimits.Scanned l (BodyStmt.scanCx cx) k (.value set) →
    BodyStmt.Frame m Γ cx ∧ ∃ σ u, Front.lay cx.st Front.layDepth t = some σ ∧
      tr k Φ Γ cx set = .ok ⟨.set σ,u⟩
  body : ∀ t σ m s u a y,
    (Check.valueDomainAt d set none false).run before = .ok (t,m) →
    Front.lay cx.st Front.layDepth t = some σ → Check.enter.run m = .ok ((),s) →
    (Check.bind x.text t).run s = .ok ((),u) →
    (Check.blockAt d (.mk ss tail bsp) (some state)).run u = .ok (a,y) →
    Check.leave.run y = .ok ((),after) →
    BodyStmt.Frame u (Γ.extend (cx.name x.text) σ) (cx.bind x.text) →
    Separate (cx.bind x.text) →
    BodyLimits.Scanned l (BodyStmt.scanCx cx) k (.block false (.mk ss tail bsp)) →
    ∃ r, trBlock k Φ (Γ.extend (cx.name x.text) σ) (cx.bind x.text) ss tail = .ok ⟨τ,r⟩

/-- The unhandled tails exclude both any and random. The selected
continuation is the one for the action's state type. -/
def ActionInputs (rs : RequestRoots st) (S : Ty) : Prop :=
  ∀ {b e z n Γ c σ},
    BodyStmt.ActionReached rs (checkDepth-1) rs.state b [] e z n Γ c
      (Alg.act .empty S) (Out.top S) →
    BodySound.PendingStep (checkDepth-2) b e → Front.lay st Front.layDepth rs.state = some σ →
    match e with
    | .mk (.any whole body) _ =>
      (∀ s, Check.enter.run b = .ok ((),s) →
        AnyInputs rs 999 (checkDepth-3) s whole (n-2) .empty Γ c) ∧
      AnyBodyInputs rs (checkDepth-3) rs.state b z whole body (n-2) Γ c
        (Alg.act .empty S) (Out.top S)
    | .mk (.random x set (.mk ss tail pos)) _ =>
      RandomInputs (checkDepth-2) 999 (n-1) .empty Γ c rs.state b z x set ss tail pos σ
    | _ => BodyStmt.TailChildren Γ c (Alg.act .empty S) (Out.top S) rs.state σ
        (checkDepth-2) n b z e

theorem actionChildren (selected : BodyLimits.roots st = .ok rs)
    (children : ActionInputs rs S) : BodyStmt.PendingChildren rs S := by
  intro b e z n Γ c σ here pending layout
  have step := children here pending layout
  split at step
  · exact scannedAny (d := checkDepth-3) selected here step.1 step.2
  · have room := (here.site.scannedTail selected).actionRoom
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt room)
    exact scannedRandom (d := checkDepth-2) (l := 999) (k := k)
      here.site.path.separate step.domain step.body
  · exact step

open BodyStmt (StmtReached Draw Probe scanCx InlineChild Maps)
open BodyLimits (Scanned)

/-- For a statement draw the expression supplies its checked post-frame
and element layout. A maps call supplies its two operands and pick reads.
The invocation rule belongs to the action-call induction. -/
structure BindingInputs (rs : RequestRoots st) (S : Ty) : Prop where
  invoke : ∀ {d b p ann e s xs tail j Γ c w call z recv args},
    StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail (j+2) Γ c →
    ¬ Draw p e → Probe d b ann e w (some call) z →
    calledAction c e = some (call.key,recv,args) →
    Scanned 1000 (scanCx c) (j+2) (.action e) →
    ∃ σ, Front.lay st Front.layDepth call.state = some σ ∧ z.within = b.within ∧
      BodyEntry.Scope z Γ c ∧
      InlineChild .empty Γ c (j+1) (Alg.act .empty S) call.key recv args σ
  draw : ∀ {d b ann s xs tail n Γ c w z v u t} {x one : Ident} {path pat pos fn arg sp},
    StmtReached rs true (d+1) b (.let_ (.mk (.path ⟨[x],path⟩) pat) ann
      (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk none arg]) sp) s :: xs) tail n Γ c →
    one.text = "one_of" → (ann.mapM (Check.tyAt d)).run b = .ok (w,z) →
    (Check.exprAt d arg (w.map Check.Ty.set)).run z = .ok (v,u) → v.ty = .set t →
    ∃ σ, Front.lay st Front.layDepth t = some σ ∧ BodyStmt.Frame u Γ c ∧
      ((¬ ∃ keys vals, Maps arg keys vals) → Scanned 1000 (scanCx c) n (.value arg) →
        ∃ t, tr n .empty Γ c arg = .ok ⟨.set σ,t⟩) ∧
      (∀ keys vals, Maps arg keys vals →
        Scanned 1000 (scanCx c) (n-1) (.value keys) →
        Scanned 1000 (scanCx c) (n-1) (.value vals) →
        ∃ (kt vt : Ty) (u : Tm .empty Γ (.set kt)) (w : Tm .empty Γ (.set vt)),
          σ = .map kt vt ∧ tr (n-1) .empty Γ c keys = .ok ⟨.set kt,u⟩ ∧
          tr (n-1) .empty Γ c vals = .ok ⟨.set vt,w⟩ ∧
          PickInputs 1000 (n-1) .empty Γ (scanCx c) c vt keys vals u)

theorem bindingChildren (children : BindingInputs rs S) :
    BodyStmt.ActionLetChildren rs (Alg.act .empty S) where
  invoke := children.invoke
  draw := by
    intro d b ann s xs tail n Γ c w z v u t x one path pat pos fn arg sp here name read expr set
    obtain ⟨σ,lay,frame,term,draw⟩ := children.draw here name read expr set
    refine ⟨σ,lay,frame.owner.trans here.frame.owner.symm,frame.scope,term,?_⟩
    intro keys vals pair scan
    exact scannedDraw scan (draw keys vals pair)

open BodyExpr (ExprReached Descent Pending Ready)

/-- At the remaining expression cases, pass the induction hypothesis on
exactly as the shared induction supplies it. The collection cases take
scan and lookup evidence and the smaller operand obligations. -/
structure ValueInputs (rs : RequestRoots st) (c : Cx) : Prop extends BodyExpr.Observations rs c where
  meet : ∀ {i b e w r u v z n Φ Γ τ},
    ExprReached rs (i+1) b e w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit e.sp ≠ none → Ready (n+1) Φ Γ c e τ
  row : ∀ {i b p args gs base s w r u v z n Φ Γ τ},
    ExprReached rs (i+1) b (.mk (.struct p args gs base) s) w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit s = none → ¬ Pending c r.ty (.struct p args gs base) →
    ∃ k id name fs ts, n = k+1 ∧ τ = Front.tupTy ts ∧
      Families.Records.Layout c s id name fs ts ∧ BodyExpr.RowChildren Φ Γ c k fs ts gs base
  remaining : ∀ {i b e w r u v z n Φ Γ τ},
    ExprReached rs (i+1) b e w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit e.sp = none → Pending c r.ty e.k →
    match e with
    | .mk (.quant .all whole (.mk ss tail pos)) _ =>
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k, i = d+1 → n = k+1 →
          BooleanInputs rs j d k Φ Γ c b whole ss tail pos
    | .mk (.quant .exists_ whole (.mk ss tail pos)) _ =>
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k, i = d+1 → n = k+1 →
          BooleanInputs rs j d k Φ Γ c b whole ss tail pos
    | .mk (.setOf value whole filter) sp => BodyStmt.TypeWrite.Survives c z sp ∧
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k, i = d+1 → n = k+1 →
          ProjectionInputs rs j d k Φ Γ c b u whole value filter w
    | .mk (.quant .choose whole (.mk ss tail bsp)) _ =>
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k x path pos dom binder, i = d+1 → n = k+1 →
          whole = [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] →
          ChooseChildren j d k Φ Γ c b u x path pos dom binder ss tail bsp τ
    | .mk (.quant .sum whole (.mk ss tail bsp)) _ =>
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d k x path pos dom binder, i = d+1 → n = k+1 →
          whole = [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] →
          SumChildren j d k Φ Γ c b u x path pos dom binder ss tail bsp
    | .mk (.mapOf key value whole) sp => BodyStmt.TypeWrite.Survives c z sp ∧
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧
          MapProjectionInputs rs j i n Φ Γ c b u whole key value w
    | .mk (.set xs) sp => BodyStmt.TypeWrite.Survives c z sp ∧
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧
          ∀ d, i = d+1 → xs ≠ [] → SetChildren st d j n Φ Γ c b u xs w r
    | .mk (.map pairs) sp => BodyStmt.TypeWrite.Survives c z sp ∧
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ MapChildren st i j n Φ Γ c b u pairs w r
    | .mk (.binary .in_ a domain) _ =>
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧
          ∀ d, i = d+1 → ProbeRun d b a domain u → ProbeChildren j (n-1) Φ Γ c a domain
    | _ => Ready (n+1) Φ Γ c e τ

theorem ValueInputs.cases {c : Cx} (inputs : ValueInputs rs c) : BodyExpr.Cases rs c where
  toObservations := inputs.toObservations
  meet := inputs.meet
  row := inputs.row
  remaining := by
    intro i b e w r u v z n Φ Γ τ here go plain pending
    have children := inputs.remaining here go plain pending
    split at children
    · obtain ⟨j,scan,inputs⟩ := children
      exact scannedBoolean true here plain scan inputs
    · obtain ⟨j,scan,inputs⟩ := children
      exact scannedBoolean false here plain scan inputs
    · obtain ⟨keep,j,scan,inputs⟩ := children
      exact scannedSet here plain keep scan inputs
    · obtain ⟨j,scan,inputs⟩ := children
      exact scannedChoose here plain scan inputs
    · obtain ⟨j,scan,inputs⟩ := children
      exact scannedSum here plain scan inputs
    · obtain ⟨keep,j,scan,inputs⟩ := children
      exact scannedMapProjection here plain keep scan inputs
    · obtain ⟨keep,j,scan,items⟩ := children
      exact scannedSetLiteral here plain keep scan items
    · obtain ⟨keep,j,scan,pairs⟩ := children
      exact scannedMapLiteral here plain keep scan pairs
    · obtain ⟨j,scan,operands⟩ := children
      exact scannedMembership here plain scan operands
    · exact children

structure ExpressionInputs (rs : RequestRoots st) : Prop where
  cases : ∀ {step d b ss tail n Γ c}, StmtReached rs step d b ss tail n Γ c → ValueInputs rs c
  probe : ∀ {d b e n Γ c u},
    StmtReached rs true (d+1) b [] e (n+1) Γ c → BodySound.CallForm e →
    (Check.actionCallAt d e).run b = .ok (none,u) →
    BodyExpr.Preserves b u ∧ calledAction c e = none

theorem expressionChildren (inputs : ExpressionInputs rs) : BodySound.Expressions rs where
  cases := fun site => (inputs.cases site).cases
  probe := inputs.probe

/-- The selected state fixes both action continuations. The layout
induction supplies the state predicate given its computed range bounds.
Other pending cases and the local children are still premises. -/
theorem soundOfChildren
    (bounds : ∀ {p : Input} {rs : RequestRoots p.st}, BodySound.Selected p rs →
      BodyLayout.Remaining (BodyLimits.stateScope p.st rs.initial.unit) 400 rs.state)
    (families : ∀ {p : Input} {rs : RequestRoots p.st}, BodySound.Selected p rs →
      Front.lay p.st Front.layDepth rs.state = some p.S →
      ExpressionInputs rs ∧ BodyStmt.LetLookups rs ∧ BodyStmt.RhsChildren rs .empty ∧
      BindingInputs rs p.S ∧ ActionInputs rs p.S) :
    Sound (BodySound.checkedBodies BodyLayout.Source) := by
  apply BodyLayout.families bounds
  intro p rs selected lay
  obtain ⟨inputs,laws,rhs,bindings,actions⟩ := families selected lay
  have expr := expressionChildren inputs
  exact ⟨expr,BodyStmt.remainder selected.selected expr laws rhs
    (bindingChildren bindings) (actionChildren selected.selected actions)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
