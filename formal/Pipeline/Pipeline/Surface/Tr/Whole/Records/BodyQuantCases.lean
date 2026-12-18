import Pipeline.Surface.Tr.Whole.Records.BodyQuantCalls
import Pipeline.Surface.Tr.Whole.Records.BodyQuantParent
import Pipeline.Surface.Tr.Whole.Records.BodyQuantLiterals
import Pipeline.Surface.Tr.Whole.Records.BodyQuantProbe

/-! F0019, #440. Connect quantified and collection values to the
remaining branches of the shared reached expression induction. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyLimits (RequestRoots Scanned)
variable {st : St} {rs : RequestRoots st}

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
          ∀ d, i = d+1 → ProbeRun d b a domain u → ProbeChildren d j (n-1) Φ Γ c b u a domain
    | .mk (.method recv m args) _ =>
        if m.text = "contains" ∨ m.text = "contains_key" then
          ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d, i = d+1 →
            ContainsChildren st d j (n-1) Φ Γ c b u recv m args τ
        else Ready (n+1) Φ Γ c e τ
    | .mk (.call (.mk (.path ⟨[⟨"maps",_⟩],_⟩) _) args) _ =>
        ∃ j, Scanned (j+1) c (n+1) (.value e) ∧ ∀ d, i = d+1 →
          MapsChildren st d j (n-1) Φ Γ c b u args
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
    · split at children
      · rename_i name
        obtain ⟨j,scan,operands⟩ := children
        exact scannedContains here plain name scan operands
      · exact children
    · obtain ⟨j,scan,operands⟩ := children
      exact scannedMaps here plain scan operands
    · exact children

open BodyStmt (StmtReached Draw Probe scanCx InlineChild Maps)
variable {S : Ty}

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
        ∀ i raw last left mid right kty vty, DrawCheck d z arg (w.map Check.Ty.set) v u
            keys vals i raw last left mid right kty vty →
          ∀ kt vt, σ = .map kt vt → Front.lay st Front.layDepth kty = some kt →
            Front.lay st Front.layDepth vty = some vt →
            ∃ (key : Tm .empty Γ (.set kt)) (val : Tm .empty Γ (.set vt)),
              tr (n-1) .empty Γ c keys = .ok ⟨.set kt,key⟩ ∧
              tr (n-1) .empty Γ c vals = .ok ⟨.set vt,val⟩ ∧
              PickInputs 1000 (n-1) .empty Γ (scanCx c) c vt keys vals key)

theorem bindingChildren (children : BindingInputs rs S) :
    BodyStmt.ActionLetChildren rs (Alg.act .empty S) where
  invoke := children.invoke
  draw := by
    intro d b ann s xs tail n Γ c w z v u t x one path pat pos fn arg sp here name read expr set
    obtain ⟨σ,lay,frame,term,draw⟩ := children.draw here name read expr set
    refine ⟨σ,lay,frame.owner.trans here.frame.owner.symm,frame.scope,term,?_⟩
    intro keys vals pair scan
    obtain ⟨i,raw,last,lhs,mid,rhs,kty,vty,checked⟩ := drawCheck pair expr
    obtain ⟨kt,vt,shape,kl,vl⟩ := checked.layouts set lay
    apply scannedDraw scan
    intro left right
    obtain ⟨key,val,first,second,picks⟩ := draw keys vals pair left right
      i raw last lhs mid rhs kty vty checked kt vt shape kl vl
    exact ⟨kt,vt,key,val,shape,first,second,picks⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
