import Pipeline.Surface.Tr.Whole.Records.BodyExprCases
import Pipeline.Surface.Tr.Whole.Records.BodyQuantMethods
import Pipeline.Surface.Tr.Whole.Records.BodyStmtTypes

/-! F0019, #440. Plain collection calls and their reached arguments. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyExpr (Ready readyOfValue)
open BodyLimits (Scanned AtTypeScan RequestRoots)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d j : Nat} {sp : Span}
  {kt vt τ : Ty} {st before after z : St} {rs : RequestRoots st}
  {l r : SExpr} {want : Option Check.Ty} {raw v : V}

theorem setLayout {t : Check.Ty}
    (layout : Front.lay st Front.layDepth (.set t) = some τ) :
    ∃ σ, τ = .set σ ∧ Front.lay st Front.layDepth t = some σ := by
  rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay] at layout
  cases read : Front.lay st (Front.layDepth-1) t with
  | none => rw [read] at layout; contradiction
  | some σ =>
    rw [read] at layout
    cases layout
    exact ⟨σ,rfl,BodyExpr.layoutMore (Nat.sub_le ..) read⟩

theorem mapLayout {st : St} {a b : Check.Ty} {τ : Ty}
    (layout : Front.lay st Front.layDepth (.map a b) = some τ) :
    ∃ σ ξ, τ = .map σ ξ ∧ Front.lay st Front.layDepth a = some σ ∧
      Front.lay st Front.layDepth b = some ξ := by
  rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay] at layout
  cases left : Front.lay st (Front.layDepth-1) a with
  | none => rw [left] at layout; contradiction
  | some σ =>
    rw [left] at layout
    cases right : Front.lay st (Front.layDepth-1) b with
    | none => rw [right] at layout; contradiction
    | some ξ =>
      rw [right] at layout
      cases layout
      exact ⟨σ,ξ,rfl,BodyExpr.layoutMore (Nat.sub_le ..) left,
        BodyExpr.layoutMore (Nat.sub_le ..) right⟩

/-- The checker has only an intrinsic contains_key rule. A declared
method, including a function named contains, dispatches first. -/
theorem containsKey {key : SExpr} {label : Option _root_.Surface.Ident}
    {m : Span} {a b : Check.Ty} (plain : cx.wantAtRec cx.unit sp = none)
    (receiver : cx.checkTy r.sp = .ok (.map a b))
    (builtin : cx.resAtRec cx.unit m = none)
    (term : ∃ t, tr k Φ Γ cx r = .ok ⟨.map kt vt,t⟩)
    (probe : ∃ u, trAt k Φ Γ cx kt key = .ok u) :
    Ready (k+2) Φ Γ cx (.mk (.method r ⟨"contains_key",m⟩ [.mk label key]) sp) .bool := by
  obtain ⟨t,recv⟩ := term
  obtain ⟨u,arg⟩ := probe
  apply readyOfValue (by rintro ⟨_,h⟩; cases h)
  refine ⟨Tm.mem u (Tm.mapDom t),?_⟩
  rw [tr,plain,trMethod.eq_def]
  simp only [receiver,readsHandler,Bind.bind,Except.bind,pure,Except.pure]
  have skip : ("contains_key" == "len") = false := by decide
  split <;> simp only [skip,Bool.false_eq_true,↓reduceIte,recv,builtin,castMethod,
    List.getElem?_cons_zero,arg,STm.at,Tm.at?,↓reduceDIte,Tm.cast] <;> rfl

theorem mapsValue {id path call : Span} {a b : Option _root_.Surface.Ident}
    (plain : cx.wantAtRec cx.unit sp = none) (builtin : cx.resAtRec cx.unit path = none)
    (keys : ∃ u, tr k Φ Γ cx l = .ok ⟨.set kt,u⟩)
    (values : ∃ v, tr k Φ Γ cx r = .ok ⟨.set vt,v⟩) :
    Ready (k+2) Φ Γ cx (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call)
      [.mk a l,.mk b r]) sp) (.set (.map kt vt)) := by
  obtain ⟨u,left⟩ := keys
  obtain ⟨v,right⟩ := values
  apply readyOfValue (by rintro ⟨_,h⟩; cases h)
  refine ⟨Tm.setMaps u v,?_⟩
  rw [tr,plain,trCall]
  simp only [builtin,Bind.bind,Except.bind,pure,Except.pure,List.map_cons,List.map_nil,
    left,right,STm.at,Tm.at?,↓reduceDIte,Tm.cast] <;> rfl

set_option maxHeartbeats 1200000 in
/-- Dispatch a user-defined contains or contains_key before considering
builtins. Only the method invocation is left to the call induction. -/
theorem declaredContains {method : _root_.Surface.Ident} {args : List SArg}
    {key : String} {t : Check.Ty} {recv : STm Φ Γ}
    (name : method.text = "contains" ∨ method.text = "contains_key")
    (plain : cx.wantAtRec cx.unit sp = none)
    (receiver : cx.checkTy r.sp = .ok t) (allowed : readsHandler cx t = .ok ())
    (term : tr k Φ Γ cx r = .ok recv)
    (resolve : cx.resAtRec cx.unit method.span = some (.fn key))
    (invoke : ∃ a, inlineFn k Φ Γ cx key (some recv) (some r) args = .ok ⟨τ,a⟩) :
    BodyExpr.Ready (k+2) Φ Γ cx (.mk (.method r method args) sp) τ := by
  have skip : (method.text == "len") = false := by
    rcases name with h | h <;> rw [h] <;> decide
  obtain ⟨a,hit⟩ := invoke
  apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
  refine ⟨a,?_⟩
  rw [tr,plain,trMethod.eq_def]
  simp only [receiver,allowed,Bind.bind,Except.bind,pure,Except.pure]
  split <;> simp only [skip,Bool.false_eq_true,↓reduceIte,term,resolve,hit] <;> rfl

variable {id path call : Span} {args : List SArg} {method : _root_.Surface.Ident}

/-- The two recursive hypotheses start at the checker's actual states,
with the element layouts determined by the checked return type. -/
def MapsChildren (st : St) (d j k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx)
    (before after : St) (args : List SArg) : Prop :=
  ∀ l r u mid v a b σ ξ, args = [.mk none l,.mk none r] →
    (Check.exprAt d l none).run before = .ok (u,mid) →
    (Check.exprAt d r none).run mid = .ok (v,after) →
    u.ty = .set a → v.ty = .set b →
    Front.lay st Front.layDepth a = some σ → Front.lay st Front.layDepth b = some ξ →
    Scanned j cx k (.value l) → Scanned j cx k (.value r) →
    (∃ t, tr k Φ Γ cx l = .ok ⟨.set σ,t⟩) ∧ (∃ t, tr k Φ Γ cx r = .ok ⟨.set ξ,t⟩)

/-- The scan fixes the two-argument route. Its checker result is a set,
so a width probe cannot use this call as its fixed-width operand. -/
theorem mapsNotWidth
    (plain : cx.wantAtRec cx.unit sp = none)
    (scan : Scanned (j+1) cx (k+1)
      (.value (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call) args) sp)))
    (run : (Check.exprBodyAt (d+1)
      (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call) args) sp) want).run before =
        .ok (raw,after)) : Check.isBv raw.ty ≠ true := by
  obtain ⟨_,_,a,l,b,r,rfl,_⟩ := mapsScan plain scan
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  cases d with
  | zero => rw [Check.callExprAt.eq_1] at run; contradiction
  | succ i =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,result⟩ := mapsRun run
    rw [result]
    simp [Check.isBv]

/-- Use the intrinsic result layout to translate both sets at the
actual states threaded through the maps call. -/
theorem mapsAtUse
    (here : BodyExpr.BodyUse rs (d+1) before
      (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call) args) sp)
      want raw after v z (k+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (scan : Scanned (j+1) cx (k+1)
      (.value (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call) args) sp)))
    (children : ∀ i, d = i+1 → MapsChildren st i j (k-1) Φ Γ cx before after args) :
    Ready (k+1) Φ Γ cx (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call) args) sp) τ := by
  obtain ⟨room,absent,a,l,b,r,rfl,ls,rs'⟩ := mapsScan plain scan
  have check := here.finish.body
  rw [Check.exprBodyAt.eq_def] at check
  simp only [_root_.Surface.Expr.k] at check
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by
    rintro rfl
    rw [Check.callExprAt.eq_1] at check
    contradiction)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨rfl,rfl,u,mid,w,x,y,left,right,keys,vals,result⟩ := mapsRun check
  have layout := (here.finish.layout st Front.layDepth).symm.trans here.layout
  rw [result] at layout
  obtain ⟨_,rfl,inner⟩ := setLayout layout
  obtain ⟨σ,ξ,rfl,keyTy,valTy⟩ := mapLayout inner
  obtain ⟨first,last⟩ := children i rfl l r u mid w x y σ ξ rfl left right keys vals
    keyTy valTy ls rs'
  exact mapsValue plain absent first last

/-- Specialize the body translation to a full checker visit. -/
theorem scannedMaps
    (here : BodyExpr.ExprReached rs (d+1) before
      (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call) args) sp)
      want raw after v z (k+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (scan : Scanned (j+1) cx (k+1)
      (.value (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call) args) sp)))
    (children : ∀ i, d = i+1 → MapsChildren st i j (k-1) Φ Γ cx before after args) :
    Ready (k+1) Φ Γ cx (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call) args) sp) τ :=
  mapsAtUse here.useBody plain scan children

/-- The value scan paid for the site check before dispatch. A surviving
type write therefore supplies a layout for the receiver. -/
theorem scannedLayout {e : SExpr} {t : Check.Ty} (visit : Scanned j cx k (.value e))
    (read : cx.tyAtRec cx.unit e.sp = some t) :
    ∃ σ, Front.lay cx.st Front.layDepth t = some σ := by
  cases j with
  | zero => contradiction
  | succ _ =>
    unfold Scanned at visit
    obtain ⟨_,site,_⟩ := BodyLimits.splitRun visit
    exact BodyExpr.siteLayout site read

/-- Probing a Nat key, including a set of Nat, widens the source
expectation to Int. The translated key layout stays the same. -/
theorem probeLayout {e : SExpr} {x : Check.Ty} {a : V}
    (run : (Check.exprAt d e (some (Check.probeTy x))).run before = .ok (a,after))
    (layout : Front.lay st Front.layDepth x = some kt) :
    Front.lay st Front.layDepth a.ty = some kt := by
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
  apply trace.expectedLayout.trans
  apply Eq.trans _ layout
  rw [Check.probeTy.eq_def]
  split <;> rfl

/-- The expected-site scanner checks the magnitude on both routes.
The surviving type read ties the width it checked to the argument. -/
theorem scannedFits {e : SExpr} (scan : AtTypeScan j cx k e)
    (lit : BodyExpr.BVLiteral τ e) (read : BodyExpr.NumericRead cx e.sp τ) :
    BodyExpr.FitsLiteral τ e := by
  have valid : BodyLimits.literalCheck cx e.sp e.k = .ok () := by
    unfold AtTypeScan at scan
    obtain ⟨_,_,visit⟩ := BodyLimits.splitRun scan
    split at visit
    · exact (BodyLimits.splitRun visit).choose_spec.2
    · exact (BodyLimits.splitRun visit).choose_spec.2
    · cases j with
      | zero => contradiction
      | succ i =>
        obtain ⟨_,_,rest⟩ := BodyLimits.splitRun visit
        obtain ⟨_,_,check⟩ := BodyLimits.splitRun rest
        cases lit <;> exact check
  have fits : BodyLimits.validLiteral cx e.sp e.k = true := by
    cases h : BodyLimits.validLiteral cx e.sp e.k
    · rw [BodyLimits.literalCheck,h] at valid
      contradiction
    · rfl
  unfold BodyExpr.NumericRead at read
  cases lit <;>
    simp only [_root_.Surface.Expr.k,BodyLimits.validLiteral,
      BodyLimits.fitsMagnitude,bvAt,read,Bool.and_eq_true] at fits <;>
    exact fits

/-- A directly encoded fixed-width literal spends the expected-type
charge but never visits the child as a value. -/
theorem probeArgument {e : SExpr} (scan : AtTypeScan j cx k e)
    (read : BodyExpr.BVLiteral τ e → BodyExpr.NumericRead cx e.sp τ)
    (child : ¬ BodyExpr.BVLiteral τ e → ∃ a, trAt k Φ Γ cx τ e = .ok a) :
    ∃ a, trAt k Φ Γ cx τ e = .ok a := by
  by_cases lit : BodyExpr.BVLiteral τ e
  · cases k with
    | zero => contradiction
    | succ _ => exact lit.argument (scannedFits scan lit (read lit))
  · exact child lit

/-- Retain the exact receiver write and term across dispatch. The
declaration induction only sees a resolved call. The builtin argument
only sees the positional key, checked after this receiver. -/
def ContainsChildren (st : St) (d j k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx)
    (before after : St) (r : SExpr) (m : _root_.Surface.Ident) (args : List SArg)
    (τ : Ty) : Prop :=
  ∀ u mid, (Check.exprAt d r none).run before = .ok (u,mid) → Scanned j cx k (.value r) →
    BodyStmt.TypeWrite.Survives cx mid r.sp ∧
    ∀ σ, Front.lay st Front.layDepth u.ty = some σ → ∃ t : Tm Φ Γ σ,
      tr k Φ Γ cx r = .ok ⟨σ,t⟩ ∧
      (∀ decl, cx.resAtRec cx.unit m.span = some (.fn decl) →
        readsHandler cx u.ty = .ok () ∧
        ∃ a, inlineFn k Φ Γ cx decl (some ⟨σ,t⟩) (some r) args = .ok ⟨τ,a⟩) ∧
      ∀ key x y i a kt, cx.resAtRec cx.unit m.span = none → m.text = "contains_key" →
        args = [.mk none key] → u.ty = .map x y → d = i+1 →
        (Check.exprAt i key (some (Check.probeTy x))).run mid = .ok (a,after) →
        Front.lay st Front.layDepth a.ty = some kt →
        AtTypeScan j cx k key →
        (BodyExpr.BVLiteral kt key → BodyStmt.TypeWrite.Survives cx after key.sp) ∧
        (¬ BodyExpr.BVLiteral kt key → ∃ b, trAt k Φ Γ cx kt key = .ok b)

/-- Dispatch on the recorded receiver at the actual checker finish. -/
theorem containsAtUse
    (here : BodyExpr.BodyUse rs (d+1) before (.mk (.method r method args) sp)
      want raw after v z (k+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (name : method.text = "contains" ∨ method.text = "contains_key")
    (scan : Scanned (j+1) cx (k+1) (.value (.mk (.method r method args) sp)))
    (children : ∀ i, d = i+1 →
      ContainsChildren st i j (k-1) Φ Γ cx before after r method args τ) :
    Ready (k+1) Φ Γ cx (.mk (.method r method args) sp) τ := by
  obtain ⟨room,visit,route⟩ := containsScan name plain scan
  have check := here.finish.body
  rw [Check.exprBodyAt.eq_def] at check
  simp only [_root_.Surface.Expr.k] at check
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by
    rintro rfl
    rw [Check.methodExprAt.eq_1] at check
    contradiction)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨u,mid,recv⟩ := methodReceiver check
  obtain ⟨keep,translate⟩ := children i rfl u mid recv visit
  obtain ⟨a,hit,_,same⟩ := BodyStmt.TypeWrite.agreement recv here.recording keep
  obtain ⟨σ,layout⟩ := scannedLayout visit hit
  rw [here.finalState,same rfl] at layout
  obtain ⟨t,term,invoke,probe⟩ := translate σ layout
  have read : cx.checkTy r.sp = .ok u.ty := by rw [Cx.checkTy,hit,same rfl]; rfl
  rcases route with ⟨decl,found⟩ | ⟨none,eq,⟨x,y,record⟩,label,key,rfl,arg⟩
  · obtain ⟨allowed,call⟩ := invoke decl found
    exact declaredContains name plain read allowed term found call
  · have shape : u.ty = .map x y := by
      unfold BodyLimits.typed at record
      rw [hit,same rfl] at record
      exact Option.some.inj record
    obtain ⟨text,pos⟩ := method
    change text = "contains_key" at eq
    subst text
    obtain ⟨rfl,boolean,q,w,depth,checked⟩ := mapProbeRun check recv shape
    have result := (here.finish.layout st Front.layDepth).symm.trans here.layout
    rw [boolean] at result
    change some Ty.bool = some τ at result
    cases result
    rw [shape] at layout read
    obtain ⟨kt,vt,rfl,keyTy,_⟩ := mapLayout layout
    have target := probeLayout checked keyTy
    obtain ⟨keepKey,child⟩ := probe key x y q w kt none rfl rfl shape depth checked target arg
    refine containsKey plain read none ⟨t,term⟩ (probeArgument arg ?_ child)
    intro lit
    have record := (((BodyHistory.Pass.step _).exprAt _ _).run (b := true) recv).record.trans here.recording
    obtain ⟨_,hit,ok,_⟩ := BodyStmt.TypeWrite.agreement checked record (keepKey lit)
    unfold BodyExpr.NumericRead
    simp only [here.finalState,hit,Bind.bind,Option.bind,(BodyExpr.compatibleLayout ok).trans target]

/-- Specialize the body translation to a full checker visit. -/
theorem scannedContains
    (here : BodyExpr.ExprReached rs (d+1) before (.mk (.method r method args) sp)
      want raw after v z (k+1) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (name : method.text = "contains" ∨ method.text = "contains_key")
    (scan : Scanned (j+1) cx (k+1) (.value (.mk (.method r method args) sp)))
    (children : ∀ i, d = i+1 →
      ContainsChildren st i j (k-1) Φ Γ cx before after r method args τ) :
    Ready (k+1) Φ Γ cx (.mk (.method r method args) sp) τ :=
  containsAtUse here.useBody plain name scan children

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
