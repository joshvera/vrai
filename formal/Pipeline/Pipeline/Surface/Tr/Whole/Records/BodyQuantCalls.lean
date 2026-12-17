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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
