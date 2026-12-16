import Pipeline.Surface.Tr.RangeState.Range
import Pipeline.Surface.Tr.Domains.Interval
import Std.Do
import Std.Tactic.Do

/-! The interval and the generated invariant use the same endpoints.
The action has no receiver. It binds the selected field by shorthand. -/

namespace Pipeline.Surface.Tr.RangeState
open _root_.Surface TypedTLA Std.Do
open Fragment.Preservation.Domains (Interval)

def ident (x : String) (sp : Span) : Ident := ⟨x,sp⟩
def path (x : String) (sp : Span) : _root_.Surface.Path := ⟨[ident x sp],sp⟩
def make (b : Bounds) (owner field outer : Span) (v : Option SExpr) : SExpr :=
  .mk (.struct (path b.owner owner) [] [(ident b.field field,v)] none) outer

structure InitSites where
  name : Span
  lo : Span
  hi : Span
  range : Span
  binder : Span
  owner : Span
  field : Span
  record : Span
  inner : Span
  outer : Span

def InitSites.interval (i : InitSites) (b : Bounds) : Interval :=
  ⟨ident b.field i.name,i.name,i.name,.lit b.lo i.lo,.lit b.hi i.hi,true,i.range,i.binder⟩

def InitSites.expr (i : InitSites) (b : Bounds) : SExpr :=
  .mk (.any [(i.interval b).binder] (.block (.mk []
    (make b i.owner i.field i.record none) i.inner))) i.outer

def lookupTy (st : Check.St) (sp : Span) := st.tyAt.get? (0,sp.lo,sp.hi)

structure InitReads (cx : Cx) (id : Nat) (i : InitSites) : Prop where
  pat : cx.patTyRec 0 i.name = some .int
  lo : lookupTy cx.st i.lo = some .int
  hi : lookupTy cx.st i.hi = some .int
  record : lookupTy cx.st i.record = some (.def_ id)

def first (b : Bounds) (x : Var) : Ta .empty Closed .int :=
  Ta.oneOf x b.domain (Ta.ret ⟨.var x,.var (by simp [TyEnv.extend])⟩)

variable {cx : Cx} {b : Bounds} {id : Nat} {i : InitSites}

theorem record {env : TyEnv} {owner field sp : Span} {v : Option SExpr}
    {t : T env .int} {k}
    (h : Layout cx.st b id) (u : cx.unit = 0) (ty : lookupTy cx.st sp = some (.def_ id))
    (built : trFields k .empty env cx [⟨b.field,b.range⟩] [.int] [(ident b.field field,v)] none =
      .ok [⟨.int,t⟩]) :
    tr (k+1) .empty env cx (make b owner field sp v) = .ok ⟨.int,t⟩ := by
  have checked : cx.checkTy sp = .ok (.def_ id) := by
    unfold lookupTy at ty
    rw [Cx.checkTy,h.read cx rfl u,ty]; rfl
  have lay : cx.lay (.def_ id) = .ok .int := by rw [Cx.lay,h.lay]; rfl
  unfold make
  rw [tr.eq_def]
  simp only [h.wantAt cx rfl,checked,Bind.bind,Except.bind,lay,h.slot]
  change (do let fs ← trFields k .empty env cx [⟨b.field,b.range⟩] [.int]
               [(ident b.field field,v)] none
             return (⟨.int,← (← tupOf [.int] fs).at? .int "a struct"⟩ : STm .empty env)) = _
  rw [built]
  rfl

theorem initRecord (h : Layout cx.st b id) (u : cx.unit = 0) (r : InitReads cx id i) :
    let x := cx.name b.field
    let env := Closed.extend x .int
    trBlockA 996 .empty env (cx.bind b.field) _ (Alg.act .empty .int) (Out.top .int) []
      (make b i.owner i.field i.record none) =
        .ok (Ta.ret ⟨.var x,.var (by simp [env,TyEnv.extend])⟩) := by
  intro x env
  let t : T env .int := ⟨.var x,.var (by simp [env,TyEnv.extend])⟩
  have built : trFields 993 .empty env (cx.bind b.field) [⟨b.field,b.range⟩] [.int]
      [(ident b.field i.field,none)] none = .ok [⟨.int,t⟩] := by
    rw [trFields]
    simp only [List.zip_cons_cons,List.zip_nil_left,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil,List.find?_cons,ident,beq_self_eq_true,
      Cx.bind,Cx.bindVar,List.lookup_cons]
    have ok : env (cx.name b.field) = some .int := by simp [env,x,TyEnv.extend]
    have var : varAt (Φ := .empty) (Γ := env) (cx.name b.field) .int = .ok t := by
      unfold varAt Tm.var
      split <;> simp_all only [Option.some.injEq, reduceCtorEq]
      subst_vars
      rfl
    simp only [var]
    rfl
  have term := record (owner := i.owner) (cx := cx.bind b.field) h u r.record built
  rw [trBlockA.eq_def]
  change trA 995 .empty env (cx.bind b.field) _ (Alg.act .empty .int) (Out.top .int)
    (make b i.owner i.field i.record none) = _
  rw [trA.eq_def]
  change (do let v ← tr 994 .empty env (cx.bind b.field) (make b i.owner i.field i.record none)
             (Out.top (Φ := .empty) .int).k env v) = _
  rw [term]; rfl

theorem initial (h : Layout cx.st b id) (u : cx.unit = 0) (r : InitReads cx id i) :
    trBlockA 1000 .empty Closed cx _ (Alg.act .empty .int) (Out.top .int) [] (i.expr b) =
      .ok (first b (cx.name b.field)) := by
  have dom : binderDom 997 .empty Closed cx i.name (i.interval b).domain =
      .ok (⟨.set .int,b.domain⟩,.int,false) := by
    have lo := literal (n := b.lo) (sp := i.lo) (k := 993) (env := Closed) h u r.lo
    have hi := literal (n := b.hi) (sp := i.hi) (k := 993) (env := Closed) h u r.hi
    rw [binderDom]
    simp only [Interval.domain,InitSites.interval,Fragment.Preservation.Domains.Endpoint.expr,
      u,r.pat]
    rw [tr.eq_def]
    simp only [h.wantAt cx rfl]
    unfold lit at lo hi
    rw [lo,hi]; rfl
  have body := initRecord h u r
  dsimp only at body
  rw [trBlockA.eq_def]
  change trA 999 .empty Closed cx _ (Alg.act .empty .int) (Out.top .int) (i.expr b) = _
  rw [trA.eq_def]
  change trAny 998 .empty Closed cx _ (Alg.act .empty .int) (Out.top .int)
    [(i.interval b).binder] (.block (.mk [] (make b i.owner i.field i.record none) i.inner)) = _
  rw [trAny.eq_def]
  have skip : mapsBinder (i.interval b).binder = none := rfl
  simp only [Interval.binder] at skip ⊢
  simp only [skip]
  change (do
    let (d,c,_) ← binderDom 997 .empty Closed cx i.name (i.interval b).domain
    let t ← setElem "a choice's domain" d.ty
    let d ← d.at (.set t) "a choice's domain"
    let (v,lets,inner) ← bindPat (Φ := .empty) 997 cx (i.interval b).pat c t
    return Ta.oneOf v d (← wrapLetsA (Alg.act .empty .int) lets (Closed.extend v t) fun env =>
      trAny 997 .empty env inner _ (Alg.act .empty .int) (Out.top .int) []
        (.block (.mk [] (make b i.owner i.field i.record none) i.inner)))) = _
  rw [dom]
  change (do
    let a ← trAny 997 .empty (Closed.extend (cx.name b.field) .int) (cx.bind b.field) _
      (Alg.act .empty .int) (Out.top .int) []
      (.block (.mk [] (make b i.owner i.field i.record none) i.inner))
    pure (Ta.oneOf (cx.name b.field) b.domain a)) = _
  rw [trAny.eq_def]
  simp only [body]
  rfl

end Pipeline.Surface.Tr.RangeState
