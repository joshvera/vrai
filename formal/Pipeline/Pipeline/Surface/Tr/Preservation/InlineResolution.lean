import Pipeline.Surface.Tr.Preservation.ChoiceBridge

/-! # Experimental F0019 / #249, resolving action calls in tail position

Read the callee from the caller's resolution tables. Keep the callable key,
declaration unit, argument order and continuation through the inliner.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.InlineResolution
open _root_.Surface TypedTLA
open Pipeline.Surface.Front (CTy)

/-- An instance-specific resolution takes priority over the unit's entry. -/
inductive Found (cx : Cx) (p : Span) (key : String) : Prop where
  | instanceKey (hit : cx.st.monoRes.get? (cx.key,cx.unit,p.lo,p.hi) = some (.fn key))
  | unitKey (miss : cx.st.monoRes.get? (cx.key,cx.unit,p.lo,p.hi) = none)
      (hit : cx.st.resAt.get? (cx.unit,p.lo,p.hi) = some (.fn key))

variable {cx : Cx} {key : String} {p : Span}

theorem Found.read (found : Found cx p key) : cx.resAtRec cx.unit p = some (.fn key) := by
  unfold Cx.resAtRec
  cases found with
  | instanceKey hit => rw [hit] <;> rfl
  | unitKey miss hit => rw [miss,hit] <;> rfl

theorem wrong_instance {other : String}
    (hit : cx.st.monoRes.get? (cx.key,cx.unit,p.lo,p.hi) = some (.fn other))
    (ne : other ≠ key) : ¬ Found cx p key := by
  intro found
  have picked : Found cx p other := .instanceKey hit
  have eq := Option.some.inj (picked.read.symm.trans found.read)
  injection eq with same
  exact ne same

/-- The three call shapes recognized by calledAction. -/
inductive Site where
  | direct (path : _root_.Surface.Path) (atFn : Span)
  | generic (path : _root_.Surface.Path) (tys : List _root_.Surface.TypeExpr)
      (member : Ident) (atFn : Span)
  | method (recv : SExpr) (name : Ident)

def Site.span : Site → Span
  | .direct path _ | .generic path _ _ _ => path.span
  | .method _ name => name.span

def Site.receiver : Site → Option SExpr
  | .direct .. | .generic .. => none
  | .method recv _ => some recv

def Site.source (site : Site) (args : List SArg) (sp : Span) : SExpr :=
  match site with
  | .direct path atFn => .mk (.call (.mk (.path path) atFn) args) sp
  | .generic path tys member atFn => .mk (.call (.mk (.genericPath path tys (some member)) atFn) args) sp
  | .method recv name => .mk (.method recv name args) sp

structure Target where
  key : String
  decl : SFn
  unit : Nat

def Target.context (d : Target) (cx : Cx) : Cx :=
  { st := cx.st, unit := d.unit, key := d.key, fn := cx.freshScope d.key,
    stack := d.key :: d.decl.name.text :: cx.stack, recs := cx.recs, consts := cx.consts,
    tempDepth := cx.tempDepth, reserved := cx.live }

structure Definition (cx : Cx) (d : Target) : Prop where
  entry : cx.st.fnDefs.get? d.key = some (d.decl,d.unit)
  kind : d.decl.kind = .action

variable {d : Target} {site : Site} {Φ : FnTyEnv} {F : TyEnv → Type}

/-- No hypothesis on the translated receiver, arguments, or body. -/
theorem dispatch (k : Nat) (Γ : TyEnv) (alg : Alg Φ F) (out : Out Φ F)
    (args : List SArg) (sp : Span) (decl : Definition cx d) (found : Found cx site.span d.key) :
    trA (k+1) Φ Γ cx F alg out (site.source args sp) =
      inlineA k Φ Γ cx F alg d.key site.receiver args out := by
  have read := found.read
  cases site <;> simp only [Site.span] at read <;>
    simp only [Site.source,Site.receiver] <;> rw [trA.eq_def] <;>
    simp only [calledAction,read,decl.entry,decl.kind] <;> rfl

/-- Layout evidence is per checker type, including the receiver when present. -/
inductive Layouts (cx : Cx) : List CTy → List TypedTLA.Ty → Prop where
  | nil : Layouts cx [] []
  | cons {c t cs ts} (one : Front.lay cx.st Front.layDepth c = some t)
      (tail : Layouts cx cs ts) : Layouts cx (c :: cs) (t :: ts)

private theorem laid {c t} (h : Front.lay cx.st Front.layDepth c = some t) :
    cx.lay c = .ok t := by
  unfold Cx.lay
  rw [h] <;> rfl

variable {cs : List CTy} {ts : List TypedTLA.Ty}

theorem Layouts.params (ls : Layouts cx cs ts) : cs.mapM cx.lay = .ok ts := by
  induction ls with
  | nil => rfl
  | cons one _ ih =>
    rw [List.mapM_cons,laid (cx := cx) one,ih] <;> rfl

structure Ready (cx : Cx) (d : Target) (cs : List CTy) (ts : List TypedTLA.Ty)
    (ret : CTy) (result : TypedTLA.Ty) : Prop extends Definition cx d where
  callable : cx.st.callables.get? d.key = some (.action cs ret)
  ordinary : (cx.st.fxOps.lookup d.key).isSome = false
  fresh : cx.stack.contains d.key = false
  layouts : Layouts cx cs ts
  returns : Front.lay cx.st Front.layDepth ret = some result
  notNat : (ret == .nat) = false

variable {ret : CTy} {result : TypedTLA.Ty} {ss : List SStmt} {tail : SExpr} {outer : Span}

theorem Ready.lookup (ok : Ready cx d cs ts ret result) :
    actionOf cx d.key = .ok (d.decl,d.unit,cs,ret) := by
  unfold actionOf
  rw [ok.entry,ok.callable] <;> rfl

/-- Use a variable receiver directly. Evaluate a computed receiver once,
before any actual argument, at the original caller's typing context. -/
def withReceiver (k : Nat) (Γ : TyEnv) (cx : Cx) (alg : Alg Φ F) (out : Out Φ F)
    (d : Target) (recv : SExpr) (cs : List CTy) (ts : List TypedTLA.Ty)
    (args : List SArg) (ss : List SStmt) (tail : SExpr) : E (F Γ) := do
  let r ← tr k Φ Γ cx recv
  let callee := d.context cx
  match r.tm.e with
  | .var v =>
    bindParamsA k Φ Γ cx { callee with self := some v } F alg d.decl.params cs ts args out ss tail
  | _ =>
    let x := callee.temp "receiver"
    return alg.letAct x r.tm (← bindParamsA k Φ (Γ.extend x r.ty) cx
      { callee with self := some x } F alg d.decl.params cs ts args out ss tail)

/-- All argument expressions and the whole continuation are preserved.
Only a method consumes the first checker type and its layout. -/
theorem resolve (k : Nat) (Γ : TyEnv) (alg : Alg Φ F) (out : Out Φ F)
    (args : List SArg) (recv : Option SExpr) (ok : Ready cx d cs ts ret result)
    (body : d.decl.body = .mk ss tail outer) :
    inlineA (k+1) Φ Γ cx F alg d.key recv args out =
      match d.decl.selfParam,recv,ts with
      | some _,some e,_ :: rest => withReceiver k Γ cx alg out d e (cs.drop 1) rest args ss tail
      | none,none,pts =>
        bindParamsA k Φ Γ cx (d.context cx) F alg d.decl.params cs pts args out ss tail
      | _,_,_ => .error s!"translator: {d.decl.name.text}: self and the receiver do not match" := by
  have dest : natDest ret = .ok false := by
    unfold natDest
    rw [ok.notNat] <;> rfl
  have params := ok.layouts.params
  have returns := laid (cx := cx) ok.returns
  rw [inlineA.eq_def]
  simp only [ok.lookup,Bind.bind,Except.bind,ok.ordinary,ok.fresh,Bool.false_eq_true,
    ↓reduceIte,params,returns,dest,body]
  cases d.decl.selfParam <;> cases recv <;> cases ts <;> rfl

/-- Direct and generic free calls require no implicit state argument. -/
theorem free_call (k : Nat) (Γ : TyEnv) (alg : Alg Φ F) (out : Out Φ F)
    (args : List SArg) (sp : Span) (ok : Ready cx d cs ts ret result)
    (found : Found cx site.span d.key) (free : site.receiver = none)
    (noSelf : d.decl.selfParam = none) (body : d.decl.body = .mk ss tail outer) :
    trA (k+2) Φ Γ cx F alg out (site.source args sp) =
      bindParamsA k Φ Γ cx (d.context cx) F alg d.decl.params cs ts args out ss tail := by
  refine (dispatch (site := site) (k+1) Γ alg out args sp ok.toDefinition found).trans ?_
  rw [free,resolve k Γ alg out args none ok body,noSelf] <;> rfl

/-- A self method uses the caller's actual variable without allocating
a second receiver or shifting the ordinary argument list. -/
theorem self_call (k : Nat) (Γ : TyEnv) (alg : Alg Φ F) (out : Out Φ F)
    (args : List SArg) (name : Ident) (sp siteSpan : Span)
    {c t param v} (ok : Ready cx d (c :: cs) (t :: ts) ret result)
    (found : Found cx name.span d.key) (method : d.decl.selfParam = some param)
    (body : d.decl.body = .mk ss tail outer)
    (plain : cx.wantAtRec cx.unit siteSpan = none)
    (self : cx.self = some v) (bound : Γ v = some t) :
    trA (k+3) Φ Γ cx F alg out (.mk (.method (.mk .selfValue siteSpan) name args) sp) =
      bindParamsA (k+1) Φ Γ cx { d.context cx with self := some v } F alg
        d.decl.params cs ts args out ss tail := by
  let recv : SExpr := .mk .selfValue siteSpan
  have variableRead : Tm.var (Φ := Φ) (Γ := Γ) v = .ok ⟨t,.mk (.var v) (.var bound)⟩ := by
    unfold Tm.var
    split <;> rename_i he <;> rw [bound] at he
    · cases he
      rfl
    · contradiction
  have read : tr (k+1) Φ Γ cx recv = .ok ⟨t,.mk (.var v) (.var bound)⟩ := by
    unfold recv
    rw [tr,plain]
    simp only [self]
    exact variableRead
  have route := dispatch (site := .method recv name) (k+2) Γ alg out args sp ok.toDefinition found
  refine route.trans ?_
  change inlineA (k+1+1) Φ Γ cx F alg d.key (some recv) args out = _
  rw [resolve (k+1) Γ alg out args (some recv) ok body,method]
  change withReceiver (k+1) Γ cx alg out d recv cs ts args ss tail = _
  unfold withReceiver
  rw [read] <;> rfl

/-- The declaration alone cannot turn a free call into a method call. -/
theorem missing_receiver (k : Nat) (Γ : TyEnv) (alg : Alg Φ F) (out : Out Φ F)
    (args : List SArg) (sp : Span) {param} (ok : Ready cx d cs ts ret result)
    (found : Found cx site.span d.key) (free : site.receiver = none)
    (method : d.decl.selfParam = some param) (body : d.decl.body = .mk ss tail outer) :
    trA (k+2) Φ Γ cx F alg out (site.source args sp) =
      .error s!"translator: {d.decl.name.text}: self and the receiver do not match" := by
  refine (dispatch (site := site) (k+1) Γ alg out args sp ok.toDefinition found).trans ?_
  rw [free,resolve k Γ alg out args none ok body,method] <;> cases ts <;> rfl

theorem missing_signature (decl : Definition cx d)
    (miss : cx.st.callables.get? d.key = none) :
    actionOf cx d.key = .error s!"translator: {d.key} is not an action" := by
  unfold actionOf
  rw [decl.entry,miss] <;> rfl

/-- A caller-dependent first argument followed by an arbitrary suffix.
The first formal receives self.n + q, before the rest of the arguments
are translated. The return and receiver share the scalar state layout. -/
theorem shifted_method (k : Nat) (q : Int) (name x : Ident)
    (sp selfSpan sumSpan : Span) (label : Option Ident)
    (more : List SArg) {id lo param ann paramSpan ps}
    (layout : ChoiceBridge.Layout cx id) (slots : ChoiceBridge.AddSlots cx id lo p)
    (decl : Definition cx d) (found : Found cx name.span d.key)
    (sig : cx.st.callables.get? d.key =
      some (.action (.def_ id :: .int :: cs) (.def_ id)))
    (ordinary : (cx.st.fxOps.lookup d.key).isSome = false)
    (fresh : cx.stack.contains d.key = false) (rest : Layouts cx cs ts)
    (method : d.decl.selfParam = some param)
    (params : d.decl.params = .mk x ann paramSpan :: ps)
    (body : d.decl.body = .mk ss tail outer) :
    let callee := { d.context cx with self := some "self" }
    let y := callee.name x.text
    trA (k+11) .empty ChoiceBridge.env cx _ (Alg.act .empty .int) (Out.top .int)
      (.mk (.method (.mk .selfValue selfSpan) name
        (.mk label (ChoiceBridge.plus lo q p sumSpan) :: more)) sp) =
      (do
        return Ta.letAct y (ChoiceBridge.shifted q)
          (← bindParamsA (k+8) .empty (ChoiceBridge.env.extend y .int) cx
            (callee.bind x.text) _ (Alg.act .empty .int) ps cs ts more (Out.top .int) ss tail)
        : E ChoiceBridge.Step) := by
  intro callee y
  have owner : Front.lay cx.st Front.layDepth (.def_ id) = some .int :=
    Witness.Action.lay_field layout.plain.clear layout.slot (Front.layDepth - 3)
  have ok : Ready cx d (.def_ id :: .int :: cs) (.int :: .int :: ts) (.def_ id) .int :=
    ⟨decl,sig,ordinary,fresh,.cons owner (.cons rfl rest),owner,rfl⟩
  have arg : trDest (k+8) .empty ChoiceBridge.env cx .int .int (ChoiceBridge.plus lo q p sumSpan) =
      .ok (ChoiceBridge.shifted q) :=
    Capture.field_value (k+6) (ChoiceBridge.add_term layout k q sumSpan slots)
  refine (self_call (k+8) ChoiceBridge.env (Alg.act .empty .int) (Out.top .int)
    (.mk label (ChoiceBridge.plus lo q p sumSpan) :: more) name sp selfSpan ok found
    method body (layout.plain.want selfSpan) layout.receiver rfl).trans ?_
  rw [params,bindParamsA.eq_def]
  change (do
    let v ← trDest (k+8) .empty ChoiceBridge.env cx .int .int (ChoiceBridge.plus lo q p sumSpan)
    return Ta.letAct y v (← bindParamsA (k+8) .empty (ChoiceBridge.env.extend y .int) cx
      (callee.bind x.text) _ (Alg.act .empty .int) ps cs ts more (Out.top .int) ss tail)
    : E ChoiceBridge.Step) = _
  rw [arg] <;> rfl

/-- A translated argument can fail before any result of the body is visible. -/
theorem shifted_eval (cfg : Cfg) (mode : cfg.ints = .checked64)
    (n q : Int) (fit : inI64b q = true) (x : String) (a : Action) :
    evalActionM cfg (Model.env (.int n)) (.letAct x (ChoiceBridge.shifted q).e a) =
      if inI64b (n+q) then
        evalActionM cfg ((Model.env (.int n)).extend x (.int (n+q))) a
      else ([],true) := by
  change evalActionM cfg (Model.env (.int n)) (.letAct x (.add (.var "self") (.intLit q)) a) = _
  cases eq : inI64b (n+q) <;>
    simp [evalActionM,evalM,Model.env,ValEnv.extend,mode,IntMode.chk,fit,eq]

theorem overflow_control :
    let run := fun n => evalActionM elabCfg (Model.env (.int n))
      (.letAct "h.x" (ChoiceBridge.shifted 1).e
        (.any [.ret (.var "h.x"),.ret (.var "self"),.ret (.var "h.x")]))
    run 8 = ([.int 9,.int 8,.int 9],false) ∧ run 9223372036854775807 = ([],true) := by
  exact ⟨rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Preservation.InlineResolution
