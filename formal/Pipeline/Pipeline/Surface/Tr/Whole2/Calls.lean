import Pipeline.Surface.Tr.Whole2.Layout

/-! A method that returns a record built from its integer parameter.
The caller environment may also contain a match temporary. -/

namespace Pipeline.Surface.Tr.Fragment.Whole2
open _root_.Surface TypedTLA
open Preservation InlineResolution Std.Do

variable {cx : Cx} {id : Nat} {key owner : String} {Δ : TyEnv} {g : Graph}

theorem selfTerm (k : Nat) (atSelf : Span) (plain : NamedLt.Plain cx.st)
    (recv : cx.self = some "self") (bound : Δ "self" = some .int) :
    tr (k+1) .empty Δ cx (.mk .selfValue atSelf) =
      .ok ⟨.int,⟨.var "self",.var bound⟩⟩ := by
  rw [tr,plain.want]
  simp only [recv]
  exact IntLayout.variable_term bound

structure Setter (g : Graph) (cx : Cx) (id : Nat) (owner key : String)
    (name : Ident) (lit : Span) (d : Target) : Prop where
  source : ∃ f, ∃ o : Ident, g.files[d.unit]? = some f ∧ (some o,d.decl) ∈ f.ast.items.flatMap headers ∧
    o.text = owner ∧ d.decl.name.text = name.text
  decl : Definition cx d
  found : Found cx name.span d.key
  sig : cx.st.callables.get? d.key = some (.action [.def_ id,.int] (.def_ id))
  ordinary : (cx.st.fxOps.lookup d.key).isSome = false
  fresh : cx.active.contains d.key = false
  value : cx.tyAtRec cx.unit lit = some .int
  method : ∃ self, d.decl.selfParam = some ⟨.move,self⟩
  writes : ∃ x ty param p field y path inner sp outer,
    d.decl.params = [.mk x ty param] ∧ x.text = y.text ∧ field.text = key ∧
    d.decl.body = .mk [] (.mk (.struct p [] [(field,some (.mk (.path ⟨[y],path⟩) inner))] none) sp) outer ∧
    (d.context cx).tyAtRec d.unit sp = some (.def_ id) ∧
    (d.context cx).resAtRec d.unit path = some (.local_ y.text)

def call (name : Ident) (recv lit site : Span) (n : Int) : SExpr :=
  .mk (.method (.mk .selfValue recv) name [.mk none (.mk (.int n) lit)]) site

set_option linter.deprecated.syntax false in
theorem letStep {x : Var} {v : Tm .empty Δ .int} {t : Ta .empty (Δ.extend x .int) .int}
    {arg : E (Tm .empty Δ .int)} {rest : E (Ta .empty (Δ.extend x .int) .int)}
    (a : arg = .ok v) (b : rest = .ok t) :
    (do let value ← arg
        return Ta.letAct x value (← rest)) = .ok (Ta.letAct x v t) := by
  have wp {α : Type} {m : E α} {y : α} (ok : m = .ok y)
      (Q : PostCond α (.except String .pure)) : Triple m (Q.1 y) Q := by
    rw [ok]; exact fun hp => hp
  have argWP := wp a
  have bodyWP := wp b
  apply IntLayout.okOfWp
  intro Q
  mvcgen [argWP,bodyWP] <;> exact fun hp => hp

def assigned (Δ : TyEnv) (x : Var) (n : Int) : Ta .empty Δ .int :=
  Ta.letAct x (Tm.intLit n) (Ta.ret ⟨.var x,.var (by simp [TyEnv.extend])⟩)

theorem invokeExact {name lit d} (h : Setter g cx id owner key name lit d)
    (layout : Witness.Action.FieldLayout id cx owner key)
    (self : cx.self = some "self") (bound : Δ "self" = some .int)
    (k : Nat) (recv site : Span) (n : Int) :
    ∃ x : Ident, ∃ ty sp, d.decl.params = [.mk x ty sp] ∧
      stepTr Δ cx (k+13) (call name recv lit site n) =
        .ok (assigned Δ ((d.context cx).name x.text) n) := by
  have laid : Front.lay cx.st Front.layDepth (.def_ id) = some .int :=
    Witness.Action.lay_field layout.plain.clear layout.slot (Front.layDepth - 3)
  have ok : Ready cx d [.def_ id,.int] [.int,.int] (.def_ id) .int :=
    ⟨h.decl,h.sig,h.ordinary,h.fresh,.cons laid (.cons rfl .nil),laid,rfl⟩
  obtain ⟨_,meth⟩ := h.method
  obtain ⟨x,ty,param,p,field,y,path,inner,sp,outer,params,same,label,body,recTy,read⟩ := h.writes
  obtain ⟨a,px⟩ := x
  obtain ⟨b,py⟩ := y
  change a = b at same
  subst a
  let y : Ident := ⟨b,py⟩
  let child := { d.context cx with self := some "self" }
  have localTerm := Witness.Action.local_value_exact (k+1) Δ (cx := child) (x := y) inner
    layout.plain (p := path) read
  have fieldLayout : Witness.Action.FieldLayout id (child.bind y.text) owner key :=
    ⟨layout.plain,layout.slot⟩
  have result := Witness.Action.return_field (k+3) p (field := field) (sp := sp)
    fieldLayout label recTy localTerm
  have actual := Capture.field_value (k+8) (Witness.Action.literal (Γ := Δ) (k+7) n layout.plain h.value)
  refine ⟨⟨b,px⟩,ty,param,params,?_⟩
  unfold stepTr call
  rw [self_call (k+10) Δ _ _ _ name site recv ok h.found meth body
    (layout.plain.want recv) self bound,params,bindParamsA.eq_def]
  simp only [bindParamsA.eq_def]
  exact letStep (x := child.name y.text) actual result

theorem invoke {name lit d} (h : Setter g cx id owner key name lit d)
    (layout : Witness.Action.FieldLayout id cx owner key)
    (self : cx.self = some "self") (bound : Δ "self" = some .int)
    (k : Nat) (recv site : Span) (n : Int) :
    ∃ t, stepTr Δ cx (k+13) (call name recv lit site n) = .ok t := by
  obtain ⟨_,_,_,_,hit⟩ := invokeExact h layout self bound k recv site n
  exact ⟨_,hit⟩

end Pipeline.Surface.Tr.Fragment.Whole2
