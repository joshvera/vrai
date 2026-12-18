import Pipeline.Surface.Tr.Whole2.Calls

/-! Unbound alternatives and integer patterns, including a default arm.
Each branch is checked at the translator's actual decreasing budget. -/

namespace Pipeline.Surface.Tr.Fragment.Whole2
open _root_.Surface TypedTLA
open Preservation InlineResolution Std.Do
open IntLayout (okOfWp)

variable {g : Graph} {cx : Cx} {id k : Nat} {owner key : String} {Δ : TyEnv}
  {es : List SExpr} {e : SExpr}

inductive Body (g : Graph) (cx : Cx) (id : Nat) (owner key : String) : Nat → SExpr → Prop where
  | stay {k : Nat} (sp : Span) : Body g cx id owner key (k+2) (.mk .selfValue sp)
  | invoke {k : Nat} {name : Ident} {recv lit site : Span} {n : Int} {d : Target} (h : Setter g cx id owner key name lit d) :
      Body g cx id owner key (k+13) (call name recv lit site n)
  | choices {k : Nat} {es : List SExpr} (sp : Span) (arms : ∀ e ∈ es, Body g cx id owner key k e) :
      Body g cx id owner key (k+2) (.mk (.any [] (.arms es)) sp)

private theorem children (all : ∀ e ∈ es, ∃ t, stepTr Δ cx k e = .ok t) :
    ∃ ts, es.mapM (stepTr Δ cx k) = .ok ts := by
  induction es with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    obtain ⟨t,head⟩ := all e (.head _)
    obtain ⟨ts,tail⟩ := ih fun a m => all a (.tail _ m)
    refine ⟨t::ts,?_⟩
    rw [List.mapM_cons,head,tail]; rfl

set_option linter.deprecated.syntax false in
theorem choicesWP {ts} (sp : Span) (hit : es.mapM (stepTr Δ cx k) = .ok ts)
    (Q : PostCond (Ta .empty Δ .int) (.except String .pure)) :
    Triple (stepTr Δ cx (k+2) (.mk (.any [] (.arms es)) sp)) (Q.1 (Ta.any ts)) Q := by
  have arms (R : PostCond (List (Ta .empty Δ .int)) (.except String .pure)) :
      Triple (es.mapM (stepTr Δ cx k)) (R.1 ts) R := by rw [hit]; exact fun h => h
  unfold stepTr at arms ⊢
  rw [trA.eq_def]
  simp only [trAny.eq_def]
  mvcgen [arms] <;> exact fun h => h

theorem Body.sound (h : Body g cx id owner key k e)
    (layout : Witness.Action.FieldLayout id cx owner key)
    (self : cx.self = some "self") (bound : Δ "self" = some .int) :
    ∃ t, stepTr Δ cx k e = .ok t := by
  induction h with
  | @stay k sp =>
    refine ⟨Ta.ret ⟨.var "self",.var bound⟩,?_⟩
    unfold stepTr
    rw [trA.eq_def]
    dsimp only
    erw [selfTerm k sp layout.plain self bound]
    rfl
  | invoke h => exact Whole2.invoke h layout self bound _ _ _ _
  | choices sp _ ih =>
    obtain ⟨_,hit⟩ := children ih
    exact ⟨_,okOfWp (choicesWP sp hit)⟩

inductive Arms (g : Graph) (cx : Cx) (id : Nat) (owner key : String) :
    Nat → List _root_.Surface.Arm → Prop where
  | last {k : Nat} {e : SExpr} (pat sp : Span) (body : Body g cx id owner key (k+1) e) :
      Arms g cx id owner key (k+2) [.mk (.mk .wild pat) e sp]
  | more {k : Nat} {e : SExpr} {rest : List _root_.Surface.Arm} (n : Int) (pat sp : Span) (body : Body g cx id owner key (k+1) e)
      (tail : Arms g cx id owner key (k+1) rest) :
      Arms g cx id owner key (k+2) (.mk (.mk (.int n) pat) e sp :: rest)

abbrev seqArms (cx : Cx) (Δ : TyEnv) (k : Nat) :=
  trArmsSeqA k .empty Δ cx _ (Alg.act .empty .int) (Out.top .int) .int .int
    (fun _ => varAt cx.matchVar .int)

theorem lastExact {t} (pat sp : Span) (hit : stepTr Δ cx (k+1) e = .ok t) :
    seqArms cx Δ (k+2) [.mk (.mk .wild pat) e sp] = .ok t := by
  unfold seqArms
  rw [trArmsSeqA.eq_def]
  simp only [matchPat,Bind.bind,Except.bind,pure,Except.pure,wrapLetsA]
  unfold stepTr at hit
  rw [hit]
  rfl

theorem moreExact {rest t ts} (n : Int) (pat sp : Span) (var : Δ cx.matchVar = some .int)
    (hit : stepTr Δ cx (k+1) e = .ok t) (tail : seqArms cx Δ (k+1) rest = .ok ts) :
    seqArms cx Δ (k+2) (.mk (.mk (.int n) pat) e sp :: rest) =
      .ok (let test := Tm.eq (⟨.var cx.matchVar,.var var⟩ : Tm .empty Δ .int) (Tm.intLit n)
           Ta.any [Ta.req test t,Ta.req (Tm.not test) ts]) := by
  unfold seqArms at tail ⊢
  rw [trArmsSeqA.eq_def]
  simp only [matchPat,Bind.bind,Except.bind,pure,Except.pure,wrapLetsA]
  unfold stepTr at hit
  rw [hit]
  simp only [Bool.false_eq_true,↓reduceIte,IntLayout.variable_at var,tail]
  rfl

theorem Arms.sound {arms} (h : Arms g cx id owner key k arms)
    (layout : Witness.Action.FieldLayout id cx owner key)
    (self : cx.self = some "self") (bound : Δ "self" = some .int)
    (var : Δ cx.matchVar = some .int) :
    ∃ t, seqArms cx Δ k arms = .ok t := by
  induction h with
  | last pat sp body =>
    obtain ⟨t,hit⟩ := body.sound layout self bound
    exact ⟨t,lastExact pat sp hit⟩
  | more n pat sp body _ ih =>
    obtain ⟨t,hit⟩ := body.sound layout self bound
    obtain ⟨ts,tail⟩ := ih
    exact ⟨_,moreExact n pat sp var hit tail⟩

def scrutinee (field : Ident) (base proj : Span) : SExpr :=
  .mk (.field (.mk .selfValue base) field) proj

theorem matchedExact {arms} {field : Ident} {base proj : Span}
    (layout : Witness.Action.FieldLayout id cx owner key)
    (self : cx.self = some "self") (bound : Δ "self" = some .int)
    (label : field.text = key)
    (recTy : cx.tyAtRec cx.unit base = some (.def_ id))
    (intTy : cx.tyAtRec cx.unit proj = some .int)
    {steps} (run : seqArms cx (Δ.extend cx.matchVar .int) (k+3) arms = .ok steps) (sp : Span) :
    stepTr Δ cx (k+5) (.mk (.match_ (scrutinee field base proj) arms) sp) =
      .ok (Ta.letAct cx.matchVar ⟨.var "self",.var bound⟩ steps) := by
  let Δ' := Δ.extend cx.matchVar .int
  have read := Witness.Action.project_field (k+1) proj (e := .mk .selfValue base) (field := field) layout label recTy
    (selfTerm k base layout.plain self bound)
  have check : cx.checkTy (scrutinee field base proj).sp = .ok .int := by
    change cx.checkTy proj = _
    rw [Cx.checkTy,intTy]; rfl
  unfold stepTr
  rw [trA.eq_def]
  simp only [trMatchA.eq_def,check,Bind.bind,Except.bind]
  unfold scrutinee
  erw [read]
  change (do let ts ← seqArms cx Δ' (k+3) arms
             pure (Ta.letAct cx.matchVar ⟨.var "self",.var bound⟩ ts)) = _
  exact letStep (x := cx.matchVar) (v := ⟨.var "self",.var bound⟩) rfl run

theorem matched {arms} {field : Ident} {base proj : Span}
    (layout : Witness.Action.FieldLayout id cx owner key)
    (self : cx.self = some "self") (bound : Δ "self" = some .int)
    (fresh : cx.matchVar ≠ "self") (label : field.text = key)
    (recTy : cx.tyAtRec cx.unit base = some (.def_ id))
    (intTy : cx.tyAtRec cx.unit proj = some .int)
    (h : Arms g cx id owner key (k+3) arms) (sp : Span) :
    ∃ t, stepTr Δ cx (k+5) (.mk (.match_ (scrutinee field base proj) arms) sp) = .ok t := by
  let Δ' := Δ.extend cx.matchVar .int
  have keep : Δ' "self" = some .int := by simp [Δ',TyEnv.extend,Ne.symm fresh,bound]
  have temp : Δ' cx.matchVar = some .int := by simp [Δ',TyEnv.extend]
  obtain ⟨steps,run⟩ := h.sound layout self keep temp
  exact ⟨_,matchedExact (field := field) layout self bound label recTy intTy run sp⟩

end Pipeline.Surface.Tr.Fragment.Whole2
