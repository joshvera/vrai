import Pipeline.Constrained
import TypedTLA.TypeInfer

/-!
# Well-typed models

`Model.Typed M S` says that every part of `M` is well typed in Typed TLA (`HasTypeM`,
`HasActionTypeM`) with the state of type `S`: `init` yields states of type `S` from the empty
environment; `next` and every fairness action yield states of type `S` from `self : S`;
invariants, state constraints and the terminal predicate are Booleans over `self : S`; step
constraints and step properties are Booleans over `self, next : S`; assumptions are closed
Booleans.

`Typed.reachable` is what a typing buys: every reachable state, with or without the
constraints, is a value of type `S` (widened), and `Typed.inv_bool` and friends: a predicate of
the model never evaluates to a value that is not a Boolean. Whatever the evaluator, mode and
recursion depth, an error is then never a type error.

`Model.typeCheck M S h` decides `Typed M S` given hints `h` (`typeCheck_sound`), and
`Model.inferTyping M` computes `S` and `h` by unification (untrusted).
-/

namespace Pipeline

open TypedTLA

namespace Model

/-- `self : S`. -/
def selfTy (S : Ty) : TyEnv := TyEnv.extend (fun _ => none) "self" S

/-- `self, next : S`. -/
def stepTy (S : Ty) : TyEnv := (selfTy S).extend "next" S

/-- Every part of the model is well typed, with states of type `S`. -/
structure Typed (M : Model) (S : Ty) : Prop where
  init : HasActionTypeM .empty (fun _ => none) M.init S
  next : HasActionTypeM .empty (selfTy S) M.next S
  invs : ∀ φ ∈ M.invs, HasTypeM .empty (selfTy S) φ .bool
  fairness : ∀ f ∈ M.fairness, HasActionTypeM .empty (selfTy S) f.act S
  constraints : ∀ φ ∈ M.constraints, HasTypeM .empty (selfTy S) φ .bool
  stepConstraints : ∀ φ ∈ M.stepConstraints, HasTypeM .empty (stepTy S) φ .bool
  stepProps : ∀ φ ∈ M.stepProps, HasTypeM .empty (stepTy S) φ .bool
  terminal : ∀ φ, M.terminal = some φ → HasTypeM .empty (selfTy S) φ .bool
  assumes : ∀ φ ∈ M.assumes, HasTypeM .empty (fun _ => none) φ .bool

theorem envOk_empty : EnvOk (fun _ => none) (fun _ => none) := fun _ _ h => by cases h

theorem envOk_self {S : Ty} {s : Val} (hs : HasValType s S.widen) : EnvOk (selfTy S) (env s) :=
  envOk_empty.extend hs

theorem envOk_step {S : Ty} {s s' : Val} (hs : HasValType s S.widen)
    (hs' : HasValType s' S.widen) : EnvOk (stepTy S) (env2 s s') :=
  (envOk_self hs).extend hs'

variable {M : Model} {S : Ty}

theorem Typed.init_typed (h : M.Typed S) {s : Val} (hs : M.Init s) : HasValType s S.widen :=
  action_type_soundnessM h.init envOk_empty s hs

theorem Typed.next_typed (h : M.Typed S) {s s' : Val} (hs : HasValType s S.widen)
    (hn : M.Next s s') : HasValType s' S.widen :=
  action_type_soundnessM h.next (envOk_self hs) s' hn

theorem Typed.act_typed (h : M.Typed S) {f : Fair} (hf : f ∈ M.fairness) {s s' : Val}
    (hs : HasValType s S.widen) (hn : M.Act f.act s s') : HasValType s' S.widen :=
  action_type_soundnessM (h.fairness f hf) (envOk_self hs) s' hn

/-- **Every reachable state has the state type.** -/
theorem Typed.reachable (h : M.Typed S) {s : Val} (hr : Reachable M.Init M.Next s) :
    HasValType s S.widen := by
  induction hr with
  | init hi => exact h.init_typed hi
  | step _ hstep ih =>
    rcases hstep with hn | rfl
    · exact h.next_typed ih hn
    · exact ih

/-- The same, under the model's constraints. -/
theorem Typed.reachableC (h : M.Typed S) {s : Val} (hr : Reachable M.InitC M.NextC s) :
    HasValType s S.widen := by
  induction hr with
  | init hi => exact h.init_typed hi.1
  | step _ hstep ih =>
    rcases hstep with hn | rfl
    · exact h.next_typed ih hn.1
    · exact ih

theorem bool_of_typed {v : Val} (h : HasValType v Ty.bool.widen) : ∃ b, v = .bool b := by
  cases v <;> first | exact ⟨_, rfl⟩ | exact False.elim h

/-- An invariant, at a state of the state type, is a Boolean or an error. -/
theorem Typed.inv_bool (h : M.Typed S) {φ : Expr} (hφ : φ ∈ M.invs) {s v : Val}
    (hs : HasValType s S.widen) (he : M.ev (env s) φ = .ok v) : ∃ b, v = .bool b :=
  bool_of_typed (type_soundnessM (h.invs φ hφ) (envOk_self hs) (FnOk.empty _) he)

/-- A state constraint, likewise. -/
theorem Typed.constraint_bool (h : M.Typed S) {φ : Expr} (hφ : φ ∈ M.constraints) {s v : Val}
    (hs : HasValType s S.widen) (he : M.ev (env s) φ = .ok v) : ∃ b, v = .bool b :=
  bool_of_typed (type_soundnessM (h.constraints φ hφ) (envOk_self hs) (FnOk.empty _) he)

/-- A step property, at a step between states of the state type. -/
theorem Typed.stepProp_bool (h : M.Typed S) {φ : Expr} (hφ : φ ∈ M.stepProps) {s s' v : Val}
    (hs : HasValType s S.widen) (hs' : HasValType s' S.widen)
    (he : M.ev (env2 s s') φ = .ok v) : ∃ b, v = .bool b :=
  bool_of_typed (type_soundnessM (h.stepProps φ hφ) (envOk_step hs hs') (FnOk.empty _) he)

/-! ## Deciding `Typed` -/

/-- Hints for each part of a model, in the order of its lists. -/
structure Hints where
  init : Ann
  next : Ann
  invs : List Ann
  fairness : List Ann
  constraints : List Ann
  stepConstraints : List Ann
  stepProps : List Ann
  terminal : Ann
  assumes : List Ann
  deriving Inhabited

/-- Every expression is a Boolean under `Γ`, with the hint at the same position. -/
def allBool (Γ : TyEnv) : List Expr → List Ann → Bool
  | [], _ => true
  | e :: es, as => decide (infer .empty Γ e (as.headD default) = some .bool) && allBool Γ es as.tail

theorem allBool_sound {Γ : TyEnv} :
    ∀ {es : List Expr} {as : List Ann}, allBool Γ es as = true →
      ∀ φ ∈ es, HasTypeM .empty Γ φ .bool
  | [], _, _, _, h => by cases h
  | e :: es, as, h, φ, hφ => by
    simp only [allBool, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hφ with rfl | hφ
    · exact infer_sound h.1
    · exact allBool_sound h.2 φ hφ

/-- Every fairness action yields states of type `S` from `self : S`. -/
def allFair (S : Ty) : List Fair → List Ann → Bool
  | [], _ => true
  | f :: fs, as => checkAction .empty (selfTy S) S f.act (as.headD default) && allFair S fs as.tail

theorem allFair_sound {S : Ty} :
    ∀ {fs : List Fair} {as : List Ann}, allFair S fs as = true →
      ∀ f ∈ fs, HasActionTypeM .empty (selfTy S) f.act S
  | [], _, _, _, h => by cases h
  | g :: fs, as, h, f, hf => by
    simp only [allFair, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact checkAction_sound h.1
    · exact allFair_sound h.2 f hf

/-- Decide `Typed M S` with hints `h`. -/
def typeCheck (M : Model) (S : Ty) (h : Hints) : Bool :=
  checkAction .empty (fun _ => none) S M.init h.init &&
  checkAction .empty (selfTy S) S M.next h.next &&
  allBool (selfTy S) M.invs h.invs &&
  allFair S M.fairness h.fairness &&
  allBool (selfTy S) M.constraints h.constraints &&
  allBool (stepTy S) M.stepConstraints h.stepConstraints &&
  allBool (stepTy S) M.stepProps h.stepProps &&
  (match M.terminal with
   | some φ => decide (infer .empty (selfTy S) φ h.terminal = some .bool)
   | none => true) &&
  allBool (fun _ => none) M.assumes h.assumes

theorem typeCheck_sound {M : Model} {S : Ty} {h : Hints} (hc : M.typeCheck S h = true) :
    M.Typed S := by
  simp only [typeCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hi, hn⟩, hinv⟩, hf⟩, hcs⟩, hsc⟩, hsp⟩, ht⟩, ha⟩ := hc
  refine ⟨checkAction_sound hi, checkAction_sound hn, allBool_sound hinv, allFair_sound hf,
    allBool_sound hcs, allBool_sound hsc, allBool_sound hsp, ?_, allBool_sound ha⟩
  intro φ hφ
  rw [hφ] at ht
  simp only [decide_eq_true_eq] at ht
  exact infer_sound ht

/-! ## Computing the state type and the hints (untrusted) -/

open TypeInfer in
/-- The state type and hints, by unification over the whole model. -/
def inferTyping (M : Model) : Except String (Ty × Hints) :=
  (go.run {}).map (·.1)
where
  go : TypeInfer.M (Ty × Hints) := do
    let s ← fresh
    let self : Env := [("self", s)]
    let step : Env := [("next", s), ("self", s)]
    let ni ← action [] s M.init
    let nn ← action self s M.next
    let bools (env : Env) (es : List Expr) : TypeInfer.M (List UAnn) :=
      es.mapM fun e => do
        let (t, n) ← expr [] env e
        unify t .bool
        return n
    let nInv ← bools self M.invs
    let nFair ← M.fairness.mapM fun f => action self s f.act
    let nCons ← bools self M.constraints
    let nStepC ← bools step M.stepConstraints
    let nStepP ← bools step M.stepProps
    let nTerm ← bools self M.terminal.toList
    let nAss ← bools [] M.assumes
    let z (ns : List UAnn) := ns.mapM zonkAnn
    return (← zonk s, {
      init := ← zonkAnn ni, next := ← zonkAnn nn, invs := ← z nInv, fairness := ← z nFair,
      constraints := ← z nCons, stepConstraints := ← z nStepC, stepProps := ← z nStepP,
      terminal := (← z nTerm).headD default, assumes := ← z nAss })

/-- The state type of `M`, when inference finds one and the checker confirms it. -/
def typeOf (M : Model) : Except String Ty := do
  let (S, h) ← M.inferTyping
  if M.typeCheck S h then return S
  else throw "the inferred typing does not check"

theorem typeOf_sound {M : Model} {S : Ty} (h : M.typeOf = .ok S) : M.Typed S := by
  unfold typeOf at h
  cases hi : M.inferTyping with
  | error e => rw [hi] at h; cases h
  | ok p =>
    rw [hi] at h
    obtain ⟨S', hs⟩ := p
    simp only [bind, Except.bind] at h
    split at h
    · cases h; exact typeCheck_sound ‹_›
    · cases h

end Model
end Pipeline
