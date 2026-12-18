import Pipeline.Surface.Tr.Expr
import Init.Internal.Order.Lemmas
import Lean.Elab.Tactic.Monotonicity

/-! # Stability of completed translations

Order results by taking only exhaustion as bottom. A completed refusal must be
stable too, since it can select another translation strategy. Compare adjacent
budgets simultaneously for all expression and action translators, including
the result continuations built by inlining.
-/

namespace Pipeline.Surface.Tr.Fuel
open TypedTLA Lean.Order

local instance {α : Type} : PartialOrder (Except String α) :=
  inferInstanceAs (PartialOrder (FlatOrder (fuelErr (α := α))))

local instance : MonoBind (Except String) where
  bind_mono_left h := by
    cases h
    · exact FlatOrder.rel.bot
    · exact FlatOrder.rel.refl
  bind_mono_right h := by
    cases ‹Except String _›
    · exact FlatOrder.rel.refl
    · exact h _

local instance {Φ F} : PartialOrder (Out Φ F) where
  rel a b := a.k ⊑ b.k
  rel_refl := PartialOrder.rel_refl
  rel_trans := PartialOrder.rel_trans
  rel_antisymm h g := by
    cases ‹Out Φ F›
    cases ‹Out Φ F›
    exact congrArg Out.mk (PartialOrder.rel_antisymm h g)

private abbrev Side := FlatOrder false

private def level (n : Nat) (i : Side) := if i.inner then n + 1 else n

private theorem level_succ (n : Nat) (i : Side) : level (n+1) i = level n i + 1 := by
  unfold level
  split <;> rfl

private theorem zero {α : Type} {f : Side → E α} (h : f (FlatOrder.mk false false) = fuelErr) :
    monotone f := by
  intro x y xy
  cases xy with
  | refl => exact FlatOrder.rel.refl
  | bot => change f (FlatOrder.mk false false) ⊑ _; rw [h]; exact FlatOrder.rel.bot

@[local partial_fixpoint_monotone]
private theorem out_mk {Φ F} (f : Side → (Γ : TyEnv) → STm Φ Γ → E (F Γ))
    (h : monotone f) : monotone (fun i => (⟨f i⟩ : Out Φ F)) := h

@[local partial_fixpoint_monotone]
private theorem out_k {Φ F} (f : Side → Out Φ F) (Γ : TyEnv) (v : STm Φ Γ)
    (h : monotone f) : monotone (fun i => (f i).k Γ v) :=
  fun i j le => h i j le Γ v

@[local partial_fixpoint_monotone]
private theorem retry {α β : Type} (a : Side → E α) (b : Side → α → E β)
    (c : Side → String → E β) (ha : monotone a) (hb : monotone b) (hc : monotone c) :
    monotone (fun i => tryTranslation (a i) (b i) (c i)) := by
  intro i j le
  have h := ha i j le
  dsimp only
  generalize a i = x at h ⊢
  generalize a j = y at h ⊢
  cases h with
  | bot =>
    change tryTranslation (.error exhausted) _ _ ⊑ _
    rw [tryTranslation, ite_eq_left rfl]
    exact FlatOrder.rel.bot
  | refl =>
    cases x with
    | ok v => exact hb i j le v
    | error s =>
      simp only [tryTranslation]
      split
      · exact FlatOrder.rel.refl
      · exact hc i j le s

private theorem pat_step (name : String) (fields : List PatternField) (n : Nat) (p : _root_.Surface.Pattern) :
    patBinds name fields n p = some fuelErr ∨
    patBinds name fields n p = patBinds name fields (n+1) p := by
  induction n generalizing p with
  | zero => exact .inl rfl
  | succ n ih =>
    obtain ⟨k, sp⟩ := p
    cases k <;> try exact .inr rfl
    case or alts =>
      simp only [patBinds]
      induction alts with
      | nil => exact .inr rfl
      | cons a as hs =>
        simp only [List.findSome?_cons]
        rcases ih a with h | h
        · rw [h]; exact .inl rfl
        · rw [h]
          cases patBinds name fields (n+1) a
          · exact hs
          · exact .inr rfl

@[local partial_fixpoint_monotone]
private theorem ctor_step (name : String) (fields : List PatternField) (n : Nat)
    (arms : List _root_.Surface.Arm) :
    monotone (fun i => ctorArm name fields (level n i) arms) := by
  intro i j h
  cases h with
  | refl => exact FlatOrder.rel.refl
  | bot =>
    cases j with
    | false => exact FlatOrder.rel.refl
    | true =>
      change ctorArm name fields n arms ⊑ ctorArm name fields (n+1) arms
      induction arms with
      | nil => exact FlatOrder.rel.refl
      | cons arm arms ih =>
        obtain ⟨p, e, sp⟩ := arm
        simp only [ctorArm, List.findSome?_cons]
        rcases pat_step name fields n p with h | h
        · rw [h]; exact FlatOrder.rel.bot
        · rw [h]
          cases patBinds name fields (n+1) p
          · exact ih
          · exact FlatOrder.rel.refl

@[local partial_fixpoint_monotone]
private theorem chain {Φ τ} (tmp : Var)
    (branch : Side → (Γ : TyEnv) → String × List _root_.Surface.Check.Field → (p : Ty) →
      E ((x : Var) × Tm Φ (Γ.extend x p) τ))
    (Γ : TyEnv) (ctors : List ((String × List _root_.Surface.Check.Field) × Ty))
    (s : Tm Φ Γ (Front.sumTy (ctors.map (·.2)))) (h : monotone branch) :
    monotone (fun i => matchChain tmp (branch i) Γ ctors s) := by
  induction ctors generalizing Γ with
  | nil => exact fun _ _ _ => FlatOrder.rel.refl
  | cons k ks ih =>
    obtain ⟨name, p⟩ := k
    cases ks with
    | nil =>
      simp only [matchChain]
      repeat' first | monotonicity | exact fun i j le => h i j le _ _ _
    | cons k ks =>
      obtain ⟨name', p'⟩ := k
      simp only [matchChain]
      repeat' first | apply ih | monotonicity | exact fun i j le => h i j le _ _ _

@[local partial_fixpoint_monotone]
private theorem lets {Φ τ} (ls : List (PLet Φ)) (Γ : TyEnv) (body : Side → Open Φ τ)
    (h : monotone body) : monotone (fun i => wrapLets ls Γ (body i)) := by
  induction ls generalizing Γ with
  | nil => exact fun i j le => h i j le Γ
  | cons l ls ih =>
    simp only [wrapLets]
    repeat' first | apply ih | monotonicity

@[local partial_fixpoint_monotone]
private theorem letsA {Φ F} (alg : Alg Φ F) (ls : List (PLet Φ)) (Γ : TyEnv)
    (body : Side → (Γ : TyEnv) → E (F Γ)) (h : monotone body) :
    monotone (fun i => wrapLetsA alg ls Γ (body i)) := by
  induction ls generalizing Γ with
  | nil => exact fun i j le => h i j le Γ
  | cons l ls ih =>
    simp only [wrapLetsA]
    repeat' first | apply ih | monotonicity

@[local partial_fixpoint_monotone]
private theorem fold {α Φ t te} (a xv : Var) (xs : List α) (acc : Side → Open Φ (.seq te))
    (read : Side → α → Open Φ t)
    (next : Side → (Γ : TyEnv) → E (Tm Φ ((Γ.extend a (.seq te)).extend xv t) (.seq te)))
    (Γ : TyEnv) (ha : monotone acc) (hr : monotone read) (hn : monotone next) :
    monotone (fun i => seqFold a xv xs (acc i) (read i) (next i) Γ) := by
  induction xs generalizing acc with
  | nil => exact fun i j le => ha i j le Γ
  | cons x xs ih =>
    unfold seqFold at *
    simp only [List.foldl_cons]
    apply ih
    repeat' first | monotonicity | exact fun i j le => ha i j le _ |
      exact fun i j le => hr i j le _ _ | exact fun i j le => hn i j le _

-- The induction hypothesis is indexed by both budgets at once. Keeping the
-- level function abstract lets the monotonicity tactic recognize recursive
-- calls, including those whose output continuation depends on the budget.
private class Step (f : Side → Nat) : Prop where
  matchPat : ∀ (Φ : FnTyEnv) use cx p c τ v, monotone (fun j => Tr.matchPat (Φ := Φ) use (f j) cx p c τ v)
  subPats : ∀ (Φ : FnTyEnv) use cx ts v ps acc, monotone (fun j => Tr.subPats (Φ := Φ) use (f j) cx ts v ps acc)
  payload : ∀ (Φ : FnTyEnv) cx tmp pts i fs subs τ v,
    monotone (fun j => Tr.payload (Φ := Φ) (f j) cx tmp pts i fs subs τ v)
  bindingWrites : ∀ (Φ : FnTyEnv) cx root p c τ v,
    monotone (fun j => Tr.bindingWrites (Φ := Φ) (f j) cx root p c τ v)
  tr : ∀ Φ Γ cx e, monotone (fun j => Tr.tr (f j) Φ Γ cx e)
  trAt : ∀ Φ Γ cx τ e, monotone (fun j => Tr.trAt (f j) Φ Γ cx τ e)
  trDest : ∀ Φ Γ cx c τ e, monotone (fun j => Tr.trDest (f j) Φ Γ cx c τ e)
  trList : ∀ Φ Γ cx es, monotone (fun j => Tr.trList (f j) Φ Γ cx es)
  trListAt : ∀ Φ Γ cx τ es, monotone (fun j => Tr.trListAt (f j) Φ Γ cx τ es)
  trEntries : ∀ Φ Γ cx kt vt es m, monotone (fun j => Tr.trEntries (f j) Φ Γ cx kt vt es m)
  trPath : ∀ Φ Γ cx sp e, monotone (fun j => Tr.trPath (f j) Φ Γ cx sp e)
  trBinary : ∀ Φ Γ cx op l r, monotone (fun j => Tr.trBinary (f j) Φ Γ cx op l r)
  trResultBlock : ∀ Φ Γ cx stmts tail, monotone (fun j => Tr.trResultBlock (f j) Φ Γ cx stmts tail)
  trBlock : ∀ Φ Γ cx stmts tail, monotone (fun j => Tr.trBlock (f j) Φ Γ cx stmts tail)
  trLetValue : ∀ Φ Γ cx ann v, monotone (fun j => Tr.trLetValue (f j) Φ Γ cx ann v)
  trBlockAt : ∀ Φ Γ cx τ stmts tail, monotone (fun j => Tr.trBlockAt (f j) Φ Γ cx τ stmts tail)
  trBound : ∀ Φ Γ cx key, monotone (fun j => Tr.trBound (f j) Φ Γ cx key)
  tyDom : ∀ Φ Γ cx c, monotone (fun j => Tr.tyDom (f j) Φ Γ cx c)
  tyVals : ∀ Φ Γ cx c τ, monotone (fun j => Tr.tyVals (f j) Φ Γ cx c τ)
  variantVals : ∀ Φ Γ cx c τ, monotone (fun j => Tr.variantVals (f j) Φ Γ cx c τ)
  typeDom : ∀ Φ Γ cx c, monotone (fun j => Tr.typeDom (f j) Φ Γ cx c)
  trFields : ∀ Φ Γ cx fs ts entries base, monotone (fun j => Tr.trFields (f j) Φ Γ cx fs ts entries base)
  trArms : ∀ Φ Γ cx c τ tmp pv arms ctors s,
    monotone (fun j => Tr.trArms (f j) Φ Γ cx c τ tmp pv arms ctors s)
  trArmsSeq : ∀ Φ Γ cx τ c sty v arms, monotone (fun j => Tr.trArmsSeq (f j) Φ Γ cx τ c sty v arms)
  trGuarded : ∀ Φ Γ cx τ c sty v arms, monotone (fun j => Tr.trGuarded (f j) Φ Γ cx τ c sty v arms)
  trAlternatives : ∀ Φ Γ cx τ c sty v pats test body,
    monotone (fun j => Tr.trAlternatives (f j) Φ Γ cx τ c sty v pats test body)
  trBinds : ∀ Φ Γ cx τ ts pv binds body, monotone (fun j => Tr.trBinds (f j) Φ Γ cx τ ts pv binds body)
  trSeqOf : ∀ Φ Γ cx te value binders filter acc,
    monotone (fun j => Tr.trSeqOf (f j) Φ Γ cx te value binders filter acc)
  binderDom : ∀ Φ Γ cx psp dom, monotone (fun j => Tr.binderDom (f j) Φ Γ cx psp dom)
  trUnion : ∀ Φ Γ cx te binders value filter,
    monotone (fun j => Tr.trUnion (f j) Φ Γ cx te binders value filter)
  trQuant : ∀ Φ Γ cx isAll binders stmts tail,
    monotone (fun j => Tr.trQuant (f j) Φ Γ cx isAll binders stmts tail)
  trMethod : ∀ Φ Γ cx recv m args, monotone (fun j => Tr.trMethod (f j) Φ Γ cx recv m args)
  trCall : ∀ Φ Γ cx callee args sp, monotone (fun j => Tr.trCall (f j) Φ Γ cx callee args sp)
  trArgs : ∀ Φ Γ cx cs ts args, monotone (fun j => Tr.trArgs (f j) Φ Γ cx cs ts args)
  inlineFn : ∀ Φ Γ cx key self recv args, monotone (fun j => Tr.inlineFn (f j) Φ Γ cx key self recv args)
  unpack : ∀ Φ Γ cx ts xa names i ret body,
    monotone (fun j => Tr.unpack (f j) Φ Γ cx ts xa names i ret body)
  bindParams : ∀ Φ Γ cx callee params pcs ptys args body,
    monotone (fun j => Tr.bindParams (f j) Φ Γ cx callee params pcs ptys args body)
  trA : ∀ Φ Γ cx F alg (out : Side → Out Φ F) e, monotone out →
    monotone (fun j => Tr.trA (f j) Φ Γ cx F alg (out j) e)
  trBlockA : ∀ Φ Γ cx F alg (out : Side → Out Φ F) stmts tail, monotone out →
    monotone (fun j => Tr.trBlockA (f j) Φ Γ cx F alg (out j) stmts tail)
  trLet : ∀ Φ Γ cx F alg (out : Side → Out Φ F) stmts tail, monotone out →
    monotone (fun j => Tr.trLet (f j) Φ Γ cx F alg (out j) stmts tail)
  trOneOfMaps : ∀ Φ Γ cx F alg x d r (rest : Side → (Γ' : TyEnv) → Cx → E (F Γ')), monotone rest →
    monotone (fun j => Tr.trOneOfMaps (f j) Φ Γ cx F alg x d r (rest j))
  trPicks : ∀ Φ Γ cx F alg x d kt vt r is (rest : Side → (Γ' : TyEnv) → Cx → E (F Γ')), monotone rest →
    monotone (fun j => Tr.trPicks (f j) Φ Γ cx F alg x d kt vt r is (rest j))
  trAny : ∀ Φ Γ cx F alg (out : Side → Out Φ F) binders body, monotone out →
    monotone (fun j => Tr.trAny (f j) Φ Γ cx F alg (out j) binders body)
  trMatchA : ∀ Φ Γ cx F alg (out : Side → Out Φ F) scrut arms, monotone out →
    monotone (fun j => Tr.trMatchA (f j) Φ Γ cx F alg (out j) scrut arms)
  trArmsSeqA : ∀ Φ Γ cx F alg (out : Side → Out Φ F) c sty v arms, monotone out →
    monotone (fun j => Tr.trArmsSeqA (f j) Φ Γ cx F alg (out j) c sty v arms)
  inlineA : ∀ Φ Γ cx F alg key recv args (out : Side → Out Φ F), monotone out →
    monotone (fun j => Tr.inlineA (f j) Φ Γ cx F alg key recv args (out j))
  bindParamsA : ∀ Φ Γ cx callee F alg params pcs ptys args (out : Side → Out Φ F) stmts tail, monotone out →
    monotone (fun j => Tr.bindParamsA (f j) Φ Γ cx callee F alg params pcs ptys args (out j) stmts tail)

attribute [local partial_fixpoint_monotone]
  Step.matchPat Step.subPats Step.payload Step.bindingWrites
  Step.tr Step.trAt Step.trDest Step.trList Step.trListAt
  Step.trEntries Step.trPath Step.trBinary Step.trResultBlock Step.trBlock Step.trLetValue Step.trBlockAt
  Step.trBound Step.tyDom Step.tyVals Step.variantVals Step.typeDom Step.trFields Step.trArms
  Step.trArmsSeq Step.trGuarded Step.trAlternatives
  Step.trBinds Step.trSeqOf Step.binderDom Step.trUnion Step.trQuant Step.trMethod
  Step.trCall Step.trArgs Step.inlineFn Step.unpack Step.bindParams Step.trA Step.trBlockA
  Step.trLet Step.trOneOfMaps Step.trPicks Step.trAny Step.trMatchA Step.trArmsSeqA
  Step.inlineA Step.bindParamsA

@[local partial_fixpoint_monotone]
private theorem matchBinding_step {f : Side → Nat} [Step f] {Φ} (cx : Cx) (bound : Bool)
    (x : Var) (p : _root_.Surface.Pattern) (c : Front.CTy) (τ : Ty) :
    monotone (fun i => matchBinding (Φ := Φ) (f i) cx bound x p c τ) := by
  unfold matchBinding
  repeat' monotonicity

@[local partial_fixpoint_monotone]
private theorem bind_step {f : Side → Nat} [Step f] {Φ} (cx : Cx) (p : _root_.Surface.Pattern)
    (c : Front.CTy) (τ : Ty) :
    monotone (fun i => bindPat (Φ := Φ) (f i) cx p c τ) := by
  unfold bindPat
  repeat' monotonicity

private theorem base : Step (level 0) := by
  constructor <;> intros <;> apply zero
  all_goals simp only [show level 0 (FlatOrder.mk false false) = 0 from rfl,
    matchPat.eq_1, subPats.eq_1, payload.eq_1, bindingWrites.eq_1,
    tr.eq_1, trAt.eq_1, trDest.eq_1, trList.eq_1,
    trListAt.eq_1, trEntries.eq_1, trPath.eq_1, trBinary.eq_1, trResultBlock.eq_1, trBlock.eq_1, trLetValue.eq_1,
    trBlockAt.eq_1, trBound.eq_1, tyDom.eq_1, tyVals.eq_1, variantVals.eq_1, typeDom.eq_1,
    trFields.eq_1, trArms.eq_1, trArmsSeq.eq_1, trGuarded.eq_1, trAlternatives.eq_1,
    trBinds.eq_1, trSeqOf.eq_1, binderDom.eq_1,
    trUnion.eq_1, trQuant.eq_1, trMethod.eq_1, trCall.eq_1, trArgs.eq_1, inlineFn.eq_1,
    unpack.eq_1, bindParams.eq_1, trA.eq_1, trBlockA.eq_1, trLet.eq_1, trOneOfMaps.eq_1,
    trPicks.eq_1, trAny.eq_1, trMatchA.eq_1, trArmsSeqA.eq_1, inlineA.eq_1,
    bindParamsA.eq_1]

-- Unfold exactly one layer. The smaller calls are discharged by Step.
local macro "lift_fuel " eqn:ident : tactic =>
  `(tactic| (
    all_goals conv => arg 1; ext i; rw [level_succ, ($eqn)]; dsimp only
    all_goals repeat' first | assumption | monotonicity | apply ctor_step))

set_option maxHeartbeats 2000000 in
private theorem advance (n : Nat) [Step (level n)] : Step (level (n+1)) := by
  constructor
  · intro Φ use cx p c τ v
    cases p
    lift_fuel matchPat.eq_def
  · intro Φ use cx ts v ps acc
    cases ps
    lift_fuel subPats.eq_def
  · intros; lift_fuel payload.eq_def
  · intro Φ cx root p c τ v
    cases p
    lift_fuel bindingWrites.eq_def
  · intro Φ Γ cx e
    cases e
    lift_fuel tr.eq_def
  · intros; lift_fuel trAt.eq_def
  · intros; lift_fuel trDest.eq_def
  · intro Φ Γ cx es
    cases es
    lift_fuel trList.eq_def
  · intro Φ Γ cx τ es
    cases es
    lift_fuel trListAt.eq_def
  · intro Φ Γ cx kt vt es m
    cases es
    lift_fuel trEntries.eq_def
  · intros; lift_fuel trPath.eq_def
  · intros; lift_fuel trBinary.eq_def
  · intros; lift_fuel trResultBlock.eq_def
  · intros; lift_fuel trBlock.eq_def
  · intros; lift_fuel trLetValue.eq_def
  · intros; lift_fuel trBlockAt.eq_def
  · intros; lift_fuel trBound.eq_def
  · intros; lift_fuel tyDom.eq_def
  · intros; lift_fuel tyVals.eq_def
  · intros; lift_fuel variantVals.eq_def
  · intros; lift_fuel typeDom.eq_def
  · intros; lift_fuel trFields.eq_def
  · intros; lift_fuel trArms.eq_def
  · intros; lift_fuel trArmsSeq.eq_def
  · intros; lift_fuel trGuarded.eq_def
  · intros; lift_fuel trAlternatives.eq_def
  · intros; lift_fuel trBinds.eq_def
  · intros; lift_fuel trSeqOf.eq_def
  · intros; lift_fuel binderDom.eq_def
  · intros; lift_fuel trUnion.eq_def
  · intros; lift_fuel trQuant.eq_def
  · intros; lift_fuel trMethod.eq_def
  · intros; lift_fuel trCall.eq_def
  · intros; lift_fuel trArgs.eq_def
  · intros; lift_fuel inlineFn.eq_def
  · intros; lift_fuel unpack.eq_def
  · intros; lift_fuel bindParams.eq_def
  · intros; lift_fuel trA.eq_def
  · intros; lift_fuel trBlockA.eq_def
  · intros; lift_fuel trLet.eq_def
  · intros; lift_fuel trOneOfMaps.eq_def
    all_goals apply monotone_apply; apply monotone_apply; assumption
  · intros; lift_fuel trPicks.eq_def
    all_goals apply monotone_apply; apply monotone_apply; assumption
  · intros; lift_fuel trAny.eq_def
    all_goals apply monotone_of_monotone_apply; intro; monotonicity; assumption
  · intros; lift_fuel trMatchA.eq_def
  · intros; lift_fuel trArmsSeqA.eq_def
  · intros; lift_fuel inlineA.eq_def
  · intros; lift_fuel bindParamsA.eq_def

private theorem steps (n : Nat) : Step (level n) := by
  induction n with
  | zero => exact base
  | succ n ih => exact advance n

private theorem stable {α : Type} (f : Nat → E α)
    (step : ∀ n, monotone (fun i => f (level n i))) {k k' : Nat} (le : k ≤ k')
    (done : f k ≠ fuelErr) : f k' = f k := by
  induction le with
  | refl => rfl
  | @step n _ ih =>
    have h : f n ⊑ f (n+1) := step n (FlatOrder.mk false false) (FlatOrder.mk false true) FlatOrder.rel.bot
    rw [ih] at h
    generalize f k = x at done h ⊢
    generalize f (n+1) = y at h ⊢
    cases h with
    | bot => exact False.elim (done rfl)
    | refl => rfl

theorem atType {Φ Γ cx k k' τ e t} (le : k ≤ k')
    (hit : trAt k Φ Γ cx τ e = .ok t) :
    trAt k' Φ Γ cx τ e = .ok t :=
  (stable (fun n => trAt n Φ Γ cx τ e) (fun n => (steps n).trAt Φ Γ cx τ e)
    le (by rw [hit]; exact nofun)).trans hit

/-- A typed union can revisit the same domain with a larger budget.
Keep completed refusals as well as successes, since the caller may
select the symbolic union after a refusal. -/
theorem domain {Φ Γ cx k k' t} (le : k ≤ k')
    (done : tyDom k Φ Γ cx t ≠ fuelErr) :
    tyDom k' Φ Γ cx t = tyDom k Φ Γ cx t :=
  stable (fun n => tyDom n Φ Γ cx t) (fun n => (steps n).tyDom Φ Γ cx t) le done

theorem block {Φ Γ cx k k' ss e} (le : k ≤ k')
    (done : trBlock k Φ Γ cx ss e ≠ fuelErr) :
    trBlock k' Φ Γ cx ss e = trBlock k Φ Γ cx ss e :=
  stable (fun n => trBlock n Φ Γ cx ss e) (fun n => (steps n).trBlock Φ Γ cx ss e) le done

theorem action {Φ Γ cx F alg out k k' ss e} (le : k ≤ k')
    (done : trBlockA k Φ Γ cx F alg out ss e ≠ fuelErr) :
    trBlockA k' Φ Γ cx F alg out ss e = trBlockA k Φ Γ cx F alg out ss e :=
  stable (fun n => trBlockA n Φ Γ cx F alg out ss e)
    (fun n => (steps n).trBlockA Φ Γ cx F alg (fun _ => out) ss e (monotone_const _)) le done

end Pipeline.Surface.Tr.Fuel

namespace Pipeline.Surface.Tr

theorem trBlock_mono {Φ Γ cx k k' ss e t} (le : k ≤ k')
    (hit : trBlock k Φ Γ cx ss e = .ok t) :
    trBlock k' Φ Γ cx ss e = .ok t :=
  (Fuel.block le (by rw [hit]; exact nofun)).trans hit

theorem trBlockA_mono {Φ Γ cx F alg out k k' ss e t} (le : k ≤ k')
    (hit : trBlockA k Φ Γ cx F alg out ss e = .ok t) :
    trBlockA k' Φ Γ cx F alg out ss e = .ok t :=
  (Fuel.action le (by rw [hit]; exact nofun)).trans hit

end Pipeline.Surface.Tr
