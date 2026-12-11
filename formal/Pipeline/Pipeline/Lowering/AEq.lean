import Pipeline.FreeVars

/-!
# Equivalence of Typed TLA terms (F0020, L5)

The lifted model and `elabModel`'s are compared part by part with `aeqE`/`aeqA`, which accept
two terms that are equal up to:

* the names of bound variables (`Γ` pairs the binders passed so far, innermost first);
* a variable bound on the left to a variable (`let p = self`, an argument passed on by an inlined
  call): an alias of whatever that variable stands for on the right (`Ent.left`);
* closed subterms without calls that evaluate to the same result (`ceq`): literals written in
  another order, constants folded;
* on actions, `let x = e; ret x` against `ret e` (the lift's continuation of an inlined call).

`aeqE_sound`, `aeqA_sound`: terms accepted evaluate alike in environments that agree along `Γ`
(`Agree`), under every mode and function environment. An alias needs the aliased variable to
have a value: it is bound, or one of the variables `D` the environments define (`self`).
-/

namespace Pipeline.Lowering

open TypedTLA
open Pipeline (free eval_congr)

/-- A binder pair, or a left variable that aliases a right one. -/
inductive Ent where
  | both (x y : Var)
  | left (x y : Var)

/-- Binder entries, innermost first. -/
abbrev Ren := List Ent

/-- The right variable a left variable stands for: through its innermost entry, unless a newer
binder pair rebinds that right variable; a free variable stands for itself. -/
def target : Ren → Var → Option Var
  | [], x => some x
  | .both a b :: Γ, x => if a == x then some b else (target Γ x).filter (· != b)
  | .left a b :: Γ, x => if a == x then some b else target Γ x

/-- The left variable is bound by an entry. -/
def bound : Ren → Var → Bool
  | [], _ => false
  | .both a _ :: Γ, x | .left a _ :: Γ, x => a == x || bound Γ x

/-- The environments agree along `Γ`, and every bound variable and every variable of `D` has a
value on the left. -/
def Agree (D : List Var) (Γ : Ren) (ρ ρ' : ValEnv) : Prop :=
  (∀ x y, target Γ x = some y → ρ x = ρ' y) ∧
    ∀ x, (bound Γ x || D.contains x) = true → ρ x ≠ none

section agree
variable {D : List Var} {Γ : Ren} {ρ ρ' : ValEnv}

theorem Agree.both (h : Agree D Γ ρ ρ') (x y : Var) (v : Val) :
    Agree D (.both x y :: Γ) (ρ.extend x v) (ρ'.extend y v) := by
  refine ⟨fun a b hab => ?_, fun a ha => ?_⟩
  · simp only [target, beq_iff_eq] at hab
    by_cases hx : x = a
    · subst hx; simp only [if_true, Option.some.injEq] at hab; subst hab
      simp [ValEnv.extend]
    · simp only [hx, if_false, Option.filter_eq_some_iff, bne_iff_ne, ne_eq] at hab
      obtain ⟨h1, h2⟩ := hab
      simp [ValEnv.extend, Ne.symm hx, h2, h.1 a b h1]
  · by_cases hx : a = x
    · subst hx; simp [ValEnv.extend]
    · simp only [bound, Bool.or_eq_true, beq_iff_eq, Ne.symm hx, false_or] at ha
      simpa [ValEnv.extend, hx] using h.2 a (by simpa using ha)

theorem Agree.left (h : Agree D Γ ρ ρ') {z y : Var} {v : Val} (hz : target Γ z = some y)
    (hv : ρ z = some v) (x : Var) : Agree D (.left x y :: Γ) (ρ.extend x v) ρ' := by
  refine ⟨fun a b hab => ?_, fun a ha => ?_⟩
  · simp only [target, beq_iff_eq] at hab
    by_cases hx : x = a
    · subst hx; simp only [if_true, Option.some.injEq] at hab; subst hab
      simp [ValEnv.extend, ← hv, h.1 z _ hz]
    · simp only [hx, if_false] at hab
      simp [ValEnv.extend, Ne.symm hx, h.1 a b hab]
  · by_cases hx : a = x
    · subst hx; simp [ValEnv.extend]
    · simp only [bound, Bool.or_eq_true, beq_iff_eq, Ne.symm hx, false_or] at ha
      simpa [ValEnv.extend, hx] using h.2 a (by simpa using ha)

theorem agree_nil (ρ : ValEnv) (hD : ∀ x ∈ D, ρ x ≠ none) : Agree D [] ρ ρ :=
  ⟨fun x y h => by simp only [target, Option.some.injEq] at h; rw [h],
   fun x hx => hD x (by simpa [bound] using hx)⟩

end agree

/-! ### Closed terms -/

/-- `e` calls no function: its value does not read the function environment. -/
def noCall : Expr → Bool
  | .var _ | .boolLit _ | .intLit _ | .bvLit .. | .atomLit _ | .setEmpty | .mapEmpty | .seqEmpty => true
  | .not a | .bvNot a | .bvCast _ _ a | .bvToInt a | .fst a | .snd a | .inl a | .inr a | .mapDom a | .head a | .tail a | .seqLen a | .seqSingle a | .setCard a | .bigUnion a | .powerset a => noCall a
  | .and a b | .or a b | .imp a b | .eq a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .le a b | .pair a b | .setInsert a b | .rangeSet a b | .mem a b | .setUnion a b | .setInter a b | .setDiff a b | .mapIdx a b | .seqAppend a b | .seqIdx a b | .setMaps a b
  | .bvArith _ _ a b | .bvDivRem _ a b | .bvBitwise _ a b | .bvCmp _ a b
  | .letIn _ a b | .forallIn _ a b | .existsIn _ a b | .mapOf _ a b | .choose _ a b => noCall a && noCall b
  | .ite a b d | .mapUpdate a b d | .seqSlice a b d | .matchSum a _ b _ d | .comp _ a b d =>
    noCall a && noCall b && noCall d
  | .call .. | .letRec .. => false

/-- Closed, and calling no function. -/
def closedB (e : Expr) : Bool := (free e).isEmpty && noCall e

/-- Two closed terms with the same result. -/
@[irreducible] def ceq (c : Cfg) (a b : Expr) : Bool :=
  closedB a && closedB b &&
    decide (evalM c .empty (fun _ => none) a = evalM c .empty (fun _ => none) b)

/-- A term without calls does not read the function environment. -/
theorem eval_noCall {c : Cfg} : ∀ (e : Expr) {δ δ' : FnEnv} {ρ : ValEnv}, noCall e = true →
    evalM c δ ρ e = evalM c δ' ρ e := by
  intro e
  induction e with
  | var | boolLit | intLit | bvLit | atomLit | setEmpty | mapEmpty | seqEmpty => intros; rfl
  | not a ih | bvNot a ih | bvCast _ _ a ih | bvToInt a ih | fst a ih | snd a ih | inl a ih | inr a ih | mapDom a ih | head a ih | tail a ih | seqLen a ih | seqSingle a ih | setCard a ih | bigUnion a ih | powerset a ih =>
    intro δ δ' ρ h
    simp only [noCall] at h
    simp only [evalM, ih (δ := δ) (δ' := δ') h]
  | and a₁ a₂ ih₁ ih₂ | or a₁ a₂ ih₁ ih₂ | imp a₁ a₂ ih₁ ih₂ | eq a₁ a₂ ih₁ ih₂
  | add a₁ a₂ ih₁ ih₂ | sub a₁ a₂ ih₁ ih₂ | mul a₁ a₂ ih₁ ih₂ | div a₁ a₂ ih₁ ih₂
  | mod a₁ a₂ ih₁ ih₂ | lt a₁ a₂ ih₁ ih₂ | le a₁ a₂ ih₁ ih₂ | pair a₁ a₂ ih₁ ih₂
  | setInsert a₁ a₂ ih₁ ih₂ | rangeSet a₁ a₂ ih₁ ih₂ | mem a₁ a₂ ih₁ ih₂ | setUnion a₁ a₂ ih₁ ih₂
  | setInter a₁ a₂ ih₁ ih₂ | setDiff a₁ a₂ ih₁ ih₂ | mapIdx a₁ a₂ ih₁ ih₂ | seqAppend a₁ a₂ ih₁ ih₂
  | seqIdx a₁ a₂ ih₁ ih₂ | setMaps a₁ a₂ ih₁ ih₂ =>
    intro δ δ' ρ h
    simp only [noCall, Bool.and_eq_true] at h
    simp only [evalM, ih₁ (δ := δ) (δ' := δ') h.1, ih₂ (δ := δ) (δ' := δ') h.2]
  | ite a₁ a₂ a₃ ih₁ ih₂ ih₃ | mapUpdate a₁ a₂ a₃ ih₁ ih₂ ih₃ | seqSlice a₁ a₂ a₃ ih₁ ih₂ ih₃ =>
    intro δ δ' ρ h
    simp only [noCall, Bool.and_eq_true] at h
    simp only [evalM, ih₁ (δ := δ) (δ' := δ') h.1.1, ih₂ (δ := δ) (δ' := δ') h.1.2,
      ih₃ (δ := δ) (δ' := δ') h.2]
  | bvArith _ _ a₁ a₂ ih₁ ih₂ | bvDivRem _ a₁ a₂ ih₁ ih₂ | bvBitwise _ a₁ a₂ ih₁ ih₂ | bvCmp _ a₁ a₂ ih₁ ih₂ =>
    intro δ δ' ρ h
    simp only [noCall, Bool.and_eq_true] at h
    simp only [evalM, ih₁ (δ := δ) (δ' := δ') h.1, ih₂ (δ := δ) (δ' := δ') h.2]
  | letIn x a₁ a₂ ih₁ ih₂ | forallIn x a₁ a₂ ih₁ ih₂ | existsIn x a₁ a₂ ih₁ ih₂ | mapOf x a₁ a₂ ih₁ ih₂ | choose x a₁ a₂ ih₁ ih₂ =>
    intro δ δ' ρ h
    simp only [noCall, Bool.and_eq_true] at h
    have hb : ∀ v, evalM c δ (ρ.extend x v) a₂ = evalM c δ' (ρ.extend x v) a₂ :=
      fun v => ih₂ h.2
    simp only [evalM, ih₁ (δ := δ) (δ' := δ') h.1, hb]
  | matchSum s x l y r ihs ihl ihr =>
    intro δ δ' ρ h
    simp only [noCall, Bool.and_eq_true] at h
    have hl : ∀ v, evalM c δ (ρ.extend x v) l = evalM c δ' (ρ.extend x v) l := fun v => ihl h.1.2
    have hr : ∀ v, evalM c δ (ρ.extend y v) r = evalM c δ' (ρ.extend y v) r := fun v => ihr h.2
    simp only [evalM, ihs (δ := δ) (δ' := δ') h.1.1, hl, hr]
  | comp x d p e ihd ihp ihe =>
    intro δ δ' ρ h
    simp only [noCall, Bool.and_eq_true] at h
    have hp : ∀ v, evalM c δ (ρ.extend x v) p = evalM c δ' (ρ.extend x v) p := fun v => ihp h.1.2
    have he : ∀ v, evalM c δ (ρ.extend x v) e = evalM c δ' (ρ.extend x v) e := fun v => ihe h.2
    simp only [evalM, ihd (δ := δ) (δ' := δ') h.1.1, hp, he]
  | call | letRec => intro δ δ' ρ h; simp [noCall] at h

theorem eval_closed {c : Cfg} {e : Expr} {δ : FnEnv} {ρ : ValEnv} (h : closedB e = true) :
    evalM c δ ρ e = evalM c .empty (fun _ => none) e := by
  simp only [closedB, Bool.and_eq_true, List.isEmpty_iff] at h
  rw [eval_noCall e (δ' := .empty) h.2]
  exact eval_congr e fun x hx => by rw [h.1] at hx; cases hx

theorem ceq_sound {c : Cfg} {a b : Expr} {δ : FnEnv} {ρ ρ' : ValEnv} (h : ceq c a b = true) :
    evalM c δ ρ a = evalM c δ ρ' b := by
  unfold ceq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [eval_closed h.1.1, eval_closed h.1.2, h.2]

/-! ### Expressions -/

/-- **Equivalence of expressions**, along the binder entries `Γ`; `D` are the free variables
the environments define. -/
def aeqE (c : Cfg) (D : List Var) (Γ : Ren) : Expr → Expr → Bool
  | .var x, b => match b with | .var y => target Γ x == some y | _ => false
  | .boolLit u, b => match b with | .boolLit v => u == v | _ => false
  | .intLit u, b => match b with | .intLit v => u == v | _ => false
  | .atomLit u, b => match b with | .atomLit v => u == v | _ => false
  | .bvLit s w v, b => decide (Expr.bvLit s w v = b)
  | .setEmpty, b => match b with | .setEmpty => true | _ => false
  | .mapEmpty, b => match b with | .mapEmpty => true | _ => false
  | .seqEmpty, b => match b with | .seqEmpty => true | _ => false
  | .not a, b => match b with | .not b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .bvNot a, b => match b with | .bvNot b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .bvCast s w a, b => match b with
    | .bvCast s' w' b => s == s' && w == w' && (aeqE c D Γ a b || ceq c a b)
    | _ => false
  | .bvToInt a, b => match b with | .bvToInt b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .fst a, b => match b with | .fst b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .snd a, b => match b with | .snd b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .inl a, b => match b with | .inl b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .inr a, b => match b with | .inr b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .mapDom a, b => match b with | .mapDom b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .head a, b => match b with | .head b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .tail a, b => match b with | .tail b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .seqLen a, b => match b with | .seqLen b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .setCard a, b => match b with | .setCard b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .bigUnion a, b => match b with | .bigUnion b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .powerset a, b => match b with | .powerset b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .seqSingle a, b => match b with | .seqSingle b => (aeqE c D Γ a b || ceq c a b) | _ => false
  | .and a₁ a₂, b => match b with
    | .and b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .or a₁ a₂, b => match b with
    | .or b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .imp a₁ a₂, b => match b with
    | .imp b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .eq a₁ a₂, b => match b with
    | .eq b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .add a₁ a₂, b => match b with
    | .add b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .sub a₁ a₂, b => match b with
    | .sub b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .mul a₁ a₂, b => match b with
    | .mul b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .div a₁ a₂, b => match b with
    | .div b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .mod a₁ a₂, b => match b with
    | .mod b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .lt a₁ a₂, b => match b with
    | .lt b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .le a₁ a₂, b => match b with
    | .le b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .pair a₁ a₂, b => match b with
    | .pair b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .setInsert a₁ a₂, b => match b with
    | .setInsert b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .rangeSet a₁ a₂, b => match b with
    | .rangeSet b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .mem a₁ a₂, b => match b with
    | .mem b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .setUnion a₁ a₂, b => match b with
    | .setUnion b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .setInter a₁ a₂, b => match b with
    | .setInter b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .setDiff a₁ a₂, b => match b with
    | .setDiff b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .mapIdx a₁ a₂, b => match b with
    | .mapIdx b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .seqAppend a₁ a₂, b => match b with
    | .seqAppend b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .setMaps a₁ a₂, b => match b with
    | .setMaps b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .seqIdx a₁ a₂, b => match b with
    | .seqIdx b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .ite a₁ a₂ a₃, b => match b with
    | .ite b₁ b₂ b₃ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂) && (aeqE c D Γ a₃ b₃ || ceq c a₃ b₃)
    | _ => false
  | .mapUpdate a₁ a₂ a₃, b => match b with
    | .mapUpdate b₁ b₂ b₃ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂) && (aeqE c D Γ a₃ b₃ || ceq c a₃ b₃)
    | _ => false
  | .seqSlice a₁ a₂ a₃, b => match b with
    | .seqSlice b₁ b₂ b₃ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂) && (aeqE c D Γ a₃ b₃ || ceq c a₃ b₃)
    | _ => false
  | .bvArith m op a₁ a₂, b => match b with
    | .bvArith m' op' b₁ b₂ => m == m' && op == op' && (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .bvDivRem r a₁ a₂, b => match b with
    | .bvDivRem r' b₁ b₂ => r == r' && (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .bvBitwise op a₁ a₂, b => match b with
    | .bvBitwise op' b₁ b₂ => op == op' && (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .bvCmp s a₁ a₂, b => match b with
    | .bvCmp s' b₁ b₂ => s == s' && (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D Γ a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .forallIn x a₁ a₂, b => match b with
    | .forallIn y b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D (.both x y :: Γ) a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .existsIn x a₁ a₂, b => match b with
    | .existsIn y b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D (.both x y :: Γ) a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .mapOf x a₁ a₂, b => match b with
    | .mapOf y b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D (.both x y :: Γ) a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .choose x a₁ a₂, b => match b with
    | .choose y b₁ b₂ => (aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D (.both x y :: Γ) a₂ b₂ || ceq c a₂ b₂)
    | _ => false
  | .letIn x a₁ a₂, b =>
    -- A variable bound to a variable is paired with the other side's binder when that binds
    -- the same value, and is otherwise an alias of it.
    let alias : Bool := match a₁ with
      | .var z => match target Γ z with
        | some y => (bound Γ z || D.contains z) && (aeqE c D (.left x y :: Γ) a₂ b || ceq c a₂ b)
        | none => false
      | _ => false
    match b with
    | .letIn y b₁ b₂ => ((aeqE c D Γ a₁ b₁ || ceq c a₁ b₁) && (aeqE c D (.both x y :: Γ) a₂ b₂ || ceq c a₂ b₂)) || alias
    | _ => alias
  | .matchSum s x l y r, b => match b with
    | .matchSum s' x' l' y' r' => (aeqE c D Γ s s' || ceq c s s') && (aeqE c D (.both x x' :: Γ) l l' || ceq c l l') && (aeqE c D (.both y y' :: Γ) r r' || ceq c r r')
    | _ => false
  | .comp x d p e, b => match b with
    | .comp y d' p' e' => (aeqE c D Γ d d' || ceq c d d') && (aeqE c D (.both x y :: Γ) p p' || ceq c p p') && (aeqE c D (.both x y :: Γ) e e' || ceq c e e')
    | _ => false
  | .call f a, b => match b with | .call g b => f == g && (aeqE c D Γ a b || ceq c a b) | _ => false
  | .letRec f x body e, b => match b with
    | .letRec g y body' e' => f == g && (aeqE c D (.both x y :: Γ) body body' || ceq c body body') && (aeqE c D Γ e e' || ceq c e e')
    | _ => false

section sound
variable {c : Cfg} {D : List Var}

/-- A subterm compared by `aeqE`, or as closed. -/
theorem or_sound {a b : Expr} {Γ : Ren} {δ : FnEnv} {ρ ρ' : ValEnv}
    (ih : aeqE c D Γ a b = true → Agree D Γ ρ ρ' → evalM c δ ρ a = evalM c δ ρ' b)
    (h : (aeqE c D Γ a b || ceq c a b) = true) (hA : Agree D Γ ρ ρ') :
    evalM c δ ρ a = evalM c δ ρ' b := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact ih h hA
  · exact ceq_sound h

set_option maxHeartbeats 4000000 in
/-- **Equivalent expressions evaluate alike.** -/
theorem aeqE_sound : ∀ (a b : Expr) {Γ : Ren} {δ : FnEnv} {ρ ρ' : ValEnv},
    aeqE c D Γ a b = true → Agree D Γ ρ ρ' → evalM c δ ρ a = evalM c δ ρ' b := by
  intro a
  induction a with
  | var x =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true, beq_iff_eq] at h
    simp only [evalM, hA.1 _ _ h]
  | boolLit _ | intLit _ | atomLit _ =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true, beq_iff_eq] at h
    subst h; rfl
  | bvLit s w v =>
    intro b Γ δ ρ ρ' h hA
    simp only [aeqE, decide_eq_true_eq] at h
    subst h; rfl
  | setEmpty | mapEmpty | seqEmpty =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true] at h
    rfl
  | bvCast _ _ a ih =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h₁⟩ := h
    simp only [evalM, or_sound (δ := δ) (ih _) h₁ hA]
  | bvToInt a ih =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true] at h
    simp only [evalM, or_sound (δ := δ) (ih _) h hA]
  | not a ih | bvNot a ih | fst a ih | snd a ih | inl a ih | inr a ih | mapDom a ih | head a ih | tail a ih | seqLen a ih | seqSingle a ih | setCard a ih | bigUnion a ih | powerset a ih =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true] at h
    simp only [evalM, or_sound (δ := δ) (ih _) h hA]
  | and a₁ a₂ ih₁ ih₂ | or a₁ a₂ ih₁ ih₂ | imp a₁ a₂ ih₁ ih₂ | eq a₁ a₂ ih₁ ih₂
  | add a₁ a₂ ih₁ ih₂ | sub a₁ a₂ ih₁ ih₂ | mul a₁ a₂ ih₁ ih₂ | div a₁ a₂ ih₁ ih₂
  | mod a₁ a₂ ih₁ ih₂ | lt a₁ a₂ ih₁ ih₂ | le a₁ a₂ ih₁ ih₂ | pair a₁ a₂ ih₁ ih₂
  | setInsert a₁ a₂ ih₁ ih₂ | rangeSet a₁ a₂ ih₁ ih₂ | mem a₁ a₂ ih₁ ih₂ | setUnion a₁ a₂ ih₁ ih₂
  | setInter a₁ a₂ ih₁ ih₂ | setDiff a₁ a₂ ih₁ ih₂ | mapIdx a₁ a₂ ih₁ ih₂ | seqAppend a₁ a₂ ih₁ ih₂
  | seqIdx a₁ a₂ ih₁ ih₂ | setMaps a₁ a₂ ih₁ ih₂ =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [evalM, or_sound (δ := δ) (ih₁ _) h.1 hA, or_sound (δ := δ) (ih₂ _) h.2 hA]
  | ite a₁ a₂ a₃ ih₁ ih₂ ih₃ | mapUpdate a₁ a₂ a₃ ih₁ ih₂ ih₃ | seqSlice a₁ a₂ a₃ ih₁ ih₂ ih₃ =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [evalM, or_sound (δ := δ) (ih₁ _) h.1.1 hA, or_sound (δ := δ) (ih₂ _) h.1.2 hA,
      or_sound (δ := δ) (ih₃ _) h.2 hA]
  | bvArith _ _ a₁ a₂ ih₁ ih₂ =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩ := h
    simp only [evalM, or_sound (δ := δ) (ih₁ _) h₁ hA, or_sound (δ := δ) (ih₂ _) h₂ hA]
  | bvDivRem _ a₁ a₂ ih₁ ih₂ | bvBitwise _ a₁ a₂ ih₁ ih₂ | bvCmp _ a₁ a₂ ih₁ ih₂ =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
    simp only [evalM, or_sound (δ := δ) (ih₁ _) h₁ hA, or_sound (δ := δ) (ih₂ _) h₂ hA]
  | forallIn x a₁ a₂ ih₁ ih₂ | existsIn x a₁ a₂ ih₁ ih₂ | mapOf x a₁ a₂ ih₁ ih₂ | choose x a₁ a₂ ih₁ ih₂ =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i y _ _
    have hb : ∀ v, evalM c δ (ρ.extend x v) a₂ = evalM c δ (ρ'.extend y v) _ :=
      fun v => or_sound (ih₂ _) h.2 (hA.both x y v)
    simp only [evalM, or_sound (δ := δ) (ih₁ _) h.1 hA, hb]
  | letIn x a₁ a₂ ih₁ ih₂ =>
    intro b Γ δ ρ ρ' h hA
    have hal : ∀ z, a₁ = .var z → (match target Γ z with
        | some y => (bound Γ z || D.contains z) &&
            (aeqE c D (.left x y :: Γ) a₂ b || ceq c a₂ b)
        | none => false) = true → evalM c δ ρ (.letIn x a₁ a₂) = evalM c δ ρ' b := by
      intro z hz h'
      subst hz
      split at h'
      · next y hy =>
        simp only [Bool.and_eq_true] at h'
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hA.2 z h'.1)
        simp only [evalM, hv]
        exact or_sound (ih₂ _) h'.2 (hA.left hy hv x)
      · cases h'
    cases b with
    | letIn y b₁ b₂ =>
      simp only [aeqE, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨h₁, h₂⟩ | h
      · have hb : ∀ v, evalM c δ (ρ.extend x v) a₂ = evalM c δ (ρ'.extend y v) b₂ :=
          fun v => or_sound (ih₂ _) (Bool.or_eq_true_iff.2 h₂) (hA.both x y v)
        simp only [evalM, or_sound (δ := δ) (ih₁ _) (Bool.or_eq_true_iff.2 h₁) hA, hb]
      · cases a₁ with
        | var z => exact hal z rfl h
        | _ => simp at h
    | _ =>
      simp only [aeqE] at h
      cases a₁ with
      | var z => exact hal z rfl h
      | _ => simp at h
  | matchSum s x l y r ihs ihl ihr =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i x' _ y' _
    have hl : ∀ v, evalM c δ (ρ.extend x v) l = evalM c δ (ρ'.extend x' v) _ :=
      fun v => or_sound (ihl _) h.1.2 (hA.both x x' v)
    have hr : ∀ v, evalM c δ (ρ.extend y v) r = evalM c δ (ρ'.extend y' v) _ :=
      fun v => or_sound (ihr _) h.2 (hA.both y y' v)
    simp only [evalM, or_sound (δ := δ) (ihs _) h.1.1 hA, hl, hr]
  | comp x d p e ihd ihp ihe =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i y _ _ _
    have hp : ∀ v, evalM c δ (ρ.extend x v) p = evalM c δ (ρ'.extend y v) _ :=
      fun v => or_sound (ihp _) h.1.2 (hA.both x y v)
    have he : ∀ v, evalM c δ (ρ.extend x v) e = evalM c δ (ρ'.extend y v) _ :=
      fun v => or_sound (ihe _) h.2 (hA.both x y v)
    simp only [evalM, or_sound (δ := δ) (ihd _) h.1.1 hA, hp, he]
  | call f a ih =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [evalM, or_sound (δ := δ) (ih _) h hA]
  | letRec f x body e ihb ihe =>
    intro b Γ δ ρ ρ' h hA
    cases b <;> simp only [aeqE, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rename_i g y _ _
    obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
    have hb : (fun (g' : Val → EvalRes) v => evalM c (δ.extend f g') (ρ.extend x v) body) =
        fun g' v => evalM c (δ.extend f g') (ρ'.extend y v) _ :=
      funext fun g' => funext fun v => or_sound (ihb _) h₁ (hA.both x y v)
    simp only [evalM, hb]
    exact or_sound (ihe _) h₂ hA

end sound

/-! ### Actions -/

/-- A subterm compared by `aeqE`, or as closed. -/
def eqE (c : Cfg) (D : List Var) (Γ : Ren) (a b : Expr) : Bool := aeqE c D Γ a b || ceq c a b

theorem eqE_sound {c : Cfg} {D : List Var} {Γ : Ren} {a b : Expr} {δ : FnEnv} {ρ ρ' : ValEnv}
    (h : eqE c D Γ a b = true) (hA : Agree D Γ ρ ρ') : evalM c δ ρ a = evalM c δ ρ' b :=
  or_sound (aeqE_sound a b) h hA

/-- `a` returns the variable `x`, through aliases: `let y = x; … ret y`. -/
def retsVar (x : Var) : Action → Bool
  | .ret (.var x') => x' == x
  | .letAct y (.var x') a => x' == x && retsVar y a
  | _ => false

theorem retsVar_eval {c : Cfg} : ∀ (a : Action) {x : Var} {ρ : ValEnv} {v : Val},
    retsVar x a = true → evalM c .empty ρ (.var x) = .ok v → evalActionM c ρ a = ([v], false)
  | .ret e, x, ρ, v, h, hv => by
    cases e <;> simp only [retsVar, Bool.false_eq_true, beq_iff_eq] at h
    subst h
    simp [evalActionM, hv]
  | .letAct y e a, x, ρ, v, h, hv => by
    cases e <;> simp only [retsVar, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [evalActionM, hv]
    exact retsVar_eval a h (by simp [evalM, ValEnv.extend])
  | .req _ _, _, _, _, h, _ | .any _, _, _, _, h, _ | .oneOf _ _ _, _, _, _, h, _ => by
    simp [retsVar] at h

mutual
/-- **Equivalence of actions**, along `Γ`. Besides the rules of `aeqE`: `let x = z` with `z`
defined is an alias (`Ent.left`), and `let x = e; ret x` is `ret e`. -/
def aeqA (c : Cfg) (D : List Var) (Γ : Ren) : Action → Action → Bool
  | .ret a, b => match b with | .ret b => eqE c D Γ a b | _ => false
  | .letAct x e a, b =>
    let pair : Bool := match b with
      | .letAct y e' b' => eqE c D Γ e e' && aeqA c D (.both x y :: Γ) a b'
      | _ => false
    let alias : Bool := match e with
      | .var z => match target Γ z with
        | some y => (bound Γ z || D.contains z) && aeqA c D (.left x y :: Γ) a b
        | none => false
      | _ => false
    let yieldLet : Bool := retsVar x a && match b with
      | .ret e' => eqE c D Γ e e'
      | _ => false
    pair || alias || yieldLet
  | .req p a, b => match b with
    | .req q b => eqE c D Γ p q && aeqA c D Γ a b
    | _ => false
  | .any as, b => match b with
    | .any bs => aeqAs c D Γ as bs
    | _ => false
  | .oneOf x d a, b => match b with
    | .oneOf y d' b => eqE c D Γ d d' && aeqA c D (.both x y :: Γ) a b
    | _ => false
/-- `aeqA` branch by branch. -/
def aeqAs (c : Cfg) (D : List Var) (Γ : Ren) : List Action → List Action → Bool
  | [], [] => true
  | a :: as, b :: bs => aeqA c D Γ a b && aeqAs c D Γ as bs
  | _, _ => false
end

theorem oneOf_congr {f g : Val → List Val × Bool} (h : ∀ v, f v = g v) (xs : List Val) :
    evalAction.evalOneOfList f xs = evalAction.evalOneOfList g xs := by
  rw [funext h]

mutual
/-- **Equivalent actions have the same candidates and error flag.** -/
theorem aeqA_sound {c : Cfg} {D : List Var} : ∀ (a b : Action) {Γ : Ren} {ρ ρ' : ValEnv},
    aeqA c D Γ a b = true → Agree D Γ ρ ρ' → evalActionM c ρ a = evalActionM c ρ' b
  | .ret a, b, Γ, ρ, ρ', h, hA => by
    cases b <;> simp only [aeqA, Bool.false_eq_true] at h
    simp only [evalActionM, eqE_sound (δ := .empty) h hA]
  | .letAct x e a, b, Γ, ρ, ρ', h, hA => by
    simp only [aeqA, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · cases b <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
      rename_i y _ _
      simp only [evalActionM, eqE_sound (δ := .empty) h.1 hA]
      split
      · exact aeqA_sound _ _ h.2 (hA.both x y _)
      · rfl
    · cases e <;> simp only [Bool.false_eq_true] at h
      rename_i z
      split at h
      · next y hy =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hA.2 z h.1)
        simp only [evalActionM, evalM, hv]
        exact aeqA_sound _ _ h.2 (hA.left hy hv x)
      · cases h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨hr, h⟩ := h
      cases b <;> simp only [Bool.false_eq_true] at h
      simp only [evalActionM, ← eqE_sound (δ := .empty) h hA]
      split
      · exact retsVar_eval a hr (by simp [evalM, ValEnv.extend])
      · rfl
  | .req p a, b, Γ, ρ, ρ', h, hA => by
    cases b <;> simp only [aeqA, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [evalActionM, eqE_sound (δ := .empty) h.1 hA, aeqA_sound _ _ h.2 hA]
  | .any as, b, Γ, ρ, ρ', h, hA => by
    cases b <;> simp only [aeqA, Bool.false_eq_true] at h
    simp only [evalActionM]
    exact aeqAs_sound _ _ h hA
  | .oneOf x d a, b, Γ, ρ, ρ', h, hA => by
    cases b <;> simp only [aeqA, Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i y _ _
    simp only [evalActionM, eqE_sound (δ := .empty) h.1 hA]
    split <;> try rfl
    exact oneOf_congr (fun v => aeqA_sound _ _ h.2 (hA.both x y v)) _
theorem aeqAs_sound {c : Cfg} {D : List Var} : ∀ (as bs : List Action) {Γ : Ren} {ρ ρ' : ValEnv},
    aeqAs c D Γ as bs = true → Agree D Γ ρ ρ' → evalActionsM c ρ as = evalActionsM c ρ' bs
  | [], [], _, _, _, _, _ => rfl
  | a :: as, b :: bs, Γ, ρ, ρ', h, hA => by
    simp only [aeqAs, Bool.and_eq_true] at h
    simp only [evalActionsM, aeqA_sound _ _ h.1 hA, aeqAs_sound _ _ h.2 hA]
  | [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, h, _ => by simp [aeqAs] at h
end

end Pipeline.Lowering
