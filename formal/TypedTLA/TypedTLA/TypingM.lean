import TypedTLA.Mode

/-!
# Typed TLA: typing under a mode, with recursive functions

`HasType` (`Syntax.lean`) has no rule for `call` and `letRec`, so a term with a recursive
function is not typed by it. `HasTypeM Φ Γ e τ` is `HasType` with a second context `Φ` for
functions, each typed by its argument and result type, and the two rules for `call` and
`letRec`. A function is typed by its body: `letRec f x body e` is typed when `body` has the
result type under `x` at the argument type and `f` at the function's type.

`type_soundnessM` is `type_soundness` for `evalM`, the evaluator of every Pipeline model,
at every integer mode and recursion depth: if a well-typed term evaluates to a value, the
value has the term's (widened) type. Functions in `δ` are required to map values of their
argument type to values of their result type (`FnOk`); `letRec` keeps that true at every
unfolding depth.
-/

namespace TypedTLA

/-- The types of the functions in scope: argument and result. -/
abbrev FnTyEnv := Var → Option (Ty × Ty)

def FnTyEnv.extend (Φ : FnTyEnv) (f : Var) (a r : Ty) : FnTyEnv :=
  fun h => if h = f then some (a, r) else Φ h

/-- No function in scope. -/
def FnTyEnv.empty : FnTyEnv := fun _ => none

inductive HasTypeM : FnTyEnv → TyEnv → Expr → Ty → Prop where
  | var {Φ Γ x t} : Γ x = some t → HasTypeM Φ Γ (.var x) t
  | sub {Φ Γ e t₁ t₂} : HasTypeM Φ Γ e t₁ → Subtype t₁ t₂ → HasTypeM Φ Γ e t₂
  | boolLit {Φ Γ b} : HasTypeM Φ Γ (.boolLit b) .bool
  | intLit {Φ Γ n} : HasTypeM Φ Γ (.intLit n) .int
  | bvLit {Φ Γ s w v} : HasTypeM Φ Γ (.bvLit s w v) (.bv s w)
  | atomLit {Φ Γ a} : HasTypeM Φ Γ (.atomLit a) .atom
  | not {Φ Γ e} : HasTypeM Φ Γ e .bool → HasTypeM Φ Γ (.not e) .bool
  | and {Φ Γ e₁ e₂} : HasTypeM Φ Γ e₁ .bool → HasTypeM Φ Γ e₂ .bool → HasTypeM Φ Γ (.and e₁ e₂) .bool
  | or {Φ Γ e₁ e₂} : HasTypeM Φ Γ e₁ .bool → HasTypeM Φ Γ e₂ .bool → HasTypeM Φ Γ (.or e₁ e₂) .bool
  | imp {Φ Γ e₁ e₂} : HasTypeM Φ Γ e₁ .bool → HasTypeM Φ Γ e₂ .bool → HasTypeM Φ Γ (.imp e₁ e₂) .bool
  | ite {Φ Γ c t e τ} : HasTypeM Φ Γ c .bool → HasTypeM Φ Γ t τ → HasTypeM Φ Γ e τ → HasTypeM Φ Γ (.ite c t e) τ
  | eq {Φ Γ e₁ e₂ τ} : HasTypeM Φ Γ e₁ τ → HasTypeM Φ Γ e₂ τ → HasTypeM Φ Γ (.eq e₁ e₂) .bool
  | add {Φ Γ e₁ e₂} : HasTypeM Φ Γ e₁ .int → HasTypeM Φ Γ e₂ .int → HasTypeM Φ Γ (.add e₁ e₂) .int
  | subOp {Φ Γ e₁ e₂} : HasTypeM Φ Γ e₁ .int → HasTypeM Φ Γ e₂ .int → HasTypeM Φ Γ (.sub e₁ e₂) .int
  | mul {Φ Γ e₁ e₂} : HasTypeM Φ Γ e₁ .int → HasTypeM Φ Γ e₂ .int → HasTypeM Φ Γ (.mul e₁ e₂) .int
  | div {Φ Γ e₁ e₂} : HasTypeM Φ Γ e₁ .int → HasTypeM Φ Γ e₂ .int → HasTypeM Φ Γ (.div e₁ e₂) .int
  | mod {Φ Γ e₁ e₂} : HasTypeM Φ Γ e₁ .int → HasTypeM Φ Γ e₂ .int → HasTypeM Φ Γ (.mod e₁ e₂) .int
  | lt {Φ Γ e₁ e₂} : HasTypeM Φ Γ e₁ .int → HasTypeM Φ Γ e₂ .int → HasTypeM Φ Γ (.lt e₁ e₂) .bool
  | le {Φ Γ e₁ e₂} : HasTypeM Φ Γ e₁ .int → HasTypeM Φ Γ e₂ .int → HasTypeM Φ Γ (.le e₁ e₂) .bool
  | bvArith {Φ Γ mode op e₁ e₂ s w} :
      HasTypeM Φ Γ e₁ (.bv s w) → HasTypeM Φ Γ e₂ (.bv s w) →
      HasTypeM Φ Γ (.bvArith mode op e₁ e₂) (.bv s w)
  | bvDivRem {Φ Γ isRem e₁ e₂ s w} :
      HasTypeM Φ Γ e₁ (.bv s w) → HasTypeM Φ Γ e₂ (.bv s w) →
      HasTypeM Φ Γ (.bvDivRem isRem e₁ e₂) (.bv s w)
  | bvBitwise {Φ Γ op e₁ e₂ s w} :
      HasTypeM Φ Γ e₁ (.bv s w) → HasTypeM Φ Γ e₂ (.bv s w) →
      HasTypeM Φ Γ (.bvBitwise op e₁ e₂) (.bv s w)
  | bvNot {Φ Γ e s w} :
      HasTypeM Φ Γ e (.bv s w) → HasTypeM Φ Γ (.bvNot e) (.bv s w)
  | bvCmp {Φ Γ strict e₁ e₂ s w} :
      HasTypeM Φ Γ e₁ (.bv s w) → HasTypeM Φ Γ e₂ (.bv s w) →
      HasTypeM Φ Γ (.bvCmp strict e₁ e₂) .bool
  | bvCastInt {Φ Γ s w e} : HasTypeM Φ Γ e .int → HasTypeM Φ Γ (.bvCast s w e) (.bv s w)
  | bvCastBv {Φ Γ s w s' w' e} :
      HasTypeM Φ Γ e (.bv s' w') → HasTypeM Φ Γ (.bvCast s w e) (.bv s w)
  | bvToInt {Φ Γ e s w} : HasTypeM Φ Γ e (.bv s w) → HasTypeM Φ Γ (.bvToInt e) .int
  | letIn {Φ Γ x e₁ e₂ t₁ t₂} :
      HasTypeM Φ Γ e₁ t₁ → HasTypeM Φ (Γ.extend x t₁) e₂ t₂ → HasTypeM Φ Γ (.letIn x e₁ e₂) t₂
  | pair {Φ Γ e₁ e₂ t₁ t₂} :
      HasTypeM Φ Γ e₁ t₁ → HasTypeM Φ Γ e₂ t₂ → HasTypeM Φ Γ (.pair e₁ e₂) (.pair t₁ t₂)
  | fst {Φ Γ e t₁ t₂} : HasTypeM Φ Γ e (.pair t₁ t₂) → HasTypeM Φ Γ (.fst e) t₁
  | snd {Φ Γ e t₁ t₂} : HasTypeM Φ Γ e (.pair t₁ t₂) → HasTypeM Φ Γ (.snd e) t₂
  | inl {Φ Γ e t₁ t₂} : HasTypeM Φ Γ e t₁ → HasTypeM Φ Γ (.inl e) (.sum t₁ t₂)
  | inr {Φ Γ e t₁ t₂} : HasTypeM Φ Γ e t₂ → HasTypeM Φ Γ (.inr e) (.sum t₁ t₂)
  | matchSum {Φ Γ scrut x eL y eR t₁ t₂ τ} :
      HasTypeM Φ Γ scrut (.sum t₁ t₂) →
      HasTypeM Φ (Γ.extend x t₁) eL τ →
      HasTypeM Φ (Γ.extend y t₂) eR τ →
      HasTypeM Φ Γ (.matchSum scrut x eL y eR) τ
  | setEmpty {Φ Γ τ} : HasTypeM Φ Γ .setEmpty (.set τ)
  | setInsert {Φ Γ e es τ} :
      HasTypeM Φ Γ e τ → HasTypeM Φ Γ es (.set τ) → HasTypeM Φ Γ (.setInsert e es) (.set τ)
  | rangeSet {Φ Γ lo hi} :
      HasTypeM Φ Γ lo .int → HasTypeM Φ Γ hi .int → HasTypeM Φ Γ (.rangeSet lo hi) (.set .int)
  | mem {Φ Γ e₁ e₂ τ} : HasTypeM Φ Γ e₁ τ → HasTypeM Φ Γ e₂ (.set τ) → HasTypeM Φ Γ (.mem e₁ e₂) .bool
  | setUnion {Φ Γ e₁ e₂ τ} :
      HasTypeM Φ Γ e₁ (.set τ) → HasTypeM Φ Γ e₂ (.set τ) → HasTypeM Φ Γ (.setUnion e₁ e₂) (.set τ)
  | setInter {Φ Γ e₁ e₂ τ} :
      HasTypeM Φ Γ e₁ (.set τ) → HasTypeM Φ Γ e₂ (.set τ) → HasTypeM Φ Γ (.setInter e₁ e₂) (.set τ)
  | setDiff {Φ Γ e₁ e₂ τ} :
      HasTypeM Φ Γ e₁ (.set τ) → HasTypeM Φ Γ e₂ (.set τ) → HasTypeM Φ Γ (.setDiff e₁ e₂) (.set τ)
  | setCard {Φ Γ e τ} : HasTypeM Φ Γ e (.set τ) → HasTypeM Φ Γ (.setCard e) .int
  | bigUnion {Φ Γ e τ} : HasTypeM Φ Γ e (.set (.set τ)) → HasTypeM Φ Γ (.bigUnion e) (.set τ)
  | powerset {Φ Γ e τ} : HasTypeM Φ Γ e (.set τ) → HasTypeM Φ Γ (.powerset e) (.set (.set τ))
  | setMaps {Φ Γ d r tk tv} :
      HasTypeM Φ Γ d (.set tk) → HasTypeM Φ Γ r (.set tv) → HasTypeM Φ Γ (.setMaps d r) (.set (.map tk tv))
  | mapEmpty {Φ Γ tk tv} : HasTypeM Φ Γ .mapEmpty (.map tk tv)
  | mapIdx {Φ Γ em ek tk tv} :
      HasTypeM Φ Γ em (.map tk tv) → HasTypeM Φ Γ ek tk → HasTypeM Φ Γ (.mapIdx em ek) tv
  | mapUpdate {Φ Γ em ek ev tk tv} :
      HasTypeM Φ Γ em (.map tk tv) → HasTypeM Φ Γ ek tk → HasTypeM Φ Γ ev tv →
      HasTypeM Φ Γ (.mapUpdate em ek ev) (.map tk tv)
  | mapDom {Φ Γ em tk tv} :
      HasTypeM Φ Γ em (.map tk tv) → HasTypeM Φ Γ (.mapDom em) (.set tk)
  | seqEmpty {Φ Γ τ} : HasTypeM Φ Γ .seqEmpty (.seq τ)
  | seqSingle {Φ Γ e τ} : HasTypeM Φ Γ e τ → HasTypeM Φ Γ (.seqSingle e) (.seq τ)
  | head {Φ Γ e τ} : HasTypeM Φ Γ e (.seq τ) → HasTypeM Φ Γ (.head e) τ
  | tail {Φ Γ e τ} : HasTypeM Φ Γ e (.seq τ) → HasTypeM Φ Γ (.tail e) (.seq τ)
  | seqAppend {Φ Γ e₁ e₂ τ} :
      HasTypeM Φ Γ e₁ (.seq τ) → HasTypeM Φ Γ e₂ (.seq τ) → HasTypeM Φ Γ (.seqAppend e₁ e₂) (.seq τ)
  | seqLen {Φ Γ e τ} : HasTypeM Φ Γ e (.seq τ) → HasTypeM Φ Γ (.seqLen e) .int
  | seqIdx {Φ Γ es ei τ} :
      HasTypeM Φ Γ es (.seq τ) → HasTypeM Φ Γ ei .int → HasTypeM Φ Γ (.seqIdx es ei) τ
  | seqSlice {Φ Γ es lo hi τ} :
      HasTypeM Φ Γ es (.seq τ) → HasTypeM Φ Γ lo .int → HasTypeM Φ Γ hi .int →
      HasTypeM Φ Γ (.seqSlice es lo hi) (.seq τ)
  | forallIn {Φ Γ x dom body τ} :
      HasTypeM Φ Γ dom (.set τ) → HasTypeM Φ (Γ.extend x τ) body .bool →
      HasTypeM Φ Γ (.forallIn x dom body) .bool
  | existsIn {Φ Γ x dom body τ} :
      HasTypeM Φ Γ dom (.set τ) → HasTypeM Φ (Γ.extend x τ) body .bool →
      HasTypeM Φ Γ (.existsIn x dom body) .bool
  | comp {Φ Γ x dom pred body τ₁ τ₂} :
      HasTypeM Φ Γ dom (.set τ₁) →
      HasTypeM Φ (Γ.extend x τ₁) pred .bool →
      HasTypeM Φ (Γ.extend x τ₁) body τ₂ →
      HasTypeM Φ Γ (.comp x dom pred body) (.set τ₂)
  | mapOf {Φ Γ x dom body τ₁ τ₂} :
      HasTypeM Φ Γ dom (.set τ₁) →
      HasTypeM Φ (Γ.extend x τ₁) body τ₂ →
      HasTypeM Φ Γ (.mapOf x dom body) (.map τ₁ τ₂)
  | choose {Φ Γ x dom pred τ} :
      HasTypeM Φ Γ dom (.set τ) → HasTypeM Φ (Γ.extend x τ) pred .bool →
      HasTypeM Φ Γ (.choose x dom pred) τ
  | call {Φ Γ f arg a r} :
      Φ f = some (a, r) → HasTypeM Φ Γ arg a → HasTypeM Φ Γ (.call f arg) r
  | letRec {Φ Γ f x body e a r τ} :
      HasTypeM (Φ.extend f a r) (Γ.extend x a) body r →
      HasTypeM (Φ.extend f a r) Γ e τ →
      HasTypeM Φ Γ (.letRec f x body e) τ

/-- Every function of `Φ` is in `δ` and maps its argument type to its result type. -/
def FnOk (Φ : FnTyEnv) (δ : FnEnv) : Prop :=
  ∀ f a r, Φ f = some (a, r) → ∃ g, δ f = some g ∧
    ∀ v w, HasValType v a.widen → g v = .ok w → HasValType w r.widen

theorem FnOk.empty (δ : FnEnv) : FnOk .empty δ := fun _ _ _ h => by cases h

theorem FnOk.extend {Φ : FnTyEnv} {δ : FnEnv} (hFn : FnOk Φ δ) {f : Var} {a r : Ty}
    {g : Val → EvalRes} (hg : ∀ v w, HasValType v a.widen → g v = .ok w → HasValType w r.widen) :
    FnOk (Φ.extend f a r) (δ.extend f g) := by
  intro h a' r' hh
  simp only [FnTyEnv.extend, FnEnv.extend] at hh ⊢
  by_cases e : h = f
  · subst e; simp only [↓reduceIte] at hh ⊢; cases hh; exact ⟨g, rfl, hg⟩
  · simp only [e, ↓reduceIte] at hh ⊢; exact hFn h a' r' hh

theorem unfold_typed {a r : Ty} {step : (Val → EvalRes) → Val → EvalRes}
    (hstep : ∀ g, (∀ v w, HasValType v a.widen → g v = .ok w → HasValType w r.widen) →
      ∀ v w, HasValType v a.widen → step g v = .ok w → HasValType w r.widen) :
    ∀ n v w, HasValType v a.widen → unfold step n v = .ok w → HasValType w r.widen
  | 0, _, _, _, h => by cases h
  | n + 1, v, w, hv, h => hstep _ (unfold_typed hstep n) v w hv h

variable {m : Cfg}

theorem chk_typed {n : Int} {v : Val} (h : m.ints.chk n = .ok v) : HasValType v Ty.int.widen := by
  obtain ⟨rfl, _⟩ := IntMode.chk_ok h; trivial

theorem type_soundnessM {Φ : FnTyEnv} {Γ : TyEnv} {e : Expr} {τ : Ty} {δ : FnEnv} {ρ : ValEnv}
    {v : Val} (ht : HasTypeM Φ Γ e τ) (hEnv : EnvOk Γ ρ) (hFn : FnOk Φ δ)
    (hev : evalM m δ ρ e = .ok v) : HasValType v τ.widen := by
  induction ht generalizing δ ρ v with
  | var hΓ =>
    simp only [evalM] at hev
    rcases hEnv _ _ hΓ with ⟨v', hρ, hvt⟩
    rw [hρ] at hev
    cases hev
    exact hvt
  | sub _ hsub ih =>
    rw [← hsub.widen_eq]
    exact ih hEnv hFn hev
  | boolLit => cases hev; trivial
  | intLit => exact chk_typed hev
  | bvLit => cases hev; exact ⟨rfl, rfl⟩
  | atomLit => cases hev; trivial
  | not _ _ =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r <;> simp at hev
      subst hev; trivial
  | and _ _ _ _ =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r1 =>
      rw [h1] at hev
      cases r1 with
      | bool b1 =>
        cases b1
        · cases hev; trivial
        · cases h2 : evalM m δ ρ _ with
          | err => rw [h2] at hev; cases hev
          | ok r2 =>
            rw [h2] at hev
            cases r2 <;> simp at hev
            subst hev; trivial
      | _ => cases hev
  | or _ _ _ _ =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r1 =>
      rw [h1] at hev
      cases r1 with
      | bool b1 =>
        cases b1
        · cases h2 : evalM m δ ρ _ with
          | err => rw [h2] at hev; cases hev
          | ok r2 =>
            rw [h2] at hev
            cases r2 <;> simp at hev
            subst hev; trivial
        · cases hev; trivial
      | _ => cases hev
  | imp _ _ _ _ =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r1 =>
      rw [h1] at hev
      cases r1 with
      | bool b1 =>
        cases b1
        · cases hev; trivial
        · cases h2 : evalM m δ ρ _ with
          | err => rw [h2] at hev; cases hev
          | ok r2 =>
            rw [h2] at hev
            cases r2 <;> simp at hev
            subst hev; trivial
      | _ => cases hev
  | ite _ _ _ _ iht ihe =>
    simp only [evalM] at hev
    cases hc : evalM m δ ρ _ with
    | err => rw [hc] at hev; cases hev
    | ok rc =>
      rw [hc] at hev
      cases rc with
      | bool b =>
        cases b
        · exact ihe hEnv hFn hev
        · exact iht hEnv hFn hev
      | _ => cases hev
  | eq _ _ _ _ =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ <;> cases h2 : evalM m δ ρ _ <;> rw [h1, h2] at hev
    · cases hev; trivial
    · cases hev
    · cases hev
    · cases hev
  | add _ _ _ _ | subOp _ _ _ _ | mul _ _ _ _ =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : evalM m δ ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 <;> cases v2 <;> simp at hev
        exact chk_typed hev
  | lt _ _ _ _ | le _ _ _ _ =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : evalM m δ ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 <;> cases v2 <;> simp at hev
        subst hev; trivial
  | div _ _ _ _ | mod _ _ _ _ =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : evalM m δ ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 <;> cases v2 <;> simp at hev
        split at hev
        · cases hev
        · exact chk_typed hev
  | bvArith _ _ ih1 ih2 =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : evalM m δ ρ _ with
      | err => rw [h2] at hev; cases hev
      | ok v2 =>
        rw [h2] at hev
        have ht1 := ih1 hEnv hFn h1
        have ht2 := ih2 hEnv hFn h2
        cases v1 <;> try (exact False.elim ht1)
        cases v2 <;> try (exact False.elim ht2)
        rcases ht1 with ⟨rfl, rfl⟩
        rcases ht2 with ⟨hs, hw⟩; cases hs; cases hw
        simp only [evalBvBin, and_self, ↓reduceDIte] at hev
        cases hm : evalBvArithVal _ _ _ _ _ _ <;> rw [hm] at hev
        · cases hev
        · cases hev; exact ⟨rfl, rfl⟩
  | bvDivRem _ _ ih1 ih2 =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : evalM m δ ρ _ with
      | err => rw [h2] at hev; cases hev
      | ok v2 =>
        rw [h2] at hev
        have ht1 := ih1 hEnv hFn h1
        have ht2 := ih2 hEnv hFn h2
        cases v1 <;> try (exact False.elim ht1)
        cases v2 <;> try (exact False.elim ht2)
        rcases ht1 with ⟨rfl, rfl⟩
        rcases ht2 with ⟨hs, hw⟩; cases hs; cases hw
        simp only [evalBvBin, and_self, ↓reduceDIte] at hev
        cases hm : evalBvDivRemVal _ _ _ _ _ <;> rw [hm] at hev
        · cases hev
        · cases hev; exact ⟨rfl, rfl⟩
  | bvBitwise _ _ ih1 ih2 =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : evalM m δ ρ _ with
      | err => rw [h2] at hev; cases hev
      | ok v2 =>
        rw [h2] at hev
        have ht1 := ih1 hEnv hFn h1
        have ht2 := ih2 hEnv hFn h2
        cases v1 <;> try (exact False.elim ht1)
        cases v2 <;> try (exact False.elim ht2)
        rcases ht1 with ⟨rfl, rfl⟩
        rcases ht2 with ⟨hs, hw⟩; cases hs; cases hw
        simp only [evalBvBin, and_self, ↓reduceDIte] at hev
        cases hm : evalBvBitwiseVal _ _ _ _ _ <;> rw [hm] at hev
        · cases hev
        · cases hev; exact ⟨rfl, rfl⟩
  | bvNot _ ih =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      have ht1 := ih hEnv hFn h1
      cases v1 <;> try (exact False.elim ht1)
      rcases ht1 with ⟨rfl, rfl⟩
      cases hev; exact ⟨rfl, rfl⟩
  | bvCmp _ _ ih1 ih2 =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : evalM m δ ρ _ with
      | err => rw [h2] at hev; cases hev
      | ok v2 =>
        rw [h2] at hev
        have ht1 := ih1 hEnv hFn h1
        have ht2 := ih2 hEnv hFn h2
        cases v1 <;> try (exact False.elim ht1)
        cases v2 <;> try (exact False.elim ht2)
        rcases ht1 with ⟨rfl, rfl⟩
        rcases ht2 with ⟨hs, hw⟩; cases hs; cases hw
        simp only [evalBvBin, and_self, ↓reduceDIte] at hev
        cases hev; trivial
  | bvCastInt _ ih =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      have ht1 := ih hEnv hFn h1
      cases v1 <;> try (exact False.elim ht1)
      all_goals (simp only [evalBvCast] at hev; split at hev <;> cases hev; exact ⟨rfl, rfl⟩)
  | bvCastBv _ ih =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      have ht1 := ih hEnv hFn h1
      cases v1 <;> try (exact False.elim ht1)
      all_goals (simp only [evalBvCast] at hev; split at hev <;> cases hev; exact ⟨rfl, rfl⟩)
  | bvToInt _ ih =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      have ht1 := ih hEnv hFn h1
      cases v1 <;> try (exact False.elim ht1)
      exact chk_typed hev
  | letIn _ _ ih1 ih2 =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      exact ih2 (hEnv.extend (ih1 hEnv hFn h1)) hFn hev
  | pair _ _ ih1 ih2 =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ <;> cases h2 : evalM m δ ρ _ <;> rw [h1, h2] at hev
    · cases hev
      exact ⟨ih1 hEnv hFn h1, ih2 hEnv hFn h2⟩
    · cases hev
    · cases hev
    · cases hev
  | fst _ ih =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r with
      | pair v1 v2 =>
        cases hev
        exact (ih hEnv hFn h1).1
      | _ => cases hev
  | snd _ ih =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r with
      | pair v1 v2 =>
        cases hev
        exact (ih hEnv hFn h1).2
      | _ => cases hev
  | inl _ ih =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r => rw [h1] at hev; cases hev; exact ih hEnv hFn h1
  | inr _ ih =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r => rw [h1] at hev; cases hev; exact ih hEnv hFn h1
  | matchSum _ _ _ ihs ihl ihr =>
    simp only [evalM] at hev
    cases hs : evalM m δ ρ _ with
    | err => rw [hs] at hev; cases hev
    | ok rs =>
      rw [hs] at hev
      have hts := ihs hEnv hFn hs
      cases rs with
      | inl vl => exact ihl (hEnv.extend hts) hFn hev
      | inr vr => exact ihr (hEnv.extend hts) hFn hev
      | _ => exact False.elim hts
  | setEmpty =>
    cases hev; intro _ hx; cases hx
  | setInsert _ _ ihe ihs =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : evalM m δ ρ _ with
      | err => rw [h2] at hev; cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v2 with
        | set xs =>
          cases hev
          intro y hy
          rcases List.mem_cons.1 (mem_canonSet.1 hy) with rfl | htl
          · exact ihe hEnv hFn h1
          · exact ihs hEnv hFn h2 y htl
        | _ => cases hev
  | rangeSet _ _ _ _ =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : evalM m δ ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 <;> cases v2 <;> simp at hev
        subst hev
        intro y hy
        simp only [makeRangeSet] at hy
        split at hy
        · cases hy
        · rcases List.mem_map.1 (mem_canonSet.1 hy) with ⟨_, _, rfl⟩
          trivial
  | mem _ _ _ _ =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ <;> cases h2 : evalM m δ ρ _ <;> rw [h1, h2] at hev
    · rename_i v1 v2
      cases v2 <;> simp at hev
      subst hev; trivial
    · cases hev
    · cases hev
    · cases hev
  | setUnion _ _ ih1 ih2 =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : evalM m δ ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 with
        | set xs =>
          cases v2 with
          | set ys =>
            cases hev
            intro y hy
            rcases List.mem_append.1 (mem_canonSet.1 hy) with hx | hy'
            · exact ih1 hEnv hFn h1 y hx
            · exact ih2 hEnv hFn h2 y hy'
          | _ => cases hev
        | _ => cases hev
  | setInter _ _ ih1 _ =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : evalM m δ ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 with
        | set xs =>
          cases v2 with
          | set ys =>
            cases hev
            intro y hy
            exact ih1 hEnv hFn h1 y (List.mem_filter.1 (mem_canonSet.1 hy)).1
          | _ => cases hev
        | _ => cases hev
  | setDiff _ _ ih1 _ =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : evalM m δ ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 with
        | set xs =>
          cases v2 with
          | set ys =>
            cases hev
            intro y hy
            exact ih1 hEnv hFn h1 y (List.mem_filter.1 (mem_canonSet.1 hy)).1
          | _ => cases hev
        | _ => cases hev
  | setCard _ _ =>
    simp only [evalM] at hev
    cases hm : evalM m δ ρ _ with
    | err => rw [hm] at hev; cases hev
    | ok vm =>
      rw [hm] at hev
      cases vm with
      | set xs => cases hev; trivial
      | _ => cases hev
  | bigUnion _ ih =>
    simp only [evalM] at hev
    cases hm : evalM m δ ρ _ with
    | err => rw [hm] at hev; cases hev
    | ok vm =>
      rw [hm] at hev
      cases vm with
      | set xs =>
        simp only at hev
        cases hf : flattenSets xs with
        | none => rw [hf] at hev; cases hev
        | some zs =>
          rw [hf] at hev
          cases hev
          intro z hz
          obtain ⟨ys, hys, hzy⟩ := (mem_flattenSets hf).1 (mem_canonSet.1 hz)
          exact ih hEnv hFn hm _ hys z hzy
      | _ => cases hev
  | powerset _ ih =>
    simp only [evalM] at hev
    cases hm : evalM m δ ρ _ with
    | err => rw [hm] at hev; cases hev
    | ok vm =>
      rw [hm] at hev
      cases vm with
      | set xs =>
        cases hev
        intro s hs
        obtain ⟨ys, rfl, hsub⟩ := mem_powersetVals.1 hs
        exact fun y hy => ih hEnv hFn hm y (mem_canonSet.1 (hsub.subset hy))
      | _ => cases hev
  | setMaps _ _ ihd ihr =>
    simp only [evalM] at hev
    cases hd : evalM m δ ρ _ with
    | err => rw [hd] at hev; cases hev
    | ok vd =>
      cases hr : evalM m δ ρ _ with
      | err => rw [hd, hr] at hev; cases vd <;> cases hev
      | ok vr =>
        rw [hd, hr] at hev
        cases vd with
        | set ks =>
          cases vr with
          | set vs =>
            cases hev
            intro m hm
            obtain ⟨es, rfl, hk, hv⟩ := mem_mapsVals.1 hm
            intro p hp
            have hpk : p.1 ∈ canonSet ks := hk ▸ List.mem_map.2 ⟨p, hp, rfl⟩
            exact ⟨ihd hEnv hFn hd _ (mem_canonSet.1 hpk), ihr hEnv hFn hr _ (mem_canonSet.1 (hv p hp))⟩
          | _ => cases hev
        | _ => cases hev
  | mapEmpty =>
    cases hev; intro _ hp; cases hp
  | mapIdx _ _ ihm _ =>
    simp only [evalM] at hev
    cases hm : evalM m δ ρ _ with
    | err => rw [hm] at hev; cases hev
    | ok vm =>
      rw [hm] at hev
      cases hk : evalM m δ ρ _ with
      | err => rw [hk] at hev; cases vm <;> cases hev
      | ok vk =>
        rw [hk] at hev
        cases vm with
        | map es =>
          simp only at hev
          cases hl : mapLookup es vk with
          | none => rw [hl] at hev; cases hev
          | some rv =>
            rw [hl] at hev
            cases hev
            have hmt := ihm hEnv hFn hm
            exact (hmt (vk, _) (mapLookup_some_mem hl)).2
        | _ => cases hev
  | mapUpdate _ _ _ ihm ihk ihv =>
    simp only [evalM] at hev
    cases hm : evalM m δ ρ _ with
    | err => rw [hm] at hev; cases hev
    | ok vm =>
      rw [hm] at hev
      cases hk : evalM m δ ρ _ with
      | err => rw [hk] at hev; cases vm <;> cases hev
      | ok vk =>
        rw [hk] at hev
        cases hv : evalM m δ ρ _ with
        | err => rw [hv] at hev; cases vm <;> cases hev
        | ok vv =>
          rw [hv] at hev
          cases vm with
          | map es =>
            cases hev
            intro p hp
            rcases mem_updateMapEntries.1 hp with rfl | ⟨hpes, _⟩
            · exact ⟨ihk hEnv hFn hk, ihv hEnv hFn hv⟩
            · exact ihm hEnv hFn hm p hpes
          | _ => cases hev
  | mapDom _ ihm =>
    simp only [evalM] at hev
    cases hm : evalM m δ ρ _ with
    | err => rw [hm] at hev; cases hev
    | ok vm =>
      rw [hm] at hev
      cases vm with
      | map es =>
        cases hev
        intro k hk
        rcases List.mem_map.1 (mem_canonSet.1 hk) with ⟨p, hp, rfl⟩
        exact (ihm hEnv hFn hm p hp).1
      | _ => cases hev
  | seqEmpty =>
    cases hev; intro _ hx; cases hx
  | seqSingle _ ih =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev; cases hev
      intro y hy
      cases List.mem_singleton.1 hy
      exact ih hEnv hFn h1
  | head _ ih =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r with
      | seq xs =>
        cases xs with
        | nil => cases hev
        | cons x xs' =>
          cases hev
          exact ih hEnv hFn h1 _ List.mem_cons_self
      | _ => cases hev
  | tail _ ih =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r with
      | seq xs =>
        cases xs with
        | nil => cases hev
        | cons x xs' =>
          cases hev
          intro y hy
          exact ih hEnv hFn h1 y (List.mem_cons_of_mem _ hy)
      | _ => cases hev
  | seqAppend _ _ ih1 ih2 =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : evalM m δ ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 with
        | seq xs =>
          cases v2 with
          | seq ys =>
            cases hev
            intro y hy
            rcases List.mem_append.1 hy with hx | hy'
            · exact ih1 hEnv hFn h1 y hx
            · exact ih2 hEnv hFn h2 y hy'
          | _ => cases hev
        | _ => cases hev
  | seqLen _ _ =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases v1 <;> simp at hev
      subst hev; trivial
  | seqIdx _ _ ihs _ =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : evalM m δ ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 with
        | seq xs =>
          cases v2 with
          | int i =>
            simp only at hev
            split at hev
            · cases hev
              exact ihs hEnv hFn h1 _ (List.getElem_mem _)
            · cases hev
          | _ => cases hev
        | _ => cases hev
  | seqSlice _ _ _ ihs _ _ =>
    simp only [evalM] at hev
    split at hev
    · next xs a b h1 _ _ =>
      split at hev
      · next ys hys =>
        cases hev
        exact fun y hy => ihs hEnv hFn h1 y (mem_sliceVals hys y hy)
      · cases hev
    · cases hev
  | forallIn _ _ _ _ =>
    simp only [evalM] at hev
    cases hd : evalM m δ ρ _ with
    | err => rw [hd] at hev; cases hev
    | ok r =>
      rw [hd] at hev
      cases r with
      | set xs =>
        rcases evalForallList_bool hev with ⟨b, rfl⟩
        trivial
      | _ => cases hev
  | existsIn _ _ _ _ =>
    simp only [evalM] at hev
    cases hd : evalM m δ ρ _ with
    | err => rw [hd] at hev; cases hev
    | ok r =>
      rw [hd] at hev
      cases r with
      | set xs =>
        rcases evalExistsList_bool hev with ⟨b, rfl⟩
        trivial
      | _ => cases hev
  | comp _ _ _ ihd _ ihb =>
    simp only [evalM] at hev
    cases hd : evalM m δ ρ _ with
    | err => rw [hd] at hev; cases hev
    | ok r =>
      rw [hd] at hev
      cases r with
      | set xs =>
        simp only at hev
        cases hc : evalCompList _ _ xs with
        | none => rw [hc] at hev; cases hev
        | some ys =>
          rw [hc] at hev
          cases hev
          have hxs := ihd hEnv hFn hd
          intro y hy
          rcases evalCompList_mem hc y (mem_canonSet.1 hy) with ⟨x, hx, hbx⟩
          exact ihb (hEnv.extend (hxs x hx)) hFn hbx
      | _ => cases hev
  | mapOf _ _ ihd ihb =>
    simp only [evalM] at hev
    cases hd : evalM m δ ρ _ with
    | err => rw [hd] at hev; cases hev
    | ok r =>
      rw [hd] at hev
      cases r with
      | set xs =>
        simp only at hev
        cases hc : evalMapOfList _ (canonSet xs) with
        | none => rw [hc] at hev; cases hev
        | some es =>
          rw [hc] at hev
          cases hev
          have hxs := ihd hEnv hFn hd
          intro p hp
          rcases evalMapOfList_mem hc p (mem_sortEntries.1 hp) with ⟨hk, hbk⟩
          have hkt := hxs p.1 (mem_canonSet.1 hk)
          exact ⟨hkt, ihb (hEnv.extend hkt) hFn hbk⟩
      | _ => cases hev
  | choose _ _ ihd _ =>
    simp only [evalM] at hev
    cases hd : evalM m δ ρ _ with
    | err => rw [hd] at hev; cases hev
    | ok r =>
      rw [hd] at hev
      cases r with
      | set xs =>
        have hxs := ihd hEnv hFn hd
        have hmem := mem_sortVals.1 (evalChooseSorted_mem hev)
        exact hxs _ hmem
      | _ => cases hev

  | call hf _ iha =>
    simp only [evalM] at hev
    cases h1 : evalM m δ ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok va =>
      rw [h1] at hev
      rcases hFn _ _ _ hf with ⟨g, hg, hgt⟩
      rw [hg] at hev
      exact hgt va v (iha hEnv hFn h1) hev
  | letRec _ _ ihb ihe =>
    simp only [evalM] at hev
    refine ihe hEnv (hFn.extend ?_) hev
    exact unfold_typed (fun g hg v w hv h => ihb (hEnv.extend hv) (hFn.extend hg) h) _

/-- `HasActionType` with expression typing `HasTypeM Φ`. Pipeline actions evaluate their
expressions with no function in scope, so they are typed at `Φ = FnTyEnv.empty`. -/
inductive HasActionTypeM (Φ : FnTyEnv) : TyEnv → Action → Ty → Prop where
  | ret {Γ e τ} : HasTypeM Φ Γ e τ → HasActionTypeM Φ Γ (.ret e) τ
  | letAct {Γ x e a t₁ τ} :
      HasTypeM Φ Γ e t₁ → HasActionTypeM Φ (Γ.extend x t₁) a τ →
      HasActionTypeM Φ Γ (.letAct x e a) τ
  | req {Γ cond a τ} :
      HasTypeM Φ Γ cond .bool → HasActionTypeM Φ Γ a τ →
      HasActionTypeM Φ Γ (.req cond a) τ
  | anyNil {Γ τ} : HasActionTypeM Φ Γ (.any []) τ
  | anyCons {Γ a rest τ} :
      HasActionTypeM Φ Γ a τ → HasActionTypeM Φ Γ (.any rest) τ →
      HasActionTypeM Φ Γ (.any (a :: rest)) τ
  | oneOf {Γ x dom a t₁ τ} :
      HasTypeM Φ Γ dom (.set t₁) → HasActionTypeM Φ (Γ.extend x t₁) a τ →
      HasActionTypeM Φ Γ (.oneOf x dom a) τ

/-- **Action type soundness under a mode**: every successor a well-typed action yields has
the action's (widened) type. -/
theorem action_type_soundnessM {Γ : TyEnv} {a : Action} {τ : Ty} {ρ : ValEnv}
    (ht : HasActionTypeM .empty Γ a τ) (hEnv : EnvOk Γ ρ) :
    ∀ s' ∈ (evalActionM m ρ a).1, HasValType s' τ.widen := by
  induction ht generalizing ρ with
  | ret he =>
    intro s' hs'
    simp only [evalActionM] at hs'
    cases h : evalM m .empty ρ _ with
    | err => rw [h] at hs'; simp at hs'
    | ok v =>
      rw [h] at hs'; simp only [List.mem_singleton] at hs'
      subst hs'; exact type_soundnessM he hEnv (FnOk.empty _) h
  | letAct he _ ih =>
    intro s' hs'
    simp only [evalActionM] at hs'
    cases h : evalM m .empty ρ _ with
    | err => rw [h] at hs'; simp at hs'
    | ok v =>
      rw [h] at hs'
      exact ih (hEnv.extend (type_soundnessM he hEnv (FnOk.empty _) h)) s' hs'
  | req hc _ ih =>
    intro s' hs'
    simp only [evalActionM] at hs'
    cases h : evalM m .empty ρ _ with
    | err => rw [h] at hs'; simp at hs'
    | ok vc =>
      rw [h] at hs'
      cases vc with
      | bool b =>
        cases b
        · simp at hs'
        · exact ih hEnv s' hs'
      | _ => simp at hs'
  | anyNil => intro _ hs'; simp [evalActionM, evalActionsM] at hs'
  | anyCons _ _ ih1 ih2 =>
    intro s' hs'
    simp only [evalActionM, evalActionsM, List.mem_append] at hs'
    refine hs'.elim (ih1 hEnv s') (fun h => ih2 hEnv s' ?_)
    simpa only [evalActionM] using h
  | oneOf hdom _ ih =>
    intro s' hs'
    simp only [evalActionM] at hs'
    cases hd : evalM m .empty ρ _ with
    | err => rw [hd] at hs'; simp at hs'
    | ok vd =>
      rw [hd] at hs'
      cases vd with
      | set xs =>
        rcases evalOneOfList_mem.1 hs' with ⟨v, hv, hs'v⟩
        have hxs := type_soundnessM hdom hEnv (FnOk.empty _) hd
        exact ih (hEnv.extend (hxs v (mem_sortVals.1 hv))) s' hs'v
      | _ => simp at hs'

end TypedTLA
