import Pipeline.Surface.Tr.Model

/-!
# Equality up to bound names, and why it keeps typing (F0019 S4e)

`elab` names some binders by its fuel (`__b{fuel}`), which the translator does not mirror, so
`pipeline trdiff` compares their terms up to the names of bound variables: `alphaEq`, with
`fenv` pairing the functions `letRec` binds and `env` the variables, innermost first.
`alphaEq_typed`: a term `alphaEq` relates to a well-typed term has its type, under contexts
the pairs relate. `Model.typed_of_alpha`: a model related part by part to one the translator
gives (`trModel`) has its typing. So wherever `trdiff` reports a model the same, `elab`'s own
model is well typed.
-/

namespace Pipeline.Surface.Tr

open TypedTLA

/-- Whether `x` and `y` name the same binder of `env`, or, bound by neither, are equal. -/
def look (env : List (Var × Var)) (x y : Var) : Bool :=
  match env.find? (fun p => p.1 == x || p.2 == y) with
  | some p => p.1 == x && p.2 == y
  | none => x == y

/-- `env` relates the contexts `Γ` and `Γ'`: names it pairs have the same entry. -/
def Rel {α : Type} (env : List (Var × Var)) (Γ Γ' : Var → Option α) : Prop :=
  ∀ x y, look env x y = true → Γ x = Γ' y

theorem Rel.nil {α : Type} (Γ : Var → Option α) : Rel [] Γ Γ := by
  intro x y h
  simp [look] at h
  rw [h]

theorem Rel.cons {α : Type} {env : List (Var × Var)} {Γ Γ' : Var → Option α} (h : Rel env Γ Γ')
    (x y : Var) (t : α) :
    Rel ((x, y) :: env) (fun v => if v = x then some t else Γ v)
      (fun v => if v = y then some t else Γ' v) := by
  intro a b hab
  simp only [look, List.find?_cons] at hab
  by_cases hx : a = x
  · subst hx
    simp at hab
    simp [hab]
  · by_cases hy : b = y
    · subst hy
      simp at hab
      exact absurd hab.symm hx
    · have : (x == a || y == b) = false := by simp [Ne.symm hx, Ne.symm hy]
      simp only [this] at hab
      simp only [hx, hy, ite_false]
      exact h a b hab

theorem Rel.extend {env : List (Var × Var)} {Γ Γ' : TyEnv} (h : Rel env Γ Γ') (x y : Var)
    (t : Ty) : Rel ((x, y) :: env) (Γ.extend x t) (Γ'.extend y t) :=
  Rel.cons h x y t

theorem Rel.extendF {env : List (Var × Var)} {Φ Φ' : FnTyEnv} (h : Rel env Φ Φ') (f g : Var)
    (a r : Ty) : Rel ((f, g) :: env) (Φ.extend f a r) (Φ'.extend g a r) :=
  Rel.cons h f g (a, r)

/-- Equality up to the names of bound variables. -/
def alphaEq : Nat → List (Var × Var) → List (Var × Var) → TypedTLA.Expr → TypedTLA.Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, fenv, env, a, b =>
    match a with
    | .var x => match b with
      | .var y => look env x y
      | _ => false
    | .call f a1 => match b with
      | .call g b1 => look fenv f g && alphaEq n fenv env a1 b1
      | _ => false
    | .letRec f x a1 a2 => match b with
      | .letRec g y b1 b2 =>
        alphaEq n ((f, g) :: fenv) ((x, y) :: env) a1 b1 && alphaEq n ((f, g) :: fenv) env a2 b2
      | _ => false
    | .boolLit v => match b with
      | .boolLit w => v == w
      | _ => false
    | .intLit v => match b with
      | .intLit w => v == w
      | _ => false
    | .atomLit v => match b with
      | .atomLit w => v == w
      | _ => false
    | .bvLit s w v => decide (b = TypedTLA.Expr.bvLit s w v)
    | .setEmpty => match b with
      | .setEmpty => true
      | _ => false
    | .mapEmpty => match b with
      | .mapEmpty => true
      | _ => false
    | .seqEmpty => match b with
      | .seqEmpty => true
      | _ => false
    | .not a1 => match b with
      | .not a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .and a1 b1 => match b with
      | .and a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .or a1 b1 => match b with
      | .or a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .imp a1 b1 => match b with
      | .imp a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .ite a1 b1 c1 => match b with
      | .ite a2 b2 c2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2 && alphaEq n fenv env c1 c2
      | _ => false
    | .eq a1 b1 => match b with
      | .eq a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .add a1 b1 => match b with
      | .add a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .mul a1 b1 => match b with
      | .mul a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .div a1 b1 => match b with
      | .div a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .mod a1 b1 => match b with
      | .mod a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .lt a1 b1 => match b with
      | .lt a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .le a1 b1 => match b with
      | .le a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .sub a1 b1 => match b with
      | .sub a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .bvArith m1 o1 a1 b1 => match b with
      | .bvArith m2 o2 a2 b2 => m1 == m2 && o1 == o2 && alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .bvDivRem r1 a1 b1 => match b with
      | .bvDivRem r2 a2 b2 => r1 == r2 && alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .bvBitwise o1 a1 b1 => match b with
      | .bvBitwise o2 a2 b2 => o1 == o2 && alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .bvNot a1 => match b with
      | .bvNot a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .bvCast s1 w1 a1 => match b with
      | .bvCast s2 w2 a2 => s1 == s2 && w1 == w2 && alphaEq n fenv env a1 a2
      | _ => false
    | .bvToInt a1 => match b with
      | .bvToInt a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .bvCmp s1 a1 b1 => match b with
      | .bvCmp s2 a2 b2 => s1 == s2 && alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .letIn x1 a1 b1 => match b with
      | .letIn x2 a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv ((x1, x2) :: env) b1 b2
      | _ => false
    | .pair a1 b1 => match b with
      | .pair a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .fst a1 => match b with
      | .fst a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .snd a1 => match b with
      | .snd a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .inl a1 => match b with
      | .inl a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .inr a1 => match b with
      | .inr a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .setCard a1 => match b with
      | .setCard a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .bigUnion a1 => match b with
      | .bigUnion a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .powerset a1 => match b with
      | .powerset a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .mapDom a1 => match b with
      | .mapDom a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .seqSingle a1 => match b with
      | .seqSingle a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .head a1 => match b with
      | .head a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .tail a1 => match b with
      | .tail a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .seqLen a1 => match b with
      | .seqLen a2 => alphaEq n fenv env a1 a2
      | _ => false
    | .matchSum s1 x1 a1 y1 b1 => match b with
      | .matchSum s2 x2 a2 y2 b2 => alphaEq n fenv env s1 s2 && alphaEq n fenv ((x1, x2) :: env) a1 a2 && alphaEq n fenv ((y1, y2) :: env) b1 b2
      | _ => false
    | .setInsert a1 b1 => match b with
      | .setInsert a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .rangeSet a1 b1 => match b with
      | .rangeSet a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .mem a1 b1 => match b with
      | .mem a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .setUnion a1 b1 => match b with
      | .setUnion a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .setInter a1 b1 => match b with
      | .setInter a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .setDiff a1 b1 => match b with
      | .setDiff a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .setMaps a1 b1 => match b with
      | .setMaps a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .mapIdx a1 b1 => match b with
      | .mapIdx a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .seqAppend a1 b1 => match b with
      | .seqAppend a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .seqIdx a1 b1 => match b with
      | .seqIdx a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2
      | _ => false
    | .mapUpdate a1 b1 c1 => match b with
      | .mapUpdate a2 b2 c2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2 && alphaEq n fenv env c1 c2
      | _ => false
    | .seqSlice a1 b1 c1 => match b with
      | .seqSlice a2 b2 c2 => alphaEq n fenv env a1 a2 && alphaEq n fenv env b1 b2 && alphaEq n fenv env c1 c2
      | _ => false
    | .forallIn x1 a1 b1 => match b with
      | .forallIn x2 a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv ((x1, x2) :: env) b1 b2
      | _ => false
    | .existsIn x1 a1 b1 => match b with
      | .existsIn x2 a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv ((x1, x2) :: env) b1 b2
      | _ => false
    | .mapOf x1 a1 b1 => match b with
      | .mapOf x2 a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv ((x1, x2) :: env) b1 b2
      | _ => false
    | .choose x1 a1 b1 => match b with
      | .choose x2 a2 b2 => alphaEq n fenv env a1 a2 && alphaEq n fenv ((x1, x2) :: env) b1 b2
      | _ => false
    | .comp x1 a1 b1 c1 => match b with
      | .comp x2 a2 b2 c2 => alphaEq n fenv env a1 a2 && alphaEq n fenv ((x1, x2) :: env) b1 b2 && alphaEq n fenv ((x1, x2) :: env) c1 c2
      | _ => false

/-- **`alphaEq` keeps typing**: a term related to a well-typed term, under contexts the pairs
relate, has the same type. -/
theorem alphaEq_typed {Φ : FnTyEnv} {Γ : TyEnv} {a : TypedTLA.Expr} {τ : Ty} (ht : HasTypeM Φ Γ a τ) :
    ∀ (n : Nat) (fenv env : List (Var × Var)) (Φ' : FnTyEnv) (Γ' : TyEnv) (b : TypedTLA.Expr),
      Rel fenv Φ Φ' → Rel env Γ Γ' → alphaEq n fenv env a b = true → HasTypeM Φ' Γ' b τ := by
  induction ht with
  | sub _ hs ih => exact fun n fenv env Φ' Γ' b hF hE h => .sub (ih n fenv env Φ' Γ' b hF hE h) hs
  | var hx =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · exact .var ((hE _ _ h) ▸ hx)
    · simp at h
  | call hf _ ih =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · simp only [Bool.and_eq_true] at h
      exact .call ((hF _ _ h.1) ▸ hf) (ih n fenv env Φ' Γ' _ hF hE h.2)
    · simp at h
  | letRec _ _ ih1 ih2 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · simp only [Bool.and_eq_true] at h
      exact .letRec (ih1 n _ _ _ _ _ (hF.extendF _ _ _ _) (hE.extend _ _ _) h.1)
        (ih2 n _ _ _ _ _ (hF.extendF _ _ _ _) hE h.2)
    · simp at h
  | bvLit =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq, decide_eq_true_eq] at h
    subst h
    exact .bvLit
  | boolLit =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · simp only [beq_iff_eq] at h
      subst h
      exact .boolLit
    · simp at h
  | intLit =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · simp only [beq_iff_eq] at h
      subst h
      exact .intLit
    · simp at h
  | atomLit =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · simp only [beq_iff_eq] at h
      subst h
      exact .atomLit
    · simp at h
  | setEmpty =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · exact .setEmpty
    · simp at h
  | mapEmpty =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · exact .mapEmpty
    · simp at h
  | seqEmpty =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · exact .seqEmpty
    · simp at h
  | not _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .not (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | and _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .and (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | or _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .or (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | imp _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .imp (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | ite _ _ _ ih0 ih1 ih2 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1, h2⟩ := and_assoc.mp h
      exact .ite (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1) (ih2 n fenv env Φ' Γ' _ hF hE h2)
    · simp at h
  | eq _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .eq (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | add _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .add (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | mul _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .mul (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | div _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .div (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | mod _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .mod (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | lt _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .lt (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | le _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .le (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | subOp _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .subOp (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | bvArith _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1, h2, h3⟩ := and_assoc.mp (and_assoc.mp h)
      subst h0
      subst h1
      exact .bvArith (ih0 n fenv env Φ' Γ' _ hF hE h2) (ih1 n fenv env Φ' Γ' _ hF hE h3)
    · simp at h
  | bvDivRem _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1, h2⟩ := and_assoc.mp h
      subst h0
      exact .bvDivRem (ih0 n fenv env Φ' Γ' _ hF hE h1) (ih1 n fenv env Φ' Γ' _ hF hE h2)
    · simp at h
  | bvBitwise _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1, h2⟩ := and_assoc.mp h
      subst h0
      exact .bvBitwise (ih0 n fenv env Φ' Γ' _ hF hE h1) (ih1 n fenv env Φ' Γ' _ hF hE h2)
    · simp at h
  | bvNot _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .bvNot (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | bvCastInt _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h1⟩ := h
      exact .bvCastInt (ih0 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | bvCastBv _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h1⟩ := h
      exact .bvCastBv (ih0 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | bvToInt _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · exact .bvToInt (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | bvCmp _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1, h2⟩ := and_assoc.mp h
      subst h0
      exact .bvCmp (ih0 n fenv env Φ' Γ' _ hF hE h1) (ih1 n fenv env Φ' Γ' _ hF hE h2)
    · simp at h
  | letIn _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .letIn (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv _ Φ' _ _ hF (hE.extend _ _ _) h1)
    · simp at h
  | pair _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .pair (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | fst _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .fst (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | snd _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .snd (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | inl _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .inl (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | inr _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .inr (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | setCard _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .setCard (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | bigUnion _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .bigUnion (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | powerset _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .powerset (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | mapDom _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .mapDom (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | seqSingle _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .seqSingle (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | head _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .head (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | tail _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .tail (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | seqLen _ ih0 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .seqLen (ih0 n fenv env Φ' Γ' _ hF hE h)
    · simp at h
  | matchSum _ _ _ ih0 ih1 ih2 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1, h2⟩ := and_assoc.mp h
      exact .matchSum (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv _ Φ' _ _ hF (hE.extend _ _ _) h1) (ih2 n fenv _ Φ' _ _ hF (hE.extend _ _ _) h2)
    · simp at h
  | setInsert _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .setInsert (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | rangeSet _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .rangeSet (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | mem _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .mem (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | setUnion _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .setUnion (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | setInter _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .setInter (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | setDiff _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .setDiff (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | setMaps _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .setMaps (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | mapIdx _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .mapIdx (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | seqAppend _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .seqAppend (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | seqIdx _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .seqIdx (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1)
    · simp at h
  | mapUpdate _ _ _ ih0 ih1 ih2 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1, h2⟩ := and_assoc.mp h
      exact .mapUpdate (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1) (ih2 n fenv env Φ' Γ' _ hF hE h2)
    · simp at h
  | seqSlice _ _ _ ih0 ih1 ih2 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1, h2⟩ := and_assoc.mp h
      exact .seqSlice (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv env Φ' Γ' _ hF hE h1) (ih2 n fenv env Φ' Γ' _ hF hE h2)
    · simp at h
  | forallIn _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .forallIn (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv _ Φ' _ _ hF (hE.extend _ _ _) h1)
    · simp at h
  | existsIn _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .existsIn (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv _ Φ' _ _ hF (hE.extend _ _ _) h1)
    · simp at h
  | mapOf _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .mapOf (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv _ Φ' _ _ hF (hE.extend _ _ _) h1)
    · simp at h
  | choose _ _ ih0 ih1 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1⟩ := h
      exact .choose (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv _ Φ' _ _ hF (hE.extend _ _ _) h1)
    · simp at h
  | comp _ _ _ ih0 ih1 ih2 =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEq] at h
    simp only [alphaEq] at h
    split at h
    · try simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h0, h1, h2⟩ := and_assoc.mp h
      exact .comp (ih0 n fenv env Φ' Γ' _ hF hE h0) (ih1 n fenv _ Φ' _ _ hF (hE.extend _ _ _) h1) (ih2 n fenv _ Φ' _ _ hF (hE.extend _ _ _) h2)
    · simp at h

mutual
/-- `alphaEq` on actions. -/
def alphaEqA : Nat → List (Var × Var) → List (Var × Var) → Action → Action → Bool
  | 0, _, _, _, _ => false
  | n + 1, fenv, env, a, b =>
    match a with
    | .ret a1 => match b with
      | .ret b1 => alphaEq n fenv env a1 b1
      | _ => false
    | .letAct x a1 p => match b with
      | .letAct y b1 q => alphaEq n fenv env a1 b1 && alphaEqA n fenv ((x, y) :: env) p q
      | _ => false
    | .req a1 p => match b with
      | .req b1 q => alphaEq n fenv env a1 b1 && alphaEqA n fenv env p q
      | _ => false
    | .oneOf x a1 p => match b with
      | .oneOf y b1 q => alphaEq n fenv env a1 b1 && alphaEqA n fenv ((x, y) :: env) p q
      | _ => false
    | .any ps => match b with
      | .any qs => alphasA n fenv env ps qs
      | _ => false
  termination_by n _ _ a => (n, 0)

def alphasA : Nat → List (Var × Var) → List (Var × Var) → List Action → List Action → Bool
  | _, _, _, [], [] => true
  | n, fenv, env, p :: ps, q :: qs => alphaEqA n fenv env p q && alphasA n fenv env ps qs
  | _, _, _, _, _ => false
  termination_by n _ _ ps => (n, ps.length + 1)
end

/-- **`alphaEqA` keeps typing.** -/
theorem alphaEqA_typed {Φ : FnTyEnv} {Γ : TyEnv} {a : Action} {τ : Ty}
    (ht : HasActionTypeM Φ Γ a τ) :
    ∀ (n : Nat) (fenv env : List (Var × Var)) (Φ' : FnTyEnv) (Γ' : TyEnv) (b : Action),
      Rel fenv Φ Φ' → Rel env Γ Γ' → alphaEqA n fenv env a b = true →
      HasActionTypeM Φ' Γ' b τ := by
  induction ht with
  | ret he =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEqA.eq_1] at h
    cases b <;> simp [alphaEqA] at h
    exact .ret (alphaEq_typed he n fenv env Φ' Γ' _ hF hE h)
  | letAct he _ ih =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEqA.eq_1] at h
    cases b <;> simp [alphaEqA] at h
    exact .letAct (alphaEq_typed he n fenv env Φ' Γ' _ hF hE h.1)
      (ih n fenv _ Φ' _ _ hF (hE.extend _ _ _) h.2)
  | req he _ ih =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEqA.eq_1] at h
    cases b <;> simp [alphaEqA] at h
    exact .req (alphaEq_typed he n fenv env Φ' Γ' _ hF hE h.1) (ih n fenv env Φ' Γ' _ hF hE h.2)
  | oneOf he _ ih =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEqA.eq_1] at h
    cases b <;> simp [alphaEqA] at h
    exact .oneOf (alphaEq_typed he n fenv env Φ' Γ' _ hF hE h.1)
      (ih n fenv _ Φ' _ _ hF (hE.extend _ _ _) h.2)
  | anyNil =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEqA.eq_1] at h
    cases b <;> simp [alphaEqA] at h
    rename_i qs
    cases qs with
    | nil => exact .anyNil
    | cons q qs => simp [alphasA] at h
  | @anyCons _ a rest _ _ _ iha ihr =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEqA.eq_1] at h
    cases b <;> simp [alphaEqA] at h
    rename_i qs
    cases qs with
    | nil => simp [alphasA] at h
    | cons q qs =>
      simp only [alphasA, Bool.and_eq_true] at h
      have hr : alphaEqA (n + 1) fenv env (.any rest) (.any qs) = true := by
        simp [alphaEqA]; exact h.2
      exact .anyCons (iha n fenv env Φ' Γ' q hF hE h.1) (ihr (n + 1) fenv env Φ' Γ' _ hF hE hr)

/-- The fuel `trdiff` gives `alphaEq`. -/
def alphaFuel : Nat := 100000

/-- Two lists of closed-over terms, pairwise `alphaEq` with no binders paired. -/
def alphaList : List TypedTLA.Expr → List TypedTLA.Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => alphaEq alphaFuel [] [] a b && alphaList as bs
  | _, _ => false

theorem alphaList_typed {Γ : TyEnv} {τ : Ty} :
    ∀ {as bs : List TypedTLA.Expr}, (∀ φ ∈ as, HasTypeM .empty Γ φ τ) → alphaList as bs = true →
      ∀ φ ∈ bs, HasTypeM .empty Γ φ τ
  | [], [], _, _ => by simp
  | a :: as, b :: bs, ha, h => by
    simp only [alphaList, Bool.and_eq_true] at h
    intro φ hφ
    rcases List.mem_cons.1 hφ with rfl | hφ
    · exact alphaEq_typed (ha a (by simp)) _ _ _ _ _ _ (Rel.nil _) (Rel.nil _) h.1
    · exact alphaList_typed (fun ψ hψ => ha ψ (by simp [hψ])) h.2 φ hφ
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [alphaList] at h

def alphaFair : List Pipeline.Fair → List Pipeline.Fair → Bool
  | [], [] => true
  | f :: fs, g :: gs =>
    f.strong == g.strong && alphaEqA alphaFuel [] [] f.act g.act && alphaFair fs gs
  | _, _ => false

theorem alphaFair_typed {Γ : TyEnv} {S : Ty} :
    ∀ {fs gs : List Pipeline.Fair}, (∀ f ∈ fs, HasActionTypeM .empty Γ f.act S) →
      alphaFair fs gs = true → ∀ g ∈ gs, HasActionTypeM .empty Γ g.act S
  | [], [], _, _ => by simp
  | f :: fs, g :: gs, hf, h => by
    simp only [alphaFair, Bool.and_eq_true] at h
    intro g' hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact alphaEqA_typed (hf f (by simp)) _ _ _ _ _ _ (Rel.nil _) (Rel.nil _) h.1.2
    · exact alphaFair_typed (fun f' hf' => hf f' (by simp [hf'])) h.2 g' hg
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [alphaFair] at h

/-- Two models, part by part `alphaEq`: what `trdiff` checks of `elab`'s model against the
translator's. -/
def _root_.Pipeline.Model.alpha (M N : Pipeline.Model) : Bool :=
  alphaList M.assumes N.assumes &&
  alphaEqA alphaFuel [] [] M.init N.init && alphaEqA alphaFuel [] [] M.next N.next &&
  alphaList M.invs N.invs && alphaFair M.fairness N.fairness &&
  alphaList M.constraints N.constraints && alphaList M.stepConstraints N.stepConstraints &&
  alphaList M.stepProps N.stepProps && alphaList M.terminal.toList N.terminal.toList &&
  M.deadlock == N.deadlock

/-- **A model related part by part to a well-typed model is well typed.** -/
theorem _root_.Pipeline.Model.Typed.of_alpha {M N : Pipeline.Model} {S : Ty} (ht : M.Typed S)
    (h : M.alpha N = true) : N.Typed S := by
  simp only [Pipeline.Model.alpha, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, hI⟩, hN⟩, hV⟩, hF⟩, hC⟩, hSC⟩, hSP⟩, hT⟩, _⟩ := h
  have rel := fun (Γ : TyEnv) => Rel.nil Γ
  exact {
    init := alphaEqA_typed ht.init _ _ _ _ _ _ (Rel.nil _) (rel _) hI
    next := alphaEqA_typed ht.next _ _ _ _ _ _ (Rel.nil _) (rel _) hN
    invs := alphaList_typed ht.invs hV
    fairness := alphaFair_typed ht.fairness hF
    constraints := alphaList_typed ht.constraints hC
    stepConstraints := alphaList_typed ht.stepConstraints hSC
    stepProps := alphaList_typed ht.stepProps hSP
    terminal := by
      intro φ hφ
      have := alphaList_typed (as := M.terminal.toList) (bs := N.terminal.toList)
        (fun ψ hψ => by
          cases hM : M.terminal with
          | none => simp [hM] at hψ
          | some t => simp [hM] at hψ; subst hψ; exact ht.terminal _ hM) hT
      exact this φ (by simp [hφ])
    assumes := alphaList_typed ht.assumes hA }

/-- **`elab`'s model is well typed wherever `trdiff` reports it the same** (F0019 S4e): if the
translator gives `t` for what `check` accepted, and `elab`'s model `M` is `t.M` up to bound
names, then `M` is well typed at the translator's state type. -/
theorem elab_typed_of_tr {st : _root_.Surface.Check.St} {t : TModel} {M : Pipeline.Model}
    (ht : trModel st = .ok t) (h : t.M.alpha M = true) : M.Typed t.S :=
  (trModel_typed ht).of_alpha h

end Pipeline.Surface.Tr
