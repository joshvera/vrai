import TypedTLA.TypingM

/-!
# Typed TLA: a type checker with a soundness proof

`infer Φ Γ e a` computes a type of `e`, or `none`. It is structural in `e`, so the kernel and
the compiler both run it, and `infer_sound` proves that a type it returns is a `HasTypeM`
derivation. It is not complete: it never uses subtyping, and it returns `none` where it
cannot decide.

Typed TLA terms carry no types, and a few constructs do not determine theirs from their
operands: the empty set, map and sequence, the injections `inl`/`inr`, and a recursive
function's argument and result. The annotation `a : Ann` supplies those types; it mirrors
the term (`Ann.kid i` is the annotation of the `i`-th operand) and is read only at those
nodes. An annotation is untrusted: a wrong one makes `infer` return `none` or a different
type, never an unsound one. `Pipeline/Typing/Infer.lean` computes annotations by
unification.
-/

namespace TypedTLA

/-- Type hints for a term: `t` is read at the nodes listed above, `kids` are the operands'. -/
inductive Ann where
  | mk (t : Ty) (kids : List Ann)

instance : Inhabited Ann := ⟨.mk .bool []⟩

def Ann.ty : Ann → Ty
  | .mk t _ => t

def Ann.kid (a : Ann) (i : Nat) : Ann :=
  match a with
  | .mk _ kids => kids.getD i (.mk .bool [])

/-- The hint `pair a r`, read as a function type. -/
def Ann.fnTy (a : Ann) : Option (Ty × Ty) :=
  match a.ty with
  | .pair x y => some (x, y)
  | _ => none

/-- Both operands have type `t`. -/
def both (o₁ o₂ : Option Ty) (t : Ty) : Bool := decide (o₁ = some t) && decide (o₂ = some t)

theorem both_iff {o₁ o₂ : Option Ty} {t : Ty} : both o₁ o₂ t = true ↔ o₁ = some t ∧ o₂ = some t := by
  simp [both]

/-- A type of `e` under `Φ` and `Γ`, with hints `a`. -/
def infer (Φ : FnTyEnv) (Γ : TyEnv) : Expr → Ann → Option Ty
  | .var x, _ => Γ x
  | .boolLit _, _ => some .bool
  | .intLit _, _ => some .int
  | .bvLit s w _, _ => some (.bv s w)
  | .atomLit _, _ => some .atom
  | .not e, a => if infer Φ Γ e (a.kid 0) = some .bool then some .bool else none
  | .and e₁ e₂, a =>
      if both (infer Φ Γ e₁ (a.kid 0)) (infer Φ Γ e₂ (a.kid 1)) .bool then some .bool else none
  | .or e₁ e₂, a =>
      if both (infer Φ Γ e₁ (a.kid 0)) (infer Φ Γ e₂ (a.kid 1)) .bool then some .bool else none
  | .imp e₁ e₂, a =>
      if both (infer Φ Γ e₁ (a.kid 0)) (infer Φ Γ e₂ (a.kid 1)) .bool then some .bool else none
  | .ite c t e, a =>
      if infer Φ Γ c (a.kid 0) = some .bool then
        match infer Φ Γ t (a.kid 1) with
        | some τ => if infer Φ Γ e (a.kid 2) = some τ then some τ else none
        | none => none
      else none
  | .eq e₁ e₂, a =>
      match infer Φ Γ e₁ (a.kid 0) with
      | some τ => if infer Φ Γ e₂ (a.kid 1) = some τ then some .bool else none
      | none => none
  | .add e₁ e₂, a =>
      if both (infer Φ Γ e₁ (a.kid 0)) (infer Φ Γ e₂ (a.kid 1)) .int then some .int else none
  | .sub e₁ e₂, a =>
      if both (infer Φ Γ e₁ (a.kid 0)) (infer Φ Γ e₂ (a.kid 1)) .int then some .int else none
  | .mul e₁ e₂, a =>
      if both (infer Φ Γ e₁ (a.kid 0)) (infer Φ Γ e₂ (a.kid 1)) .int then some .int else none
  | .div e₁ e₂, a =>
      if both (infer Φ Γ e₁ (a.kid 0)) (infer Φ Γ e₂ (a.kid 1)) .int then some .int else none
  | .mod e₁ e₂, a =>
      if both (infer Φ Γ e₁ (a.kid 0)) (infer Φ Γ e₂ (a.kid 1)) .int then some .int else none
  | .lt e₁ e₂, a =>
      if both (infer Φ Γ e₁ (a.kid 0)) (infer Φ Γ e₂ (a.kid 1)) .int then some .bool else none
  | .le e₁ e₂, a =>
      if both (infer Φ Γ e₁ (a.kid 0)) (infer Φ Γ e₂ (a.kid 1)) .int then some .bool else none
  | .bvArith _ _ e₁ e₂, a =>
      match infer Φ Γ e₁ (a.kid 0) with
      | some (.bv s w) => if infer Φ Γ e₂ (a.kid 1) = some (.bv s w) then some (.bv s w) else none
      | _ => none
  | .bvDivRem _ e₁ e₂, a =>
      match infer Φ Γ e₁ (a.kid 0) with
      | some (.bv s w) => if infer Φ Γ e₂ (a.kid 1) = some (.bv s w) then some (.bv s w) else none
      | _ => none
  | .bvBitwise _ e₁ e₂, a =>
      match infer Φ Γ e₁ (a.kid 0) with
      | some (.bv s w) => if infer Φ Γ e₂ (a.kid 1) = some (.bv s w) then some (.bv s w) else none
      | _ => none
  | .bvNot e, a =>
      match infer Φ Γ e (a.kid 0) with
      | some (.bv s w) => some (.bv s w)
      | _ => none
  | .bvCast s w e, a =>
      match infer Φ Γ e (a.kid 0) with
      | some .int => some (.bv s w)
      | some (.bv _ _) => some (.bv s w)
      | _ => none
  | .bvToInt e, a =>
      match infer Φ Γ e (a.kid 0) with
      | some (.bv _ _) => some .int
      | _ => none
  | .bvCmp _ e₁ e₂, a =>
      match infer Φ Γ e₁ (a.kid 0) with
      | some (.bv s w) => if infer Φ Γ e₂ (a.kid 1) = some (.bv s w) then some .bool else none
      | _ => none
  | .letIn x e₁ e₂, a =>
      match infer Φ Γ e₁ (a.kid 0) with
      | some t => infer Φ (Γ.extend x t) e₂ (a.kid 1)
      | none => none
  | .pair e₁ e₂, a =>
      match infer Φ Γ e₁ (a.kid 0), infer Φ Γ e₂ (a.kid 1) with
      | some t₁, some t₂ => some (.pair t₁ t₂)
      | _, _ => none
  | .fst e, a =>
      match infer Φ Γ e (a.kid 0) with
      | some (.pair t₁ _) => some t₁
      | _ => none
  | .snd e, a =>
      match infer Φ Γ e (a.kid 0) with
      | some (.pair _ t₂) => some t₂
      | _ => none
  | .inl e, a =>
      match a.ty with
      | .sum t₁ t₂ => if infer Φ Γ e (a.kid 0) = some t₁ then some (.sum t₁ t₂) else none
      | _ => none
  | .inr e, a =>
      match a.ty with
      | .sum t₁ t₂ => if infer Φ Γ e (a.kid 0) = some t₂ then some (.sum t₁ t₂) else none
      | _ => none
  | .matchSum scrut x eL y eR, a =>
      match infer Φ Γ scrut (a.kid 0) with
      | some (.sum t₁ t₂) =>
          match infer Φ (Γ.extend x t₁) eL (a.kid 1) with
          | some τ => if infer Φ (Γ.extend y t₂) eR (a.kid 2) = some τ then some τ else none
          | none => none
      | _ => none
  | .setEmpty, a =>
      match a.ty with
      | .set τ => some (.set τ)
      | _ => none
  | .setInsert e es, a =>
      match infer Φ Γ e (a.kid 0) with
      | some τ => if infer Φ Γ es (a.kid 1) = some (.set τ) then some (.set τ) else none
      | none => none
  | .rangeSet lo hi, a =>
      if both (infer Φ Γ lo (a.kid 0)) (infer Φ Γ hi (a.kid 1)) .int then some (.set .int) else none
  | .mem e₁ e₂, a =>
      match infer Φ Γ e₁ (a.kid 0) with
      | some τ => if infer Φ Γ e₂ (a.kid 1) = some (.set τ) then some .bool else none
      | none => none
  | .setUnion e₁ e₂, a =>
      match infer Φ Γ e₁ (a.kid 0) with
      | some (.set τ) => if infer Φ Γ e₂ (a.kid 1) = some (.set τ) then some (.set τ) else none
      | _ => none
  | .setInter e₁ e₂, a =>
      match infer Φ Γ e₁ (a.kid 0) with
      | some (.set τ) => if infer Φ Γ e₂ (a.kid 1) = some (.set τ) then some (.set τ) else none
      | _ => none
  | .setDiff e₁ e₂, a =>
      match infer Φ Γ e₁ (a.kid 0) with
      | some (.set τ) => if infer Φ Γ e₂ (a.kid 1) = some (.set τ) then some (.set τ) else none
      | _ => none
  | .setCard e, a =>
      match infer Φ Γ e (a.kid 0) with
      | some (.set _) => some .int
      | _ => none
  | .bigUnion e, a =>
      match infer Φ Γ e (a.kid 0) with
      | some (.set (.set τ)) => some (.set τ)
      | _ => none
  | .powerset e, a =>
      match infer Φ Γ e (a.kid 0) with
      | some (.set τ) => some (.set (.set τ))
      | _ => none
  | .setMaps d r, a =>
      match infer Φ Γ d (a.kid 0), infer Φ Γ r (a.kid 1) with
      | some (.set tk), some (.set tv) => some (.set (.map tk tv))
      | _, _ => none
  | .mapEmpty, a =>
      match a.ty with
      | .map tk tv => some (.map tk tv)
      | _ => none
  | .mapIdx em ek, a =>
      match infer Φ Γ em (a.kid 0) with
      | some (.map tk tv) => if infer Φ Γ ek (a.kid 1) = some tk then some tv else none
      | _ => none
  | .mapUpdate em ek ev, a =>
      match infer Φ Γ em (a.kid 0) with
      | some (.map tk tv) =>
          if infer Φ Γ ek (a.kid 1) = some tk ∧ infer Φ Γ ev (a.kid 2) = some tv then
            some (.map tk tv)
          else none
      | _ => none
  | .mapDom em, a =>
      match infer Φ Γ em (a.kid 0) with
      | some (.map tk _) => some (.set tk)
      | _ => none
  | .seqEmpty, a =>
      match a.ty with
      | .seq τ => some (.seq τ)
      | _ => none
  | .seqSingle e, a =>
      match infer Φ Γ e (a.kid 0) with
      | some τ => some (.seq τ)
      | none => none
  | .head e, a =>
      match infer Φ Γ e (a.kid 0) with
      | some (.seq τ) => some τ
      | _ => none
  | .tail e, a =>
      match infer Φ Γ e (a.kid 0) with
      | some (.seq τ) => some (.seq τ)
      | _ => none
  | .seqAppend e₁ e₂, a =>
      match infer Φ Γ e₁ (a.kid 0) with
      | some (.seq τ) => if infer Φ Γ e₂ (a.kid 1) = some (.seq τ) then some (.seq τ) else none
      | _ => none
  | .seqLen e, a =>
      match infer Φ Γ e (a.kid 0) with
      | some (.seq _) => some .int
      | _ => none
  | .seqIdx es ei, a =>
      match infer Φ Γ es (a.kid 0) with
      | some (.seq τ) => if infer Φ Γ ei (a.kid 1) = some .int then some τ else none
      | _ => none
  | .seqSlice es lo hi, a =>
      match infer Φ Γ es (a.kid 0) with
      | some (.seq τ) =>
          if both (infer Φ Γ lo (a.kid 1)) (infer Φ Γ hi (a.kid 2)) .int then some (.seq τ)
          else none
      | _ => none
  | .forallIn x dom body, a =>
      match infer Φ Γ dom (a.kid 0) with
      | some (.set τ) =>
          if infer Φ (Γ.extend x τ) body (a.kid 1) = some .bool then some .bool else none
      | _ => none
  | .existsIn x dom body, a =>
      match infer Φ Γ dom (a.kid 0) with
      | some (.set τ) =>
          if infer Φ (Γ.extend x τ) body (a.kid 1) = some .bool then some .bool else none
      | _ => none
  | .comp x dom pred body, a =>
      match infer Φ Γ dom (a.kid 0) with
      | some (.set τ₁) =>
          if infer Φ (Γ.extend x τ₁) pred (a.kid 1) = some .bool then
            match infer Φ (Γ.extend x τ₁) body (a.kid 2) with
            | some τ₂ => some (.set τ₂)
            | none => none
          else none
      | _ => none
  | .mapOf x dom body, a =>
      match infer Φ Γ dom (a.kid 0) with
      | some (.set τ₁) =>
          match infer Φ (Γ.extend x τ₁) body (a.kid 1) with
          | some τ₂ => some (.map τ₁ τ₂)
          | none => none
      | _ => none
  | .choose x dom pred, a =>
      match infer Φ Γ dom (a.kid 0) with
      | some (.set τ) =>
          if infer Φ (Γ.extend x τ) pred (a.kid 1) = some .bool then some τ else none
      | _ => none
  | .call f arg, a =>
      match Φ f with
      | some (ta, tr) => if infer Φ Γ arg (a.kid 0) = some ta then some tr else none
      | none => none
  | .letRec f x body e, a =>
      match a.fnTy with
      | some (ta, tr) =>
          if infer (Φ.extend f ta tr) (Γ.extend x ta) body (a.kid 0) = some tr then
            infer (Φ.extend f ta tr) Γ e (a.kid 1)
          else none
      | none => none

/-- **Soundness of the checker**: a type `infer` returns is a typing derivation. -/
theorem infer_sound {e : Expr} : ∀ {Φ : FnTyEnv} {Γ : TyEnv} {a : Ann} {τ : Ty},
    infer Φ Γ e a = some τ → HasTypeM Φ Γ e τ := by
  induction e with
  | var x => intro Φ Γ a τ h; exact .var h
  | boolLit => intro Φ Γ a τ h; cases h; exact .boolLit
  | intLit => intro Φ Γ a τ h; cases h; exact .intLit
  | bvLit => intro Φ Γ a τ h; cases h; exact .bvLit
  | atomLit => intro Φ Γ a τ h; cases h; exact .atomLit
  | not e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; exact .not (ih ‹_›)
    · cases h
  | and e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; obtain ⟨h₁, h₂⟩ := both_iff.1 ‹_›; exact .and (ih₁ h₁) (ih₂ h₂)
    · cases h
  | or e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; obtain ⟨h₁, h₂⟩ := both_iff.1 ‹_›; exact .or (ih₁ h₁) (ih₂ h₂)
    · cases h
  | imp e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; obtain ⟨h₁, h₂⟩ := both_iff.1 ‹_›; exact .imp (ih₁ h₁) (ih₂ h₂)
    · cases h
  | ite c t e ihc iht ihe =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i hc; split at h
      · rename_i τ' ht; split at h
        · cases h; exact .ite (ihc hc) (iht ht) (ihe ‹_›)
        · cases h
      · cases h
    · cases h
  | eq e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i τ' h₁; split at h
      · cases h; exact .eq (ih₁ h₁) (ih₂ ‹_›)
      · cases h
    · cases h
  | add e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; obtain ⟨h₁, h₂⟩ := both_iff.1 ‹_›; exact .add (ih₁ h₁) (ih₂ h₂)
    · cases h
  | sub e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; obtain ⟨h₁, h₂⟩ := both_iff.1 ‹_›; exact .subOp (ih₁ h₁) (ih₂ h₂)
    · cases h
  | mul e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; obtain ⟨h₁, h₂⟩ := both_iff.1 ‹_›; exact .mul (ih₁ h₁) (ih₂ h₂)
    · cases h
  | div e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; obtain ⟨h₁, h₂⟩ := both_iff.1 ‹_›; exact .div (ih₁ h₁) (ih₂ h₂)
    · cases h
  | mod e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; obtain ⟨h₁, h₂⟩ := both_iff.1 ‹_›; exact .mod (ih₁ h₁) (ih₂ h₂)
    · cases h
  | lt e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; obtain ⟨h₁, h₂⟩ := both_iff.1 ‹_›; exact .lt (ih₁ h₁) (ih₂ h₂)
    · cases h
  | le e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; obtain ⟨h₁, h₂⟩ := both_iff.1 ‹_›; exact .le (ih₁ h₁) (ih₂ h₂)
    · cases h
  | bvArith _ _ e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .bvArith (ih₁ h₁) (ih₂ ‹_›)
      · cases h
    · cases h
  | bvDivRem _ e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .bvDivRem (ih₁ h₁) (ih₂ ‹_›)
      · cases h
    · cases h
  | bvBitwise _ e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .bvBitwise (ih₁ h₁) (ih₂ ‹_›)
      · cases h
    · cases h
  | bvNot e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; cases h; exact .bvNot (ih h₁)
    · cases h
  | bvCast s w e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; cases h; exact .bvCastInt (ih h₁)
    · rename_i h₁; cases h; exact .bvCastBv (ih h₁)
    · cases h
  | bvToInt e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; cases h; exact .bvToInt (ih h₁)
    · cases h
  | bvCmp _ e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .bvCmp (ih₁ h₁) (ih₂ ‹_›)
      · cases h
    · cases h
  | letIn x e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i t h₁; exact .letIn (ih₁ h₁) (ih₂ h)
    · cases h
  | pair e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i t₁ t₂ h₁ h₂; cases h; exact .pair (ih₁ h₁) (ih₂ h₂)
    · cases h
  | fst e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; cases h; exact .fst (ih h₁)
    · cases h
  | snd e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; cases h; exact .snd (ih h₁)
    · cases h
  | inl e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · split at h
      · cases h; exact .inl (ih ‹_›)
      · cases h
    · cases h
  | inr e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · split at h
      · cases h; exact .inr (ih ‹_›)
      · cases h
    · cases h
  | matchSum scrut x eL y eR ihs ihl ihr =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i hs; split at h
      · rename_i hl; split at h
        · cases h; exact .matchSum (ihs hs) (ihl hl) (ihr ‹_›)
        · cases h
      · cases h
    · cases h
  | setEmpty =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; exact .setEmpty
    · cases h
  | setInsert e es ih ihs =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .setInsert (ih h₁) (ihs ‹_›)
      · cases h
    · cases h
  | rangeSet lo hi ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; obtain ⟨h₁, h₂⟩ := both_iff.1 ‹_›; exact .rangeSet (ih₁ h₁) (ih₂ h₂)
    · cases h
  | mem e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .mem (ih₁ h₁) (ih₂ ‹_›)
      · cases h
    · cases h
  | setUnion e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .setUnion (ih₁ h₁) (ih₂ ‹_›)
      · cases h
    · cases h
  | setInter e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .setInter (ih₁ h₁) (ih₂ ‹_›)
      · cases h
    · cases h
  | setDiff e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .setDiff (ih₁ h₁) (ih₂ ‹_›)
      · cases h
    · cases h
  | setCard e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; cases h; exact .setCard (ih h₁)
    · cases h
  | bigUnion e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; cases h; exact .bigUnion (ih h₁)
    · cases h
  | powerset e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; cases h; exact .powerset (ih h₁)
    · cases h
  | setMaps d r ihd ihr =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁ h₂; cases h; exact .setMaps (ihd h₁) (ihr h₂)
    · cases h
  | mapEmpty =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; exact .mapEmpty
    · cases h
  | mapIdx em ek ihm ihk =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .mapIdx (ihm h₁) (ihk ‹_›)
      · cases h
    · cases h
  | mapUpdate em ek ev ihm ihk ihv =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; rename_i hkv; exact .mapUpdate (ihm h₁) (ihk hkv.1) (ihv hkv.2)
      · cases h
    · cases h
  | mapDom em ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; cases h; exact .mapDom (ih h₁)
    · cases h
  | seqEmpty =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · cases h; exact .seqEmpty
    · cases h
  | seqSingle e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; cases h; exact .seqSingle (ih h₁)
    · cases h
  | head e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; cases h; exact .head (ih h₁)
    · cases h
  | tail e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; cases h; exact .tail (ih h₁)
    · cases h
  | seqAppend e₁ e₂ ih₁ ih₂ =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .seqAppend (ih₁ h₁) (ih₂ ‹_›)
      · cases h
    · cases h
  | seqLen e ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; cases h; exact .seqLen (ih h₁)
    · cases h
  | seqIdx es ei ihs ihi =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .seqIdx (ihs h₁) (ihi ‹_›)
      · cases h
    · cases h
  | seqSlice es lo hi ihs ihl ihh =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; obtain ⟨h₂, h₃⟩ := both_iff.1 ‹_›; exact .seqSlice (ihs h₁) (ihl h₂) (ihh h₃)
      · cases h
    · cases h
  | forallIn x dom body ihd ihb =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .forallIn (ihd h₁) (ihb ‹_›)
      · cases h
    · cases h
  | existsIn x dom body ihd ihb =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .existsIn (ihd h₁) (ihb ‹_›)
      · cases h
    · cases h
  | comp x dom pred body ihd ihp ihb =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · rename_i hp; split at h
        · rename_i hb; cases h; exact .comp (ihd h₁) (ihp hp) (ihb hb)
        · cases h
      · cases h
    · cases h
  | mapOf x dom body ihd ihb =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · rename_i hb; cases h; exact .mapOf (ihd h₁) (ihb hb)
      · cases h
    · cases h
  | choose x dom pred ihd ihp =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact .choose (ihd h₁) (ihp ‹_›)
      · cases h
    · cases h
  | call f arg ih =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · rename_i hf; split at h
      · cases h; exact .call hf (ih ‹_›)
      · cases h
    · cases h
  | letRec f x body e ihb ihe =>
    intro Φ Γ a τ h; simp only [infer] at h; split at h
    · split at h
      · exact .letRec (ihb ‹_›) (ihe h)
      · cases h
    · cases h

/-- A type check of an action at the type `τ`, with hints `a`. -/
def checkAction (Φ : FnTyEnv) (Γ : TyEnv) (τ : Ty) : Action → Ann → Bool
  | .ret e, a => decide (infer Φ Γ e (a.kid 0) = some τ)
  | .letAct x e act, a =>
      match infer Φ Γ e (a.kid 0) with
      | some t => checkAction Φ (Γ.extend x t) τ act (a.kid 1)
      | none => false
  | .req c act, a => decide (infer Φ Γ c (a.kid 0) = some .bool) && checkAction Φ Γ τ act (a.kid 1)
  | .any [], _ => true
  | .any (b :: bs), a => checkAction Φ Γ τ b (a.kid 0) && checkAction Φ Γ τ (.any bs) (a.kid 1)
  | .oneOf x dom act, a =>
      match infer Φ Γ dom (a.kid 0) with
      | some (.set t) => checkAction Φ (Γ.extend x t) τ act (a.kid 1)
      | _ => false

theorem checkAction_sound {Φ : FnTyEnv} {τ : Ty} :
    ∀ {act : Action} {Γ : TyEnv} {a : Ann}, checkAction Φ Γ τ act a = true →
      HasActionTypeM Φ Γ act τ
  | .ret e, Γ, a, h => by
    simp only [checkAction, decide_eq_true_eq] at h; exact .ret (infer_sound h)
  | .letAct x e act, Γ, a, h => by
    simp only [checkAction] at h; split at h
    · rename_i t ht; exact .letAct (infer_sound ht) (checkAction_sound h)
    · cases h
  | .req c act, Γ, a, h => by
    simp only [checkAction, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .req (infer_sound h.1) (checkAction_sound h.2)
  | .any [], Γ, a, _ => .anyNil
  | .any (b :: bs), Γ, a, h => by
    simp only [checkAction, Bool.and_eq_true] at h
    exact .anyCons (checkAction_sound h.1) (checkAction_sound h.2)
  | .oneOf x dom act, Γ, a, h => by
    simp only [checkAction] at h; split at h
    · rename_i t ht; exact .oneOf (infer_sound ht) (checkAction_sound h)
    · cases h

end TypedTLA
