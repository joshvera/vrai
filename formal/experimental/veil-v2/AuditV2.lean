import InteropVeil

open Loom Loom.Order Veil
namespace ExpectedV2

def clean {m : Mode} {ρ σ : Type} (x : VeilM m ρ σ Unit) (r : ρ) (s : σ) : Prop :=
  ∀ ex : Int, [IgnoreEx (fun e => e ≠ ex)|
    triple (fun t u => t = r ∧ u = s) x (fun _ _ _ => True)]

def point : Prop :=
  ∀ {m : Mode} {ρ σ : Type} (x : VeilM m ρ σ Unit) (r : ρ) (s : σ),
    clean x r s ↔ ¬ (Composed.Veil.ofVeil r (InteropVeil.toTrans x)).Errs s

def mapped {m : Mode} {ρ σ A : Type} {Arg : A → Type} (r : ρ) (init : σ → Prop)
    (f : (a : A) → Arg a → VeilM m ρ σ Unit) (xs : List (Sigma Arg)) : Composed.Spec σ Int :=
  ⟨init, (xs.map (fun p => InteropVeil.toTrans (f p.1 p.2))).map (Composed.Veil.ofVeil r)⟩

def behavior : Prop :=
  ∀ {m : Mode} {ρ σ A Label : Type} {Arg : A → Type}
    (r : ρ) (valid : ρ → Prop), valid r →
    ∀ (I R S N : σ → Prop) (edge : Label → σ → σ → Prop)
      (f : (a : A) → Arg a → VeilM m ρ σ Unit) (xs : List (Sigma Arg)),
      (valid r → ∀ s, I s → R s) →
      (∀ l s t, R s → edge l s t → R t) →
      (∀ p ∈ xs, ∃ l, ∀ s t, VeilM.toTransition (f p.1 p.2) r s t → edge l s t) →
      (∀ s, R s → S s ∧ N s) →
      (∀ s, N s → ∀ p ∈ xs, ∀ i : Arg p.1, clean (f p.1 i) r s) →
      ∀ {b : TypedTLA.Behavior σ}, (mapped r I f xs).IsBehavior b →
        ∀ k, S (b k) ∧ N (b k) ∧ (mapped r I f xs).ErrFree (b k)

def original {m : Mode} : Bool → Unit → VeilM m Unit Nat Unit
  | false, _ => .pure ()
  | true, _ => .vis (InteropVeil.setThenThrow (m := m)) .pure

def single (m : Mode) := mapped (Arg := fun _ : Bool => Unit) () (· = 0) (original (m := m)) [⟨false, ()⟩]
def mixed (m : Mode) := mapped (Arg := fun _ : Bool => Unit) () (· = 0) (original (m := m)) [⟨false, ()⟩, ⟨true, ()⟩]

def positive : Prop :=
  ∀ {m : Mode}, (original (m := m) false ()).toTransition () 0 0 ∧
    (single m).IsBehavior (fun _ => 0) ∧ ∀ b, (single m).IsBehavior b →
      ∀ k, b k = 0 ∧ b k ≤ 0 ∧ (single m).ErrFree (b k)

def negative : Prop :=
  ∀ {m : Mode}, (∀ i, clean (original (m := m) false i) () 0) ∧
    (∀ t, ¬ (original (m := m) true ()).toTransition () 0 t) ∧
    ¬ clean (original (m := m) true ()) () 0 ∧
    (∀ t, (mixed m).next 0 t ↔ (single m).next 0 t) ∧
    (mixed m).IsBehavior (fun _ => 0) ∧ ¬ (mixed m).ErrFree 0

open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (n,p) in [(``InteropVeil.Safety.noThrow_iff,``point),
      (``InteropVeil.Safety.transfer,``behavior),
      (``InteropVeil.Safety.Controls.identity_safe,``positive),
      (``InteropVeil.Safety.Controls.omitted_throw,``negative)] do
    let some (.thmInfo th) := env.find? n | throwError "missing theorem {n}"
    let some (.defnInfo anchor) := env.find? p | throwError "missing type {p}"
    unless ← isDefEq th.type anchor.value do throwError "unexpected type {n}"
    let deps ← collectAxioms n
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"
    logInfo m!"PASS {n} {deps}"
end ExpectedV2

#print axioms InteropVeil.Safety.noThrow_iff
#print axioms InteropVeil.Safety.transfer
#print axioms InteropVeil.Safety.Controls.identity_safe
#print axioms InteropVeil.Safety.Controls.omitted_throw
