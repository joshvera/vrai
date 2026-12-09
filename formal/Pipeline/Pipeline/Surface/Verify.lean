import Pipeline.Verify
import Pipeline.Live
import Pipeline.Replay
import Pipeline.RefineVerify
import Pipeline.Surface.Elab
import Pipeline.FxVerify

/-!
# Verdicts about a `.spock` file's syntax tree

A verdict about model `name` of `file` is a statement about the Typed TLA model `elabModel`
gives it. The tree is in the statement, and the checker runs `elabModel` in the closed term,
so the kernel (or, for `native_decide`, the compiler) computes the model from the tree: no
hand translation is trusted.
-/

namespace Pipeline.Surface



/-- `elabModel` accepts model `name` of `file`, and `P` holds of what it gives. -/
def OfElab (file : File) (name : String) (P : Model → Prop) : Prop :=
  ∃ M, elabModel file name = .ok M ∧ P M

/-- **A spock model is safe**: `Safe` of its elaboration. -/
abbrev ElabSafe (file : File) (name : String) : Prop := OfElab file name Safe

/-- **A spock model's property `prop`, an `eventually(always(p))`, holds under its fairness
`weakly_fair(next)`**, and the model is safe. -/
def ElabStab (file : File) (name prop : String) : Prop :=
  ∃ r P, elabFull file name = .ok r ∧ r.stabs.lookup prop = some P ∧
    Safe r.model ∧ Stab r.model P

/-- Run a checker on the elaborated model; a rejected file fails. -/
def checkElab (file : File) (name : String) (check : Model → Bool) : Bool :=
  match elabModel file name with
  | .ok M => check M
  | .error _ => false

theorem checkElab_sound {file : File} {name : String} {check : Model → Bool} {P : Model → Prop}
    (hs : ∀ M, check M = true → P M) (h : checkElab file name check = true) :
    OfElab file name P := by
  unfold checkElab at h
  split at h
  · next M hM => exact ⟨M, hM, hs M h⟩
  · cases h

/-- Run a `◇□` checker on the elaborated model and its property `prop`. -/
def checkElabStab (file : File) (name prop : String) (check : Model → TExpr → Bool) : Bool :=
  match elabFull file name with
  | .ok r => match r.stabs.lookup prop with
    | some P => check r.model P
    | none => false
  | .error _ => false

theorem checkElabStab_sound {file : File} {name prop : String} {check : Model → TExpr → Bool}
    (hs : ∀ M P, check M P = true → Safe M ∧ Stab M P)
    (h : checkElabStab file name prop check = true) : ElabStab file name prop := by
  unfold checkElabStab at h
  split at h
  · next r hr =>
    split at h
    · next P hP => exact ⟨r, P, hr, hP, hs _ _ h⟩
    · cases h
  · cases h

/-- `P` holds of what `elabRefine` gives for refinement `k` of a spock model: the model, the
spec and the mapping, with the files the model's file uses in `deps`. -/
def OfElabRefine (file : File) (deps : List (String × File)) (name : String) (k : Nat)
    (P : Model → Model → TExpr → Prop) : Prop :=
  ∃ r, elabRefine file deps name k = .ok r ∧ P r.model r.spec r.map

/-- **Refinement `k` of a spock model holds**, the model is safe and its fairness is machine
closed: `ClosedRefines` of what `elabRefine` gives. -/
def ElabRefines (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0) : Prop :=
  OfElabRefine file deps name k ClosedRefines

/-- Run a refinement checker on the elaborated model, spec and mapping. -/
def checkElabRefine (file : File) (deps : List (String × File)) (name : String) (k : Nat)
    (check : Model → Model → TExpr → Bool) : Bool :=
  match elabRefine file deps name k with
  | .ok r => check r.model r.spec r.map
  | .error _ => false

theorem checkElabRefine_sound {file : File} {deps : List (String × File)} {name : String}
    {k : Nat} {check : Model → Model → TExpr → Bool} {P : Model → Model → TExpr → Prop}
    (hs : ∀ M A f, check M A f = true → P M A f)
    (h : checkElabRefine file deps name k check = true) : OfElabRefine file deps name k P := by
  unfold checkElabRefine at h
  split at h
  · next r hr => exact ⟨r, hr, hs _ _ _ h⟩
  · cases h

/-- The kernel's refinement verdict. -/
theorem elabRefinesK {file : File} {deps : List (String × File)} {name : String} {k fuel : Nat}
    (h : checkElabRefine file deps name k (verifyRefineK · · · fuel) = true) :
    ElabRefines file deps name k :=
  checkElabRefine_sound (fun _ _ _ => verifyRefineK_sound) h

/-- The compiler's refinement verdict. -/
theorem elabRefinesN {file : File} {deps : List (String × File)} {name : String} {k : Nat}
    (h : checkElabRefine file deps name k verifyRefineN = true) : ElabRefines file deps name k :=
  checkElabRefine_sound (fun _ _ _ => verifyRefineN_sound) h

/-- The kernel's safety verdict. -/
theorem elabSafeK {file : File} {name : String} {fuel : Nat}
    (h : checkElab file name (verifyK · fuel) = true) : ElabSafe file name :=
  checkElab_sound (fun _ => verifyK_sound) h

/-- The compiler's safety verdict. -/
theorem elabSafeN {file : File} {name : String}
    (h : checkElab file name verifyN = true) : ElabSafe file name :=
  checkElab_sound (fun _ => verifyN_sound) h

/-- The kernel's refutation: a violation, an error or a deadlock is reachable. -/
theorem elabUnsafeK {file : File} {name : String} {fuel : Nat}
    (h : checkElab file name (refuteB · fuel) = true) : OfElab file name (¬ Safe ·) :=
  checkElab_sound (fun _ => refuteB_sound) h

/-- The compiler's `◇□` verdict. -/
theorem elabStabN {file : File} {name prop : String}
    (h : checkElabStab file name prop verifyStabN = true) : ElabStab file name prop :=
  checkElabStab_sound (fun _ _ => verifyStabN_sound) h

/-! ## Models with effects -/

/-- `elabFx` accepts model `name` of `file`, and `P` holds of what it gives. -/
def OfElabFx (file : File) (name : String) (P : FxModel → Prop) : Prop :=
  ∃ F, elabFx file name = .ok F ∧ P F

/-- **A spock model with effects is safe**: `FxSafe` of its effect form. The verdict about
the handler-substituted model is `Safe F.subst`; `ElabSafeFx.transfers` says what it gives
for another handler. -/
abbrev ElabSafeFx (file : File) (name : String) : Prop := OfElabFx file name FxSafe

/-- Run a checker on the effect form; a rejected file fails. -/
def checkElabFx (file : File) (name : String) (check : FxModel → Bool) : Bool :=
  match elabFx file name with
  | .ok F => check F
  | .error _ => false

theorem checkElabFx_sound {file : File} {name : String} {check : FxModel → Bool}
    {P : FxModel → Prop} (hs : ∀ F, check F = true → P F)
    (h : checkElabFx file name check = true) : OfElabFx file name P := by
  unfold checkElabFx at h
  split at h
  · next F hF => exact ⟨F, hF, hs F h⟩
  · cases h

/-- The kernel's safety verdict about a model with effects. -/
theorem elabSafeFxK {file : File} {name : String} {fuel : Nat}
    (h : checkElabFx file name (verifyFxK · fuel) = true) : ElabSafeFx file name :=
  checkElabFx_sound (fun _ => verifyFxK_sound) h

/-- The compiler's. -/
theorem elabSafeFxN {file : File} {name : String}
    (h : checkElabFx file name verifyFxN = true) : ElabSafeFx file name :=
  checkElabFx_sound (fun _ => verifyFxN_sound) h

/-- **The link, on a file**: a safe model with effects keeps every invariant of its workload
under every handler that conforms to the model's, over any state type. -/
theorem ElabSafeFx.transfers {file : File} {name : String} (h : ElabSafeFx file name) :
    ∃ F, elabFx file name = .ok F ∧ Safe F.subst ∧
      ∀ (τ : Type) (R : τ → TypedTLA.Val → Prop) (hd : Composed.Handler FxOp τ Unit) (t₀ : τ),
        F.Conforms R hd t₀ → ∀ b : TypedTLA.Behavior (TypedTLA.Val × τ), F.Behavior hd t₀ b →
          ∀ k, ∀ φ ∈ F.invs, TypedTLA.eval (Model.env (b k).1) φ = .ok (.bool true) := by
  obtain ⟨F, hF, hs⟩ := h
  exact ⟨F, hF, hs.safe, fun _ _ _ _ hc _ hb => hs.transfers hc hb⟩

/-- `P` holds of what `elabRefineFx` gives for refinement `k` of a model with effects. -/
def OfElabRefineFx (file : File) (deps : List (String × File)) (name : String) (k : Nat)
    (P : FxModel → Model → TExpr → Prop) : Prop :=
  ∃ r, elabRefineFx file deps name k = .ok r ∧ P r.model r.spec r.map

/-- **Refinement `k` of a spock model with effects holds**: `FxRefines` of its effect form. -/
def ElabRefinesFx (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0) :
    Prop :=
  OfElabRefineFx file deps name k FxRefines

def checkElabRefineFx (file : File) (deps : List (String × File)) (name : String) (k : Nat)
    (check : FxModel → Model → TExpr → Bool) : Bool :=
  match elabRefineFx file deps name k with
  | .ok r => check r.model r.spec r.map
  | .error _ => false

theorem checkElabRefineFx_sound {file : File} {deps : List (String × File)} {name : String}
    {k : Nat} {check : FxModel → Model → TExpr → Bool} {P : FxModel → Model → TExpr → Prop}
    (hs : ∀ F A f, check F A f = true → P F A f)
    (h : checkElabRefineFx file deps name k check = true) : OfElabRefineFx file deps name k P := by
  unfold checkElabRefineFx at h
  split at h
  · next r hr => exact ⟨r, hr, hs _ _ _ h⟩
  · cases h

theorem elabRefinesFxK {file : File} {deps : List (String × File)} {name : String} {k fuel : Nat}
    (h : checkElabRefineFx file deps name k (verifyFxRefineK · · · fuel) = true) :
    ElabRefinesFx file deps name k :=
  checkElabRefineFx_sound (fun _ _ _ => verifyFxRefineK_sound) h

theorem elabRefinesFxN {file : File} {deps : List (String × File)} {name : String} {k : Nat}
    (h : checkElabRefineFx file deps name k verifyFxRefineN = true) :
    ElabRefinesFx file deps name k :=
  checkElabRefineFx_sound (fun _ _ _ => verifyFxRefineN_sound) h

/-- **The link, on a file's refinement**: under every conforming handler, every finite
prefix of a behaviour maps to a prefix of a fair behaviour of the spec. -/
theorem ElabRefinesFx.transfers {file : File} {deps : List (String × File)} {name : String}
    {k : Nat} (h : ElabRefinesFx file deps name k) :
    ∃ r, elabRefineFx file deps name k = .ok r ∧ ClosedRefines r.model.subst r.spec (fxMap r.map) ∧
      ∀ (τ : Type) (R : τ → TypedTLA.Val → Prop) (hd : Composed.Handler FxOp τ Unit) (t₀ : τ),
        r.model.Conforms R hd t₀ →
        ∀ b : TypedTLA.Behavior (TypedTLA.Val × τ), r.model.Behavior hd t₀ b → ∀ n,
          ∃ α : TypedTLA.Behavior TypedTLA.Val, r.spec.FairBehavior α ∧
            ∀ i, i ≤ n → TypedTLA.eval (Model.env (b i).1) r.map = .ok (α i) := by
  obtain ⟨r, hr, hs⟩ := h
  exact ⟨r, hr, hs.refines, fun _ _ _ _ hc _ hb n => hs.transfers hc hb n⟩

end Pipeline.Surface
