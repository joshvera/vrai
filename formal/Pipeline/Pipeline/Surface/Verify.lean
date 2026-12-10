import Pipeline.Verify
import Pipeline.Live
import Pipeline.Replay
import Pipeline.RefineVerify
import Pipeline.Constrained
import Pipeline.Surface.Elab

/-!
# Verdicts about a `.spock` file's syntax tree

A verdict about model `name` of `file` is a statement about the Typed TLA model `elabModel`
gives it. The tree is in the statement, and the checker runs `elabModel` in the closed term,
so the kernel (or, for `native_decide`, the compiler) computes the model from the tree: no
hand translation is trusted.

`elabModel` also gives a model its constraints, step properties and terminal predicate (M10).
The whole safety verdict of any model is `ElabSafeC` (`SafeC`). `ElabSafe`, `ElabUnsafe`,
`ElabStab` and `ElabRefines` are about `Safe`, `Stab` and `Refines`, which do not speak about
those settings, so each also states that the model has none (`Model.plain`): none of them can
be proved of a model with a constraint. `ElabSafe.safeC` is the step from the first to
`ElabSafeC`.
-/

namespace Pipeline.Surface



/-- `elabModel` accepts model `name` of `file`, and `P` holds of what it gives. -/
def OfElab (file : File) (name : String) (P : Model → Prop) : Prop :=
  ∃ M, elabModel file name = .ok M ∧ P M

/-- **A spock model without constraints, step properties or a terminal predicate is safe**:
its elaboration is `Model.plain` and `Safe`. -/
abbrev ElabSafe (file : File) (name : String) : Prop :=
  OfElab file name fun M => M.plain = true ∧ Safe M

/-- **A spock model is safe**, under its constraints, with its step properties and its
terminal predicate: `SafeC` of its elaboration. -/
abbrev ElabSafeC (file : File) (name : String) : Prop := OfElab file name SafeC

/-- **A spock model without constraints, step properties or a terminal predicate is not
safe**: a violation, an error or a deadlock is reachable. -/
abbrev ElabUnsafe (file : File) (name : String) : Prop :=
  OfElab file name fun M => M.plain = true ∧ ¬ Safe M

/-- `ElabSafe` is `ElabSafeC` of a model that has no constraints. -/
theorem ElabSafe.safeC {file : File} {name : String} (h : ElabSafe file name) :
    ElabSafeC file name :=
  let ⟨M, hM, hp, hs⟩ := h
  ⟨M, hM, (safeC_iff_safe hp).2 hs⟩

/-- **A spock model's property `prop`, an `eventually(always(p))`, holds under its fairness
`weakly_fair(next)`**, and the model is safe. -/
def ElabStab (file : File) (name prop : String) : Prop :=
  ∃ r P, elabFull file name = .ok r ∧ r.stabs.lookup prop = some P ∧
    r.model.plain = true ∧ Safe r.model ∧ Stab r.model P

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
    | some P => r.model.plain && check r.model P
    | none => false
  | .error _ => false

theorem checkElabStab_sound {file : File} {name prop : String} {check : Model → TExpr → Bool}
    (hs : ∀ M P, check M P = true → Safe M ∧ Stab M P)
    (h : checkElabStab file name prop check = true) : ElabStab file name prop := by
  unfold checkElabStab at h
  split at h
  · next r hr =>
    split at h
    · next P hP =>
      simp only [Bool.and_eq_true] at h
      exact ⟨r, P, hr, hP, h.1, hs _ _ h.2⟩
    · cases h
  · cases h

/-- `P` holds of what `elabRefine` gives for refinement `k` of a spock model: the model, the
spec and the mapping, with the files the model's file uses in `deps`. -/
def OfElabRefine (file : File) (deps : List (String × File)) (name : String) (k : Nat)
    (P : Model → Model → TExpr → Prop) : Prop :=
  ∃ r, elabRefine file deps name k = .ok r ∧ P r.model r.spec r.map

/-- **Refinement `k` of a spock model holds**, the model is safe and its fairness is machine
closed: `ClosedRefines` of what `elabRefine` gives, a model and a spec without constraints,
step properties or a terminal predicate. -/
def ElabRefines (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0) : Prop :=
  OfElabRefine file deps name k fun M A f =>
    M.plain = true ∧ A.plain = true ∧ ClosedRefines M A f

/-- A checker for plain models only. -/
def plainly (check : Model → Bool) (M : Model) : Bool := M.plain && check M

/-- A refinement checker for plain models and specs only. -/
def plainly2 (check : Model → Model → TExpr → Bool) (M A : Model) (f : TExpr) : Bool :=
  M.plain && A.plain && check M A f

theorem plainly_sound {check : Model → Bool} {P : Model → Prop} (hs : ∀ M, check M = true → P M)
    (M : Model) (h : plainly check M = true) : M.plain = true ∧ P M := by
  simp only [plainly, Bool.and_eq_true] at h
  exact ⟨h.1, hs M h.2⟩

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
    (h : checkElabRefine file deps name k (plainly2 (verifyRefineK · · · fuel)) = true) :
    ElabRefines file deps name k :=
  checkElabRefine_sound (fun _ _ _ h => by
    simp only [plainly2, Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2, verifyRefineK_sound h.2⟩) h

/-- The compiler's refinement verdict. -/
theorem elabRefinesN {file : File} {deps : List (String × File)} {name : String} {k : Nat}
    (h : checkElabRefine file deps name k (plainly2 verifyRefineN) = true) :
    ElabRefines file deps name k :=
  checkElabRefine_sound (fun _ _ _ h => by
    simp only [plainly2, Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2, verifyRefineN_sound h.2⟩) h

/-- The kernel's safety verdict. -/
theorem elabSafeK {file : File} {name : String} {fuel : Nat}
    (h : checkElab file name (plainly (verifyK · fuel)) = true) : ElabSafe file name :=
  checkElab_sound (plainly_sound fun _ => verifyK_sound) h

/-- The compiler's safety verdict. -/
theorem elabSafeN {file : File} {name : String}
    (h : checkElab file name (plainly verifyN) = true) : ElabSafe file name :=
  checkElab_sound (plainly_sound fun _ => verifyN_sound) h

/-- The kernel's safety verdict under the model's constraints. -/
theorem elabSafeCK {file : File} {name : String} {fuel : Nat}
    (h : checkElab file name (verifyCK · fuel) = true) : ElabSafeC file name :=
  checkElab_sound (fun _ => verifyCK_sound) h

/-- The compiler's safety verdict under the model's constraints. -/
theorem elabSafeCN {file : File} {name : String}
    (h : checkElab file name verifyCN = true) : ElabSafeC file name :=
  checkElab_sound (fun _ => verifyCN_sound) h

/-- **A spock model without `init` and `next` passes**: it has no states and its assumptions
hold. -/
abbrev ElabAssumed (file : File) (name : String) : Prop := OfElab file name Assumed

theorem elabAssumed {file : File} {name : String}
    (h : checkElab file name verifyAssumed = true) : ElabAssumed file name :=
  checkElab_sound (fun _ => verifyAssumed_sound) h

/-- The kernel's refutation under the model's constraints: a run of the model to a state
where a check of `SafeC` fails. -/
theorem elabUnsafeCK {file : File} {name : String} {fuel : Nat}
    (h : checkElab file name (refuteCB · fuel) = true) : OfElab file name (¬ SafeC ·) :=
  checkElab_sound (fun _ => refuteCB_sound) h

/-- The kernel's refutation: a violation, an error or a deadlock is reachable. -/
theorem elabUnsafeK {file : File} {name : String} {fuel : Nat}
    (h : checkElab file name (plainly (refuteB · fuel)) = true) : ElabUnsafe file name :=
  checkElab_sound (plainly_sound fun _ => refuteB_sound) h

/-- The compiler's `◇□` verdict. -/
theorem elabStabN {file : File} {name prop : String}
    (h : checkElabStab file name prop verifyStabN = true) : ElabStab file name prop :=
  checkElabStab_sound (fun _ _ => verifyStabN_sound) h

end Pipeline.Surface
