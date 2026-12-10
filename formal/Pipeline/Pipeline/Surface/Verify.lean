import Pipeline.Verify
import Pipeline.Live
import Pipeline.Replay
import Pipeline.RefineVerify
import Pipeline.IR.Refine
import Pipeline.FindLasso
import Pipeline.Surface.Elab

/-!
# Verdicts about a `.spock` file's syntax tree

A verdict about model `name` of `file` is a statement about the Typed TLA model `elabModel`
gives it. The tree is in the statement, and the checker runs `elabModel` in the closed term,
so the kernel (or, for `native_decide`, the compiler) computes the model from the tree: no
hand translation is trusted.

The same statements are proved by the IR route (`elabRefinesIR`, `elabStabIR`): the elaborated
model is lowered, and the check runs on IR values. `ElabRefinesAgree` also says that the IR
route and the Typed TLA route answer the same.
-/

namespace Pipeline.Surface



/-- `elabModel` accepts model `name` of `file`, and `P` holds of what it gives. -/
def OfElab (file : File) (name : String) (P : Model → Prop) : Prop :=
  ∃ M, elabModel file name = .ok M ∧ P M

/-- **A spock model is safe**: `Safe` of its elaboration. -/
abbrev ElabSafe (file : File) (name : String) : Prop := OfElab file name Safe

/-- `elabFull` accepts model `name` of `file`, whose fairness is `weakly_fair(next)` and whose
property `prop` is `eventually(always(p))`, and `Q` holds of the model and `p`. -/
def OfElabStab (file : File) (name prop : String) (Q : Model → TExpr → Prop) : Prop :=
  ∃ r P, elabFull file name = .ok r ∧ r.stabs.lookup prop = some P ∧ Q r.model P

/-- **A spock model's property `prop`, an `eventually(always(p))`, holds under its fairness
`weakly_fair(next)`**, and the model is safe. -/
def ElabStab (file : File) (name prop : String) : Prop :=
  OfElabStab file name prop fun M P => Safe M ∧ Stab M P

/-- **A spock model's property `prop`, an `eventually(always(p))`, is violated under its
fairness `weakly_fair(next)`.** -/
def ElabNotStab (file : File) (name prop : String) : Prop :=
  OfElabStab file name prop fun M P => ¬ Stab M P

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
    {Q : Model → TExpr → Prop} (hs : ∀ M P, check M P = true → Q M P)
    (h : checkElabStab file name prop check = true) : OfElabStab file name prop Q := by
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

/-- The IR route's refinement verdict: `elabRefine`, the lowering, and the check on IR values. -/
theorem elabRefinesIR {file : File} {deps : List (String × File)} {name : String}
    {k frame fuel : Nat}
    (h : checkElabRefine file deps name k (IR.verifyRefineIR · · · frame fuel) = true) :
    ElabRefines file deps name k :=
  checkElabRefine_sound (fun _ _ _ => IR.verifyRefineIR_sound) h

/-- Both routes accept: the IR route and the Typed TLA route. -/
def bothRoutes (frame fuel : Nat) (M A : Model) (f : TExpr) : Bool :=
  IR.verifyRefineIR M A f frame fuel && verifyRefineN M A f

/-- **Refinement `k` of a spock model holds, and the two routes agree on it**: on what
`elabRefine` gives, `verifyRefineIR` and `verifyRefineN` answer the same, and `ClosedRefines`
holds. -/
def ElabRefinesAgree (file : File) (deps : List (String × File)) (name : String) (k frame fuel : Nat) :
    Prop :=
  OfElabRefine file deps name k fun M A f =>
    IR.verifyRefineIR M A f frame fuel = verifyRefineN M A f ∧ ClosedRefines M A f

/-- One compiled run of both routes. `ClosedRefines` is proved by the IR route. -/
theorem elabRefinesAgree {file : File} {deps : List (String × File)} {name : String}
    {k frame fuel : Nat} (h : checkElabRefine file deps name k (bothRoutes frame fuel) = true) :
    ElabRefinesAgree file deps name k frame fuel :=
  checkElabRefine_sound (fun M A f h => by
    simp only [bothRoutes, Bool.and_eq_true] at h
    exact ⟨h.1.trans h.2.symm, IR.verifyRefineIR_sound h.1⟩) h

theorem ElabRefinesAgree.refines {file : File} {deps : List (String × File)} {name : String}
    {k frame fuel : Nat} (h : ElabRefinesAgree file deps name k frame fuel) :
    ElabRefines file deps name k := by
  obtain ⟨r, hr, -, h⟩ := h
  exact ⟨r, hr, h⟩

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

/-- The kernel's `◇□` verdict. -/
theorem elabStabK {file : File} {name prop : String} {fuel : Nat}
    (h : checkElabStab file name prop (verifyStabK · · fuel) = true) : ElabStab file name prop :=
  checkElabStab_sound (fun _ _ => verifyStabK_sound) h

/-- The compiler's `◇□` verdict. -/
theorem elabStabN {file : File} {name prop : String}
    (h : checkElabStab file name prop verifyStabN = true) : ElabStab file name prop :=
  checkElabStab_sound (fun _ _ => verifyStabN_sound) h

/-- The IR route's `◇□` verdict. -/
theorem elabStabIR {file : File} {name prop : String} {frame fuel : Nat}
    (h : checkElabStab file name prop (IR.verifyStabIR · · frame fuel) = true) :
    ElabStab file name prop :=
  checkElabStab_sound (fun _ _ => IR.verifyStabIR_sound) h

/-- The kernel's refutation of a `◇□` property: a fair lasso on which it fails for ever. -/
theorem elabNotStabK {file : File} {name prop : String} {fuel : Nat}
    (h : checkElabStab file name prop (refuteStabK · · fuel) = true) :
    ElabNotStab file name prop :=
  checkElabStab_sound (fun _ _ => refuteStabK_sound) h

/-- The compiler's refutation of a `◇□` property. -/
theorem elabNotStabN {file : File} {name prop : String}
    (h : checkElabStab file name prop refuteStabN = true) : ElabNotStab file name prop :=
  checkElabStab_sound (fun _ _ => refuteStabN_sound) h

/-- **Refinement `k` of a spock model is violated**: `¬ Refines` of what `elabRefine` gives. -/
def ElabNotRefines (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0) :
    Prop :=
  OfElabRefine file deps name k (¬ Refines · · ·)

/-- The kernel's refutation of a refinement: a fair lasso whose image is no fair behaviour of
the spec. -/
theorem elabNotRefinesK {file : File} {deps : List (String × File)} {name : String}
    {k fuel : Nat} (h : checkElabRefine file deps name k (refuteRefineK · · · fuel) = true) :
    ElabNotRefines file deps name k :=
  checkElabRefine_sound (fun _ _ _ => refuteRefineK_sound) h

/-- The compiler's refutation of a refinement. -/
theorem elabNotRefinesN {file : File} {deps : List (String × File)} {name : String} {k : Nat}
    (h : checkElabRefine file deps name k refuteRefineN = true) :
    ElabNotRefines file deps name k :=
  checkElabRefine_sound (fun _ _ _ => refuteRefineN_sound) h

end Pipeline.Surface
