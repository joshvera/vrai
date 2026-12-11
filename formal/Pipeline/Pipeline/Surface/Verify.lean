import Pipeline.Verify
import Pipeline.Live
import Pipeline.Replay
import Pipeline.RefineVerify
import Pipeline.Constrained
import Pipeline.IR.Refine
import Pipeline.FindLasso
import Pipeline.Surface.Elab
import Pipeline.FxVerify
import Pipeline.Props
import Pipeline.FxLive

/-!
# Verdicts about a `.spock` file's syntax tree

A verdict about model `name` of `file` is a statement about the Typed TLA model `elabModel`
gives it. The tree is in the statement, and the checker runs `elabModel` in the closed term,
so the kernel (or, for `native_decide`, the compiler) computes the model from the tree: no
hand translation is trusted.

`elabModel` also gives a model its constraints, step properties and terminal predicate (M10).
The whole safety verdict of any model is `ElabSafeC` (`SafeC`). `ElabSafe`, `ElabUnsafe`,
`ElabStab`, `ElabNotStab`, `ElabRefines` and `ElabNotRefines` are about `Safe`, `Stab` and
`Refines`, which do not speak about those settings, so each also states that the model has
none (`Model.plain`): none of them can be proved of a model with a constraint.
`ElabSafe.safeC` is the step from the first to `ElabSafeC`.

The same statements are proved by the IR route (`elabRefinesIR`, `elabStabIR`): the elaborated
model is lowered, and the check runs on IR values. `ElabRefinesAgree` also says that the IR
route and the Typed TLA route answer the same.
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

/-- `elabFull` accepts model `name` of `file`, whose fairness is `weakly_fair(next)` and whose
property `prop` is `eventually(always(p))`, and `Q` holds of the model and `p`. -/
def OfElabStab (file : File) (name prop : String) (Q : Model → TExpr → Prop) : Prop :=
  ∃ r P, elabFull file name = .ok r ∧ r.stabs.lookup prop = some P ∧ Q r.model P

/-- **A spock model's property `prop`, an `eventually(always(p))`, holds under its fairness
`weakly_fair(next)`**, and the model is safe. -/
def ElabStab (file : File) (name prop : String) : Prop :=
  OfElabStab file name prop fun M P => M.plain = true ∧ Safe M ∧ Stab M P

/-- **A spock model's property `prop`, an `eventually(always(p))`, is violated under its
fairness `weakly_fair(next)`**, a model without constraints, step properties or a terminal
predicate. -/
def ElabNotStab (file : File) (name prop : String) : Prop :=
  OfElabStab file name prop fun M P => M.plain = true ∧ ¬ Stab M P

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

/-- Run a `◇□` checker on the elaborated model and its property `prop`; a model that is not
`Model.plain` fails. -/
def checkElabStab (file : File) (name prop : String) (check : Model → TExpr → Bool) : Bool :=
  match elabFull file name with
  | .ok r => match r.stabs.lookup prop with
    | some P => r.model.plain && check r.model P
    | none => false
  | .error _ => false

theorem checkElabStab_sound {file : File} {name prop : String} {check : Model → TExpr → Bool}
    {Q : Model → TExpr → Prop} (hs : ∀ M P, check M P = true → Q M P)
    (h : checkElabStab file name prop check = true) :
    OfElabStab file name prop fun M P => M.plain = true ∧ Q M P := by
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
step properties or a terminal predicate; and the spec's `next` errs at no image of a
reachable state (`ImagesOk`, so a step that matches one branch while another errs is
rejected). -/
def ElabRefines (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0) : Prop :=
  OfElabRefine file deps name k fun M A f =>
    M.plain = true ∧ A.plain = true ∧ ClosedRefines M A f ∧ ImagesOk M A f

/-- **Refinement `k` of a spock model holds under its constraints**, the model is safe and
its fairness is machine closed: `ConstrainedRefines` of what `elabRefine` gives, the
refinement of the constrained system by a spec without constraints, step properties or a
terminal predicate, and `SimOut`: the steps into the states the constraints exclude are
simulated too, as spock's engine checks them. No checker here concludes it; a proof
certificate does (`Pipeline/ProofCert.lean`, F0017). -/
def ElabRefinesC (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0) :
    Prop :=
  OfElabRefine file deps name k fun M A f =>
    A.plain = true ∧ ConstrainedRefines M A f ∧ SimOut M A f

/-- `elabFull` accepts model `name` of `file`, whose property `prop` is `leads_to(p, q)` and
whose fairness is modelled, and `Q` holds of the model, `p` and `q`. -/
def OfElabLeads (file : File) (name prop : String) (Q : Model → TExpr → TExpr → Prop) : Prop :=
  ∃ r P R, elabFull file name = .ok r ∧ r.leads.lookup prop = some (P, R) ∧ Q r.model P R

/-- **A spock model's property `prop`, a `leads_to(p, q)`, holds under its fairness and its
constraints**: `LeadsToFC` of its elaboration, on the fair behaviours of the constrained
system, each fairness condition weak or strong on its own action. -/
def ElabLeadsToFC (file : File) (name prop : String) : Prop :=
  OfElabLeads file name prop LeadsToFC

/-- `OfElabLeads` from the two parts of `elabFull`'s answer it reads, which is how a proof
about a given model states that the model is what `elabFull` gives: the kernel evaluates the
left side, and no term for the rest of the answer is needed. -/
theorem OfElabLeads.of_parts {file : File} {name prop : String}
    {Q : Model → TExpr → TExpr → Prop} {M : Model} {P R : TExpr}
    (h : Except.map (fun r : Elabd => (r.model, r.leads.lookup prop)) (elabFull file name) =
      .ok (M, some (P, R)))
    (hQ : Q M P R) : OfElabLeads file name prop Q := by
  generalize he : elabFull file name = e at h
  cases e with
  | error _ => cases h
  | ok r =>
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨r, P, R, he, h2, h1 ▸ hQ⟩

/-- A checker for plain models only. -/
def plainly (check : Model → Bool) (M : Model) : Bool := M.plain && check M

/-- A refinement checker for plain models and specs only. -/
def plainly2 (check : Model → Model → TExpr → Bool) (M A : Model) (f : TExpr) : Bool :=
  M.plain && A.plain && check M A f

theorem plainly_sound {check : Model → Bool} {P : Model → Prop} (hs : ∀ M, check M = true → P M)
    (M : Model) (h : plainly check M = true) : M.plain = true ∧ P M := by
  simp only [plainly, Bool.and_eq_true] at h
  exact ⟨h.1, hs M h.2⟩

theorem plainly2_sound {check : Model → Model → TExpr → Bool} {P : Model → Model → TExpr → Prop}
    (hs : ∀ M A f, check M A f = true → P M A f) (M A : Model) (f : TExpr)
    (h : plainly2 check M A f = true) : M.plain = true ∧ A.plain = true ∧ P M A f := by
  simp only [plainly2, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, hs M A f h.2⟩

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
  checkElabRefine_sound (plainly2_sound fun _ _ _ h => ⟨verifyRefineK_sound h,
    verifyRefineK_imagesOk h⟩) h

/-- The compiler's refinement verdict. -/
theorem elabRefinesN {file : File} {deps : List (String × File)} {name : String} {k : Nat}
    (h : checkElabRefine file deps name k (plainly2 verifyRefineN) = true) :
    ElabRefines file deps name k :=
  checkElabRefine_sound (plainly2_sound fun _ _ _ h => ⟨verifyRefineN_sound h,
    verifyRefineN_imagesOk h⟩) h

/-- The IR route's refinement verdict: `elabRefine`, the lowering, and the check on IR values. -/
theorem elabRefinesIR {file : File} {deps : List (String × File)} {name : String}
    {k frame fuel : Nat}
    (h : checkElabRefine file deps name k (plainly2 (IR.verifyRefineIR · · · frame fuel)) = true) :
    ElabRefines file deps name k :=
  checkElabRefine_sound (plainly2_sound fun _ _ _ h => ⟨IR.verifyRefineIR_sound h,
    IR.verifyRefineIR_imagesOk h⟩) h

/-- Both routes accept: the IR route and the Typed TLA route. -/
def bothRoutes (frame fuel : Nat) (M A : Model) (f : TExpr) : Bool :=
  IR.verifyRefineIR M A f frame fuel && verifyRefineN M A f

/-- **Refinement `k` of a spock model holds, and the two routes agree on it**: on what
`elabRefine` gives, `verifyRefineIR` and `verifyRefineN` answer the same, and `ClosedRefines`
holds, of a model and a spec without constraints, step properties or a terminal predicate. -/
def ElabRefinesAgree (file : File) (deps : List (String × File)) (name : String) (k frame fuel : Nat) :
    Prop :=
  OfElabRefine file deps name k fun M A f =>
    M.plain = true ∧ A.plain = true ∧
      IR.verifyRefineIR M A f frame fuel = verifyRefineN M A f ∧ ClosedRefines M A f ∧
        ImagesOk M A f

/-- One compiled run of both routes. `ClosedRefines` is proved by the IR route. -/
theorem elabRefinesAgree {file : File} {deps : List (String × File)} {name : String}
    {k frame fuel : Nat}
    (h : checkElabRefine file deps name k (plainly2 (bothRoutes frame fuel)) = true) :
    ElabRefinesAgree file deps name k frame fuel :=
  checkElabRefine_sound (plainly2_sound fun M A f h => by
    simp only [bothRoutes, Bool.and_eq_true] at h
    exact ⟨h.1.trans h.2.symm, IR.verifyRefineIR_sound h.1, IR.verifyRefineIR_imagesOk h.1⟩) h

theorem ElabRefinesAgree.refines {file : File} {deps : List (String × File)} {name : String}
    {k frame fuel : Nat} (h : ElabRefinesAgree file deps name k frame fuel) :
    ElabRefines file deps name k := by
  obtain ⟨r, hr, hM, hA, -, h⟩ := h
  exact ⟨r, hr, hM, hA, h⟩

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

/-- **Refinement `k` of a spock model is violated**: `¬ Refines` of what `elabRefine` gives, a
model and a spec without constraints, step properties or a terminal predicate. -/
def ElabNotRefines (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0) :
    Prop :=
  OfElabRefine file deps name k fun M A f => M.plain = true ∧ A.plain = true ∧ ¬ Refines M A f

/-- The kernel's refutation of a refinement: a fair lasso whose image is no fair behaviour of
the spec. -/
theorem elabNotRefinesK {file : File} {deps : List (String × File)} {name : String}
    {k fuel : Nat}
    (h : checkElabRefine file deps name k (plainly2 (refuteRefineK · · · fuel)) = true) :
    ElabNotRefines file deps name k :=
  checkElabRefine_sound (plainly2_sound fun _ _ _ => refuteRefineK_sound) h

/-- The compiler's refutation of a refinement. -/
theorem elabNotRefinesN {file : File} {deps : List (String × File)} {name : String} {k : Nat}
    (h : checkElabRefine file deps name k (plainly2 refuteRefineN) = true) :
    ElabNotRefines file deps name k :=
  checkElabRefine_sound (plainly2_sound fun _ _ _ => refuteRefineN_sound) h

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
          ∀ k, ∀ φ ∈ F.invs,
            TypedTLA.evalM F.cfg .empty (Model.env (b k).1) φ = .ok (.bool true) := by
  obtain ⟨F, hF, hs⟩ := h
  exact ⟨F, hF, hs.safe, fun _ _ _ _ hc _ hb => hs.transfers hc hb⟩

/-- `P` holds of what `elabRefineFx` gives for refinement `k` of a model with effects. -/
def OfElabRefineFx (file : File) (deps : List (String × File)) (name : String) (k : Nat)
    (P : FxModel → Model → TExpr → Prop) : Prop :=
  ∃ r, elabRefineFx file deps name k = .ok r ∧ P r.model r.spec r.map

/-- **Refinement `k` of a spock model with effects holds**: `FxRefines` of its effect form, to a
spec without constraints, step properties or a terminal predicate. -/
def ElabRefinesFx (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0) :
    Prop :=
  OfElabRefineFx file deps name k fun F A f => A.plain = true ∧ FxRefines F A f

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
    (h : checkElabRefineFx file deps name k (fun F A f => A.plain && verifyFxRefineK F A f fuel) =
      true) : ElabRefinesFx file deps name k :=
  checkElabRefineFx_sound (fun _ _ _ h => by
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1, verifyFxRefineK_sound h.2⟩) h

theorem elabRefinesFxN {file : File} {deps : List (String × File)} {name : String} {k : Nat}
    (h : checkElabRefineFx file deps name k (fun F A f => A.plain && verifyFxRefineN F A f) = true) :
    ElabRefinesFx file deps name k :=
  checkElabRefineFx_sound (fun _ _ _ h => by
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1, verifyFxRefineN_sound h.2⟩) h

/-- **The link, on a file's refinement**: under every conforming handler, every finite
prefix of a behaviour maps to a prefix of a fair behaviour of the spec. -/
theorem ElabRefinesFx.transfers {file : File} {deps : List (String × File)} {name : String}
    {k : Nat} (h : ElabRefinesFx file deps name k) :
    ∃ r, elabRefineFx file deps name k = .ok r ∧ ClosedRefines r.model.subst r.spec (fxMap r.map) ∧
      ∀ (τ : Type) (R : τ → TypedTLA.Val → Prop) (hd : Composed.Handler FxOp τ Unit) (t₀ : τ),
        r.model.Conforms R hd t₀ →
        ∀ b : TypedTLA.Behavior (TypedTLA.Val × τ), r.model.Behavior hd t₀ b → ∀ n,
          ∃ α : TypedTLA.Behavior TypedTLA.Val, r.spec.FairBehavior α ∧
            ∀ i, i ≤ n →
              TypedTLA.evalM r.model.cfg .empty (Model.env (b i).1) r.map = .ok (α i) := by
  obtain ⟨r, hr, -, hs⟩ := h
  exact ⟨r, hr, hs.refines, fun _ _ _ _ hc _ hb n => hs.transfers hc hb n⟩

/-- **Refinement `k` of a spock model with effects holds, with the fairness hypotheses of the
link** (`FxFair`): what `ElabRefinesFxFair.transfers_fair` needs for the liveness part. -/
def ElabRefinesFxFair (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0) :
    Prop :=
  OfElabRefineFx file deps name k fun F A f => A.plain = true ∧ FxRefines F A f ∧ FxFair F

/-- The kernel's verdict. -/
theorem elabRefinesFxFairK {file : File} {deps : List (String × File)} {name : String}
    {k fuel : Nat}
    (h : checkElabRefineFx file deps name k (fun F A f =>
      A.plain && verifyFxRefineK F A f fuel && verifyFxFairK F fuel) = true) :
    ElabRefinesFxFair file deps name k :=
  checkElabRefineFx_sound (fun _ _ _ h => by
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1.1, verifyFxRefineK_sound h.1.2, verifyFxFairK_sound h.2⟩) h

/-- **The link's liveness part, on a file's refinement** (F0019 S4c): under every conforming
handler, every behaviour that serves the model's fairness actions (`FxModel.Served`) maps,
up to stuttering, onto a fair behaviour of the spec. -/
theorem ElabRefinesFxFair.transfers_fair {file : File} {deps : List (String × File)}
    {name : String} {k : Nat} (h : ElabRefinesFxFair file deps name k) :
    ∃ r, elabRefineFx file deps name k = .ok r ∧
      ∀ (τ V : Type) (R : τ → TypedTLA.Val → Prop) (hd : Composed.Handler FxOp τ Unit) (t₀ : τ)
        (v : TypedTLA.Val × τ → V), r.model.Conforms R hd t₀ → FxModel.Sees R v →
        ∀ b : TypedTLA.Behavior (TypedTLA.Val × τ), r.model.Behavior hd t₀ b →
          r.model.Served R hd v b →
          ∃ (α : TypedTLA.Behavior TypedTLA.Val) (g : Nat → Nat), r.spec.FairBehavior α ∧
            TypedTLA.StutterMap g ∧ ∀ n,
              TypedTLA.evalM r.model.cfg .empty (Model.env (b (g n)).1) r.map = .ok (α n) := by
  obtain ⟨r, hr, -, hs, hl⟩ := h
  exact ⟨r, hr, fun _ _ _ _ _ _ hc hv _ hb hS => hs.transfers_fair hl hc hv hb hS⟩

/-- **The temporal properties of a spock model with effects hold**: `elabFx` reads every
property, and `FxProps` of its effect form. -/
def ElabPropsFx (file : File) (name : String) : Prop :=
  ∃ r, elabFxFull file name = .ok r ∧ r.propErrs = [] ∧ FxProps r.model

/-- `ElabPropsFx`, for the compiler. -/
def checkElabPropsFx (file : File) (name : String) : Bool :=
  match elabFxFull file name with
  | .ok r => r.propErrs.isEmpty && verifyFxPropsN r.model
  | .error _ => false

theorem checkElabPropsFx_sound {file : File} {name : String}
    (h : checkElabPropsFx file name = true) : ElabPropsFx file name := by
  unfold checkElabPropsFx at h
  split at h
  · next r hr =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨r, hr, h.1, verifyFxPropsN_sound h.2⟩
  · cases h

/-- **Liveness across handlers, on a file** (F0019 S4c): the properties hold of the
workload's states of every behaviour, under every conforming handler, that serves the
model's fairness actions. -/
theorem ElabPropsFx.transfers {file : File} {name : String} (h : ElabPropsFx file name) :
    ∃ r, elabFxFull file name = .ok r ∧
      ∀ (τ V : Type) (R : τ → TypedTLA.Val → Prop) (hd : Composed.Handler FxOp τ Unit) (t₀ : τ)
        (v : TypedTLA.Val × τ → V), r.model.Conforms R hd t₀ → FxModel.Sees R v →
        ∀ b : TypedTLA.Behavior (TypedTLA.Val × τ), r.model.Behavior hd t₀ b →
          r.model.Served R hd v b → ∀ φ ∈ r.model.props, φ.SatOn r.model b := by
  obtain ⟨r, hr, -, hs⟩ := h
  exact ⟨r, hr, fun _ _ _ _ _ _ hc hv _ hb hS => hs.transfers hc hv hb hS⟩

/-! ## Temporal properties under the model's fairness -/

/-- **A spock model's temporal properties hold** (`Pipeline/Props.lean`): `elabFull` models
each of them, and every fair behaviour satisfies each; the model is safe (`SafeC`, with its
step properties and terminal predicate), has no state or step constraints (which would change
its behaviours), and its fairness is machine closed, so the fair behaviours are not vacuous. -/
def ElabProps (file : File) (deps : List (String × File)) (name : String) : Prop :=
  ∃ r, elabFull file name defaultFuel deps = .ok r ∧ r.propErrs = [] ∧
    r.model.constraints = [] ∧ r.model.stepConstraints = [] ∧
    SafeC r.model ∧ MachineClosed r.model ∧ ∀ p ∈ r.props, p.2.Holds r.model

/-- What `checkElabProps` checks of a model a front end made, on the reachable states `S` from any
search. -/
def propsOn (r : Meaning) (S : List TypedTLA.Val) : Bool :=
  let M := r.model
  let t : VTree := Tree.ofList S
  let L := t.toList
  r.propErrs.isEmpty && M.constraints.isEmpty && M.stepConstraints.isEmpty &&
    checkTreeC M t && coversB M t &&
    (subOn M t || closedB M L (indexIn TypedTLA.Val.cmp (indexTree L) L.length)) &&
    r.props.all fun p => checkPropIn M t (S.length + 1) p.2

theorem propsOn_sound {r : Meaning} {S : List TypedTLA.Val} (h : propsOn r S = true) :
    r.propErrs = [] ∧ r.model.constraints = [] ∧ r.model.stepConstraints = [] ∧
      SafeC r.model ∧ MachineClosed r.model ∧ ∀ p ∈ r.props, p.2.Holds r.model := by
  simp only [propsOn, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨he, hc⟩, hsc⟩, ht⟩, hcov⟩, hcl⟩, hp⟩ := h
  have hmc : MachineClosed r.model := by
    rcases Bool.or_eq_true _ _ ▸ hcl with hs | hcl
    · exact machineClosed_of_subAction (subOn_sound (coversB_sound hcov) hs)
    · exact closedB_sound (coversB_sound hcov) hcl
  exact ⟨he, hc, hsc, checkTreeC_sound _ _ ht, hmc,
    fun p hp' => checkPropIn_sound (coversB_sound hcov) (hp p hp')⟩

/-- `ElabProps`, for the compiler. -/
def checkElabProps (file : File) (deps : List (String × File)) (name : String) : Bool :=
  match elabFull file name defaultFuel deps with
  | .ok r => match searchSorted r.model with
    | .ok S => propsOn r.toMeaning S
    | .error _ => false
  | .error _ => false

theorem checkElabProps_sound {file : File} {deps : List (String × File)} {name : String}
    (h : checkElabProps file deps name = true) : ElabProps file deps name := by
  unfold checkElabProps at h
  split at h
  · next r hr =>
    split at h
    · exact ⟨r, hr, propsOn_sound h⟩
    · cases h
  · cases h

end Pipeline.Surface
