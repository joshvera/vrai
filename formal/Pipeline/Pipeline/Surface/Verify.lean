import Pipeline.Verify
import Pipeline.Live
import Pipeline.Replay
import Pipeline.RefineVerify
import Pipeline.Constrained
import Pipeline.IR.Refine
import Pipeline.FindLasso
import Pipeline.Surface.Diff
import Pipeline.FxVerify
import Pipeline.Props
import Pipeline.FxLive

/-!
# Verdicts about a `.spock` file

A verdict about model `name` is a statement about the Typed TLA model a front end (`Frontend`,
`Meaning.lean`) gives it: `elab` over the file's syntax tree (`Frontend.elab`), or the typed
translator over the exporter's source graph (`Tr.Frontend.tr`), whose models are well typed by
construction. The input is in the statement, and the checker runs the front end in the closed
term, so the kernel (or, for `native_decide`, the compiler) computes the model from it: no hand
translation is trusted.

The front end also gives a model its constraints, step properties and terminal predicate (M10).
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



/-- The front end accepts model `name`, and `P` holds of the model it gives. -/
def OfElab (fe : Frontend) (name : String) (P : Model → Prop) : Prop :=
  ∃ r, fe.meaning name = .ok r ∧ P r.model

/-- **A spock model without constraints, step properties or a terminal predicate is safe**:
its elaboration is `Model.plain` and `Safe`. -/
abbrev ElabSafe (fe : Frontend) (name : String) : Prop :=
  OfElab fe name fun M => M.plain = true ∧ Safe M

/-- **A spock model is safe**, under its constraints, with its step properties and its
terminal predicate: `SafeC` of its elaboration. -/
abbrev ElabSafeC (fe : Frontend) (name : String) : Prop := OfElab fe name SafeC

/-- **A spock model without constraints, step properties or a terminal predicate is not
safe**: a violation, an error or a deadlock is reachable. -/
abbrev ElabUnsafe (fe : Frontend) (name : String) : Prop :=
  OfElab fe name fun M => M.plain = true ∧ ¬ Safe M

/-- `P` of the model a front end gives, as `OfElab`. -/
theorem ofElab_model {fe : Frontend} {name : String} {P : Model → Prop} {M : Model}
    (h : (fe.meaning name).map (·.model) = .ok M) (hP : P M) : OfElab fe name P := by
  generalize he : fe.meaning name = e at h
  cases e with
  | error _ => cases h
  | ok r =>
    have hm : r.model = M := Except.ok.inj h
    exact ⟨r, he, hm ▸ hP⟩

/-- `ElabSafe` is `ElabSafeC` of a model that has no constraints. -/
theorem ElabSafe.safeC {fe : Frontend} {name : String} (h : ElabSafe fe name) :
    ElabSafeC fe name :=
  let ⟨M, hM, hp, hs⟩ := h
  ⟨M, hM, (safeC_iff_safe hp).2 hs⟩

/-- The front end accepts model `name`, whose fairness is `weakly_fair(next)` and whose
property `prop` is `eventually(always(p))`, and `Q` holds of the model and `p`. -/
def OfElabStab (fe : Frontend) (name prop : String) (Q : Model → TExpr → Prop) : Prop :=
  ∃ r P, fe.meaning name = .ok r ∧ r.stabs.lookup prop = some P ∧ Q r.model P

/-- **A spock model's property `prop`, an `eventually(always(p))`, holds under its fairness
`weakly_fair(next)`**, and the model is safe. -/
def ElabStab (fe : Frontend) (name prop : String) : Prop :=
  OfElabStab fe name prop fun M P => M.plain = true ∧ Safe M ∧ Stab M P

/-- **A spock model's property `prop`, an `eventually(always(p))`, is violated under its
fairness `weakly_fair(next)`**, a model without constraints, step properties or a terminal
predicate. -/
def ElabNotStab (fe : Frontend) (name prop : String) : Prop :=
  OfElabStab fe name prop fun M P => M.plain = true ∧ ¬ Stab M P

/-- Run a checker on the elaborated model; a rejected file fails. -/
def checkElab (fe : Frontend) (name : String) (check : Model → Bool) : Bool :=
  match fe.meaning name with
  | .ok r => check r.model
  | .error _ => false

theorem checkElab_sound {fe : Frontend} {name : String} {check : Model → Bool} {P : Model → Prop}
    (hs : ∀ M, check M = true → P M) (h : checkElab fe name check = true) :
    OfElab fe name P := by
  unfold checkElab at h
  split at h
  · next r hr => exact ⟨r, hr, hs _ h⟩
  · cases h

/-- Run a `◇□` checker on the elaborated model and its property `prop`; a model that is not
`Model.plain` fails. -/
def checkElabStab (fe : Frontend) (name prop : String) (check : Model → TExpr → Bool) : Bool :=
  match fe.meaning name with
  | .ok r => match r.stabs.lookup prop with
    | some P => r.model.plain && check r.model P
    | none => false
  | .error _ => false

theorem checkElabStab_sound {fe : Frontend} {name prop : String} {check : Model → TExpr → Bool}
    {Q : Model → TExpr → Prop} (hs : ∀ M P, check M P = true → Q M P)
    (h : checkElabStab fe name prop check = true) :
    OfElabStab fe name prop fun M P => M.plain = true ∧ Q M P := by
  unfold checkElabStab at h
  split at h
  · next r hr =>
    split at h
    · next P hP =>
      simp only [Bool.and_eq_true] at h
      exact ⟨r, P, hr, hP, h.1, hs _ _ h.2⟩
    · cases h
  · cases h

/-- `P` holds of what the front end gives for refinement `k` of a spock model: the model, the
spec and the mapping, with the files the model's file uses in `deps`. -/
def OfElabRefine (fe : Frontend) (name : String) (k : Nat)
    (P : Model → Model → TExpr → Prop) : Prop :=
  ∃ r, fe.refined name k = .ok r ∧ P r.model r.spec r.map

/-- **Refinement `k` of a spock model holds**, the model is safe and its fairness is machine
closed: `ClosedRefines` of what the front end gives, a model and a spec without constraints,
step properties or a terminal predicate; and the spec's `next` errs at no image of a
reachable state (`ImagesOk`, so a step that matches one branch while another errs is
rejected). -/
def ElabRefines (fe : Frontend) (name : String) (k : Nat := 0) : Prop :=
  OfElabRefine fe name k fun M A f =>
    M.plain = true ∧ A.plain = true ∧ ClosedRefines M A f ∧ ImagesOk M A f

/-- **Refinement `k` of a spock model holds under its constraints**, the model is safe and
its fairness is machine closed: `ConstrainedRefines` of what the front end gives, the
refinement of the constrained system by a spec without constraints, step properties or a
terminal predicate, and `SimOut`: the steps into the states the constraints exclude are
simulated too, as spock's engine checks them. No checker here concludes it; a proof
certificate does (`Pipeline/ProofCert.lean`, F0017). -/
def ElabRefinesC (fe : Frontend) (name : String) (k : Nat := 0) :
    Prop :=
  OfElabRefine fe name k fun M A f =>
    A.plain = true ∧ ConstrainedRefines M A f ∧ SimOut M A f

/-- The front end accepts model `name`, whose property `prop` is `leads_to(p, q)` and
whose fairness is modelled, and `Q` holds of the model, `p` and `q`. -/
def OfElabLeads (fe : Frontend) (name prop : String) (Q : Model → TExpr → TExpr → Prop) : Prop :=
  ∃ r P R, fe.meaning name = .ok r ∧ r.leads.lookup prop = some (P, R) ∧ Q r.model P R

/-- **A spock model's property `prop`, a `leads_to(p, q)`, holds under its fairness and its
constraints**: `LeadsToFC` of its elaboration, on the fair behaviours of the constrained
system, each fairness condition weak or strong on its own action. -/
def ElabLeadsToFC (fe : Frontend) (name prop : String) : Prop :=
  OfElabLeads fe name prop LeadsToFC

/-- `OfElabLeads` from the two parts of `elabFull`'s answer it reads, which is how a proof
about a given model states that the model is what the front end gives: the kernel evaluates the
left side, and no term for the rest of the answer is needed. -/
theorem OfElabLeads.of_parts {fe : Frontend} {name prop : String}
    {Q : Model → TExpr → TExpr → Prop} {M : Model} {P R : TExpr}
    (h : Except.map (fun r : Meaning => (r.model, r.leads.lookup prop)) (fe.meaning name) =
      .ok (M, some (P, R)))
    (hQ : Q M P R) : OfElabLeads fe name prop Q := by
  generalize he : fe.meaning name = e at h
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
def checkElabRefine (fe : Frontend) (name : String) (k : Nat)
    (check : Model → Model → TExpr → Bool) : Bool :=
  match fe.refined name k with
  | .ok r => check r.model r.spec r.map
  | .error _ => false

theorem checkElabRefine_sound {fe : Frontend} {name : String}
    {k : Nat} {check : Model → Model → TExpr → Bool} {P : Model → Model → TExpr → Prop}
    (hs : ∀ M A f, check M A f = true → P M A f)
    (h : checkElabRefine fe name k check = true) : OfElabRefine fe name k P := by
  unfold checkElabRefine at h
  split at h
  · next r hr => exact ⟨r, hr, hs _ _ _ h⟩
  · cases h

/-- The kernel's refinement verdict. -/
theorem elabRefinesK {fe : Frontend} {name : String} {k fuel : Nat}
    (h : checkElabRefine fe name k (plainly2 (verifyRefineK · · · fuel)) = true) :
    ElabRefines fe name k :=
  checkElabRefine_sound (plainly2_sound fun _ _ _ h => ⟨verifyRefineK_sound h,
    verifyRefineK_imagesOk h⟩) h

/-- The compiler's refinement verdict. -/
theorem elabRefinesN {fe : Frontend} {name : String} {k : Nat}
    (h : checkElabRefine fe name k (plainly2 verifyRefineN) = true) :
    ElabRefines fe name k :=
  checkElabRefine_sound (plainly2_sound fun _ _ _ h => ⟨verifyRefineN_sound h,
    verifyRefineN_imagesOk h⟩) h

/-- The IR route's refinement verdict: the front end's refinement, the lowering, and the check on IR values. -/
theorem elabRefinesIR {fe : Frontend} {name : String}
    {k frame fuel : Nat}
    (h : checkElabRefine fe name k (plainly2 (IR.verifyRefineIR · · · frame fuel)) = true) :
    ElabRefines fe name k :=
  checkElabRefine_sound (plainly2_sound fun _ _ _ h => ⟨IR.verifyRefineIR_sound h,
    IR.verifyRefineIR_imagesOk h⟩) h

/-- Both routes accept: the IR route and the Typed TLA route. -/
def bothRoutes (frame fuel : Nat) (M A : Model) (f : TExpr) : Bool :=
  IR.verifyRefineIR M A f frame fuel && verifyRefineN M A f

/-- **Refinement `k` of a spock model holds, and the two routes agree on it**: on what
`elabRefine` gives, `verifyRefineIR` and `verifyRefineN` answer the same, and `ClosedRefines`
holds, of a model and a spec without constraints, step properties or a terminal predicate. -/
def ElabRefinesAgree (fe : Frontend) (name : String) (k frame fuel : Nat) :
    Prop :=
  OfElabRefine fe name k fun M A f =>
    M.plain = true ∧ A.plain = true ∧
      IR.verifyRefineIR M A f frame fuel = verifyRefineN M A f ∧ ClosedRefines M A f ∧
        ImagesOk M A f

/-- One compiled run of both routes. `ClosedRefines` is proved by the IR route. -/
theorem elabRefinesAgree {fe : Frontend} {name : String}
    {k frame fuel : Nat}
    (h : checkElabRefine fe name k (plainly2 (bothRoutes frame fuel)) = true) :
    ElabRefinesAgree fe name k frame fuel :=
  checkElabRefine_sound (plainly2_sound fun M A f h => by
    simp only [bothRoutes, Bool.and_eq_true] at h
    exact ⟨h.1.trans h.2.symm, IR.verifyRefineIR_sound h.1, IR.verifyRefineIR_imagesOk h.1⟩) h

theorem ElabRefinesAgree.refines {fe : Frontend} {name : String}
    {k frame fuel : Nat} (h : ElabRefinesAgree fe name k frame fuel) :
    ElabRefines fe name k := by
  obtain ⟨r, hr, hM, hA, -, h⟩ := h
  exact ⟨r, hr, hM, hA, h⟩

/-- The kernel's safety verdict. -/
theorem elabSafeK {fe : Frontend} {name : String} {fuel : Nat}
    (h : checkElab fe name (plainly (verifyK · fuel)) = true) : ElabSafe fe name :=
  checkElab_sound (plainly_sound fun _ => verifyK_sound) h

/-- The compiler's safety verdict. -/
theorem elabSafeN {fe : Frontend} {name : String}
    (h : checkElab fe name (plainly verifyN) = true) : ElabSafe fe name :=
  checkElab_sound (plainly_sound fun _ => verifyN_sound) h

/-- The kernel's safety verdict under the model's constraints. -/
theorem elabSafeCK {fe : Frontend} {name : String} {fuel : Nat}
    (h : checkElab fe name (verifyCK · fuel) = true) : ElabSafeC fe name :=
  checkElab_sound (fun _ => verifyCK_sound) h

/-- The compiler's safety verdict under the model's constraints. -/
theorem elabSafeCN {fe : Frontend} {name : String}
    (h : checkElab fe name verifyCN = true) : ElabSafeC fe name :=
  checkElab_sound (fun _ => verifyCN_sound) h

/-- **A spock model without `init` and `next` passes**: it has no states and its assumptions
hold. -/
abbrev ElabAssumed (fe : Frontend) (name : String) : Prop := OfElab fe name Assumed

theorem elabAssumed {fe : Frontend} {name : String}
    (h : checkElab fe name verifyAssumed = true) : ElabAssumed fe name :=
  checkElab_sound (fun _ => verifyAssumed_sound) h

/-- The kernel's refutation under the model's constraints: a run of the model to a state
where a check of `SafeC` fails. -/
theorem elabUnsafeCK {fe : Frontend} {name : String} {fuel : Nat}
    (h : checkElab fe name (refuteCB · fuel) = true) : OfElab fe name (¬ SafeC ·) :=
  checkElab_sound (fun _ => refuteCB_sound) h

/-- The kernel's refutation: a violation, an error or a deadlock is reachable. -/
theorem elabUnsafeK {fe : Frontend} {name : String} {fuel : Nat}
    (h : checkElab fe name (plainly (refuteB · fuel)) = true) : ElabUnsafe fe name :=
  checkElab_sound (plainly_sound fun _ => refuteB_sound) h

/-- The kernel's `◇□` verdict. -/
theorem elabStabK {fe : Frontend} {name prop : String} {fuel : Nat}
    (h : checkElabStab fe name prop (verifyStabK · · fuel) = true) : ElabStab fe name prop :=
  checkElabStab_sound (fun _ _ => verifyStabK_sound) h

/-- The compiler's `◇□` verdict. -/
theorem elabStabN {fe : Frontend} {name prop : String}
    (h : checkElabStab fe name prop verifyStabN = true) : ElabStab fe name prop :=
  checkElabStab_sound (fun _ _ => verifyStabN_sound) h

/-- The IR route's `◇□` verdict. -/
theorem elabStabIR {fe : Frontend} {name prop : String} {frame fuel : Nat}
    (h : checkElabStab fe name prop (IR.verifyStabIR · · frame fuel) = true) :
    ElabStab fe name prop :=
  checkElabStab_sound (fun _ _ => IR.verifyStabIR_sound) h

/-- The kernel's refutation of a `◇□` property: a fair lasso on which it fails for ever. -/
theorem elabNotStabK {fe : Frontend} {name prop : String} {fuel : Nat}
    (h : checkElabStab fe name prop (refuteStabK · · fuel) = true) :
    ElabNotStab fe name prop :=
  checkElabStab_sound (fun _ _ => refuteStabK_sound) h

/-- The compiler's refutation of a `◇□` property. -/
theorem elabNotStabN {fe : Frontend} {name prop : String}
    (h : checkElabStab fe name prop refuteStabN = true) : ElabNotStab fe name prop :=
  checkElabStab_sound (fun _ _ => refuteStabN_sound) h

/-- **Refinement `k` of a spock model is violated**: `¬ Refines` of what the front end gives, a
model and a spec without constraints, step properties or a terminal predicate. -/
def ElabNotRefines (fe : Frontend) (name : String) (k : Nat := 0) :
    Prop :=
  OfElabRefine fe name k fun M A f => M.plain = true ∧ A.plain = true ∧ ¬ Refines M A f

/-- The kernel's refutation of a refinement: a fair lasso whose image is no fair behaviour of
the spec. -/
theorem elabNotRefinesK {fe : Frontend} {name : String}
    {k fuel : Nat}
    (h : checkElabRefine fe name k (plainly2 (refuteRefineK · · · fuel)) = true) :
    ElabNotRefines fe name k :=
  checkElabRefine_sound (plainly2_sound fun _ _ _ => refuteRefineK_sound) h

/-- The compiler's refutation of a refinement. -/
theorem elabNotRefinesN {fe : Frontend} {name : String} {k : Nat}
    (h : checkElabRefine fe name k (plainly2 refuteRefineN) = true) :
    ElabNotRefines fe name k :=
  checkElabRefine_sound (plainly2_sound fun _ _ _ => refuteRefineN_sound) h

/-! ## Models with effects -/

/-- The front end gives model `name`'s effect form, and `P` holds of it. -/
def OfElabFx (fe : Frontend) (name : String) (P : FxModel → Prop) : Prop :=
  ∃ r, fe.fxMeaning name = .ok r ∧ P r.model

/-- **A spock model with effects is safe**: `FxSafe` of its effect form. The verdict about
the handler-substituted model is `Safe F.subst`; `ElabSafeFx.transfers` says what it gives
for another handler. -/
abbrev ElabSafeFx (fe : Frontend) (name : String) : Prop := OfElabFx fe name FxSafe

/-- Run a checker on the effect form; a rejected file fails. -/
def checkElabFx (fe : Frontend) (name : String) (check : FxModel → Bool) : Bool :=
  match fe.fxMeaning name with
  | .ok r => check r.model
  | .error _ => false

theorem checkElabFx_sound {fe : Frontend} {name : String} {check : FxModel → Bool}
    {P : FxModel → Prop} (hs : ∀ F, check F = true → P F)
    (h : checkElabFx fe name check = true) : OfElabFx fe name P := by
  unfold checkElabFx at h
  split at h
  · next r hr => exact ⟨r, hr, hs _ h⟩
  · cases h

/-- The kernel's safety verdict about a model with effects. -/
theorem elabSafeFxK {fe : Frontend} {name : String} {fuel : Nat}
    (h : checkElabFx fe name (verifyFxK · fuel) = true) : ElabSafeFx fe name :=
  checkElabFx_sound (fun _ => verifyFxK_sound) h

/-- The compiler's. -/
theorem elabSafeFxN {fe : Frontend} {name : String}
    (h : checkElabFx fe name verifyFxN = true) : ElabSafeFx fe name :=
  checkElabFx_sound (fun _ => verifyFxN_sound) h

/-- **The link, on a file**: a safe model with effects keeps every invariant of its workload
under every handler that conforms to the model's, over any state type. -/
theorem ElabSafeFx.transfers {fe : Frontend} {name : String} (h : ElabSafeFx fe name) :
    ∃ r, fe.fxMeaning name = .ok r ∧ Safe r.model.subst ∧
      ∀ (τ : Type) (R : τ → TypedTLA.Val → Prop) (hd : Composed.Handler FxOp τ Unit) (t₀ : τ),
        r.model.Conforms R hd t₀ → ∀ b : TypedTLA.Behavior (TypedTLA.Val × τ),
          r.model.Behavior hd t₀ b → ∀ k, ∀ φ ∈ r.model.invs,
            TypedTLA.evalM r.model.cfg .empty (Model.env (b k).1) φ = .ok (.bool true) := by
  obtain ⟨r, hr, hs⟩ := h
  exact ⟨r, hr, hs.safe, fun _ _ _ _ hc _ hb => hs.transfers hc hb⟩

/-- `P` holds of what the front end gives for refinement `k` of a model with effects. -/
def OfElabRefineFx (fe : Frontend) (name : String) (k : Nat)
    (P : FxModel → Model → TExpr → Prop) : Prop :=
  ∃ r, fe.fxRefined name k = .ok r ∧ P r.model r.spec r.map

/-- **Refinement `k` of a spock model with effects holds**: `FxRefines` of its effect form, to a
spec without constraints, step properties or a terminal predicate. -/
def ElabRefinesFx (fe : Frontend) (name : String) (k : Nat := 0) :
    Prop :=
  OfElabRefineFx fe name k fun F A f => A.plain = true ∧ FxRefines F A f

def checkElabRefineFx (fe : Frontend) (name : String) (k : Nat)
    (check : FxModel → Model → TExpr → Bool) : Bool :=
  match fe.fxRefined name k with
  | .ok r => check r.model r.spec r.map
  | .error _ => false

theorem checkElabRefineFx_sound {fe : Frontend} {name : String}
    {k : Nat} {check : FxModel → Model → TExpr → Bool} {P : FxModel → Model → TExpr → Prop}
    (hs : ∀ F A f, check F A f = true → P F A f)
    (h : checkElabRefineFx fe name k check = true) : OfElabRefineFx fe name k P := by
  unfold checkElabRefineFx at h
  split at h
  · next r hr => exact ⟨r, hr, hs _ _ _ h⟩
  · cases h

theorem elabRefinesFxK {fe : Frontend} {name : String} {k fuel : Nat}
    (h : checkElabRefineFx fe name k (fun F A f => A.plain && verifyFxRefineK F A f fuel) =
      true) : ElabRefinesFx fe name k :=
  checkElabRefineFx_sound (fun _ _ _ h => by
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1, verifyFxRefineK_sound h.2⟩) h

theorem elabRefinesFxN {fe : Frontend} {name : String} {k : Nat}
    (h : checkElabRefineFx fe name k (fun F A f => A.plain && verifyFxRefineN F A f) = true) :
    ElabRefinesFx fe name k :=
  checkElabRefineFx_sound (fun _ _ _ h => by
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1, verifyFxRefineN_sound h.2⟩) h

/-- **The link, on a file's refinement**: under every conforming handler, every finite
prefix of a behaviour maps to a prefix of a fair behaviour of the spec. -/
theorem ElabRefinesFx.transfers {fe : Frontend} {name : String}
    {k : Nat} (h : ElabRefinesFx fe name k) :
    ∃ r, fe.fxRefined name k = .ok r ∧ ClosedRefines r.model.subst r.spec (fxMap r.map) ∧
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
def ElabRefinesFxFair (fe : Frontend) (name : String) (k : Nat := 0) :
    Prop :=
  OfElabRefineFx fe name k fun F A f => A.plain = true ∧ FxRefines F A f ∧ FxFair F

/-- The kernel's verdict. -/
theorem elabRefinesFxFairK {fe : Frontend} {name : String}
    {k fuel : Nat}
    (h : checkElabRefineFx fe name k (fun F A f =>
      A.plain && verifyFxRefineK F A f fuel && verifyFxFairK F fuel) = true) :
    ElabRefinesFxFair fe name k :=
  checkElabRefineFx_sound (fun _ _ _ h => by
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1.1, verifyFxRefineK_sound h.1.2, verifyFxFairK_sound h.2⟩) h

/-- **The link's liveness part, on a file's refinement** (F0019 S4c): under every conforming
handler, every behaviour that serves the model's fairness actions (`FxModel.Served`) maps,
up to stuttering, onto a fair behaviour of the spec. -/
theorem ElabRefinesFxFair.transfers_fair {fe : Frontend}
    {name : String} {k : Nat} (h : ElabRefinesFxFair fe name k) :
    ∃ r, fe.fxRefined name k = .ok r ∧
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
def ElabPropsFx (fe : Frontend) (name : String) : Prop :=
  ∃ r, fe.fxMeaning name = .ok r ∧ r.propErrs = [] ∧ FxProps r.model

/-- `ElabPropsFx`, for the compiler. -/
def checkElabPropsFx (fe : Frontend) (name : String) : Bool :=
  match fe.fxMeaning name with
  | .ok r => r.propErrs.isEmpty && verifyFxPropsN r.model
  | .error _ => false

theorem checkElabPropsFx_sound {fe : Frontend} {name : String}
    (h : checkElabPropsFx fe name = true) : ElabPropsFx fe name := by
  unfold checkElabPropsFx at h
  split at h
  · next r hr =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨r, hr, h.1, verifyFxPropsN_sound h.2⟩
  · cases h

/-- **Liveness across handlers, on a file** (F0019 S4c): the properties hold of the
workload's states of every behaviour, under every conforming handler, that serves the
model's fairness actions. -/
theorem ElabPropsFx.transfers {fe : Frontend} {name : String} (h : ElabPropsFx fe name) :
    ∃ r, fe.fxMeaning name = .ok r ∧
      ∀ (τ V : Type) (R : τ → TypedTLA.Val → Prop) (hd : Composed.Handler FxOp τ Unit) (t₀ : τ)
        (v : TypedTLA.Val × τ → V), r.model.Conforms R hd t₀ → FxModel.Sees R v →
        ∀ b : TypedTLA.Behavior (TypedTLA.Val × τ), r.model.Behavior hd t₀ b →
          r.model.Served R hd v b → ∀ φ ∈ r.model.props, φ.SatOn r.model b := by
  obtain ⟨r, hr, -, hs⟩ := h
  exact ⟨r, hr, fun _ _ _ _ _ _ hc hv _ hb hS => hs.transfers hc hv hb hS⟩

/-! ## Temporal properties under the model's fairness -/

/-- **All requested temporal properties hold** on every fair behaviour. The front end
reports no untranslated property or ignored fairness. The model is safe (`SafeC`), has
no state or step constraints, and its fairness is machine closed. -/
def ElabProps (fe : Frontend) (name : String) : Prop :=
  ∃ r, fe.meaning name = .ok r ∧ r.propErrs = [] ∧ "properties" ∉ r.ignored ∧
    "fairness" ∉ r.ignored ∧ r.model.constraints = [] ∧ r.model.stepConstraints = [] ∧
    SafeC r.model ∧ MachineClosed r.model ∧ ∀ p ∈ r.props, p.2.Holds r.model

/-- Shared prerequisites for reporting even one property. Only the aggregate also
requires local safety and all sibling properties. A failed closure check does not
refute machine closure. -/
def propsBlocker (r : Meaning) (t : VTree) : Option String :=
  let M := r.model
  let L := t.toList
  if r.ignored.contains "fairness" then some "fairness not modelled"
  else if !M.constraints.isEmpty || !M.stepConstraints.isEmpty then some "constraints not supported"
  else if !checkGlobalC M t then some "initial conditions not shown"
  else if !coversB M t then some "reachable states not covered"
  else if subOn M t || closedB M L (indexIn TypedTLA.Val.cmp (indexTree L) L.length) then none
  else some "machine closure not shown"

/-- Check all properties of the accepted model on the states from any search. -/
def propsOn (r : Meaning) (S : List TypedTLA.Val) : Bool :=
  let t : VTree := Tree.ofList S
  r.propErrs.isEmpty && !r.ignored.contains "properties" && (propsBlocker r t).isNone &&
    t.all (checkAtC r.model t) && r.props.all fun p => checkPropIn r.model t (S.length + 1) p.2

theorem propsOn_sound {r : Meaning} {S : List TypedTLA.Val} (h : propsOn r S = true) :
    r.propErrs = [] ∧ "properties" ∉ r.ignored ∧ "fairness" ∉ r.ignored ∧
      r.model.constraints = [] ∧ r.model.stepConstraints = [] ∧
      SafeC r.model ∧ MachineClosed r.model ∧ ∀ p ∈ r.props, p.2.Holds r.model := by
  simp only [propsOn, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
    Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨he, hprops⟩, hb⟩, hlocal⟩, hp⟩ := h
  have guard_none {p : Prop} [Decidable p] {msg : String} {rest : Option String} :
      (if p then some msg else rest) = none ↔ ¬p ∧ rest = none := by
    by_cases h : p <;> simp [h]
  simp [propsBlocker, guard_none] at hb hprops
  obtain ⟨hf, ⟨hc, hsc⟩, hglobal, hcov, hcl⟩ := hb
  have hmc : MachineClosed r.model := by
    cases hs : subOn r.model (Tree.ofList S) with
    | true => exact machineClosed_of_subAction (subOn_sound (coversB_sound hcov) hs)
    | false => exact closedB_sound (coversB_sound hcov) (hcl hs)
  have ht : checkTreeC r.model (Tree.ofList S) = true := by simp [checkTreeC, hglobal, hlocal]
  exact ⟨he, hprops, hf, hc, hsc, checkTreeC_sound _ _ ht, hmc,
    fun p hp' => checkPropIn_sound (coversB_sound hcov) (hp p hp')⟩

/-- `ElabProps`, for the compiler. -/
def checkElabProps (fe : Frontend) (name : String) : Bool :=
  match fe.meaning name with
  | .ok r => match searchSorted r.model with
    | .ok S => propsOn r S
    | .error _ => false
  | .error _ => false

theorem checkElabProps_sound {fe : Frontend} {name : String}
    (h : checkElabProps fe name = true) : ElabProps fe name := by
  unfold checkElabProps at h
  split at h
  · next r hr =>
    split at h
    · exact ⟨r, hr, propsOn_sound h⟩
    · cases h
  · cases h

end Pipeline.Surface
