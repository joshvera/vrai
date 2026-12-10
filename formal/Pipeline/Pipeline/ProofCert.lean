import Pipeline.Constrained

/-!
# Proof certificates that conclude `SafeC` and `ConstrainedRefines`

What a deductive proof of a model with constraints supplies, as structures, and the theorems
that turn them into the Pipeline's verdicts (F0017). Nothing is enumerated: the invariant is a
predicate of a state, and each field is an obligation over all states that hold it.

* `SafeCertC M`: an inductive invariant of the constrained system (`InitC`, `NextC`) at whose
  states `LocalC` holds. `SafeCertC.safeC : SafeC M`.
* `RefCertC M A f`: with it, a mapping `F` that agrees with the expression `f` on the
  invariant and simulates: initial states of the model map to initial states of `A`, and a
  step of the model to a step of `A` or to no change.
* `LiveCertC M A f`: with it, for each fairness condition of `A` an `ExitRep`
  (`Pipeline/Fair.lean`) of the constrained system for the behaviours that would violate it,
  and the sub-action condition on the invariant. `LiveCertC.constrainedRefines :
  ConstrainedRefines M A f`.

`SafeCertC.leadsToFC` gives `LeadsToFC` from a region and an `ExitRep`, and `RefCertC.simOut`
gives `SimOut`, the simulation of the steps into excluded states.

The liveness half is `refines_rep` and machine closure is `fair_extends`, both at `M.InitC`,
`M.NextC` and `M.FairnessC`. Fairness is that of the constrained system (`Fair.onC`,
`Pipeline/Constrained.lean`). Nothing here produces a certificate.
-/

namespace Pipeline

open TypedTLA

/-- An inductive invariant of the constrained system that gives `SafeC`. -/
structure SafeCertC (M : Model) where
  /-- The invariant. It includes the state constraints. -/
  Inv : Val → Prop
  global : M.GlobalC
  init : ∀ s, M.InitC s → Inv s
  step : ∀ s s', Inv s → M.NextC s s' → Inv s'
  /-- What `SafeC` asks at a state, also of the successors the constraints exclude. -/
  local_ : ∀ s, Inv s → M.LocalC s

namespace SafeCertC

variable {M : Model}

/-- The invariant holds of every state of the model. -/
theorem reach (P : SafeCertC M) {s : Val} (h : Reachable M.InitC M.NextC s) : P.Inv s := by
  induction h with
  | init h => exact P.init _ h
  | step _ h ih =>
    rcases h with h | h
    · exact P.step _ _ ih h
    · rw [h]; exact ih

/-- The invariant holds along every behaviour of the constrained system. -/
theorem along (P : SafeCertC M) {σ : Behavior Val} (h0 : M.InitC (σ 0))
    (hN : NextOrStutter M.NextC σ) : ∀ k, P.Inv (σ k) := by
  intro k
  induction k with
  | zero => exact P.init _ h0
  | succ k ih =>
    rcases hN k with h | h
    · exact P.step _ _ ih h
    · rw [h]; exact ih

/-- **Soundness of the safety certificate.** -/
theorem safeC (P : SafeCertC M) : SafeC M :=
  ⟨P.global, fun _ h => P.local_ _ (P.reach h)⟩

/-- **Soundness of the leads-to certificate.** A region `Reg` that `P` enters and that the
steps of the model do not leave before `Q`, and an `ExitRep` (`Pipeline/Fair.lean`) of the
constrained system for the behaviours that stay in the region without `Q`: a rank and, for
each of its classes, a fairness condition of the model. -/
theorem leadsToFC (C : SafeCertC M) {P Q : Expr} (Reg : Val → Prop)
    (enter : ∀ s, C.Inv s → M.ev (Model.env s) P = .ok (.bool true) → Reg s)
    (stay : ∀ s s', C.Inv s → Reg s → M.ev (Model.env s) Q ≠ .ok (.bool true) → M.NextC s s' →
      Reg s')
    (E : ExitRep M.NextC M.FairnessC
      (fun s => Reg s ∧ M.ev (Model.env s) Q ≠ .ok (.bool true)) (fun _ => True)
      (fun _ _ => True) (fun s x => x = s) C.Inv) : LeadsToFC M P Q := by
  intro σ hσ k hP
  apply Classical.byContradiction
  intro hnot
  have hQ : ∀ m, k ≤ m → M.ev (Model.env (σ m)) Q ≠ .ok (.bool true) :=
    fun m hm h => hnot ⟨m, hm, h⟩
  have hInv := C.along hσ.1 hσ.2.1
  have hReg : ∀ j, Reg (σ (k + j)) := by
    intro j
    induction j with
    | zero => exact enter _ (hInv k) hP
    | succ j ih =>
      rcases hσ.2.1 (k + j) with h | h
      · exact stay _ _ (hInv _) ih (hQ _ (by omega)) h
      · rw [show k + (j + 1) = k + j + 1 from rfl, h]; exact ih
  refine fair_exit E σ hσ.2.1 hσ.2.2 k (σ k) ⟨rfl, hInv k⟩ (fun m hm => ?_)
    (fun j => ⟨j, Nat.le_refl _, trivial⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨⟨hReg j, hQ _ hm⟩, fun _ => trivial⟩

end SafeCertC

/-- A safety certificate and a simulation of the spec `A` through the mapping `f`. -/
structure RefCertC (M A : Model) (f : Expr) extends SafeCertC M where
  /-- The mapping, as a function. -/
  F : Val → Val
  mapOk : ∀ s, Inv s → M.ev (Model.env s) f = .ok (F s)
  absInit : ∀ s, M.InitC s → A.Init (F s)
  sim : ∀ s s', Inv s → M.NextC s s' → A.Next (F s) (F s') ∨ F s' = F s

/-- **The simulation of the steps the constraints exclude**: where the mapping evaluates at
every successor and every step `next` gives from a state of the invariant simulates,
`SimOut` holds. -/
theorem RefCertC.simOut {M A : Model} {f : Expr} (P : RefCertC M A f)
    (mapOut : ∀ s s', P.Inv s → M.Next s s' → M.ev (Model.env s') f = .ok (P.F s'))
    (out : ∀ s s', P.Inv s → M.Next s s' → A.Next (P.F s) (P.F s') ∨ P.F s' = P.F s) :
    SimOut M A f := fun s hs s' hN =>
  have hI := P.toSafeCertC.reach hs
  ⟨P.F s, P.F s', P.mapOk s hI, mapOut s s' hI hN, out s s' hI hN⟩

/-- A simulation, an exit for each fairness condition of the spec, and the sub-action
condition of the constrained system on the invariant. -/
structure LiveCertC (M A : Model) (f : Expr) extends RefCertC M A f where
  exit : ∀ b ∈ A.Fairness, Nonempty
    (ExitRep M.NextC M.FairnessC (ObU b F) (ObRec b F) (ObEdge b F) (fun s x => x = s) Inv)
  sub : Pipeline.SubAction M.NextC M.FairnessC Inv

namespace LiveCertC

variable {M A : Model} {f : Expr}

/-- The liveness half: `refines_rep` with the invariant as the representation. -/
theorem refinesC (P : LiveCertC M A f) : RefinesC M A f := by
  intro σ hσ
  refine ⟨fun k => P.F (σ k), fun k => P.mapOk _ (P.toSafeCertC.along hσ.1 hσ.2.1 k), ?_⟩
  exact refines_rep (R := fun s x => x = s) (T := P.Inv)
    (fun s hs => ⟨P.absInit s hs, s, rfl, P.init s hs⟩)
    (fun s x s' hx hT hN => by
      subst hx
      exact ⟨P.sim _ _ hT hN, s', rfl, P.step _ _ hT hN⟩)
    P.exit σ hσ

theorem machineClosedC (P : LiveCertC M A f) : MachineClosedC M :=
  machineClosedC_of_subActionC fun s hs => P.sub s (P.toSafeCertC.reach hs)

/-- **Soundness of the liveness certificate.** -/
theorem constrainedRefines (P : LiveCertC M A f) : ConstrainedRefines M A f :=
  ⟨P.toSafeCertC.safeC, P.machineClosedC, P.refinesC⟩

end LiveCertC

end Pipeline

#print axioms Pipeline.SafeCertC.safeC
#print axioms Pipeline.LiveCertC.constrainedRefines
#print axioms Pipeline.SafeCertC.leadsToFC
#print axioms Pipeline.RefCertC.simOut
