import Pipeline.ProofCert

/-!
# A safety certificate from a shallow model (F0017 M2b, S1)

A deductive proof of `SafeC` for a model `M` without step constraints or step properties
supplies a *shallow model*: a type `St` of states, their encoding `enc` as the values `elab`
lays out, the state constraint `C` as a Boolean function, an invariant `I`, the initial states
and the successors as lists, and a predicate `Good` that every successor holds, also the ones
the constraint excludes. `ShallowCert M` holds these with the equations that tie them to `M`
and the verification conditions over them; `ShallowCert.safeCertC` is the `SafeCertC`
(`Pipeline/ProofCert.lean`) whose invariant is `∃ x, s = enc x ∧ C x ∧ I x`.

Nothing in the shallow model is trusted: the equations say that `M`'s `init`, `next`,
constraint and invariants evaluate to it at `enc x`. Everything a model's proof writes
besides the equations and the VCs is here once.
-/

namespace Pipeline

open TypedTLA

/-- A shallow model of `M` with its equations and verification conditions. -/
structure ShallowCert (M : Model) where
  St : Type
  enc : St → Val
  /-- The state constraints. -/
  C : St → Prop
  decC : DecidablePred C
  /-- The inductive invariant without the constraint. -/
  I : St → Prop
  /-- What every successor of a state of the model holds, also one the constraint excludes:
  enough for the invariants to evaluate to `true`. -/
  Good : St → Prop
  inits : List St
  succs : St → List St
  noStepCons : M.stepConstraints = []
  noStepProps : M.stepProps = []
  assumes : ∀ φ ∈ M.assumes, M.ev (fun _ => none) φ = .ok (.bool true)
  init_eq : M.evA (fun _ => none) M.init = (inits.map enc, false)
  inits_ne : inits ≠ []
  stateIn_eq : ∀ x, M.stateIn (enc x) = some (@decide (C x) (decC x))
  next_eq : ∀ x, C x → I x → M.evA (Model.env (enc x)) M.next = ((succs x).map enc, false)
  holds : ∀ x, Good x → M.Holds (enc x)
  quiet : ∀ x, C x → I x → M.Quiet (enc x)
  init_inv : ∀ x ∈ inits, C x ∧ I x
  good_of : ∀ x, C x → I x → Good x
  step_inv : ∀ x, C x → I x → ∀ y ∈ succs x, I y ∧ Good y

namespace ShallowCert

variable {M : Model} (P : ShallowCert M)

/-- A model that does not check deadlock is quiet everywhere. -/
theorem quiet_of_deadlock (h : M.deadlock = false) (s : Val) : M.Quiet s := fun hd =>
  absurd (h ▸ hd) (by decide)

theorem init_enc {s : Val} (h : M.Init s) : ∃ x ∈ P.inits, s = P.enc x := by
  rw [Model.Init, P.init_eq] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨x, hx, rfl⟩

theorem next_enc {x : P.St} (hC : P.C x) (hI : P.I x) {s' : Val}
    (h : M.Next (P.enc x) s') : ∃ y ∈ P.succs x, s' = P.enc y := by
  have h : s' ∈ (M.evA (Model.env (P.enc x)) M.next).1 := h
  rw [P.next_eq x hC hI] at h
  exact (List.mem_map.1 h).imp fun y hy => ⟨hy.1, hy.2.symm⟩

attribute [instance] ShallowCert.decC

theorem inModel_enc (s : Val) (y : P.St) : M.inModel s (P.enc y) = some (decide (P.C y)) := by
  simp only [Model.inModel, P.stateIn_eq]
  by_cases h : P.C y
  · simp [h, Model.stepIn, Model.allOf, P.noStepCons]
  · simp [h]

/-- The invariant of the certificate: an encoded state that holds the constraint and `I`. -/
def Inv (s : Val) : Prop := ∃ x, s = P.enc x ∧ P.C x ∧ P.I x

/-- **The safety certificate of a shallow model.** -/
def safeCertC : SafeCertC M where
  Inv := P.Inv
  global := by
    refine ⟨⟨P.assumes, by rw [P.init_eq], ?_⟩, fun s hs => ?_⟩
    · refine ⟨P.enc (P.inits.head P.inits_ne), ?_⟩
      rw [Model.Init, P.init_eq]
      exact List.mem_map_of_mem (List.head_mem _)
    · obtain ⟨x, hx, rfl⟩ := P.init_enc hs
      simp [Model.InitOk, P.stateIn_eq, (P.init_inv x hx).1]
  init := fun s hs => by
    obtain ⟨x, hx, rfl⟩ := P.init_enc hs.1
    exact ⟨x, rfl, P.init_inv x hx⟩
  step := fun s s' hs hN => by
    obtain ⟨x, rfl, hC, hI⟩ := hs
    obtain ⟨y, hy, rfl⟩ := P.next_enc hC hI hN.1
    have hM := hN.2
    rw [P.inModel_enc] at hM
    exact ⟨y, rfl, by simpa using hM, (P.step_inv x hC hI y hy).1⟩
  local_ := fun s hs => by
    obtain ⟨x, rfl, hC, hI⟩ := hs
    refine ⟨congrArg Prod.snd (P.next_eq x hC hI), P.holds x (P.good_of x hC hI),
      P.quiet x hC hI, fun s' hN => ?_⟩
    obtain ⟨y, hy, rfl⟩ := P.next_enc hC hI hN
    refine ⟨by rw [P.inModel_enc]; simp, fun _ => P.holds y (P.step_inv x hC hI y hy).2,
      fun _ φ hφ => ?_⟩
    rw [P.noStepProps] at hφ
    exact absurd hφ List.not_mem_nil

theorem safeC (P : ShallowCert M) : SafeC M := SafeCertC.safeC (safeCertC P)

end ShallowCert

end Pipeline

#print axioms Pipeline.ShallowCert.safeC
