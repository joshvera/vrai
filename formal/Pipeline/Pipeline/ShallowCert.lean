import Pipeline.ProofCert

/-!
# A safety certificate from a shallow model (F0017 M2b, S1)

A deductive proof of `SafeC` for a model `M` without step constraints or step properties
supplies a *shallow model*: a type `St` of states, their encoding `enc` as the values `elab`
lays out, the state constraint `C` as a Boolean function, an invariant `I`, the successors as
a list, and a predicate `Good` that every successor holds, also the ones
the constraint excludes. `ShallowCert M` holds these with the equations that tie them to `M`
and the verification conditions over them; `ShallowCert.safeCertC` is the `SafeCertC`
(`Pipeline/ProofCert.lean`) whose invariant is `∃ x, s = enc x ∧ C x ∧ I x`.

Nothing in the shallow model is trusted: the equations say that `M`'s `next`, constraint and
invariants evaluate to it at `enc x`, and that every initial state is some `enc x` that holds
`C` and `I`. The initial states are not listed: a proof may enumerate them
(`ShallowCert.InitList`) or reason about `init`'s choices symbolically, so that its cost does
not grow with their number. Everything a model's proof writes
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
  succs : St → List St
  noStepCons : M.stepConstraints = []
  noStepProps : M.stepProps = []
  assumes : ∀ φ ∈ M.assumes, M.ev (fun _ => none) φ = .ok (.bool true)
  init_err : (M.evA (fun _ => none) M.init).2 = false
  init_ne : (M.evA (fun _ => none) M.init).1 ≠ []
  stateIn_eq : ∀ x, M.stateIn (enc x) = some (@decide (C x) (decC x))
  next_eq : ∀ x, C x → I x → M.evA (Model.env (enc x)) M.next = ((succs x).map enc, false)
  holds : ∀ x, Good x → M.Holds (enc x)
  quiet : ∀ x, C x → I x → M.Quiet (enc x)
  init_inv : ∀ s ∈ (M.evA (fun _ => none) M.init).1, ∃ x, s = enc x ∧ C x ∧ I x
  good_of : ∀ x, C x → I x → Good x
  step_inv : ∀ x, C x → I x → ∀ y ∈ succs x, I y ∧ Good y

namespace ShallowCert

variable {M : Model} (P : ShallowCert M)

/-- A model that does not check deadlock is quiet everywhere. -/
theorem quiet_of_deadlock (h : M.deadlock = false) (s : Val) : M.Quiet s := fun hd =>
  absurd (h ▸ hd) (by decide)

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
    have admitted (s : Val) (hs : M.Init s) : M.stateIn s = some true := by
      obtain ⟨x, rfl, hC, -⟩ := P.init_inv s hs
      simp [P.stateIn_eq, hC]
    have hs := List.head_mem P.init_ne
    exact ⟨⟨P.assumes, P.init_err, _, hs⟩, ⟨_, hs, admitted _ hs⟩,
      fun s h => by simp [Model.InitOk, admitted s h]⟩
  init := fun s hs => P.init_inv s hs.1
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

/-- The initial states as a list: `init` evaluates to their encodings, and each holds `C` and
`I`. Their proofs evaluate `init` in the kernel, at a cost that grows with the number of
initial states. -/
structure InitList {St : Type} (M : Model) (enc : St → Val) (C I : St → Prop) where
  inits : List St
  init_eq : M.evA (fun _ => none) M.init = (inits.map enc, false)
  inits_ne : inits ≠ []
  init_inv : ∀ x ∈ inits, C x ∧ I x

namespace InitList

variable {St : Type} {M : Model} {enc : St → Val} {C I : St → Prop}

theorem init_err (L : InitList M enc C I) : (M.evA (fun _ => none) M.init).2 = false := by rw [L.init_eq]

theorem init_ne (L : InitList M enc C I) : (M.evA (fun _ => none) M.init).1 ≠ [] := by
  rw [L.init_eq]; simpa using L.inits_ne

theorem init_cover (L : InitList M enc C I) :
    ∀ s ∈ (M.evA (fun _ => none) M.init).1, ∃ x, s = enc x ∧ C x ∧ I x := by
  rw [L.init_eq]; intro s hs
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
  exact ⟨x, rfl, L.init_inv x hx⟩

end InitList

end ShallowCert

end Pipeline

#print axioms Pipeline.ShallowCert.safeC
