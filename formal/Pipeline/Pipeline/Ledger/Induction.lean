import Pipeline.ProofCert

/-!
# Experimental F0017 / F0023. Two readings of an inductive list

Explicit search checks the union of ordinary and inductive predicates.
Deductive proof instead needs a strengthening closed under constrained steps,
including from unreachable states. Neither result substitutes for the other.
-/

namespace Pipeline.Ledger.Obligations
open TypedTLA

def AllTrue (M : Model) (xs : List Expr) (s : Val) : Prop :=
  ∀ e ∈ xs, M.ev (Model.env s) e = .ok (.bool true)

/-- At the level of truth, repetition has no effect. This is not a claim
about first error names, evaluation counts or duplicate suppression by FnId. -/
def explicit (M : Model) (xs : List Expr) : Model :=
  { M with invs := M.invs ++ xs }

theorem explicit_holds (M : Model) (xs : List Expr) (s : Val) :
    (explicit M xs).Holds s ↔ M.Holds s ∧ AllTrue M xs s := by
  simp only [Model.Holds, AllTrue, explicit, List.mem_append, or_imp, forall_and]
  exact Iff.rfl

/-- Include the boundary states: the engine checks before pruning. -/
def Checked (M : Model) (xs : List Expr) : Prop :=
  (∀ s, M.Init s → M.stateIn s = some false → AllTrue M xs s) ∧
  ∀ s, Reachable M.InitC M.NextC s → AllTrue M xs s ∧
    ∀ t, M.Next s t → M.inModel s t = some false → AllTrue M xs t

private theorem unchanged (M : Model) (xs : List Expr) (ρ : ValEnv) (es : List Expr) :
    (explicit M xs).allOf ρ es = M.allOf ρ es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [Model.allOf, ih]
    rfl

theorem explicit_iff (M : Model) (xs : List Expr) :
    SafeC (explicit M xs) ↔ SafeC M ∧ Checked M xs := by
  have hi : (explicit M xs).InitC = M.InitC := by
    funext s
    simp only [Model.InitC, Model.stateIn, unchanged]
    rfl
  have hn : (explicit M xs).NextC = M.NextC := by
    funext s t
    simp only [Model.NextC, Model.inModel, Model.stepIn, Model.stateIn, unchanged]
    rfl
  simp only [SafeC, Model.GlobalC, hi, hn, Model.InitOk, Model.LocalC,
    Model.StepOk, Model.inModel, Model.stepIn, Model.stateIn, unchanged]
  constructor
  · rintro ⟨⟨g, i, b⟩, l⟩
    refine ⟨⟨⟨g, i, fun s h => ⟨(b s h).1, fun e =>
      ((explicit_holds M xs s).mp ((b s h).2 e)).1⟩⟩, ?_⟩,
      fun s h e => ((explicit_holds M xs s).mp ((b s h).2 e)).2, ?_⟩
    · intro s hs
      obtain ⟨ok, inv, q, step⟩ := l s hs
      exact ⟨ok, ((explicit_holds M xs s).mp inv).1, q, fun t ht =>
        ⟨(step t ht).1, fun e => ((explicit_holds M xs t).mp ((step t ht).2.1 e)).1,
          (step t ht).2.2⟩⟩
    · intro s hs
      exact ⟨((explicit_holds M xs s).mp (l s hs).2.1).2, fun t ht e =>
        ((explicit_holds M xs t).mp (((l s hs).2.2.2 t ht).2.1 e)).2⟩
  · rintro ⟨⟨⟨g, i, b⟩, l⟩, bi, bl⟩
    refine ⟨⟨g, i, fun s h => ⟨(b s h).1, fun e =>
      (explicit_holds M xs s).mpr ⟨(b s h).2 e, bi s h e⟩⟩⟩, ?_⟩
    intro s hs
    obtain ⟨ok, inv, q, step⟩ := l s hs
    exact ⟨ok, (explicit_holds M xs s).mpr ⟨inv, (bl s hs).1⟩, q, fun t ht =>
      ⟨(step t ht).1, fun e => (explicit_holds M xs t).mpr
        ⟨(step t ht).2.1 e, (bl s hs).2 t ht e⟩, (step t ht).2.2⟩⟩

def Inside (M : Model) (xs : List Expr) (s : Val) : Prop :=
  M.stateIn s = some true ∧ AllTrue M xs s

/-- Fix the predicate, rather than allowing an arbitrary safety certificate
to stand in for the list that the source actually requests. -/
structure Induction (M : Model) (xs : List Expr) : Prop where
  init : ∀ s, M.InitC s → AllTrue M xs s
  step : ∀ s t, Inside M xs s → M.NextC s t → AllTrue M xs t
  impliesInv : ∀ s, Inside M xs s → M.Holds s

theorem Induction.closed {M : Model} {xs : List Expr} (h : Induction M xs)
    (s t : Val) (hs : Inside M xs s) (hn : M.NextC s t) : Inside M xs t := by
  refine ⟨?_, h.step s t hs hn⟩
  have e := hn.2
  cases ht : M.stateIn t with
  | none => simp [Model.inModel, ht] at e
  | some b => cases b <;> simp_all [Model.inModel]

/-- The remaining safety obligations are still owed, including errors,
excluded states, step properties and any deadlock check. -/
def Induction.certificate {M : Model} {xs : List Expr} (h : Induction M xs)
    (g : M.GlobalC)
    (rest : ∀ s, Inside M xs s → (M.evA (Model.env s) M.next).2 = false ∧
      M.Quiet s ∧ ∀ t, M.Next s t → M.StepOk s t) : SafeCertC M where
  Inv := Inside M xs
  global := g
  init s hi := ⟨hi.2, h.init s hi⟩
  step := h.closed
  local_ s hs := ⟨(rest s hs).1, h.impliesInv s hs, (rest s hs).2⟩

/-- One executable consecution obligation. Passing a sample does not
establish induction. A failing edge from an invariant state refutes it. -/
def post (M : Model) (xs : List Expr) (t : Val) : Bool :=
  xs.all fun e => M.ev (Model.env t) e == .ok (.bool true)

theorem post_iff (M : Model) (xs : List Expr) (t : Val) :
    post M xs t = true ↔ AllTrue M xs t := by
  simp [post, AllTrue]

end Pipeline.Ledger.Obligations
