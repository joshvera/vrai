import Pipeline.Constrained
import Pipeline.Lowering.Alias

/-!
# Equivalent models have the same verdict (F0020, L5)

`modelEq L E` compares two models part by part with `eqE`/`Alias.aeqRight`: same mode and deadlock
flag, and equivalent assumptions, `init`, `next`, invariants, constraints, step properties and
terminal predicate. `self` is the one free variable of a function of a state; `self` and
`next` are those of a function of a step. `safeC_iff`: models it accepts have the same
verdict `SafeC`.
-/

namespace Pipeline.Lowering

open TypedTLA

/-- Expressions compared pairwise, with free variables `D`. -/
def eqEs (c : Cfg) (D : List Var) : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => eqE c D [] a b && eqEs c D as bs
  | _, _ => false

theorem eqEs_holds {c : Cfg} {D : List Var} {ρ : ValEnv} (hD : ∀ x ∈ D, ρ x ≠ none) :
    ∀ {ls es : List Expr}, eqEs c D ls es = true →
      ((∀ φ ∈ ls, evalM c .empty ρ φ = .ok (.bool true)) ↔
        (∀ φ ∈ es, evalM c .empty ρ φ = .ok (.bool true)))
  | [], [], _ => by simp
  | a :: as, b :: bs, h => by
    simp only [eqEs, Bool.and_eq_true] at h
    simp only [List.forall_mem_cons, eqE_sound h.1 (agree_nil ρ hD), eqEs_holds hD h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [eqEs] at h

/-- The variables a state step and an invariant read. -/
def stateVars : List Var := ["self"]

theorem env_defined (s : Val) : ∀ x ∈ stateVars, Model.env s x ≠ none := by
  simp [stateVars, Model.env, ValEnv.extend]

/-- The variables a function of a step reads. -/
def stepVars : List Var := ["self", "next"]

theorem env2_defined (s s' : Val) : ∀ x ∈ stepVars, Model.env2 s s' x ≠ none := by
  simp [stepVars, Model.env2, Model.env, ValEnv.extend]

/-- Two optional expressions, both absent or equivalent. -/
def eqOpt (c : Cfg) (D : List Var) : Option Expr → Option Expr → Bool
  | none, none => true
  | some a, some b => eqE c D [] a b
  | _, _ => false

/-- Checks compared pairwise are evaluated alike, in order. -/
theorem eqEs_allOf {L E : Model} (hc : L.cfg = E.cfg) {D : List Var} {ρ : ValEnv}
    (hD : ∀ x ∈ D, ρ x ≠ none) :
    ∀ {ls es : List Expr}, eqEs L.cfg D ls es = true → L.allOf ρ ls = E.allOf ρ es
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [eqEs, Bool.and_eq_true] at h
    simp only [Model.allOf, Model.ev, ← hc, eqE_sound (δ := .empty) h.1 (agree_nil ρ hD),
      eqEs_allOf hc hD h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [eqEs] at h

/-- **Two models compared part by part.** -/
def modelEq (L E : Model) : Bool :=
  decide (L.cfg = E.cfg) && L.deadlock == E.deadlock && eqEs L.cfg [] L.assumes E.assumes &&
    Alias.aeqRight L.cfg [] L.init E.init && Alias.aeqRight L.cfg stateVars L.next E.next &&
    eqEs L.cfg stateVars L.invs E.invs &&
    eqEs L.cfg stateVars L.constraints E.constraints &&
    eqEs L.cfg stepVars L.stepConstraints E.stepConstraints &&
    eqEs L.cfg stepVars L.stepProps E.stepProps && eqOpt L.cfg stateVars L.terminal E.terminal

/-- **Models `modelEq` accepts have the same verdict.** -/
theorem safeC_iff {L E : Model} (h : modelEq L E = true) : SafeC L ↔ SafeC E := by
  simp only [modelEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hd⟩, ha⟩, hi⟩, hn⟩, hv⟩, hcs⟩, hscs⟩, hsp⟩, hto⟩ := h
  have nil : ∀ x ∈ ([] : List Var), (fun _ => none : ValEnv) x ≠ none := by simp
  have hI : (L.evA (fun _ => none) L.init) = (E.evA (fun _ => none) E.init) := by
    simp only [Model.evA, ← hc]; exact Alias.aeqRight_sound hi nil
  have hN : ∀ s, (L.evA (Model.env s) L.next) = (E.evA (Model.env s) E.next) := fun s => by
    simp only [Model.evA, ← hc]; exact Alias.aeqRight_sound hn (env_defined s)
  have hInit : L.Init = E.Init := funext fun s => by simp only [Model.Init, hI]
  have hNext : L.Next = E.Next := funext fun s => funext fun s' => by simp only [Model.Next, hN]
  have hH : ∀ s, L.Holds s ↔ E.Holds s := fun s => by
    simp only [Model.Holds, Model.ev, ← hc]; exact eqEs_holds (env_defined s) hv
  have hSI : ∀ s, L.stateIn s = E.stateIn s := fun s => eqEs_allOf hc (env_defined s) hcs
  have hSt : ∀ s s', L.stepIn s s' = E.stepIn s s' := fun s s' =>
    eqEs_allOf hc (env2_defined s s') hscs
  have hIM : ∀ s s', L.inModel s s' = E.inModel s s' := fun s s' => by
    simp only [Model.inModel, hSI, hSt]
  have hSH : ∀ s s', L.StepHolds s s' ↔ E.StepHolds s s' := fun s s' => by
    simp only [Model.StepHolds, Model.ev, ← hc]; exact eqEs_holds (env2_defined s s') hsp
  have hT : ∀ s, (∃ t, L.terminal = some t ∧ L.ev (Model.env s) t = .ok (.bool true)) ↔
      (∃ t, E.terminal = some t ∧ E.ev (Model.env s) t = .ok (.bool true)) := fun s => by
    revert hto
    cases L.terminal <;> cases E.terminal <;> simp [eqOpt]
    intro h
    simp only [Model.ev, ← hc, eqE_sound (δ := .empty) h (agree_nil _ (env_defined s))]
  have hInitC : L.InitC = E.InitC := funext fun s => by simp only [Model.InitC, hInit, hSI]
  have hNextC : L.NextC = E.NextC := funext fun s => funext fun s' => by
    simp only [Model.NextC, hNext, hIM]
  have hG : L.GlobalC ↔ E.GlobalC := by
    simp only [Model.GlobalC, Model.Global, Model.InitOk, hI, hInitC, hInit, hSI, hH]
    simp only [Model.ev, ← hc, eqEs_holds nil ha]
  have hL : ∀ s, L.LocalC s ↔ E.LocalC s := fun s => by
    simp only [Model.LocalC, Model.Quiet, Model.StepOk, hN, hH, hd, hT, hIM, hSH, hNext]
  simp only [SafeC, hG, hInitC, hNextC, hL]

end Pipeline.Lowering
