import Pipeline.Surface.Tr.Pattern
import Pipeline.SymEval

/-! Experimental F0019 / #249. The nullary variant layout and its eliminator. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.FirstMatch
open TypedTLA Pipeline.SymEval

/-- A right-nested sum has no injection at its last constructor. -/
def code : Nat → Nat → Val
  | _+2, 0 => .inl (.bool false)
  | n+2, i+1 => .inr (code (n+1) i)
  | _, _ => .bool false

def payloads (tags : List String) : List Ty := tags.map fun _ => .bool

variable {Δ : TyEnv}

/-- Every nullary constructor translates, including the sole or last tag. -/
theorem inject (tags : List String) (i : Nat) (bound : i < tags.length) :
    ∃ t, nullary (Φ := .empty) (Γ := Δ) (payloads tags) i = .ok t ∧
      ∀ η, evalM elabCfg .empty η t.e = .ok (code tags.length i) := by
  induction tags generalizing i with
  | nil => simp at bound
  | cons a rest ih =>
    cases rest with
    | nil =>
      have : i = 0 := by simpa using bound
      subst i
      exact ⟨Tm.boolLit false, rfl, fun _ => rfl⟩
    | cons b tail =>
      cases i with
      | zero => exact ⟨Tm.inl _ (Tm.boolLit false), rfl, fun _ => rfl⟩
      | succ j =>
        obtain ⟨t,ok,ev⟩ := ih j (Nat.lt_of_succ_lt_succ bound)
        refine ⟨Tm.inr .bool t,?_,fun η => ?_⟩
        · change (do
            let u ← nullary (Φ := .empty) (Γ := Δ) (payloads (b :: tail)) j
            pure (Tm.inr .bool u)) = _
          rw [ok]
          rfl
        · simp only [Tm.inr, evalM_inr, ev, bindR, List.length_cons, code]

private def readVar (Δ : TyEnv) (v : Var) (τ : Ty) : Tm .empty (Δ.extend v τ) τ :=
  ⟨.var v, .var (by simp [TyEnv.extend])⟩

private theorem read (v : Var) (τ : Ty) :
    varAt (Γ := Δ.extend v τ) v τ = .ok (readVar Δ v τ) := by
  have h : Tm.var (Φ := .empty) (Γ := Δ.extend v τ) v = .ok ⟨τ,readVar Δ v τ⟩ := by
    unfold Tm.var
    split <;> rename_i he <;> simp [TyEnv.extend] at he
    cases he
    rfl
  rw [varAt,h]
  simp [Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast]; rfl

private def branch (i k : Nat) :
    (x : Var) × ((p : Ty) → (Γ : TyEnv) → E (Tm .empty (Γ.extend x p) .bool)) :=
  ⟨generated "ignore", fun _ _ => pure (Tm.boolLit (decide (k = i)))⟩

private theorem testChain (tmp : Var) (i offset : Nat) (pts : List Ty) (ne : pts ≠ [])
    (s : Tm .empty Δ (Front.sumTy pts)) :
    ∃ t, chain tmp (branch i) pts offset Δ s = .ok t ∧
      ∀ (η : ValEnv) j, j < pts.length → evalM elabCfg .empty η s.e = .ok (code pts.length j) →
        evalM elabCfg .empty η t.e = .ok (.bool (decide (offset + j = i))) := by
  induction pts generalizing offset Δ with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨Tm.letIn (generated "ignore") s (Tm.boolLit (decide (offset = i))),rfl,fun η j bound hit => ?_⟩
      have : j = 0 := by simpa using bound
      subst j
      simp only [Tm.letIn,evalM_letIn,hit,bindR,Tm.boolLit,evalM_boolLit,Nat.add_zero]
    | cons b tail =>
      let v := readVar Δ tmp (Front.sumTy (b :: tail))
      obtain ⟨r,ok,ev⟩ := ih (offset+1) (by simp) v
      refine ⟨Tm.matchSum s (generated "ignore") (Tm.boolLit (decide (offset = i))) tmp r,?_,?_⟩
      · rw [chain]
        simp only [branch,read,Bind.bind,Except.bind,pure,Except.pure]
        dsimp only [v] at ok
        rw [ok]
      · intro η j bound hit
        simp only [Tm.matchSum,evalM_matchSum,hit]
        cases j with
        | zero => rfl
        | succ j =>
          rw [show offset + (j+1) = offset+1+j by omega]
          apply ev (η.extend tmp (code (b :: tail).length j)) j (Nat.lt_of_succ_lt_succ bound)
          simp [v,readVar,evalM_var,ValEnv.extend,ofOpt]

/-- The real guard emitted by trMatchA succeeds at exactly one index. -/
theorem guardAt (tmp sv : Var) (i : Nat) (pts : List Ty) (ne : pts ≠ []) :
    ∃ t, isCtor (Φ := .empty) tmp pts i (fun _ => varAt sv _) (Δ.extend sv (Front.sumTy pts)) =
      .ok t ∧ ∀ (η : ValEnv) j, j < pts.length →
        evalM elabCfg .empty (η.extend sv (code pts.length j)) t.e = .ok (.bool (decide (j = i))) := by
  obtain ⟨t,ok,ev⟩ := testChain tmp i 0 pts ne (readVar Δ sv _)
  refine ⟨t,?_,fun η j bound => ?_⟩
  · rw [isCtor,read]
    exact ok
  · simpa only [Nat.zero_add] using ev (η.extend sv (code pts.length j)) j bound
      (by simp [readVar,evalM_var,ValEnv.extend,ofOpt])

end Pipeline.Surface.Tr.Fragment.Preservation.FirstMatch
