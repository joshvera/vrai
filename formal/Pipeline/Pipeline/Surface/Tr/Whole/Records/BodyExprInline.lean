import Pipeline.Surface.Tr.Expr
import Pipeline.Surface.Tr.Whole.Records.BodyLimits

/-! F0019, #440. Receiver-only inlining at an already translated
receiver. These lemmas are independent of the visit family and accept
the actual caller, including a conversion marker. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.GetterInline
open _root_.Surface TypedTLA

variable {c : Cx} {key : String} {fn : _root_.Surface.FnItem} {home n : Nat}
  {Φ : FnTyEnv} {Γ : TyEnv} {ρ σ τ : Ty} {x : SExpr} {t r : Check.Ty}

/-- The scanner charges the block itself after inlineFn and the
empty bindParams step. This remains true for an empty statement list. -/
theorem room {j} {q : BodyLimits.ScanCx} {block : SBlock}
    (seen : BodyLimits.Failure.visit j q (n-2) (.block false block) = .ok ()) :
    2 < n := by
  cases block with
  | mk ss tail s =>
    cases j with
    | zero => contradiction
    | succ j =>
      change (BodyLimits.budget q.toCx s (n-2) "block" >>= _) = .ok () at seen
      obtain ⟨_,paid,_⟩ := BodyLimits.splitRun seen
      apply Nat.lt_of_not_ge
      intro h
      rw [Nat.sub_eq_zero_of_le h] at paid
      contradiction

/-- The two fast exits in the scan are unavailable on the ordinary
route. Cross-unit calls clear both stacks before this test. -/
def Inactive (c : Cx) (key : String) (home : Nat) : Prop :=
  let caller := if home != c.unit then {c with stack := [], recs := []} else c
  ((caller.recs.lookup key).isSome || caller.active.contains key) = false

/-- There is no explicit argument after self. The block translation
still depends on the result-binding syntax of the statements. -/
def block (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (a : Cx) (body : SBlock) : E (STm Φ Γ) :=
  let .mk ss tail _ := body
  if Check.hasTryLet ss then trResultBlock n Φ Γ a ss tail
  else trBlock n Φ Γ a ss tail

theorem bindEmpty (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c a : Cx) (body : SBlock) :
    bindParams (n+1) Φ Γ c a [] [] [] [] body = block n Φ Γ a body := by
  rw [bindParams.eq_def]
  rfl

/-- The block receives exactly the variable chosen by inlineFn. A
computed receiver introduces a let at its actual translated type. -/
def BodyTerm (n : Nat) (a : Cx) (recv : Tm Φ Γ ρ) (body : SBlock) (τ : Ty) : Prop :=
  let run := fun Δ v => ∃ b, block n Φ Δ {a with self := some v} body = .ok ⟨τ,b⟩
  match recv.e with
  | .var v => run Γ v
  | _ =>
    let sv := a.temp "receiver"
    run (Γ.extend sv ρ) sv

def once (n : Nat) (c a : Cx) (recv : Tm Φ Γ ρ) (body : SBlock) : E (STm Φ Γ) := do
  match recv.e with
  | .var v => bindParams (n+1) Φ Γ c {a with self := some v} [] [] [] [] body
  | _ =>
    let sv := a.temp "receiver"
    let b ← bindParams (n+1) Φ (Γ.extend sv ρ) c {a with self := some sv} [] [] [] [] body
    return ⟨b.ty, Tm.letIn sv recv b.tm⟩

theorem runOnce {a : Cx} {recv : Tm Φ Γ ρ} {body : SBlock}
    (c : Cx) (term : BodyTerm n a recv body τ) :
    ∃ b, once n c a recv body = .ok ⟨τ,b⟩ := by
  unfold BodyTerm at term
  dsimp only at term
  unfold once
  split at term
  · simpa only [bindEmpty] using term
  · obtain ⟨b,pass⟩ := term
    simp only [bindEmpty,pass,pure,Except.pure,Bind.bind,Except.bind]
    exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.GetterInline
