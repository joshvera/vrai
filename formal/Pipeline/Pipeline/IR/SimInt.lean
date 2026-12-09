import Pipeline.IR.SimE

/-!
# Integer expressions under `checked64`: the simulation in both directions

`sim_e` goes one way: an IR answer is a Typed TLA answer. Under mathematical integers the
converse is false, since the IR errs on an overflow that Typed TLA does not have. Under
`checked64` the integer operators have exact IR images, so on integer expressions the two
evaluators agree in both directions: the same integer, or an error on both sides, and the
IR's error is `undefined` (an overflow or a division by zero), which is a verdict, not a limit.

`IntExpr` is the fragment: variables, integer literals, `+`, `-`, `*`, `/` and `%`. `sim_int`
states the agreement at every budget from some budget on (`SpockIR.Mono`: an answer that is
not a budget error does not depend on the budget).
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (evalF Ctx Env M binaryVals chk)

/-- Integer expressions over integer variables. -/
inductive IntExpr : Expr → Prop where
  | var (x : Var) : IntExpr (.var x)
  | intLit (k : Int) : IntExpr (.intLit k)
  | add {a b : Expr} : IntExpr a → IntExpr b → IntExpr (.add a b)
  | sub {a b : Expr} : IntExpr a → IntExpr b → IntExpr (.sub a b)
  | mul {a b : Expr} : IntExpr a → IntExpr b → IntExpr (.mul a b)
  | div {a b : Expr} : IntExpr a → IntExpr b → IntExpr (.div a b)
  | mod {a b : Expr} : IntExpr a → IntExpr b → IntExpr (.mod a b)

/-- The two answers agree: the same integer, or an error on both sides, the IR's `undefined`. -/
def Same (r : EvalRes) (m : M SpockIR.Val) : Prop :=
  (∃ i, r = .ok (.int i) ∧ m = .ok (.int i)) ∨ (r = .err ∧ ∃ msg, m = .error (.undefined msg))

/-- **The check is the same check**: `checked64`'s and the IR's. -/
theorem same_chk (k : Int) : Same (IntMode.checked64.chk k) (chk k) := by
  by_cases h : inI64 k
  · exact Or.inl ⟨k, IntMode.chk_of _ h, chk_of h⟩
  · refine Or.inr ⟨IntMode.chk_err h, ?_⟩
    have := mt inI64_iff.2 h
    unfold chk
    split
    · exact ⟨_, rfl⟩
    · next hc => exact absurd (by simpa using hc) this

/-- A strict binary operator from its operands' evaluations, one budget up. -/
theorem evalF_binary {n : Nat} {c : Ctx} {fuel : Nat} {env : Env} {op : SpockIR.BinOp}
    {xa xb : SpockIR.Expr} (h1 : op ≠ .and) (h2 : op ≠ .or) (h3 : op ≠ .implies) :
    evalF (n + 1) c fuel env (mk (.binary op xa xb)) =
      (do binaryVals op (← evalF n c fuel env xa) (← evalF n c fuel env xb)) := by
  rw [evalF]
  all_goals first | rfl | exact h1 | exact h2 | exact h3

/-- Agreement from some budget on. -/
def SameFrom (r : EvalRes) (c : Ctx) (fuel : Nat) (env : Env) (x : SpockIR.Expr) : Prop :=
  ∃ n, ∀ m, n ≤ m → Same r (evalF m c fuel env x)

section
variable {cfg : Cfg} {δ : FnEnv} {ρ : ValEnv} {c : Ctx} {fuel : Nat} {env : Env}
  {a b : Expr} {xa xb : SpockIR.Expr}

/-- The shape every arithmetic case has: both operands agree, and so does the operator on two
integers. -/
theorem same_binary {op : SpockIR.BinOp} {g : Int → Int → EvalRes}
    (h1 : op ≠ .and) (h2 : op ≠ .or) (h3 : op ≠ .implies)
    (hg : ∀ i j, Same (g i j) (binaryVals op (.int i) (.int j)))
    (ha : SameFrom (evalM cfg δ ρ a) c fuel env xa)
    (hb : SameFrom (evalM cfg δ ρ b) c fuel env xb) :
    SameFrom
      (match evalM cfg δ ρ a, evalM cfg δ ρ b with
        | .ok (.int i), .ok (.int j) => g i j
        | _, _ => .err)
      c fuel env (mk (.binary op xa xb)) := by
  obtain ⟨na, ha⟩ := ha
  obtain ⟨nb, hb⟩ := hb
  refine ⟨max na nb + 1, fun m hm => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have ha := ha m (by omega)
  have hb := hb m (by omega)
  rw [evalF_binary h1 h2 h3]
  rcases ha with ⟨i, hi, hi'⟩ | ⟨hi, msg, hi'⟩
  · rcases hb with ⟨j, hj, hj'⟩ | ⟨hj, msg, hj'⟩
    · rw [hi, hj, hi', hj']; exact hg i j
    · rw [hi, hj, hi', hj']; exact Or.inr ⟨rfl, msg, rfl⟩
  · rw [hi, hi']
    exact Or.inr ⟨rfl, msg, rfl⟩

end

theorem same_div (i j : Int) :
    Same (if j = 0 then .err else IntMode.checked64.chk (Int.tdiv i j))
      (binaryVals .div (.int i) (.int j)) := by
  by_cases h : j = 0
  · subst h; exact Or.inr ⟨by simp, _, rfl⟩
  · have e : binaryVals .div (.int i) (.int j) = chk (i.tdiv j) := by
      simp [binaryVals, SpockIR.Val.asInt, bind, Except.bind, pure, Except.pure, h]
    rw [e]; simp only [h, ↓reduceIte]; exact same_chk _

theorem same_mod (i j : Int) :
    Same (if j = 0 then .err else IntMode.checked64.chk (Int.tmod i j))
      (binaryVals .rem (.int i) (.int j)) := by
  by_cases h : j = 0
  · subst h; exact Or.inr ⟨by simp, _, rfl⟩
  · have e : binaryVals .rem (.int i) (.int j) = chk (i.tmod j) := by
      simp [binaryVals, SpockIR.Val.asInt, bind, Except.bind, pure, Except.pure, h]
    rw [e]; simp only [h, ↓reduceIte]; exact same_chk _

/-- **Integer expressions under `checked64`, in both directions.** When every variable in scope
holds an integer, a lowered integer expression has the same answer on both sides from some
budget on: the same integer, or an error in Typed TLA and an `undefined` error in the IR. -/
theorem sim_int {N : Nat} {T : RecTable} {φ : FnScope} {σ : Scope} {k : Nat} {δ : FnEnv}
    {ρ : ValEnv} {c : Ctx} {fuel : Nat} {env : Env}
    (hI : ∀ x l, σ.find x = some l → ∃ i, ρ x = some (.int i) ∧ env[l]? = some (.int i)) :
    ∀ {e : Expr} {x : SpockIR.Expr}, IntExpr e → lowerE N T φ σ e = some x →
      SameFrom (evalM ⟨.checked64, k⟩ δ ρ e) c fuel env x := by
  intro e x he
  induction he generalizing x with
  | var y =>
    intro hl
    simp only [lowerE, Option.map_eq_some_iff] at hl
    obtain ⟨l, hl, rfl⟩ := hl
    obtain ⟨i, hρ, henv⟩ := hI y l hl
    refine ⟨1, fun m hm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    refine Or.inl ⟨i, by simp [evalM, hρ], ?_⟩
    rw [evalF]; simp only [henv]; rfl
  | intLit j =>
    intro hl
    cases hl
    refine ⟨1, fun m hm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have e : evalF (m + 1) c fuel env (mk (.int j)) = chk j := by rw [evalF]
    rw [e]; simp only [evalM]; exact same_chk j
  | add _ _ iha ihb =>
    intro hl
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some hl
    simp only [evalM]
    exact same_binary (g := fun i j => IntMode.checked64.chk (i + j)) (by simp) (by simp)
      (by simp) (fun i j => same_chk _) (iha ha) (ihb hb)
  | sub _ _ iha ihb =>
    intro hl
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some hl
    simp only [evalM]
    exact same_binary (g := fun i j => IntMode.checked64.chk (i - j)) (by simp) (by simp)
      (by simp) (fun i j => same_chk _) (iha ha) (ihb hb)
  | mul _ _ iha ihb =>
    intro hl
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some hl
    simp only [evalM]
    exact same_binary (g := fun i j => IntMode.checked64.chk (i * j)) (by simp) (by simp)
      (by simp) (fun i j => same_chk _) (iha ha) (ihb hb)
  | div _ _ iha ihb =>
    intro hl
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some hl
    simp only [evalM]
    exact same_binary (by simp) (by simp) (by simp) same_div (iha ha) (ihb hb)
  | mod _ _ iha ihb =>
    intro hl
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some hl
    simp only [evalM]
    exact same_binary (by simp) (by simp) (by simp) same_mod (iha ha) (ihb hb)

end Pipeline.IR
