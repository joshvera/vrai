import Pipeline.IR.Lower
import Pipeline.IR.Ops

/-!
# The simulation of expressions

`sim_e`: when the IR evaluates a lowered expression to `w`, Typed TLA evaluates the source
expression to a canonical value whose encoding is `w`. The converse is false and not needed:
the IR errs where Typed TLA does not (64-bit overflow, limits), and an IR error is inconclusive.

`SimE N σ e x` is the statement for one source expression and one IR expression, at every
budget, context and pair of related environments. There is one lemma per lowered constructor,
from `SimE` of the parts to `SimE` of the whole; `sim_e` is their induction over the source.

Evaluation is short-circuit on both sides. Symmetric models need no other mode here: the
evaluator under a symmetry agrees with `evalF` where it answers (`SpockIR.SymAgree`), and
`Pipeline.IR.CheckSym` uses this simulation as it is.
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (evalF Ctx Env M)

/-- The Typed TLA function `g` answers as the IR's recursive function `k` does, on bodies run
with less than `m` of the IR's recursion depth: a call spends one. -/
def FnRel (c : Ctx) (m : Nat) (g : Val → EvalRes) (k : SpockIR.FnId) : Prop :=
  ∃ fn, c.prog.fns[k]? = some fn ∧ fn.recursive = true ∧
    ∀ (n fuel : Nat) (v : Val) (w : SpockIR.Val), fuel < m → Canon v →
      evalF n c fuel (SpockIR.Env.ofArgs [enc v] fn.locals.length) fn.body = .ok w →
      ∃ r, g v = .ok r ∧ Canon r ∧ enc r = w

theorem FnRel.mono {c : Ctx} {m m' : Nat} {g : Val → EvalRes} {k : SpockIR.FnId}
    (h : FnRel c m g k) (hm : m' ≤ m) : FnRel c m' g k := by
  obtain ⟨fn, hf, hr, hb⟩ := h
  exact ⟨fn, hf, hr, fun n fuel v w hl => hb n fuel v w (Nat.lt_of_lt_of_le hl hm)⟩

/-- The context holds the table: function `fnBase + k` is entry `k`'s body, lowered with the
function itself and its parameter in scope, in a frame of `N` locals. -/
def TableIn (N : Nat) (T : RecTable) (c : Ctx) : Prop :=
  ∀ (k : Nat) (f x : Var) (body : Expr), T[k]? = some (f, x, body) →
    ∃ fn fb, c.prog.fns[fnBase + k]? = some fn ∧ fn.recursive = true ∧ fn.locals.length = N ∧
      0 < N ∧ fn.body = fb ∧ lowerE N T [(f, fnBase + k)] [some x] body = some fb

/-- What relates the two sides of an evaluation: the environments (`EnvRel`), the functions in
scope (`FnRel`, at the IR's remaining depth `fuel`), the table, and the depths: the IR's is at
most Typed TLA's, where there is a recursive function at all. -/
structure Rel (cfg : Cfg) (T : RecTable) (φ : FnScope) (N : Nat) (σ : Scope) (c : Ctx) (fuel : Nat)
    (δ : FnEnv) (ρ : ValEnv) (env : Env) : Prop where
  env : EnvRel N σ ρ env
  fns : ∀ f k, φ.find f = some k → ∃ g, δ f = some g ∧ FnRel c fuel g k
  table : TableIn N T c
  depth : T = [] ∨ fuel ≤ cfg.fuel

namespace Rel

variable {cfg : Cfg} {T : RecTable} {φ : FnScope} {N : Nat} {σ : Scope} {c : Ctx} {fuel : Nat}
  {δ : FnEnv} {ρ : ValEnv} {env : Env}

theorem get (h : Rel cfg T φ N σ c fuel δ ρ env) (x : Var) (l : SpockIR.LocalId)
    (hl : σ.find x = some l) : ∃ v, ρ x = some v ∧ Canon v ∧ env[l]? = some (enc v) :=
  h.env.get x l hl

theorem get_put (h : Rel cfg T φ N σ c fuel δ ρ env) (hN : σ.length < N) (w : SpockIR.Val) :
    (env.put σ.length w)[σ.length]? = some w := h.env.get_put hN w

theorem put_fresh (h : Rel cfg T φ N σ c fuel δ ρ env) (hN : σ.length < N) (x : Var) {v : Val}
    (hv : Canon v) :
    Rel cfg T φ N (some x :: σ) c fuel δ (ρ.extend x v) (env.put σ.length (enc v)) :=
  ⟨h.env.put_fresh hN x hv, h.fns, h.table, h.depth⟩

theorem put_temp (h : Rel cfg T φ N σ c fuel δ ρ env) (w : SpockIR.Val) :
    Rel cfg T φ N (none :: σ) c fuel δ ρ (env.put σ.length w) :=
  ⟨h.env.put_temp w, h.fns, h.table, h.depth⟩

/-- No function in scope and an empty table: what an expression without recursion needs. -/
theorem ofEnv (h : EnvRel N σ ρ env) (ht : TableIn N T c) (hd : T = [] ∨ fuel ≤ cfg.fuel) :
    Rel cfg T [] N σ c fuel δ ρ env :=
  ⟨h, fun _ _ hf => by simp [FnScope.find] at hf, ht, hd⟩

end Rel

/-- The IR's answer for `x` is Typed TLA's answer for `e`, encoded, under the mode `cfg`. -/
def SimE (cfg : Cfg) (T : RecTable) (φ : FnScope) (N : Nat) (σ : Scope) (e : Expr)
    (x : SpockIR.Expr) : Prop :=
  ∀ (n : Nat) (c : Ctx) (fuel : Nat) (δ : FnEnv) (ρ : ValEnv) (env : Env) (w : SpockIR.Val),
    Rel cfg T φ N σ c fuel δ ρ env → evalF n c fuel env x = .ok w →
    ∃ v, evalM cfg δ ρ e = .ok v ∧ Canon v ∧ enc v = w

variable {cfg : Cfg} {T : RecTable} {φ : FnScope} {N : Nat} {σ : Scope}

/-! ### Variables and literals -/

theorem sim_var {x : Var} {l : SpockIR.LocalId} (hl : σ.find x = some l) :
    SimE cfg T φ N σ (.var x) (mk (.local_ l)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨v, hv, hc, he⟩ := hR.get x l hl
  have := inv_local h
  rw [he] at this
  cases this
  exact ⟨v, by simp [evalM, hv], hc, rfl⟩

theorem sim_boolLit {b : Bool} : SimE cfg T φ N σ (.boolLit b) (mk (.bool b)) := by
  intro n c fuel δ ρ env w _ h
  cases inv_bool h
  exact ⟨.bool b, rfl, trivial, rfl⟩

theorem sim_intLit {k : Int} : SimE cfg T φ N σ (.intLit k) (mk (.int k)) := by
  intro n c fuel δ ρ env w _ h
  obtain ⟨rfl, hr⟩ := inv_int h
  exact ⟨.int k, by simp [evalM, cfg.ints.chk_of hr], trivial, rfl⟩

theorem sim_atomLit {a : Atom} : SimE cfg T φ N σ (.atomLit a) (mk (.atom (blockOf a) a)) := by
  intro n c fuel δ ρ env w _ h
  cases inv_atom h
  exact ⟨.atom a, rfl, trivial, rfl⟩

/-! ### Booleans -/

section bool
variable {a b t f : Expr} {xa xb xt xf : SpockIR.Expr}

/-- An operand that the IR found to be a Boolean. -/
theorem SimE.bool (ha : SimE cfg T φ N σ a xa) {n : Nat} {c : Ctx} {fuel : Nat} {δ : FnEnv} {ρ : ValEnv} {env : Env}
    {r : Bool} (hR : Rel cfg T φ N σ c fuel δ ρ env) (h : evalF n c fuel env xa = .ok (.bool r)) :
    evalM cfg δ ρ a = .ok (.bool r) := by
  obtain ⟨v, hv, hc, he⟩ := ha _ _ _ _ _ _ _ hR h
  rw [hv, enc_bool hc he]

theorem sim_not (ha : SimE cfg T φ N σ a xa) : SimE cfg T φ N σ (.not a) (mk (.unary .not xa)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, r, h1, rfl⟩ := inv_not h
  exact ⟨.bool (!r), by simp [evalM, ha.bool hR h1], trivial, rfl⟩

theorem sim_and (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.and a b) (mk (.binary .and xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, r, h1, h2⟩ := inv_and h
  cases r with
  | false => cases h2; exact ⟨.bool false, by simp [evalM, ha.bool hR h1], trivial, rfl⟩
  | true =>
    obtain ⟨s, h3, rfl⟩ := h2
    exact ⟨.bool s, by simp [evalM, ha.bool hR h1, hb.bool hR h3], trivial, rfl⟩

theorem sim_or (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.or a b) (mk (.binary .or xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, r, h1, h2⟩ := inv_or h
  cases r with
  | true => cases h2; exact ⟨.bool true, by simp [evalM, ha.bool hR h1], trivial, rfl⟩
  | false =>
    obtain ⟨s, h3, rfl⟩ := h2
    exact ⟨.bool s, by simp [evalM, ha.bool hR h1, hb.bool hR h3], trivial, rfl⟩

theorem sim_imp (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.imp a b) (mk (.binary .implies xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, r, h1, h2⟩ := inv_implies h
  cases r with
  | false => cases h2; exact ⟨.bool true, by simp [evalM, ha.bool hR h1], trivial, rfl⟩
  | true =>
    obtain ⟨s, h3, rfl⟩ := h2
    exact ⟨.bool s, by simp [evalM, ha.bool hR h1, hb.bool hR h3], trivial, rfl⟩

theorem sim_ite (ha : SimE cfg T φ N σ a xa) (ht : SimE cfg T φ N σ t xt) (hf : SimE cfg T φ N σ f xf) :
    SimE cfg T φ N σ (.ite a t f) (mk (.ite xa xt xf)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, r, h1, h2⟩ := inv_ite h
  cases r with
  | true =>
    obtain ⟨v, hv, hc, he⟩ := ht _ _ _ _ _ _ _ hR h2
    exact ⟨v, by simp [evalM, ha.bool hR h1, hv], hc, he⟩
  | false =>
    obtain ⟨v, hv, hc, he⟩ := hf _ _ _ _ _ _ _ hR h2
    exact ⟨v, by simp [evalM, ha.bool hR h1, hv], hc, he⟩

end bool

/-! ### Strict binary operators -/

section binary
variable {a b : Expr} {xa xb : SpockIR.Expr}

/-- The two operands of a strict binary operator, and what the operator made of them. -/
theorem SimE.two (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) {op : SpockIR.BinOp}
    (h1 : op ≠ .and) (h2 : op ≠ .or) (h3 : op ≠ .implies)
    {n : Nat} {c : Ctx} {fuel : Nat} {δ : FnEnv} {ρ : ValEnv} {env : Env} {w : SpockIR.Val}
    (hR : Rel cfg T φ N σ c fuel δ ρ env) (h : evalF n c fuel env (mk (.binary op xa xb)) = .ok w) :
    ∃ va vb, evalM cfg δ ρ a = .ok va ∧ evalM cfg δ ρ b = .ok vb ∧ Canon va ∧ Canon vb ∧
      SpockIR.binaryVals op (enc va) (enc vb) = .ok w := by
  obtain ⟨m, x, y, hx, hy, hw⟩ := inv_binary h1 h2 h3 h
  obtain ⟨va, hva, hca, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  obtain ⟨vb, hvb, hcb, rfl⟩ := hb _ _ _ _ _ _ _ hR hy
  exact ⟨va, vb, hva, hvb, hca, hcb, hw⟩

theorem sim_eq (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.eq a b) (mk (.binary .eq xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨va, vb, hva, hvb, hca, hcb, hw⟩ := ha.two hb (by simp) (by simp) (by simp) hR h
  cases binaryVals_eq hw
  exact ⟨.bool (decide (va = vb)), by simp [evalM, hva, hvb], trivial, by
    simp [enc, cmp_enc_eq hca hcb]⟩

theorem sim_add (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.add a b) (mk (.binary .add xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨va, vb, hva, hvb, -, -, hw⟩ := ha.two hb (by simp) (by simp) (by simp) hR h
  obtain ⟨i, j, hi, hj, rfl, hr⟩ := binaryVals_add hw
  cases enc_int hi; cases enc_int hj
  exact ⟨.int (i + j), by simp [evalM, hva, hvb, cfg.ints.chk_of hr], trivial, rfl⟩

theorem sim_sub (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.sub a b) (mk (.binary .sub xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨va, vb, hva, hvb, -, -, hw⟩ := ha.two hb (by simp) (by simp) (by simp) hR h
  obtain ⟨i, j, hi, hj, rfl, hr⟩ := binaryVals_sub hw
  cases enc_int hi; cases enc_int hj
  exact ⟨.int (i - j), by simp [evalM, hva, hvb, cfg.ints.chk_of hr], trivial, rfl⟩

theorem sim_mul (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.mul a b) (mk (.binary .mul xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨va, vb, hva, hvb, -, -, hw⟩ := ha.two hb (by simp) (by simp) (by simp) hR h
  obtain ⟨i, j, hi, hj, rfl, hr⟩ := binaryVals_mul hw
  cases enc_int hi; cases enc_int hj
  exact ⟨.int (i * j), by simp [evalM, hva, hvb, cfg.ints.chk_of hr], trivial, rfl⟩

theorem sim_div (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.div a b) (mk (.binary .div xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨va, vb, hva, hvb, -, -, hw⟩ := ha.two hb (by simp) (by simp) (by simp) hR h
  obtain ⟨i, j, hi, hj, hne, rfl, hr⟩ := binaryVals_div hw
  cases enc_int hi; cases enc_int hj
  exact ⟨.int (i.tdiv j), by simp [evalM, hva, hvb, hne, cfg.ints.chk_of hr], trivial, rfl⟩

theorem sim_mod (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.mod a b) (mk (.binary .rem xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨va, vb, hva, hvb, -, -, hw⟩ := ha.two hb (by simp) (by simp) (by simp) hR h
  obtain ⟨i, j, hi, hj, hne, rfl, hr⟩ := binaryVals_rem hw
  cases enc_int hi; cases enc_int hj
  exact ⟨.int (i.tmod j), by simp [evalM, hva, hvb, hne, cfg.ints.chk_of hr], trivial, rfl⟩

theorem sim_lt (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.lt a b) (mk (.binary .lt xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨va, vb, hva, hvb, -, -, hw⟩ := ha.two hb (by simp) (by simp) (by simp) hR h
  obtain ⟨i, j, hi, hj, rfl⟩ := binaryVals_lt hw
  cases enc_int hi; cases enc_int hj
  exact ⟨.bool (decide (i < j)), by simp [evalM, hva, hvb], trivial, rfl⟩

theorem sim_le (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.le a b) (mk (.binary .le xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨va, vb, hva, hvb, -, -, hw⟩ := ha.two hb (by simp) (by simp) (by simp) hR h
  obtain ⟨i, j, hi, hj, rfl⟩ := binaryVals_le hw
  cases enc_int hi; cases enc_int hj
  exact ⟨.bool (decide (i ≤ j)), by simp [evalM, hva, hvb], trivial, rfl⟩

theorem sim_setUnion (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.setUnion a b) (mk (.binary .union xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨va, vb, hva, hvb, hca, hcb, hw⟩ := ha.two hb (by simp) (by simp) (by simp) hR h
  obtain ⟨xs, ys, hx, hy, rfl⟩ := binaryVals_union hw
  obtain ⟨l₁, rfl, rfl⟩ := enc_set hx
  obtain ⟨l₂, rfl, rfl⟩ := enc_set hy
  have hl := canonL_append hca.1 hcb.1
  exact ⟨.set (canonSet (l₁ ++ l₂)), by simp [evalM, hva, hvb], canon_set hl, by
    rw [enc, ← normSet_enc hl, encL_append]⟩

theorem sim_setInter (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.setInter a b) (mk (.binary .intersect xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨va, vb, hva, hvb, hca, hcb, hw⟩ := ha.two hb (by simp) (by simp) (by simp) hR h
  obtain ⟨xs, ys, hx, hy, rfl⟩ := binaryVals_intersect hw
  obtain ⟨l₁, rfl, rfl⟩ := enc_set hx
  obtain ⟨l₂, rfl, rfl⟩ := enc_set hy
  have hi : Inc (l₁.filter fun x => decide (x ∈ l₂)) := hca.2.filter _
  refine ⟨.set (l₁.filter fun x => decide (x ∈ l₂)), by simp [evalM, hva, hvb, canonSet_inc hi],
    ⟨canonL_filter _ hca.1, hi⟩, ?_⟩
  rw [enc, encL_filter fun x hx => memSorted_enc (canonL_iff.1 hca.1 x hx) hcb.1]

theorem sim_setDiff (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.setDiff a b) (mk (.binary .diff xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨va, vb, hva, hvb, hca, hcb, hw⟩ := ha.two hb (by simp) (by simp) (by simp) hR h
  obtain ⟨xs, ys, hx, hy, rfl⟩ := binaryVals_diff hw
  obtain ⟨l₁, rfl, rfl⟩ := enc_set hx
  obtain ⟨l₂, rfl, rfl⟩ := enc_set hy
  have hi : Inc (l₁.filter fun x => !decide (x ∈ l₂)) := hca.2.filter _
  refine ⟨.set (l₁.filter fun x => !decide (x ∈ l₂)), by simp [evalM, hva, hvb, canonSet_inc hi],
    ⟨canonL_filter _ hca.1, hi⟩, ?_⟩
  rw [enc, encL_filter fun x hx => by rw [memSorted_enc (canonL_iff.1 hca.1 x hx) hcb.1]]

theorem sim_seqAppend (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.seqAppend a b) (mk (.binary .concat xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨va, vb, hva, hvb, hca, hcb, hw⟩ := ha.two hb (by simp) (by simp) (by simp) hR h
  obtain ⟨xs, ys, hx, hy, rfl⟩ := binaryVals_concat hw
  obtain ⟨l₁, rfl, rfl⟩ := enc_seq hx
  obtain ⟨l₂, rfl, rfl⟩ := enc_seq hy
  exact ⟨.seq (l₁ ++ l₂), by simp [evalM, hva, hvb], canonL_append hca hcb, by
    rw [enc, encL_append]⟩

/-- A singleton set literal evaluates to the singleton of its element. -/
theorem SimE.single (ha : SimE cfg T φ N σ a xa) {n : Nat} {c : Ctx} {fuel : Nat} {δ : FnEnv} {ρ : ValEnv}
    {env : Env} {w : SpockIR.Val} (hR : Rel cfg T φ N σ c fuel δ ρ env)
    (h : evalF n c fuel env (single xa) = .ok w) :
    ∃ v, evalM cfg δ ρ a = .ok v ∧ Canon v ∧ w = .set [enc v] := by
  obtain ⟨m, x, hx, rfl⟩ := inv_set1 h
  obtain ⟨v, hv, hc, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  exact ⟨v, hv, hc, rfl⟩

theorem sim_setInsert (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.setInsert a b) (mk (.binary .union (single xa) xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, hw⟩ := inv_binary (by simp) (by simp) (by simp) h
  obtain ⟨va, hva, hca, rfl⟩ := ha.single hR hx
  obtain ⟨vb, hvb, hcb, rfl⟩ := hb _ _ _ _ _ _ _ hR hy
  obtain ⟨xs, ys, hx, hy, rfl⟩ := binaryVals_union hw
  cases hx
  obtain ⟨l, rfl, rfl⟩ := enc_set hy
  have hl : CanonL (va :: l) := ⟨hca, hcb.1⟩
  exact ⟨.set (canonSet (va :: l)), by simp [evalM, hva, hvb], canon_set hl, by
    rw [enc, ← normSet_enc hl]; rfl⟩

/-- **Membership, lowered strictly**: `subset (set [x]) c`. The IR's own `mem` also answers on a
sequence and on a map, where Typed TLA errs, so this lemma is false of it. -/
theorem sim_mem (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.mem a b) (mk (.binary .subset (single xa) xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, hw⟩ := inv_binary (by simp) (by simp) (by simp) h
  obtain ⟨va, hva, hca, rfl⟩ := ha.single hR hx
  obtain ⟨vb, hvb, hcb, rfl⟩ := hb _ _ _ _ _ _ _ hR hy
  obtain ⟨xs, ys, hx, hy, rfl⟩ := binaryVals_subset hw
  cases hx
  obtain ⟨l, rfl, rfl⟩ := enc_set hy
  exact ⟨.bool (decide (va ∈ l)), by simp [evalM, hva, hvb], trivial, by
    simp [enc, memSorted_enc hca hcb.1]⟩

end binary

/-! ### Binding, pairs and sums -/

section data
variable {a b : Expr} {xa xb : SpockIR.Expr}

theorem sim_letIn {x : Var} (hd : σ.length < N) (ha : SimE cfg T φ N σ a xa)
    (hb : SimE cfg T φ N (some x :: σ) b xb) : SimE cfg T φ N σ (.letIn x a b) (mk (.let_ σ.length xa xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, u, h1, h2⟩ := inv_let h
  obtain ⟨va, hva, hca, rfl⟩ := ha _ _ _ _ _ _ _ hR h1
  obtain ⟨vb, hvb, hcb, rfl⟩ := hb _ _ _ _ _ _ _ (hR.put_fresh hd x hca) h2
  exact ⟨vb, by simp [evalM, hva, hvb], hcb, rfl⟩

theorem sim_pair (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.pair a b) (mk (.tuple [xa, xb])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, rfl⟩ := inv_tuple2 h
  obtain ⟨va, hva, hca, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  obtain ⟨vb, hvb, hcb, rfl⟩ := hb _ _ _ _ _ _ _ hR hy
  exact ⟨.pair va vb, by simp [evalM, hva, hvb], ⟨hca, hcb⟩, rfl⟩

theorem sim_fst (ha : SimE cfg T φ N σ a xa) : SimE cfg T φ N σ (.fst a) (mk (.component xa 0)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, fs, h1, h2⟩ := inv_component h
  obtain ⟨v, hv, hc, he⟩ := ha _ _ _ _ _ _ _ hR h1
  obtain ⟨p, q, rfl, rfl⟩ := enc_tuple he
  cases h2
  exact ⟨p, by simp [evalM, hv], hc.1, rfl⟩

theorem sim_snd (ha : SimE cfg T φ N σ a xa) : SimE cfg T φ N σ (.snd a) (mk (.component xa 1)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, fs, h1, h2⟩ := inv_component h
  obtain ⟨v, hv, hc, he⟩ := ha _ _ _ _ _ _ _ hR h1
  obtain ⟨p, q, rfl, rfl⟩ := enc_tuple he
  cases h2
  exact ⟨q, by simp [evalM, hv], hc.2, rfl⟩

theorem sim_inl (ha : SimE cfg T φ N σ a xa) : SimE cfg T φ N σ (.inl a) (mk (.ctor 0 0 [xa])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, hx, rfl⟩ := inv_ctor1 h
  obtain ⟨v, hv, hc, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  exact ⟨.inl v, by simp [evalM, hv], hc, rfl⟩

theorem sim_inr (ha : SimE cfg T φ N σ a xa) : SimE cfg T φ N σ (.inr a) (mk (.ctor 0 1 [xa])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, hx, rfl⟩ := inv_ctor1 h
  obtain ⟨v, hv, hc, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  exact ⟨.inr v, by simp [evalM, hv], hc, rfl⟩

theorem sim_matchSum {s l r : Expr} {xs xl xr : SpockIR.Expr} {x y : Var} (hd : σ.length < N)
    (hs : SimE cfg T φ N σ s xs) (hl : SimE cfg T φ N (some x :: σ) l xl) (hr : SimE cfg T φ N (some y :: σ) r xr) :
    SimE cfg T φ N σ (.matchSum s x l y r) (mk (.match_ xs
      [(.ctor 0 0 [.bind σ.length], xl), (.ctor 0 1 [.bind σ.length], xr)])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, u, i, p, h1, h2⟩ := inv_match2 h
  obtain ⟨v, hv, hc, he⟩ := hs _ _ _ _ _ _ _ hR h1
  obtain ⟨q, hq, hv'⟩ := enc_ctor he
  cases hq
  rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · rcases hv' with ⟨-, rfl⟩ | ⟨h0, -⟩
    · obtain ⟨vl, hvl, hcl, rfl⟩ := hl _ _ _ _ _ _ _ (hR.put_fresh hd x (v := q) hc) h2
      exact ⟨vl, by simp [evalM, hv, hvl], hcl, rfl⟩
    · cases h0
  · rcases hv' with ⟨h0, -⟩ | ⟨-, rfl⟩
    · cases h0
    · obtain ⟨vr, hvr, hcr, rfl⟩ := hr _ _ _ _ _ _ _ (hR.put_fresh hd y (v := q) hc) h2
      exact ⟨vr, by simp [evalM, hv, hvr], hcr, rfl⟩

end data

/-! ### Sets, maps and sequences -/

section coll
variable {a b : Expr} {xa xb : SpockIR.Expr}

theorem sim_setEmpty : SimE cfg T φ N σ .setEmpty (mk (.set [])) := by
  intro n c fuel δ ρ env w _ h
  cases inv_set0 h
  exact ⟨.set [], rfl, ⟨trivial, List.Pairwise.nil⟩, rfl⟩

theorem sim_rangeSet (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.rangeSet a b) (mk (.builtin .rangeSet [xa, xb])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, hw⟩ := inv_builtin2 (by simp) (by simp) h
  obtain ⟨va, hva, -, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  obtain ⟨vb, hvb, -, rfl⟩ := hb _ _ _ _ _ _ _ hR hy
  obtain ⟨lo, hi, l, hlo, hhi, hl, rfl⟩ := builtinVals_rangeSet hw
  cases enc_int hlo; cases enc_int hhi
  exact ⟨.set (makeRangeSet lo hi), by simp [evalM, hva, hvb], canon_rangeSet lo hi, by
    rw [enc, rangeVals_enc hl]⟩

theorem sim_mapEmpty : SimE cfg T φ N σ .mapEmpty (mk (.map [])) := by
  intro n c fuel δ ρ env w _ h
  cases inv_map0 h
  exact ⟨.map [], rfl, ⟨trivial, List.Pairwise.nil⟩, rfl⟩

/-- A guarded map expression: the map's evaluation, and the body's with the map in its local. -/
theorem inv_guardMap {d : SpockIR.LocalId} {xm xe : SpockIR.Expr} {n : Nat} {c : Ctx}
    {fuel : Nat} {env : Env} {w : SpockIR.Val} (hd : ∀ u, (env.put d u)[d]? = some u)
    (h : evalF n c fuel env (guardMap d xm xe) = .ok w) :
    ∃ m m' es, evalF m c fuel env xm = .ok (.map es) ∧
      evalF m' c fuel (env.put d (.map es)) xe = .ok w := by
  obtain ⟨m, u, h1, h2⟩ := inv_let h
  obtain ⟨m₁, fs, h3, h4⟩ := inv_component h2
  obtain ⟨m₂, x, y, hx, hy, he⟩ := inv_tuple2 h3
  cases he
  cases h4
  obtain ⟨m₃, z, hz, hk⟩ := inv_builtin1 (by simp) (by simp) hy
  have := inv_local hz
  rw [hd] at this
  cases this
  obtain ⟨es, rfl, -⟩ := builtinVals_keys hk
  exact ⟨m, m₂, es, h1, hx⟩

theorem sim_mapIdx {k : Expr} {xk : SpockIR.Expr} (hd : σ.length < N) (ha : SimE cfg T φ N σ a xa)
    (hk : SimE cfg T φ N (none :: σ) k xk) :
    SimE cfg T φ N σ (.mapIdx a k)
      (guardMap σ.length xa (mk (.index (mk (.local_ σ.length)) xk))) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, m', es, h1, h2⟩ := inv_guardMap (hR.get_put hd) h
  obtain ⟨va, hva, hca, he⟩ := ha _ _ _ _ _ _ _ hR h1
  obtain ⟨l, rfl, rfl⟩ := enc_map he
  obtain ⟨m₁, bv, kv, hb, hkv, hw⟩ := inv_index h2
  have := inv_local hb
  rw [hR.get_put hd] at this
  cases this
  obtain ⟨vk, hvk, hck, rfl⟩ := hk _ _ _ _ _ _ _ (hR.put_temp _) hkv
  rcases hw with ⟨es, he, hl⟩ | ⟨xs, i, he, -⟩
  · cases he
    rw [lookup_enc hck hca.1] at hl
    cases hlk : mapLookup l vk with
    | none => rw [hlk] at hl; cases hl
    | some u =>
      rw [hlk] at hl
      cases hl
      exact ⟨u, by simp [evalM, hva, hvk, hlk], canon_mapLookup hca.1 hlk, rfl⟩
  · cases he

theorem sim_mapUpdate {k v : Expr} {xk xv : SpockIR.Expr} (hd : σ.length < N)
    (ha : SimE cfg T φ N σ a xa) (hk : SimE cfg T φ N (none :: σ) k xk) (hv : SimE cfg T φ N (none :: σ) v xv) :
    SimE cfg T φ N σ (.mapUpdate a k v)
      (guardMap σ.length xa (mk (.update (mk (.local_ σ.length)) [([.index xk], xv)]))) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, m', es, h1, h2⟩ := inv_guardMap (hR.get_put hd) h
  obtain ⟨va, hva, hca, he⟩ := ha _ _ _ _ _ _ _ hR h1
  obtain ⟨l, rfl, rfl⟩ := enc_map he
  obtain ⟨m₁, bv, kv, vv, hb, hkv, hvv, hw⟩ := inv_update1 h2
  have := inv_local hb
  rw [hR.get_put hd] at this
  cases this
  obtain ⟨vk, hvk, hck, rfl⟩ := hk _ _ _ _ _ _ _ (hR.put_temp _) hkv
  obtain ⟨vv', hvv', hcv, rfl⟩ := hv _ _ _ _ _ _ _ (hR.put_temp _) hvv
  simp only [SpockIR.updatePath] at hw
  cases pure_ok.1 hw
  exact ⟨.map (updateMapEntries l vk vv'), by simp [evalM, hva, hvk, hvv'],
    canon_updateMapEntries hca hck hcv, by rw [enc, put_enc hck hca.1 hca.2]⟩

theorem sim_mapDom (ha : SimE cfg T φ N σ a xa) : SimE cfg T φ N σ (.mapDom a) (mk (.builtin .keys [xa])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, hx, hw⟩ := inv_builtin1 (by simp) (by simp) h
  obtain ⟨va, hva, hca, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  obtain ⟨es, he, rfl⟩ := builtinVals_keys hw
  obtain ⟨l, rfl, rfl⟩ := enc_map he
  have hi := inc_mapDomain hca.2
  exact ⟨.set (mapDomain l), by simp [evalM, hva, canonSet_inc hi],
    ⟨canonL_mapDomain hca.1, hi⟩, by rw [enc, keys_enc]⟩

/-- A guarded set expression evaluates to a set. -/
theorem SimE.set (ha : SimE cfg T φ N σ a xa) {n : Nat} {c : Ctx} {fuel : Nat} {δ : FnEnv} {ρ : ValEnv} {env : Env}
    {w : SpockIR.Val} (hR : Rel cfg T φ N σ c fuel δ ρ env) (h : evalF n c fuel env (guardSet xa) = .ok w) :
    ∃ l, evalM cfg δ ρ a = .ok (.set l) ∧ Canon (.set l) ∧ w = .set (encL l) := by
  obtain ⟨m, x, y, hx, hy, hw⟩ := inv_binary (by simp) (by simp) (by simp) h
  obtain ⟨va, hva, hca, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  cases inv_set0 hy
  obtain ⟨xs, ys, he, hy, rfl⟩ := binaryVals_diff hw
  cases hy
  obtain ⟨l, rfl, rfl⟩ := enc_set he
  exact ⟨l, hva, hca, by simp [SpockIR.Val.memSorted]⟩

/-- The number of elements: the IR's `len`, on a value checked to be a set. -/
theorem sim_setCard (ha : SimE cfg T φ N σ a xa) :
    SimE cfg T φ N σ (.setCard a) (mk (.builtin .len [guardSet xa])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, hx, hw⟩ := inv_builtin1 (by simp) (by simp) h
  obtain ⟨l, hl, hc, rfl⟩ := ha.set hR hx
  simp only [SpockIR.builtinVals] at hw
  cases pure_ok.1 hw
  exact ⟨.int l.length, by simp [evalM, hl, canonSet_inc hc.2], trivial, by simp [enc, length_encL]⟩

/-- The sets a canonical list of values holds, on encodings. -/
theorem mapM_asSet_enc : ∀ {l : List Val} {parts : List (List SpockIR.Val)}, CanonL l →
    (encL l).mapM SpockIR.Val.asSet = .ok parts →
    ∃ zs, flattenSets l = some zs ∧ CanonL zs ∧ parts.flatten = encL zs
  | [], parts, _, h => by
    simp only [encL, List.mapM_nil, pure_ok] at h
    subst h
    exact ⟨[], rfl, trivial, rfl⟩
  | x :: rest, parts, hc, h => by
    simp only [encL, List.mapM_cons, bind_ok, pure_ok, asSet_ok] at h
    obtain ⟨p, hp, ps, hps, rfl⟩ := h
    obtain ⟨lx, rfl, rfl⟩ := enc_set hp
    obtain ⟨zs, hz, hcz, hf⟩ := mapM_asSet_enc hc.2 hps
    exact ⟨lx ++ zs, by simp [flattenSets, hz], canonL_append hc.1.1 hcz, by
      simp [hf, encL_append]⟩

theorem sim_bigUnion (ha : SimE cfg T φ N σ a xa) :
    SimE cfg T φ N σ (.bigUnion a) (mk (.builtin .unionAll [xa])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, hx, hw⟩ := inv_builtin1 (by simp) (by simp) h
  obtain ⟨va, hva, hca, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  obtain ⟨xss, parts, he, hp, rfl⟩ := builtinVals_unionAll hw
  obtain ⟨l, rfl, rfl⟩ := enc_set he
  obtain ⟨zs, hz, hcz, hf⟩ := mapM_asSet_enc hca.1 hp
  exact ⟨.set (canonSet zs), by simp [evalM, hva, hz], canon_set hcz, by
    rw [enc, ← normSet_enc hcz, ← hf]; rfl⟩

theorem sim_powerset (ha : SimE cfg T φ N σ a xa) :
    SimE cfg T φ N σ (.powerset a) (mk (.builtin .subsets [xa])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, hx, hw⟩ := inv_builtin1 (by simp) (by simp) h
  obtain ⟨va, hva, hca, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  obtain ⟨xs, he, rfl⟩ := builtinVals_subsets hw
  obtain ⟨l, rfl, rfl⟩ := enc_set he
  refine ⟨.set ((sublistsBySize l).map Val.set), by
    simp [evalM, hva, canonSet_inc hca.2, powersetVals_inc hca.2],
    ⟨canonL_sublistsBySize hca.1 hca.2, inc_sublistsBySize hca.2⟩, ?_⟩
  rw [enc, subsets_enc]

theorem sim_setMaps (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.setMaps a b) (mk (.builtin .maps [xa, xb])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, y, hx, hy, hw⟩ := inv_builtin2 (by simp) (by simp) h
  obtain ⟨va, hva, hca, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  obtain ⟨vb, hvb, hcb, rfl⟩ := hb _ _ _ _ _ _ _ hR hy
  obtain ⟨ks, vs, hk, hv, rfl⟩ := builtinVals_maps hw
  obtain ⟨l₁, rfl, rfl⟩ := enc_set hk
  obtain ⟨l₂, rfl, rfl⟩ := enc_set hv
  exact ⟨.set (mapsVals l₁ l₂), by simp [evalM, hva, hvb, canonSet_inc hca.2, canonSet_inc hcb.2],
    canon_set (canonL_mapRows hca.1 hca.2 hcb.1), by
      rw [enc, ← maps_enc hca.1 hca.2 hcb.1]; rfl⟩

theorem sim_seqEmpty : SimE cfg T φ N σ .seqEmpty (mk (.seq [])) := by
  intro n c fuel δ ρ env w _ h
  cases inv_seq0 h
  exact ⟨.seq [], rfl, trivial, rfl⟩

theorem sim_seqSingle (ha : SimE cfg T φ N σ a xa) : SimE cfg T φ N σ (.seqSingle a) (mk (.seq [xa])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, hx, rfl⟩ := inv_seq1 h
  obtain ⟨va, hva, hca, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  exact ⟨.seq [va], by simp [evalM, hva], ⟨hca, trivial⟩, rfl⟩

theorem sim_head (ha : SimE cfg T φ N σ a xa) : SimE cfg T φ N σ (.head a) (mk (.builtin .head [xa])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, hx, hw⟩ := inv_builtin1 (by simp) (by simp) h
  obtain ⟨va, hva, hca, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  obtain ⟨ys, he⟩ := builtinVals_head hw
  obtain ⟨l, rfl, hl⟩ := enc_seq he
  cases l with
  | nil => cases hl
  | cons y l => cases hl; exact ⟨y, by simp [evalM, hva], hca.1, rfl⟩

theorem sim_tail (ha : SimE cfg T φ N σ a xa) : SimE cfg T φ N σ (.tail a) (mk (.builtin .tail [xa])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, hx, hw⟩ := inv_builtin1 (by simp) (by simp) h
  obtain ⟨va, hva, hca, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  obtain ⟨y, ys, he, rfl⟩ := builtinVals_tail hw
  obtain ⟨l, rfl, hl⟩ := enc_seq he
  cases l with
  | nil => cases hl
  | cons y l => cases hl; exact ⟨.seq l, by simp [evalM, hva], hca.2, rfl⟩

/-- A guarded sequence expression evaluates to a sequence. -/
theorem SimE.seq (ha : SimE cfg T φ N σ a xa) {n : Nat} {c : Ctx} {fuel : Nat} {δ : FnEnv} {ρ : ValEnv} {env : Env}
    {w : SpockIR.Val} (hR : Rel cfg T φ N σ c fuel δ ρ env) (h : evalF n c fuel env (guardSeq xa) = .ok w) :
    ∃ l, evalM cfg δ ρ a = .ok (.seq l) ∧ CanonL l ∧ w = .seq (encL l) := by
  obtain ⟨m, x, y, hx, hy, hw⟩ := inv_binary (by simp) (by simp) (by simp) h
  obtain ⟨va, hva, hca, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  cases inv_seq0 hy
  obtain ⟨xs, ys, he, hy, rfl⟩ := binaryVals_concat hw
  cases hy
  obtain ⟨l, rfl, rfl⟩ := enc_seq he
  exact ⟨l, hva, hca, by simp⟩

theorem sim_seqLen (ha : SimE cfg T φ N σ a xa) :
    SimE cfg T φ N σ (.seqLen a) (mk (.builtin .len [guardSeq xa])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, hx, hw⟩ := inv_builtin1 (by simp) (by simp) h
  obtain ⟨l, hl, -, rfl⟩ := ha.seq hR hx
  simp only [SpockIR.builtinVals] at hw
  cases pure_ok.1 hw
  exact ⟨.int l.length, by simp [evalM, hl], trivial, by simp [enc, length_encL]⟩

theorem sim_seqIdx (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb) :
    SimE cfg T φ N σ (.seqIdx a b) (mk (.index (guardSeq xa) xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, bv, kv, hbv, hkv, hw⟩ := inv_index h
  obtain ⟨l, hl, hcl, rfl⟩ := ha.seq hR hbv
  obtain ⟨vb, hvb, -, rfl⟩ := hb _ _ _ _ _ _ _ hR hkv
  rcases hw with ⟨es, he, -⟩ | ⟨xs, i, he, hi, rfl⟩
  · cases he
  · cases he
    simp only [SpockIR.seqPos] at hi
    msimp at hi
    obtain ⟨k, hk, hi⟩ := hi
    cases enc_int hk
    split at hi
    · exact (undef_ok.1 hi).elim
    · next hr =>
      cases pure_ok.1 hi
      simp only [length_encL, Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt,
        ge_iff_le, Int.not_le] at hr
      have hlt : k.toNat < l.length := by omega
      refine ⟨l[k.toNat], ?_, canonL_iff.1 hcl _ (List.getElem_mem hlt), ?_⟩
      · simp [evalM, hl, hvb, hr.1, hlt]
      · simp [encL_eq_map, hlt]

theorem sim_seqSlice {d : Expr} {xd : SpockIR.Expr} (ha : SimE cfg T φ N σ a xa) (hb : SimE cfg T φ N σ b xb)
    (hd : SimE cfg T φ N σ d xd) :
    SimE cfg T φ N σ (.seqSlice a b d) (mk (.builtin .slice [xa, xb, xd])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, x, y, z, hx, hy, hz, hw⟩ := inv_builtin3 (by simp) (by simp) h
  obtain ⟨va, hva, hca, rfl⟩ := ha _ _ _ _ _ _ _ hR hx
  obtain ⟨vb, hvb, -, rfl⟩ := hb _ _ _ _ _ _ _ hR hy
  obtain ⟨vd, hvd, -, rfl⟩ := hd _ _ _ _ _ _ _ hR hz
  obtain ⟨xs, lo, hi, hs, hlo, hhi, h0, h1, h2, rfl⟩ := builtinVals_slice hw
  obtain ⟨l, rfl, rfl⟩ := enc_seq hs
  cases enc_int hlo; cases enc_int hhi
  rw [length_encL] at h2
  refine ⟨.seq ((l.drop lo.toNat).take (hi - lo).toNat), by
    simp [evalM, hva, hvb, hvd, sliceVals, h0, h1, h2], ?_, ?_⟩
  · exact canonL_iff.2 fun y hy =>
      canonL_iff.1 hca y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
  · simp [enc, encL_eq_map, List.map_take, List.map_drop]

end coll

/-! ### Quantifiers and comprehensions -/

section binders
variable {dom body : Expr} {xd xb : SpockIR.Expr} {x : Var}

/-- The domain of a binder: a canonical set, visited in the same order on both sides. -/
theorem SimE.domain (hd : SimE cfg T φ N σ dom xd) {n : Nat} {c : Ctx} {fuel : Nat} {δ : FnEnv} {ρ : ValEnv}
    {env : Env} {xs : List SpockIR.Val} (hR : Rel cfg T φ N σ c fuel δ ρ env)
    (h : evalF n c fuel env xd = .ok (.set xs)) :
    ∃ l, evalM cfg δ ρ dom = .ok (.set l) ∧ CanonL l ∧ Inc l ∧ xs = encL l := by
  obtain ⟨v, hv, hc, he⟩ := hd _ _ _ _ _ _ _ hR h
  obtain ⟨l, rfl, rfl⟩ := enc_set he
  exact ⟨l, hv, hc.1, hc.2, rfl⟩

theorem quantL_forall {f : SpockIR.Val → M Bool} {g : Val → EvalRes} {r : Bool} :
    ∀ {l : List Val}, (∀ v ∈ l, ∀ s, f (enc v) = .ok s → g v = .ok (.bool s)) →
      quantL false f (encL l) = .ok r → evalForallList g l = .ok (.bool r)
  | [], _, h => by cases pure_ok.1 h; rfl
  | v :: l, hf, h => by
    simp only [encL, quantL] at h
    obtain ⟨s, hs, h⟩ := bind_ok.1 h
    have hg := hf v List.mem_cons_self s hs
    cases s with
    | false => cases pure_ok.1 h; simp [evalForallList, hg]
    | true =>
      simp only [evalForallList, hg]
      exact quantL_forall (fun u hu => hf u (List.mem_cons_of_mem _ hu)) h

theorem quantL_exists {f : SpockIR.Val → M Bool} {g : Val → EvalRes} {r : Bool} :
    ∀ {l : List Val}, (∀ v ∈ l, ∀ s, f (enc v) = .ok s → g v = .ok (.bool s)) →
      quantL true f (encL l) = .ok r → evalExistsList g l = .ok (.bool r)
  | [], _, h => by cases pure_ok.1 h; rfl
  | v :: l, hf, h => by
    simp only [encL, quantL] at h
    obtain ⟨s, hs, h⟩ := bind_ok.1 h
    have hg := hf v List.mem_cons_self s hs
    cases s with
    | true => cases pure_ok.1 h; simp [evalExistsList, hg]
    | false =>
      simp only [evalExistsList, hg]
      exact quantL_exists (fun u hu => hf u (List.mem_cons_of_mem _ hu)) h

/-- The body of a binder at one element of the domain, as a truth value. -/
theorem SimE.atElem (hd : σ.length < N) (hb : SimE cfg T φ N (some x :: σ) body xb) {m : Nat} {c : Ctx}
    {fuel : Nat} {δ : FnEnv} {ρ : ValEnv} {env : Env} (hR : Rel cfg T φ N σ c fuel δ ρ env) {v : Val} (hv : Canon v)
    {s : Bool} (h : (evalF m c fuel (env.put σ.length (enc v)) xb >>= SpockIR.Val.asBool) = .ok s) :
    evalM cfg δ (ρ.extend x v) body = .ok (.bool s) := by
  obtain ⟨u, hu, hs⟩ := bind_ok.1 h
  exact hb.bool (hR.put_fresh hd x hv) (by rw [hu, asBool_ok.1 hs])

theorem sim_forallIn (hd : σ.length < N) (hdom : SimE cfg T φ N σ dom xd)
    (hb : SimE cfg T φ N (some x :: σ) body xb) :
    SimE cfg T φ N σ (.forallIn x dom body) (mk (.quant false (over σ.length xd) xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, m', xs, r, h1, h2, rfl⟩ := inv_quant1 h
  obtain ⟨l, hl, hcl, hil, rfl⟩ := hdom.domain hR h1
  refine ⟨.bool r, ?_, trivial, rfl⟩
  simp only [evalM, hl, sortVals_inc hil]
  exact quantL_forall (fun v hv s hs => hb.atElem hd hR (canonL_iff.1 hcl v hv) hs) h2

theorem sim_existsIn (hd : σ.length < N) (hdom : SimE cfg T φ N σ dom xd)
    (hb : SimE cfg T φ N (some x :: σ) body xb) :
    SimE cfg T φ N σ (.existsIn x dom body) (mk (.quant true (over σ.length xd) xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, m', xs, r, h1, h2, rfl⟩ := inv_quant1 h
  obtain ⟨l, hl, hcl, hil, rfl⟩ := hdom.domain hR h1
  refine ⟨.bool r, ?_, trivial, rfl⟩
  simp only [evalM, hl, sortVals_inc hil]
  exact quantL_exists (fun v hv s hs => hb.atElem hd hR (canonL_iff.1 hcl v hv) hs) h2

/-- A filtered comprehension's values, element by element. -/
theorem flatM_comp {f : SpockIR.Val → M (List SpockIR.Val)} {gp gb : Val → EvalRes} :
    ∀ {l : List Val} {vals : List SpockIR.Val},
      (∀ v ∈ l, ∀ r, f (enc v) = .ok r → (gp v = .ok (.bool false) ∧ r = []) ∨
        ∃ u, gp v = .ok (.bool true) ∧ gb v = .ok u ∧ Canon u ∧ r = [enc u]) →
      flatM f (encL l) = .ok vals →
      ∃ ys, evalCompList gp gb l = some ys ∧ CanonL ys ∧ vals = encL ys
  | [], _, _, h => by cases pure_ok.1 h; exact ⟨[], rfl, trivial, rfl⟩
  | v :: l, vals, hf, h => by
    simp only [encL, flatM] at h
    obtain ⟨r, hr, h⟩ := bind_ok.1 h
    obtain ⟨rest, hrest, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨ys, hys, hc, rfl⟩ := flatM_comp (fun u hu => hf u (List.mem_cons_of_mem _ hu)) hrest
    rcases hf v List.mem_cons_self r hr with ⟨hp, rfl⟩ | ⟨u, hp, hb, hu, rfl⟩
    · exact ⟨ys, by simp [evalCompList, hp, hys], hc, rfl⟩
    · exact ⟨u :: ys, by simp [evalCompList, hp, hb, hys], ⟨hu, hc⟩, rfl⟩

theorem sim_comp {pred : Expr} {xp : SpockIR.Expr} (hd : σ.length < N)
    (hdom : SimE cfg T φ N σ dom xd) (hp : SimE cfg T φ N (some x :: σ) pred xp)
    (hb : SimE cfg T φ N (some x :: σ) body xb) :
    SimE cfg T φ N σ (.comp x dom pred body) (mk (.setOf (over σ.length xd) (some xp) xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, m', xs, vals, h1, h2, rfl⟩ := inv_setOf1 h
  obtain ⟨l, hl, hcl, hil, rfl⟩ := hdom.domain hR h1
  obtain ⟨ys, hys, hc, rfl⟩ := flatM_comp (gp := fun v => evalM cfg δ (ρ.extend x v) pred)
    (gb := fun v => evalM cfg δ (ρ.extend x v) body) (fun v hv r hr => by
      have hcv := canonL_iff.1 hcl v hv
      have hR' := hR.put_fresh hd x hcv
      obtain ⟨pv, hpv, hr⟩ := bind_ok.1 hr
      obtain ⟨s, hs, hr⟩ := bind_ok.1 hr
      have hpred := hp.bool hR' (by rw [hpv, asBool_ok.1 hs])
      cases s with
      | false => exact Or.inl ⟨hpred, (pure_ok.1 hr).symm⟩
      | true =>
        simp only [↓reduceIte] at hr
        obtain ⟨bw, hbw, hr⟩ := bind_ok.1 hr
        obtain ⟨u, hu, hcu, rfl⟩ := hb _ _ _ _ _ _ _ hR' hbw
        exact Or.inr ⟨u, hpred, hu, hcu, (pure_ok.1 hr).symm⟩) h2
  exact ⟨.set (canonSet ys), by simp [evalM, hl, hys], canon_set hc, by rw [enc, normSet_enc hc]⟩

/-- A map comprehension's entries, key by key: each key is above those already put. -/
theorem putM_mapOf {f : SpockIR.Val → M SpockIR.Val} {g : Val → EvalRes} :
    ∀ {l : List Val} {acc : List (Val × Val)} {out : List (SpockIR.Val × SpockIR.Val)},
      (∀ v ∈ l, Canon v ∧ ∀ r, f (enc v) = .ok r → ∃ u, g v = .ok u ∧ Canon u ∧ r = enc u) →
      CanonP acc → Inc (acc.map Prod.fst ++ l) → putM f (encL l) (encP acc) = .ok out →
      ∃ es, evalMapOfList g l = some es ∧ CanonP (acc ++ es) ∧ IncK (acc ++ es) ∧
        out = encP (acc ++ es)
  | [], acc, _, _, hc, hi, h => by
    cases pure_ok.1 h
    exact ⟨[], rfl, by simpa using hc, by simpa [List.pairwise_map] using hi, by simp⟩
  | v :: l, acc, out, hf, hc, hi, h => by
    simp only [encL, putM] at h
    obtain ⟨r, hr, h⟩ := bind_ok.1 h
    obtain ⟨hv, hfv⟩ := hf v List.mem_cons_self
    obtain ⟨u, hu, hcu, rfl⟩ := hfv r hr
    have hi' := List.pairwise_append.1 hi
    have hacc : IncK acc := List.pairwise_map.1 hi'.1
    have hlt : ∀ q ∈ acc, Val.cmp q.1 v = .lt := fun q hq =>
      hi'.2.2 q.1 (List.mem_map_of_mem hq) v List.mem_cons_self
    rw [put_enc hv hc hacc, updateMapEntries_last u hacc hlt] at h
    obtain ⟨es, hes, hce, hie, rfl⟩ := putM_mapOf (g := g)
      (fun z hz => hf z (List.mem_cons_of_mem _ hz))
      (canonP_iff.2 fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · exact canonP_iff.1 hc p hp
        · cases List.mem_singleton.1 hp; exact ⟨hv, hcu⟩)
      (by simpa using hi) h
    exact ⟨(v, u) :: es, by simp [evalMapOfList, hu, hes], by simpa using hce,
      by simpa using hie, by simp⟩

theorem sim_mapOf (hd : σ.length < N) (hdom : SimE cfg T φ N σ dom xd)
    (hb : SimE cfg T φ N (some x :: σ) body xb) :
    SimE cfg T φ N σ (.mapOf x dom body) (mk (.mapOf σ.length (.set xd) xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, m', xs, out, h1, h2, rfl⟩ := inv_mapOf h
  obtain ⟨l, hl, hcl, hil, rfl⟩ := hdom.domain hR h1
  obtain ⟨es, hes, hc, hi, rfl⟩ := putM_mapOf (acc := [])
    (g := fun v => evalM cfg δ (ρ.extend x v) body) (fun v hv =>
      have hcv := canonL_iff.1 hcl v hv
      ⟨hcv, fun r hr => by
        obtain ⟨u, hu, hcu, rfl⟩ := hb _ _ _ _ _ _ _ (hR.put_fresh hd x hcv) hr
        exact ⟨u, hu, hcu, rfl⟩⟩) trivial (by simpa using hil) h2
  rw [List.nil_append] at hc hi
  exact ⟨.map es, by simp [evalM, hl, canonSet_inc hil, hes, sortEntries_incK hi], ⟨hc, hi⟩, by
    simp [enc]⟩

/-- The first element a predicate accepts, in the set's order. -/
theorem findM_choose {f : SpockIR.Val → M Bool} {g : Val → EvalRes} :
    ∀ {l : List Val} {w : SpockIR.Val},
      (∀ v ∈ l, ∀ s, f (enc v) = .ok s → g v = .ok (.bool s)) →
      (encL l).findM? f = .ok (some w) → ∃ v ∈ l, evalChooseSorted g l = .ok v ∧ enc v = w
  | [], _, _, h => by cases pure_ok.1 h
  | v :: l, w, hf, h => by
    simp only [encL, List.findM?] at h
    obtain ⟨s, hs, h⟩ := bind_ok.1 h
    have hg := hf v List.mem_cons_self s hs
    cases s with
    | true => cases pure_ok.1 h; exact ⟨v, List.mem_cons_self, by simp [evalChooseSorted, hg], rfl⟩
    | false =>
      obtain ⟨u, hu, hc, rfl⟩ := findM_choose (g := g)
        (fun z hz => hf z (List.mem_cons_of_mem _ hz)) h
      exact ⟨u, List.mem_cons_of_mem _ hu, by simp [evalChooseSorted, hg, hc], rfl⟩

theorem sim_choose (hd : σ.length < N) (hdom : SimE cfg T φ N σ dom xd)
    (hb : SimE cfg T φ N (some x :: σ) body xb) :
    SimE cfg T φ N σ (.choose x dom body) (mk (.choose σ.length (.set xd) xb)) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨m, m', xs, h1, h2⟩ := inv_choose h
  obtain ⟨l, hl, hcl, hil, rfl⟩ := hdom.domain hR h1
  obtain ⟨v, hv, hc, rfl⟩ := findM_choose (g := fun v => evalM cfg δ (ρ.extend x v) body)
    (fun v hv s hs => hb.atElem hd hR (canonL_iff.1 hcl v hv) hs) h2
  exact ⟨v, by simp [evalM, hl, sortVals_inc hil, hc], canonL_iff.1 hcl v hv, rfl⟩

end binders

/-! ### Every lowered constructor -/

theorem bin_some {op : SpockIR.BinOp} {a b : Option SpockIR.Expr} {x : SpockIR.Expr}
    (h : bin op a b = some x) : ∃ xa xb, a = some xa ∧ b = some xb ∧ x = mk (.binary op xa xb) := by
  cases a <;> cases b <;> simp [bin] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

theorem un_some {b : SpockIR.Builtin} {a : Option SpockIR.Expr} {x : SpockIR.Expr}
    (h : un b a = some x) : ∃ xa, a = some xa ∧ x = mk (.builtin b [xa]) := by
  cases a <;> simp [un] at h
  exact ⟨_, rfl, h.symm⟩

/-! ### Recursive functions -/

section rec
variable {f x : Var} {body e a : Expr} {k : Nat} {xe xa : SpockIR.Expr}

theorem sim_call {j : SpockIR.FnId} (hk : φ.find f = some j) (ha : SimE cfg T φ N σ a xa) :
    SimE cfg T φ N σ (.call f a) (mk (.call j [xa])) := by
  intro n c fuel δ ρ env w hR h
  obtain ⟨g, hg, fn, hf, hrec, hb⟩ := hR.fns f j hk
  obtain ⟨m, m', y, hy, hpos, hbody⟩ := inv_call1 hf hrec h
  obtain ⟨va, hva, hca, rfl⟩ := ha _ _ _ _ _ _ _ hR hy
  obtain ⟨r, hr, hcr, rfl⟩ := hb m' (fuel - 1) va w (by omega) hca hbody
  exact ⟨r, by simp [evalM, hva, hg, hr], hcr, rfl⟩

/-- The scope of a recursive function's body: the function and its parameter. -/
theorem rel_body {c : Ctx} {fuel : Nat} {δ : FnEnv} {ρ : ValEnv} {g : Val → EvalRes} {v : Val}
    (ht : TableIn N T c) (hN : 0 < N) (hd : T = [] ∨ fuel ≤ cfg.fuel)
    (hg : FnRel c fuel g (fnBase + k)) (hv : Canon v) :
    Rel cfg T [(f, fnBase + k)] N [some x] c fuel (δ.extend f g) (ρ.extend x v)
      (SpockIR.Env.ofArgs [enc v] N) := by
  have he : SpockIR.Env.ofArgs [enc v] N = (Env.new N).put 0 (enc v) := by
    simp [SpockIR.Env.ofArgs, List.zipIdx]
  rw [he]
  refine ⟨(EnvRel.nil N ρ).put_fresh hN x hv, fun f' k' hf' => ?_, ht, hd⟩
  simp only [FnScope.find] at hf'
  split at hf'
  · next e => cases hf'; exact ⟨g, by simp [FnEnv.extend, e], hg⟩
  · cases hf'

/-- **A recursive function unfolded `j` deep answers as its IR function does on `j` of the
IR's recursion depth.** By induction on the depth, from the simulation of the body. -/
theorem fnRel_unfold (hT : T[k]? = some (f, x, body))
    (hb : ∀ {fb}, lowerE N T [(f, fnBase + k)] [some x] body = some fb →
      SimE cfg T [(f, fnBase + k)] N [some x] body fb)
    {c : Ctx} (ht : TableIn N T c) {δ : FnEnv} {ρ : ValEnv} : ∀ j, j ≤ cfg.fuel →
    FnRel c j (unfold (fun g v => evalM cfg (δ.extend f g) (ρ.extend x v) body) j)
      (fnBase + k) := by
  obtain ⟨fn, fb, hfn, hrec, hlen, hN, hfb, hlow⟩ := ht k f x body hT
  intro j
  induction j with
  | zero => exact fun _ => ⟨fn, hfn, hrec, fun n fuel v w hl => absurd hl (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hj
    refine ⟨fn, hfn, hrec, fun n fuel v w hl hv hev => ?_⟩
    rw [hlen, hfb] at hev
    exact hb hlow n c fuel _ _ _ w
      (rel_body ht hN (Or.inr (by omega)) ((ih (by omega)).mono (by omega)) hv) hev

theorem sim_letRec (hT : T[k]? = some (f, x, body))
    (hb : ∀ {fb}, lowerE N T [(f, fnBase + k)] [some x] body = some fb →
      SimE cfg T [(f, fnBase + k)] N [some x] body fb)
    (he : SimE cfg T ((f, fnBase + k) :: φ) N σ e xe) :
    SimE cfg T φ N σ (.letRec f x body e) xe := by
  intro n c fuel δ ρ env w hR h
  have hfuel : fuel ≤ cfg.fuel := by
    rcases hR.depth with h0 | h0
    · subst h0; simp at hT
    · exact h0
  have hrel := (fnRel_unfold hT hb hR.table (δ := δ) (ρ := ρ) cfg.fuel (Nat.le_refl _)).mono hfuel
  refine he n c fuel _ ρ env w ⟨hR.env, fun f' k' hf' => ?_, hR.table, hR.depth⟩ h
  simp only [FnScope.find] at hf'
  split at hf'
  · next e => cases hf'; exact ⟨_, by simp [FnEnv.extend, e], hrel⟩
  · next e =>
    obtain ⟨g, hg, hr⟩ := hR.fns f' k' hf'
    exact ⟨g, by simp [FnEnv.extend, Ne.symm e, hg], hr⟩

end rec

/-- **The simulation of expressions**, for every constructor `lowerE` lowers. -/
theorem sim_e {cfg : Cfg} {T : RecTable} {N : Nat} : ∀ (e : Expr) {φ : FnScope} {σ : Scope} {x : SpockIR.Expr},
    lowerE N T φ σ e = some x → SimE cfg T φ N σ e x := by
  intro e
  induction e with
  | var y =>
    intro φ σ x h
    simp only [lowerE, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    exact sim_var hl
  | boolLit b => intro φ σ x h; cases h; exact sim_boolLit
  | intLit k => intro φ σ x h; cases h; exact sim_intLit
  | atomLit a => intro φ σ x h; cases h; exact sim_atomLit
  | bvLit | bvArith | bvDivRem | bvBitwise | bvNot | bvCmp | bvCast | bvToInt =>
    intro φ σ x h; simp [lowerE] at h
  | not e ih =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact sim_not (ih ha)
  | and a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_and (iha ha) (ihb hb)
  | or a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_or (iha ha) (ihb hb)
  | imp a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_imp (iha ha) (ihb hb)
  | ite c t e ihc iht ihe =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨xc, hc, xt, ht, xe, he, rfl⟩ := h
    exact sim_ite (ihc hc) (iht ht) (ihe he)
  | eq a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_eq (iha ha) (ihb hb)
  | add a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_add (iha ha) (ihb hb)
  | sub a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_sub (iha ha) (ihb hb)
  | mul a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_mul (iha ha) (ihb hb)
  | div a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_div (iha ha) (ihb hb)
  | mod a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_mod (iha ha) (ihb hb)
  | lt a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_lt (iha ha) (ihb hb)
  | le a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_le (iha ha) (ihb hb)
  | letIn y e₁ e₂ ih₁ ih₂ =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Scope.fresh_some] at h
    obtain ⟨d, ⟨rfl, hd⟩, xa, ha, xb, hb, rfl⟩ := h
    exact sim_letIn hd (ih₁ ha) (ih₂ hb)
  | pair a b iha ihb =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨xa, ha, xb, hb, rfl⟩ := h
    exact sim_pair (iha ha) (ihb hb)
  | fst e ih =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact sim_fst (ih ha)
  | snd e ih =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact sim_snd (ih ha)
  | inl e ih =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact sim_inl (ih ha)
  | inr e ih =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact sim_inr (ih ha)
  | matchSum s y eL z eR ihs ihl ihr =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Scope.fresh_some] at h
    obtain ⟨d, ⟨rfl, hd⟩, xs, hs, xl, hl, xr, hr, rfl⟩ := h
    exact sim_matchSum hd (ihs hs) (ihl hl) (ihr hr)
  | setEmpty => intro φ σ x h; cases h; exact sim_setEmpty
  | setInsert e es ihe ihes =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    obtain ⟨xe, he, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact sim_setInsert (ihe he) (ihes hb)
  | rangeSet lo hi ihl ihh =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨xa, ha, xb, hb, rfl⟩ := h
    exact sim_rangeSet (ihl ha) (ihh hb)
  | mem a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    obtain ⟨xe, he, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact sim_mem (iha he) (ihb hb)
  | setUnion a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_setUnion (iha ha) (ihb hb)
  | setInter a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_setInter (iha ha) (ihb hb)
  | setDiff a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_setDiff (iha ha) (ihb hb)
  | mapEmpty => intro φ σ x h; cases h; exact sim_mapEmpty
  | mapIdx m k ihm ihk =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Scope.fresh_some] at h
    obtain ⟨d, ⟨rfl, hd⟩, xm, hm, xk, hk, rfl⟩ := h
    exact sim_mapIdx hd (ihm hm) (ihk hk)
  | mapUpdate m k v ihm ihk ihv =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Scope.fresh_some] at h
    obtain ⟨d, ⟨rfl, hd⟩, xm, hm, xk, hk, xv, hv, rfl⟩ := h
    exact sim_mapUpdate hd (ihm hm) (ihk hk) (ihv hv)
  | mapDom m ih =>
    intro φ σ x h
    obtain ⟨xa, ha, rfl⟩ := un_some h
    exact sim_mapDom (ih ha)
  | setCard e ih =>
    intro φ σ x h
    obtain ⟨xa, ha, rfl⟩ := un_some h
    obtain ⟨xe, he, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact sim_setCard (ih he)
  | bigUnion e ih =>
    intro φ σ x h
    obtain ⟨xa, ha, rfl⟩ := un_some h
    exact sim_bigUnion (ih ha)
  | powerset e ih =>
    intro φ σ x h
    obtain ⟨xa, ha, rfl⟩ := un_some h
    exact sim_powerset (ih ha)
  | setMaps d r ihd ihr =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨xa, ha, xb, hb, rfl⟩ := h
    exact sim_setMaps (ihd ha) (ihr hb)
  | seqEmpty => intro φ σ x h; cases h; exact sim_seqEmpty
  | seqSingle e ih =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact sim_seqSingle (ih ha)
  | head e ih =>
    intro φ σ x h
    obtain ⟨xa, ha, rfl⟩ := un_some h
    exact sim_head (ih ha)
  | tail e ih =>
    intro φ σ x h
    obtain ⟨xa, ha, rfl⟩ := un_some h
    exact sim_tail (ih ha)
  | seqAppend a b iha ihb =>
    intro φ σ x h
    obtain ⟨xa, xb, ha, hb, rfl⟩ := bin_some h
    exact sim_seqAppend (iha ha) (ihb hb)
  | seqLen e ih =>
    intro φ σ x h
    obtain ⟨xa, ha, rfl⟩ := un_some h
    obtain ⟨xe, he, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact sim_seqLen (ih he)
  | seqIdx s i ihs ihi =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨xa, ha, xb, hb, rfl⟩ := h
    exact sim_seqIdx (ihs ha) (ihi hb)
  | seqSlice s lo hi ihs ihl ihh =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨xa, ha, xb, hb, xd, hd, rfl⟩ := h
    exact sim_seqSlice (ihs ha) (ihl hb) (ihh hd)
  | forallIn y dom body ihd ihb =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Scope.fresh_some] at h
    obtain ⟨d, ⟨rfl, hd⟩, xd, hdom, xb, hb, rfl⟩ := h
    exact sim_forallIn hd (ihd hdom) (ihb hb)
  | existsIn y dom body ihd ihb =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Scope.fresh_some] at h
    obtain ⟨d, ⟨rfl, hd⟩, xd, hdom, xb, hb, rfl⟩ := h
    exact sim_existsIn hd (ihd hdom) (ihb hb)
  | comp y dom pred body ihd ihp ihb =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Scope.fresh_some] at h
    obtain ⟨d, ⟨rfl, hd⟩, xd, hdom, xp, hp, xb, hb, rfl⟩ := h
    exact sim_comp hd (ihd hdom) (ihp hp) (ihb hb)

  | mapOf y dom body ihd ihb =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Scope.fresh_some] at h
    obtain ⟨d, ⟨rfl, hd⟩, xd, hdom, xb, hb, rfl⟩ := h
    exact sim_mapOf hd (ihd hdom) (ihb hb)
  | choose y dom pred ihd ihb =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Scope.fresh_some] at h
    obtain ⟨d, ⟨rfl, hd⟩, xd, hdom, xb, hb, rfl⟩ := h
    exact sim_choose hd (ihd hdom) (ihb hb)
  | call f a ih =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨k, hk, xa, ha, rfl⟩ := h
    exact sim_call hk (ih ha)
  | letRec f y body e ihb ihe =>
    intro φ σ x h
    simp only [lowerE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, he⟩ := h
    exact sim_letRec (RecTable.find_get hk) (fun hb => ihb hb) (ihe he)

end Pipeline.IR
