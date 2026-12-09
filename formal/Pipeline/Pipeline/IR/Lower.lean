import Pipeline.IR.Values
import Pipeline.IR.Inv

/-!
# The lowering Typed TLA → `spock_ir`

`lowerE` and `lowerA` translate a Typed TLA expression and action to an IR expression and step.
They return `none` on an unbound variable, on a constructor the simulation does not cover (bit
vectors), and when a binder would need more than `N` locals.

A variable's local is its depth in the `Scope`. `EnvRel` relates a Typed TLA environment to an
IR frame of `N` locals under a scope: every variable in scope has a canonical value whose
encoding is in its local.

Where the IR's operation accepts more than Typed TLA's, the lowering is strict, so that an IR
answer is always a Typed TLA answer:

* `mem` is `subset (set [x]) c`: the IR's `mem` also searches sequences and map keys;
* a map index or update first takes the map's `keys` (`guardMap`): the IR's `index` and
  `update` also work on sequences;
* `seqLen` and `seqIdx` concatenate the empty sequence first (`guardSeq`): the IR's `len` also
  measures sets and maps, and `index` also reads maps.
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (LocalId ExprKind BinOp Step Env)

/-- The variables in scope, innermost first; `none` is a temporary of the lowering. -/
abbrev Scope := List (Option Var)

namespace Scope

/-- The local of the innermost binding of `x`: its depth. -/
def find (x : Var) : Scope → Option LocalId
  | [] => none
  | y :: σ => if y = some x then some σ.length else find x σ

/-- The next local, when the frame has room for it. -/
def fresh (N : Nat) (σ : Scope) : Option LocalId := if σ.length < N then some σ.length else none

theorem find_lt {x : Var} {l : LocalId} : ∀ {σ : Scope}, find x σ = some l → l < σ.length
  | [], h => by simp [find] at h
  | y :: σ, h => by
    simp only [find] at h
    split at h
    · cases h; simp
    · exact Nat.lt_succ_of_lt (find_lt h)

theorem fresh_some {N : Nat} {σ : Scope} {d : LocalId} :
    fresh N σ = some d ↔ d = σ.length ∧ σ.length < N := by
  unfold fresh; split <;> simp_all [eq_comm]

end Scope

/-- A Typed TLA environment and an IR frame of `N` locals agree on the variables in scope. -/
structure EnvRel (N : Nat) (σ : Scope) (ρ : ValEnv) (env : Env) : Prop where
  size : env.size = N
  get : ∀ x l, σ.find x = some l → ∃ v, ρ x = some v ∧ Canon v ∧ env[l]? = some (enc v)

namespace EnvRel

variable {N : Nat} {σ : Scope} {ρ : ValEnv} {env : Env}

theorem empty (N : Nat) : EnvRel N [] (fun _ => none) (Env.new N) :=
  ⟨by simp [Env.new], fun _ _ h => by simp [Scope.find] at h⟩

/-- The local a binder writes holds what was written. -/
theorem get_put (h : EnvRel N σ ρ env) (hN : σ.length < N) (w : SpockIR.Val) :
    (env.put σ.length w)[σ.length]? = some w := by
  simp [Env.put, Array.set!, h.size, hN]

theorem get_put_ne (w : SpockIR.Val) {l : LocalId} (hl : l < σ.length) :
    (env.put σ.length w)[l]? = env[l]? := by
  have : σ.length ≠ l := Nat.ne_of_gt hl
  simp [Env.put, Array.set!, this]

/-- **Binding a fresh variable** keeps the environments related. -/
theorem put_fresh (h : EnvRel N σ ρ env) (hN : σ.length < N) (x : Var) {v : Val}
    (hv : Canon v) : EnvRel N (some x :: σ) (ρ.extend x v) (env.put σ.length (enc v)) where
  size := by simp [Env.put, Array.set!, h.size]
  get y l hy := by
    simp only [Scope.find, Option.some.injEq] at hy
    by_cases e : x = y
    · subst e
      simp only [↓reduceIte, Option.some.injEq] at hy
      subst hy
      exact ⟨v, by simp [ValEnv.extend], hv, h.get_put hN _⟩
    · simp only [e, ↓reduceIte] at hy
      obtain ⟨u, hu, hc, hl⟩ := h.get y l hy
      have : ¬ y = x := fun e' => e e'.symm
      exact ⟨u, by simp [ValEnv.extend, this, hu], hc, by rw [get_put_ne _ (Scope.find_lt hy), hl]⟩

/-- A temporary of the lowering is no variable's local. -/
theorem put_temp (h : EnvRel N σ ρ env) (w : SpockIR.Val) :
    EnvRel N (none :: σ) ρ (env.put σ.length w) where
  size := by simp [Env.put, Array.set!, h.size]
  get y l hy := by
    simp only [Scope.find, reduceCtorEq, ↓reduceIte] at hy
    obtain ⟨u, hu, hc, hl⟩ := h.get y l hy
    exact ⟨u, hu, hc, by rw [get_put_ne _ (Scope.find_lt hy), hl]⟩

end EnvRel

/-- `e`, after checking that local `d`'s value `m` is a map. -/
def guardMap (d : LocalId) (m e : SpockIR.Expr) : SpockIR.Expr :=
  mk (.let_ d m (mk (.component (mk (.tuple [e, mk (.builtin .keys [mk (.local_ d)])])) 0)))

/-- `e`, after checking that it is a sequence. -/
def guardSeq (e : SpockIR.Expr) : SpockIR.Expr := mk (.binary .concat e (mk (.seq [])))

/-- A strict binary operator on two lowered operands. -/
def bin (op : BinOp) (a b : Option SpockIR.Expr) : Option SpockIR.Expr := do
  pure (mk (.binary op (← a) (← b)))

/-- A built-in on one lowered argument. -/
def un (b : SpockIR.Builtin) (a : Option SpockIR.Expr) : Option SpockIR.Expr := do
  pure (mk (.builtin b [← a]))

/-- A singleton set literal. -/
def single (a : SpockIR.Expr) : SpockIR.Expr := mk (.set [a])

/-- A quantifier or comprehension binder over a set. -/
def over (d : LocalId) (dom : SpockIR.Expr) : List (LocalId × SpockIR.Domain) := [(d, .set dom)]

/-- **The lowering of expressions.** -/
def lowerE (N : Nat) : Scope → Expr → Option SpockIR.Expr
  | σ, .var x => (σ.find x).map fun l => mk (.local_ l)
  | _, .boolLit b => some (mk (.bool b))
  | _, .intLit k => some (mk (.int k))
  | _, .atomLit a => some (mk (.atom (blockOf a) a))
  | σ, .not e => do pure (mk (.unary .not (← lowerE N σ e)))
  | σ, .and a b => bin .and (lowerE N σ a) (lowerE N σ b)
  | σ, .or a b => bin .or (lowerE N σ a) (lowerE N σ b)
  | σ, .imp a b => bin .implies (lowerE N σ a) (lowerE N σ b)
  | σ, .ite c t e => do
    pure (mk (.ite (← lowerE N σ c) (← lowerE N σ t) (← lowerE N σ e)))
  | σ, .eq a b => bin .eq (lowerE N σ a) (lowerE N σ b)
  | σ, .add a b => bin .add (lowerE N σ a) (lowerE N σ b)
  | σ, .sub a b => bin .sub (lowerE N σ a) (lowerE N σ b)
  | σ, .mul a b => bin .mul (lowerE N σ a) (lowerE N σ b)
  | σ, .div a b => bin .div (lowerE N σ a) (lowerE N σ b)
  | σ, .mod a b => bin .rem (lowerE N σ a) (lowerE N σ b)
  | σ, .lt a b => bin .lt (lowerE N σ a) (lowerE N σ b)
  | σ, .le a b => bin .le (lowerE N σ a) (lowerE N σ b)
  | σ, .letIn x e₁ e₂ => do
    let d ← σ.fresh N
    pure (mk (.let_ d (← lowerE N σ e₁) (← lowerE N (some x :: σ) e₂)))
  | σ, .pair a b => do pure (mk (.tuple [← lowerE N σ a, ← lowerE N σ b]))
  | σ, .fst e => do pure (mk (.component (← lowerE N σ e) 0))
  | σ, .snd e => do pure (mk (.component (← lowerE N σ e) 1))
  | σ, .inl e => do pure (mk (.ctor 0 0 [← lowerE N σ e]))
  | σ, .inr e => do pure (mk (.ctor 0 1 [← lowerE N σ e]))
  | σ, .matchSum s x eL y eR => do
    let d ← σ.fresh N
    pure (mk (.match_ (← lowerE N σ s)
      [(.ctor 0 0 [.bind d], ← lowerE N (some x :: σ) eL),
       (.ctor 0 1 [.bind d], ← lowerE N (some y :: σ) eR)]))
  | _, .setEmpty => some (mk (.set []))
  | σ, .setInsert e es => bin .union ((lowerE N σ e).map single) (lowerE N σ es)
  | σ, .rangeSet lo hi => do
    pure (mk (.builtin .rangeSet [← lowerE N σ lo, ← lowerE N σ hi]))
  | σ, .mem a b => bin .subset ((lowerE N σ a).map single) (lowerE N σ b)
  | σ, .setUnion a b => bin .union (lowerE N σ a) (lowerE N σ b)
  | σ, .setInter a b => bin .intersect (lowerE N σ a) (lowerE N σ b)
  | σ, .setDiff a b => bin .diff (lowerE N σ a) (lowerE N σ b)
  | _, .mapEmpty => some (mk (.map []))
  | σ, .mapIdx m k => do
    let d ← σ.fresh N
    pure (guardMap d (← lowerE N σ m) (mk (.index (mk (.local_ d)) (← lowerE N (none :: σ) k))))
  | σ, .mapUpdate m k v => do
    let d ← σ.fresh N
    pure (guardMap d (← lowerE N σ m) (mk (.update (mk (.local_ d))
      [([.index (← lowerE N (none :: σ) k)], ← lowerE N (none :: σ) v)])))
  | σ, .mapDom m => un .keys (lowerE N σ m)
  | _, .seqEmpty => some (mk (.seq []))
  | σ, .seqSingle e => do pure (mk (.seq [← lowerE N σ e]))
  | σ, .head e => un .head (lowerE N σ e)
  | σ, .tail e => un .tail (lowerE N σ e)
  | σ, .seqAppend a b => bin .concat (lowerE N σ a) (lowerE N σ b)
  | σ, .seqLen e => un .len ((lowerE N σ e).map guardSeq)
  | σ, .seqIdx s i => do
    pure (mk (.index (guardSeq (← lowerE N σ s)) (← lowerE N σ i)))
  | σ, .seqSlice s lo hi => do
    pure (mk (.builtin .slice [← lowerE N σ s, ← lowerE N σ lo, ← lowerE N σ hi]))
  | σ, .forallIn x dom body => do
    let d ← σ.fresh N
    pure (mk (.quant false (over d (← lowerE N σ dom)) (← lowerE N (some x :: σ) body)))
  | σ, .existsIn x dom body => do
    let d ← σ.fresh N
    pure (mk (.quant true (over d (← lowerE N σ dom)) (← lowerE N (some x :: σ) body)))
  | σ, .comp x dom pred body => do
    let d ← σ.fresh N
    pure (mk (.setOf (over d (← lowerE N σ dom)) (some (← lowerE N (some x :: σ) pred))
      (← lowerE N (some x :: σ) body)))
  | σ, .mapOf x dom body => do
    let d ← σ.fresh N
    pure (mk (.mapOf d (.set (← lowerE N σ dom)) (← lowerE N (some x :: σ) body)))
  | σ, .choose x dom pred => do
    let d ← σ.fresh N
    pure (mk (.choose d (.set (← lowerE N σ dom)) (← lowerE N (some x :: σ) pred)))
  | _, .bvLit .. | _, .bvArith .. | _, .bvDivRem .. | _, .bvBitwise .. | _, .bvNot _
  | _, .bvCmp .. => none

mutual
/-- **The lowering of actions.** `req` is an `ite` whose other branch is `stop`. -/
def lowerA (N : Nat) : Scope → Action → Option Step
  | σ, .ret e => (lowerE N σ e).map .yield
  | σ, .letAct x e a => do
    let d ← σ.fresh N
    pure (.let_ d (← lowerE N σ e) (← lowerA N (some x :: σ) a))
  | σ, .req c a => do pure (.ite (← lowerE N σ c) (← lowerA N σ a) .stop)
  | σ, .any bs => (lowerAs N σ bs).map .any
  | σ, .oneOf x dom a => do
    let d ← σ.fresh N
    pure (.oneOf d (.set (← lowerE N σ dom)) (← lowerA N (some x :: σ) a))
def lowerAs (N : Nat) : Scope → List Action → Option (List Step)
  | _, [] => some []
  | σ, a :: as => do pure ((← lowerA N σ a) :: (← lowerAs N σ as))
end

end Pipeline.IR
