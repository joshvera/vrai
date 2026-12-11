import Pipeline.IR.Values
import Pipeline.IR.Inv

/-!
# The lowering Typed TLA → `spock_ir`

`lowerE` and `lowerA` translate a Typed TLA expression and action to an IR expression and step.
They return `none` on an unbound variable, on a constructor the simulation does not cover (bit
vectors), when a binder would need more than `N` locals, on a call of a function that is not
in scope, and on a `letRec` that is not in the table `T` of the model's recursive functions.
A `letRec` lowers to its body's place in that table, a call to the IR's call of that function.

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

/-- No variable in scope: any environment and a fresh frame. -/
theorem nil (N : Nat) (ρ : ValEnv) : EnvRel N [] ρ (Env.new N) :=
  ⟨by simp [Env.new], fun _ _ h => by simp [Scope.find] at h⟩

theorem empty (N : Nat) : EnvRel N [] (fun _ => none) (Env.new N) := nil N _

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

/-- `e`, after checking that it is a set. -/
def guardSet (e : SpockIR.Expr) : SpockIR.Expr := mk (.binary .diff e (mk (.set [])))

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

/-- The recursive functions of a model: the name, the parameter and the body of each `letRec`.
Entry `k` is the IR function `fnBase + k`. The table is a parameter of the lowering, which looks
a `letRec` up in it, so the lowering allocates nothing and keeps no state. -/
abbrev RecTable := List (Var × Var × Expr)

/-- The IR functions before the recursive ones: the assumptions and the invariants. -/
def fnBase : SpockIR.FnId := 2

namespace RecTable

/-- The first entry equal to `d`. -/
def find (d : Var × Var × Expr) : RecTable → Option Nat
  | [] => none
  | e :: T => if e = d then some 0 else (find d T).map (· + 1)

theorem find_get {d : Var × Var × Expr} : ∀ {T : RecTable} {k : Nat}, find d T = some k →
    T[k]? = some d
  | [], _, h => by simp [find] at h
  | e :: T, k, h => by
    simp only [find] at h
    split at h
    · next he => cases h; simp [he]
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
      simpa using find_get hj

end RecTable

/-- The recursive functions in scope, innermost first, each with its IR function. -/
abbrev FnScope := List (Var × SpockIR.FnId)

/-- The IR function of the innermost binding of `f`. -/
def FnScope.find (f : Var) : FnScope → Option SpockIR.FnId
  | [] => none
  | (g, k) :: φ => if g = f then some k else find f φ

/-- **The lowering of expressions.** -/
def lowerE (N : Nat) (T : RecTable) : FnScope → Scope → Expr → Option SpockIR.Expr
  | φ, σ, .var x => (σ.find x).map fun l => mk (.local_ l)
  | _, _, .boolLit b => some (mk (.bool b))
  | _, _, .intLit k => some (mk (.int k))
  | _, _, .atomLit a => some (mk (.atom (blockOf a) a))
  | φ, σ, .not e => do pure (mk (.unary .not (← lowerE N T φ σ e)))
  | φ, σ, .and a b => bin .and (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .or a b => bin .or (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .imp a b => bin .implies (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .ite c t e => do
    pure (mk (.ite (← lowerE N T φ σ c) (← lowerE N T φ σ t) (← lowerE N T φ σ e)))
  | φ, σ, .eq a b => bin .eq (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .add a b => bin .add (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .sub a b => bin .sub (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .mul a b => bin .mul (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .div a b => bin .div (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .mod a b => bin .rem (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .lt a b => bin .lt (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .le a b => bin .le (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .letIn x e₁ e₂ => do
    let d ← σ.fresh N
    pure (mk (.let_ d (← lowerE N T φ σ e₁) (← lowerE N T φ (some x :: σ) e₂)))
  | φ, σ, .pair a b => do pure (mk (.tuple [← lowerE N T φ σ a, ← lowerE N T φ σ b]))
  | φ, σ, .fst e => do pure (mk (.component (← lowerE N T φ σ e) 0))
  | φ, σ, .snd e => do pure (mk (.component (← lowerE N T φ σ e) 1))
  | φ, σ, .inl e => do pure (mk (.ctor 0 0 [← lowerE N T φ σ e]))
  | φ, σ, .inr e => do pure (mk (.ctor 0 1 [← lowerE N T φ σ e]))
  | φ, σ, .matchSum s x eL y eR => do
    let d ← σ.fresh N
    pure (mk (.match_ (← lowerE N T φ σ s)
      [(.ctor 0 0 [.bind d], ← lowerE N T φ (some x :: σ) eL),
       (.ctor 0 1 [.bind d], ← lowerE N T φ (some y :: σ) eR)]))
  | _, _, .setEmpty => some (mk (.set []))
  | φ, σ, .setInsert e es => bin .union ((lowerE N T φ σ e).map single) (lowerE N T φ σ es)
  | φ, σ, .rangeSet lo hi => do
    pure (mk (.builtin .rangeSet [← lowerE N T φ σ lo, ← lowerE N T φ σ hi]))
  | φ, σ, .mem a b => bin .subset ((lowerE N T φ σ a).map single) (lowerE N T φ σ b)
  | φ, σ, .setUnion a b => bin .union (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .setInter a b => bin .intersect (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .setDiff a b => bin .diff (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .setCard e => un .len ((lowerE N T φ σ e).map guardSet)
  | φ, σ, .bigUnion e => un .unionAll (lowerE N T φ σ e)
  | φ, σ, .powerset e => un .subsets (lowerE N T φ σ e)
  | φ, σ, .setMaps d r => do
    pure (mk (.builtin .maps [← lowerE N T φ σ d, ← lowerE N T φ σ r]))
  | _, _, .mapEmpty => some (mk (.map []))
  | φ, σ, .mapIdx m k => do
    let d ← σ.fresh N
    pure (guardMap d (← lowerE N T φ σ m) (mk (.index (mk (.local_ d)) (← lowerE N T φ (none :: σ) k))))
  | φ, σ, .mapUpdate m k v => do
    let d ← σ.fresh N
    pure (guardMap d (← lowerE N T φ σ m) (mk (.update (mk (.local_ d))
      [([.index (← lowerE N T φ (none :: σ) k)], ← lowerE N T φ (none :: σ) v)])))
  | φ, σ, .mapDom m => un .keys (lowerE N T φ σ m)
  | _, _, .seqEmpty => some (mk (.seq []))
  | φ, σ, .seqSingle e => do pure (mk (.seq [← lowerE N T φ σ e]))
  | φ, σ, .head e => un .head (lowerE N T φ σ e)
  | φ, σ, .tail e => un .tail (lowerE N T φ σ e)
  | φ, σ, .seqAppend a b => bin .concat (lowerE N T φ σ a) (lowerE N T φ σ b)
  | φ, σ, .seqLen e => un .len ((lowerE N T φ σ e).map guardSeq)
  | φ, σ, .seqIdx s i => do
    pure (mk (.index (guardSeq (← lowerE N T φ σ s)) (← lowerE N T φ σ i)))
  | φ, σ, .seqSlice s lo hi => do
    pure (mk (.builtin .slice [← lowerE N T φ σ s, ← lowerE N T φ σ lo, ← lowerE N T φ σ hi]))
  | φ, σ, .forallIn x dom body => do
    let d ← σ.fresh N
    pure (mk (.quant false (over d (← lowerE N T φ σ dom)) (← lowerE N T φ (some x :: σ) body)))
  | φ, σ, .existsIn x dom body => do
    let d ← σ.fresh N
    pure (mk (.quant true (over d (← lowerE N T φ σ dom)) (← lowerE N T φ (some x :: σ) body)))
  | φ, σ, .comp x dom pred body => do
    let d ← σ.fresh N
    pure (mk (.setOf (over d (← lowerE N T φ σ dom)) (some (← lowerE N T φ (some x :: σ) pred))
      (← lowerE N T φ (some x :: σ) body)))
  | φ, σ, .mapOf x dom body => do
    let d ← σ.fresh N
    pure (mk (.mapOf d (.set (← lowerE N T φ σ dom)) (← lowerE N T φ (some x :: σ) body)))
  | φ, σ, .choose x dom pred => do
    let d ← σ.fresh N
    pure (mk (.choose d (.set (← lowerE N T φ σ dom)) (← lowerE N T φ (some x :: σ) pred)))
  | φ, σ, .call f arg => do
    let k ← φ.find f
    pure (mk (.call k [← lowerE N T φ σ arg]))
  | φ, σ, .letRec f x body e => do
    let k ← T.find (f, x, body)
    lowerE N T ((f, fnBase + k) :: φ) σ e
  | _, _, .bvLit .. | _, _, .bvArith .. | _, _, .bvDivRem .. | _, _, .bvBitwise .. | _, _, .bvNot _
  | _, _, .bvCmp .. | _, _, .bvCast .. | _, _, .bvToInt _ => none

mutual
/-- **The lowering of actions.** `req` is an `ite` whose other branch is `stop`. -/
def lowerA (N : Nat) (T : RecTable) : Scope → Action → Option Step
  | σ, .ret e => (lowerE N T [] σ e).map .yield
  | σ, .letAct x e a => do
    let d ← σ.fresh N
    pure (.let_ d (← lowerE N T [] σ e) (← lowerA N T (some x :: σ) a))
  | σ, .req c a => do pure (.ite (← lowerE N T [] σ c) (← lowerA N T σ a) .stop)
  | σ, .any bs => (lowerAs N T σ bs).map .any
  | σ, .oneOf x dom a => do
    let d ← σ.fresh N
    pure (.oneOf d (.set (← lowerE N T [] σ dom)) (← lowerA N T (some x :: σ) a))
def lowerAs (N : Nat) (T : RecTable) : Scope → List Action → Option (List Step)
  | _, [] => some []
  | σ, a :: as => do pure ((← lowerA N T σ a) :: (← lowerAs N T σ as))
end

/-- The `letRec`s of an expression, outermost first: the table a lowering is given. Untrusted:
a table that misses one makes the lowering fail. -/
def recsE : Expr → RecTable
  | .letRec f x b e => (f, x, b) :: (recsE b ++ recsE e)
  | .var _ | .boolLit _ | .intLit _ | .bvLit .. | .atomLit _ | .setEmpty | .mapEmpty
  | .seqEmpty => []
  | .not a | .bvNot a | .fst a | .snd a | .inl a | .inr a | .mapDom a | .seqSingle a | .head a
  | .tail a | .seqLen a | .call _ a | .setCard a | .bigUnion a | .powerset a | .bvCast _ _ a
  | .bvToInt a => recsE a
  | .and a b | .or a b | .imp a b | .eq a b | .add a b | .sub a b | .mul a b | .div a b
  | .mod a b | .lt a b | .le a b | .bvArith _ _ a b | .bvDivRem _ a b | .bvBitwise _ a b
  | .bvCmp _ a b | .letIn _ a b | .pair a b | .setInsert a b | .rangeSet a b | .mem a b
  | .setUnion a b | .setInter a b | .setDiff a b | .mapIdx a b | .seqAppend a b | .seqIdx a b
  | .forallIn _ a b | .existsIn _ a b | .mapOf _ a b | .choose _ a b | .setMaps a b =>
    recsE a ++ recsE b
  | .ite a b c | .mapUpdate a b c | .seqSlice a b c | .comp _ a b c
  | .matchSum a _ b _ c => recsE a ++ recsE b ++ recsE c

mutual
/-- The `letRec`s of an action's expressions. -/
def recsA : Action → RecTable
  | .ret e => recsE e
  | .letAct _ e a | .req e a | .oneOf _ e a => recsE e ++ recsA a
  | .any bs => recsAs bs
def recsAs : List Action → RecTable
  | [] => []
  | a :: as => recsA a ++ recsAs as
end

/-! ### The size of a term, as the lowering visits it

The lowering visits a term as a tree. A term with shared subterms (an elaborated recursive
function, unrolled) is small in memory and can be exponentially larger as a tree, so a
verifier bounds the tree before it lowers: `spendE e b` takes one unit of `b` per node of `e`
and is `none` once `b` is spent, after at most `b` steps. -/

def spendE : Expr → Nat → Option Nat
  | _, 0 => none
  | .var _, b + 1 | .boolLit _, b + 1 | .intLit _, b + 1 | .bvLit .., b + 1 | .atomLit _, b + 1
  | .setEmpty, b + 1 | .mapEmpty, b + 1 | .seqEmpty, b + 1 => some b
  | .not e, b + 1 | .bvNot e, b + 1 | .fst e, b + 1 | .snd e, b + 1 | .inl e, b + 1
  | .inr e, b + 1 | .mapDom e, b + 1 | .head e, b + 1 | .tail e, b + 1 | .seqLen e, b + 1
  | .seqSingle e, b + 1 | .call _ e, b + 1 | .setCard e, b + 1 | .bigUnion e, b + 1
  | .powerset e, b + 1 | .bvCast _ _ e, b + 1 | .bvToInt e, b + 1 =>
    spendE e b
  | .and e₁ e₂, b + 1 | .or e₁ e₂, b + 1 | .imp e₁ e₂, b + 1 | .eq e₁ e₂, b + 1
  | .add e₁ e₂, b + 1 | .sub e₁ e₂, b + 1 | .mul e₁ e₂, b + 1 | .div e₁ e₂, b + 1
  | .mod e₁ e₂, b + 1 | .lt e₁ e₂, b + 1 | .le e₁ e₂, b + 1 | .bvArith _ _ e₁ e₂, b + 1
  | .bvDivRem _ e₁ e₂, b + 1 | .bvBitwise _ e₁ e₂, b + 1 | .bvCmp _ e₁ e₂, b + 1
  | .letIn _ e₁ e₂, b + 1 | .pair e₁ e₂, b + 1 | .setInsert e₁ e₂, b + 1
  | .rangeSet e₁ e₂, b + 1 | .mem e₁ e₂, b + 1 | .setUnion e₁ e₂, b + 1
  | .setInter e₁ e₂, b + 1 | .setDiff e₁ e₂, b + 1 | .mapIdx e₁ e₂, b + 1
  | .seqAppend e₁ e₂, b + 1 | .seqIdx e₁ e₂, b + 1 | .forallIn _ e₁ e₂, b + 1
  | .existsIn _ e₁ e₂, b + 1 | .mapOf _ e₁ e₂, b + 1 | .choose _ e₁ e₂, b + 1
  | .letRec _ _ e₁ e₂, b + 1 | .setMaps e₁ e₂, b + 1 =>
    (spendE e₁ b).bind (spendE e₂)
  | .ite e₁ e₂ e₃, b + 1 | .matchSum e₁ _ e₂ _ e₃, b + 1 | .mapUpdate e₁ e₂ e₃, b + 1
  | .comp _ e₁ e₂ e₃, b + 1 | .seqSlice e₁ e₂ e₃, b + 1 =>
    ((spendE e₁ b).bind (spendE e₂)).bind (spendE e₃)

/-- `spendE` over a list. -/
def spendEs : List Expr → Nat → Option Nat
  | [], b => some b
  | e :: es, b => (spendE e b).bind (spendEs es)

mutual
/-- `spendE` over an action. -/
def spendA : Action → Nat → Option Nat
  | .ret e, b => spendE e b
  | .letAct _ e a, b | .req e a, b | .oneOf _ e a, b => (spendE e b).bind (spendA a)
  | .any bs, b => spendAs bs b
def spendAs : List Action → Nat → Option Nat
  | [], b => some b
  | a :: as, b => (spendA a b).bind (spendAs as)
end

end Pipeline.IR
