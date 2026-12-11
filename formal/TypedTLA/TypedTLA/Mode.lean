import TypedTLA.Actions

/-!
# Typed TLA: the evaluation mode, and recursive functions

`evalM c δ ρ e` is `eval ρ e` under a mode record `c : Cfg` and a function environment `δ`:

* `c.ints` is the integer mode. Under `math` integers are unbounded, as in `eval`. Under
  `checked64` an integer literal and the result of `+`, `-`, `*`, `/` and `%` err outside
  `[-2^63, 2^63 - 1]` (`inI64`), as spock's engine and its IR do.
* `c.fuel` is the recursion depth. `letRec f x body e` binds `f` in `e` to the function
  `fun x => body`, unfolded `c.fuel` deep: a call nested deeper errs. `call f a` applies it.
  The body sees the variables of the place of definition and, as `f`, one unfolding less.

`evalM` is structural, so the kernel runs it. `eval` is its instance at the default mode
(`evalM_default`): mathematical integers and no recursion depth, where every call errs. So
every theorem about `eval` is a theorem about `evalM {}`, and an expression without `call`
means the same at every depth.

`evalActionM c ρ a` is `evalAction ρ a` with `evalM c` for expressions (functions are bound
inside expressions, so an action starts from no function). It is structural too.
-/

namespace TypedTLA

/-- How integer arithmetic is evaluated. -/
inductive IntMode where
  /-- Unbounded integers. -/
  | math : IntMode
  /-- Signed 64-bit integers: a result outside the range is an error. -/
  | checked64 : IntMode
  deriving Repr, DecidableEq

/-- The evaluation mode: the integer mode and the recursion depth. -/
structure Cfg where
  ints : IntMode := .math
  fuel : Nat := 0
  deriving Repr, DecidableEq

/-- `inI64`, decided on literals: what the kernel and the compiler run. -/
def inI64b (n : Int) : Bool :=
  decide (-9223372036854775808 ≤ n) && decide (n ≤ 9223372036854775807)

theorem inI64b_iff {n : Int} : inI64b n = true ↔ inI64 n := by
  have h : (2 : Int) ^ 63 = 9223372036854775808 := by decide
  simp only [inI64b, inI64, h, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- An integer result under the mode. -/
def IntMode.chk : IntMode → Int → EvalRes
  | .math, n => .ok (.int n)
  | .checked64, n => if inI64b n then .ok (.int n) else .err

@[simp] theorem IntMode.chk_math (n : Int) : IntMode.math.chk n = .ok (.int n) := rfl

/-- An integer in range is an answer under every mode. -/
theorem IntMode.chk_of (m : IntMode) {n : Int} (h : inI64 n) : m.chk n = .ok (.int n) := by
  cases m <;> simp [IntMode.chk, inI64b_iff.2 h]

/-- An answer is the integer, and under `checked64` the integer is in range. -/
theorem IntMode.chk_ok {m : IntMode} {n : Int} {v : Val} (h : m.chk n = .ok v) :
    v = .int n ∧ (m = .checked64 → inI64 n) := by
  cases m <;> simp only [IntMode.chk] at h
  · cases h; exact ⟨rfl, fun h => by cases h⟩
  · split at h
    · next hb => cases h; exact ⟨rfl, fun _ => inI64b_iff.1 hb⟩
    · cases h

/-- Under `checked64` an integer out of range is an error. -/
theorem IntMode.chk_err {n : Int} (h : ¬ inI64 n) : IntMode.checked64.chk n = .err := by
  have : inI64b n = false := by
    cases hb : inI64b n
    · rfl
    · exact absurd (inI64b_iff.1 hb) h
  simp [IntMode.chk, this]

/-- The functions in scope: each takes its argument's value. -/
abbrev FnEnv := Var → Option (Val → EvalRes)

def FnEnv.extend (δ : FnEnv) (f : Var) (g : Val → EvalRes) : FnEnv :=
  fun h => if h = f then some g else δ h

/-- No function in scope. -/
def FnEnv.empty : FnEnv := fun _ => none

/-- A recursive function unfolded `n` deep: `step` is its body, given the function to call. -/
def unfold (step : (Val → EvalRes) → Val → EvalRes) : Nat → Val → EvalRes
  | 0, _ => .err
  | n + 1, v => step (unfold step n) v

/-- Big-step partial operational semantics of Typed TLA expressions, under a mode. -/
def evalM (m : Cfg) (δ : FnEnv) (ρ : ValEnv) : Expr → EvalRes
  | .var x =>
      match ρ x with
      | some v => .ok v
      | none => .err
  | .boolLit b => .ok (.bool b)
  | .intLit n => m.ints.chk n
  | .bvLit s w v => .ok (.bv s w v)
  | .atomLit a => .ok (.atom a)
  | .not e =>
      match evalM m δ ρ e with
      | .ok (.bool b) => .ok (.bool (!b))
      | _ => .err
  | .and e₁ e₂ =>
      match evalM m δ ρ e₁ with
      | .ok (.bool false) => .ok (.bool false)
      | .ok (.bool true) =>
          match evalM m δ ρ e₂ with
          | .ok (.bool b) => .ok (.bool b)
          | _ => .err
      | _ => .err
  | .or e₁ e₂ =>
      match evalM m δ ρ e₁ with
      | .ok (.bool true) => .ok (.bool true)
      | .ok (.bool false) =>
          match evalM m δ ρ e₂ with
          | .ok (.bool b) => .ok (.bool b)
          | _ => .err
      | _ => .err
  | .imp e₁ e₂ =>
      match evalM m δ ρ e₁ with
      | .ok (.bool false) => .ok (.bool true)
      | .ok (.bool true) =>
          match evalM m δ ρ e₂ with
          | .ok (.bool b) => .ok (.bool b)
          | _ => .err
      | _ => .err
  | .ite c t e =>
      match evalM m δ ρ c with
      | .ok (.bool true) => evalM m δ ρ t
      | .ok (.bool false) => evalM m δ ρ e
      | _ => .err
  | .eq e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok v₁, .ok v₂ => .ok (.bool (decide (v₁ = v₂)))
      | _, _ => .err
  | .add e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok (.int a), .ok (.int b) => m.ints.chk (a + b)
      | _, _ => .err
  | .sub e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok (.int a), .ok (.int b) => m.ints.chk (a - b)
      | _, _ => .err
  | .mul e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok (.int a), .ok (.int b) => m.ints.chk (a * b)
      | _, _ => .err
  | .div e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok (.int a), .ok (.int b) =>
          if b = 0 then .err else m.ints.chk (Int.tdiv a b)
      | _, _ => .err
  | .mod e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok (.int a), .ok (.int b) =>
          if b = 0 then .err else m.ints.chk (Int.tmod a b)
      | _, _ => .err
  | .lt e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok (.int a), .ok (.int b) => .ok (.bool (decide (a < b)))
      | _, _ => .err
  | .le e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok (.int a), .ok (.int b) => .ok (.bool (decide (a ≤ b)))
      | _, _ => .err
  | .bvArith mode op e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok v₁, .ok v₂ =>
          evalBvBin (fun s w a b =>
            match evalBvArithVal mode op s w a b with
            | some r => .ok (.bv s w r)
            | none => .err) v₁ v₂
      | _, _ => .err
  | .bvDivRem isRem e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok v₁, .ok v₂ =>
          evalBvBin (fun s w a b =>
            match evalBvDivRemVal isRem s w a b with
            | some r => .ok (.bv s w r)
            | none => .err) v₁ v₂
      | _, _ => .err
  | .bvBitwise op e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok v₁, .ok v₂ =>
          evalBvBin (fun s w a b =>
            match evalBvBitwiseVal op s w a b with
            | some r => .ok (.bv s w r)
            | none => .err) v₁ v₂
      | _, _ => .err
  | .bvNot e =>
      match evalM m δ ρ e with
      | .ok (.bv s w a) => .ok (.bv s w (~~~a))
      | _ => .err
  | .bvCmp strict e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok v₁, .ok v₂ =>
          evalBvBin (fun s _ a b => .ok (.bool (evalBvCmpVal strict s a b))) v₁ v₂
      | _, _ => .err
  | .bvCast s w e =>
      match evalM m δ ρ e with
      | .ok (.int n) => evalBvCast s w n
      | .ok (.bv s' _ a) => evalBvCast s w (bvToIntVal s' a)
      | _ => .err
  | .bvToInt e =>
      match evalM m δ ρ e with
      | .ok (.bv s _ a) => m.ints.chk (bvToIntVal s a)
      | _ => .err
  | .letIn x e₁ e₂ =>
      match evalM m δ ρ e₁ with
      | .ok v₁ => evalM m δ (ρ.extend x v₁) e₂
      | .err => .err
  | .pair e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok v₁, .ok v₂ => .ok (.pair v₁ v₂)
      | _, _ => .err
  | .fst e =>
      match evalM m δ ρ e with
      | .ok (.pair v₁ _) => .ok v₁
      | _ => .err
  | .snd e =>
      match evalM m δ ρ e with
      | .ok (.pair _ v₂) => .ok v₂
      | _ => .err
  | .inl e =>
      match evalM m δ ρ e with
      | .ok v => .ok (.inl v)
      | .err => .err
  | .inr e =>
      match evalM m δ ρ e with
      | .ok v => .ok (.inr v)
      | .err => .err
  | .matchSum scrut x eL y eR =>
      match evalM m δ ρ scrut with
      | .ok (.inl v) => evalM m δ (ρ.extend x v) eL
      | .ok (.inr v) => evalM m δ (ρ.extend y v) eR
      | _ => .err
  | .setEmpty => .ok (.set [])
  | .setInsert e es =>
      match evalM m δ ρ e, evalM m δ ρ es with
      | .ok v, .ok (.set xs) => .ok (.set (canonSet (v :: xs)))
      | _, _ => .err
  | .rangeSet lo hi =>
      match evalM m δ ρ lo, evalM m δ ρ hi with
      | .ok (.int a), .ok (.int b) => .ok (.set (makeRangeSet a b))
      | _, _ => .err
  | .mem e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok v, .ok (.set xs) => .ok (.bool (decide (v ∈ xs)))
      | _, _ => .err
  | .setUnion e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok (.set xs), .ok (.set ys) => .ok (.set (canonSet (xs ++ ys)))
      | _, _ => .err
  | .setInter e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok (.set xs), .ok (.set ys) =>
          .ok (.set (canonSet (xs.filter fun x => decide (x ∈ ys))))
      | _, _ => .err
  | .setDiff e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok (.set xs), .ok (.set ys) =>
          .ok (.set (canonSet (xs.filter fun x => decide (x ∉ ys))))
      | _, _ => .err
  | .setCard e =>
      match evalM m δ ρ e with
      | .ok (.set xs) => .ok (.int ((canonSet xs).length : Int))
      | _ => .err
  | .bigUnion e =>
      match evalM m δ ρ e with
      | .ok (.set xs) =>
          match flattenSets xs with
          | some zs => .ok (.set (canonSet zs))
          | none => .err
      | _ => .err
  | .powerset e =>
      match evalM m δ ρ e with
      | .ok (.set xs) => .ok (.set (powersetVals (canonSet xs)))
      | _ => .err
  | .setMaps d r =>
      match evalM m δ ρ d, evalM m δ ρ r with
      | .ok (.set ks), .ok (.set vs) => .ok (.set (mapsVals (canonSet ks) (canonSet vs)))
      | _, _ => .err
  | .mapEmpty => .ok (.map [])
  | .mapIdx em ek =>
      match evalM m δ ρ em, evalM m δ ρ ek with
      | .ok (.map es), .ok k =>
          match mapLookup es k with
          | some v => .ok v
          | none => .err
      | _, _ => .err
  | .mapUpdate em ek ev =>
      match evalM m δ ρ em, evalM m δ ρ ek, evalM m δ ρ ev with
      | .ok (.map es), .ok k, .ok v => .ok (.map (updateMapEntries es k v))
      | _, _, _ => .err
  | .mapDom em =>
      match evalM m δ ρ em with
      | .ok (.map es) => .ok (.set (canonSet (mapDomain es)))
      | _ => .err
  | .seqEmpty => .ok (.seq [])
  | .seqSingle e =>
      match evalM m δ ρ e with
      | .ok v => .ok (.seq [v])
      | .err => .err
  | .head e =>
      match evalM m δ ρ e with
      | .ok (.seq (x :: _)) => .ok x
      | _ => .err
  | .tail e =>
      match evalM m δ ρ e with
      | .ok (.seq (_ :: xs)) => .ok (.seq xs)
      | _ => .err
  | .seqAppend e₁ e₂ =>
      match evalM m δ ρ e₁, evalM m δ ρ e₂ with
      | .ok (.seq xs), .ok (.seq ys) => .ok (.seq (xs ++ ys))
      | _, _ => .err
  | .seqLen e =>
      match evalM m δ ρ e with
      | .ok (.seq xs) => .ok (.int (xs.length : Int))
      | _ => .err
  | .seqIdx es ei =>
      match evalM m δ ρ es, evalM m δ ρ ei with
      | .ok (.seq xs), .ok (.int i) =>
          if h : 0 ≤ i ∧ i.toNat < xs.length then
            .ok (xs[i.toNat]'h.2)
          else .err
      | _, _ => .err
  | .seqSlice es lo hi =>
      match evalM m δ ρ es, evalM m δ ρ lo, evalM m δ ρ hi with
      | .ok (.seq xs), .ok (.int a), .ok (.int b) =>
          match sliceVals xs a b with
          | some ys => .ok (.seq ys)
          | none => .err
      | _, _, _ => .err
  | .forallIn x dom body =>
      match evalM m δ ρ dom with
      | .ok (.set xs) => evalForallList (fun v => evalM m δ (ρ.extend x v) body) (sortVals xs)
      | _ => .err
  | .existsIn x dom body =>
      match evalM m δ ρ dom with
      | .ok (.set xs) => evalExistsList (fun v => evalM m δ (ρ.extend x v) body) (sortVals xs)
      | _ => .err
  | .comp x dom pred body =>
      match evalM m δ ρ dom with
      | .ok (.set xs) =>
          match evalCompList (fun v => evalM m δ (ρ.extend x v) pred)
                             (fun v => evalM m δ (ρ.extend x v) body) xs with
          | some ys => .ok (.set (canonSet ys))
          | none => .err
      | _ => .err
  | .mapOf x dom body =>
      match evalM m δ ρ dom with
      | .ok (.set xs) =>
          match evalMapOfList (fun v => evalM m δ (ρ.extend x v) body) (canonSet xs) with
          | some es => .ok (.map (sortEntries es))
          | none => .err
      | _ => .err
  | .choose x dom pred =>
      match evalM m δ ρ dom with
      | .ok (.set xs) =>
          evalChooseSorted (fun v => evalM m δ (ρ.extend x v) pred) (sortVals xs)
      | _ => .err
  | .call f arg =>
      match evalM m δ ρ arg with
      | .ok v =>
          match δ f with
          | some g => g v
          | none => .err
      | .err => .err
  | .letRec f x body e =>
      evalM m (δ.extend f (unfold (fun g v => evalM m (δ.extend f g) (ρ.extend x v) body) m.fuel)) ρ e

mutual
/-- Operational action evaluation `evalActionM c ρ a = (candidates, hasErr)`, under a mode. -/
def evalActionM (c : Cfg) (ρ : ValEnv) : Action → List Val × Bool
  | .ret e =>
      match evalM c .empty ρ e with
      | .ok v => ([v], false)
      | .err => ([], true)
  | .letAct x e a =>
      match evalM c .empty ρ e with
      | .ok v => evalActionM c (ρ.extend x v) a
      | .err => ([], true)
  | .req cond a =>
      match evalM c .empty ρ cond with
      | .ok (.bool true) => evalActionM c ρ a
      | .ok (.bool false) => ([], false)
      | _ => ([], true)
  | .any bs => evalActionsM c ρ bs
  | .oneOf x dom a =>
      match evalM c .empty ρ dom with
      | .ok (.set xs) =>
          evalAction.evalOneOfList (fun v => evalActionM c (ρ.extend x v) a) (sortVals xs)
      | _ => ([], true)
/-- The candidates of every branch, in order. -/
def evalActionsM (c : Cfg) (ρ : ValEnv) : List Action → List Val × Bool
  | [] => ([], false)
  | a :: rest =>
      let r₁ := evalActionM c ρ a
      let r₂ := evalActionsM c ρ rest
      (r₁.1 ++ r₂.1, r₁.2 || r₂.2)
end

/-- Every function in scope errs on every argument, as at depth 0. -/
def FnEnv.Dead (δ : FnEnv) : Prop := ∀ f g, δ f = some g → ∀ v, g v = .err

theorem FnEnv.dead_empty : FnEnv.empty.Dead := fun _ _ h => by cases h

theorem FnEnv.Dead.extend {δ : FnEnv} (h : δ.Dead) (f : Var) {g : Val → EvalRes}
    (hg : ∀ v, g v = .err) : (δ.extend f g).Dead := by
  intro h' g' hg' v
  simp only [FnEnv.extend] at hg'
  split at hg'
  · cases hg'; exact hg v
  · exact h h' g' hg' v

/-- **`eval` is `evalM` at the default mode**, under functions that err. -/
theorem evalM_default_of {e : Expr} : ∀ {δ : FnEnv} {ρ : ValEnv},
    δ.Dead → evalM {} δ ρ e = eval ρ e := by
  induction e with
  | call f arg ih =>
    intro δ ρ hδ
    simp only [evalM, eval, ih hδ]
    cases eval ρ arg with
    | err => rfl
    | ok v =>
      cases h : δ f with
      | none => rfl
      | some g => exact hδ f g h v
  | letRec f x body e _ ih =>
    intro δ ρ hδ
    simp only [evalM, eval]
    exact ih (hδ.extend f fun _ => rfl)
  | _ => intro δ ρ hδ; simp only [evalM, eval, IntMode.chk_math, *] <;> rfl

/-- **`eval` is `evalM` at the default mode.** -/
theorem evalM_default (ρ : ValEnv) (e : Expr) : evalM {} .empty ρ e = eval ρ e :=
  evalM_default_of FnEnv.dead_empty

mutual
/-- **`evalAction` is `evalActionM` at the default mode.** -/
theorem evalActionM_default : ∀ (a : Action) (ρ : ValEnv), evalActionM {} ρ a = evalAction ρ a
  | .ret e, ρ => by simp only [evalActionM, evalAction, evalM_default]; rfl
  | .letAct x e a, ρ => by
    simp only [evalActionM, evalAction, evalM_default]
    cases eval ρ e <;> simp [evalActionM_default a]
  | .req cnd a, ρ => by
    simp only [evalActionM, evalAction, evalM_default, evalActionM_default a]; rfl
  | .any bs, ρ => by simp only [evalActionM]; exact evalActionsM_default bs ρ
  | .oneOf x d a, ρ => by
    simp only [evalActionM, evalAction, evalM_default]
    have : (fun v => evalActionM {} (ρ.extend x v) a) = (fun v => evalAction (ρ.extend x v) a) :=
      funext fun v => evalActionM_default a _
    rw [this]; rfl
theorem evalActionsM_default : ∀ (bs : List Action) (ρ : ValEnv),
    evalActionsM {} ρ bs = evalAction ρ (.any bs)
  | [], ρ => by simp [evalActionsM, evalAction]
  | a :: rest, ρ => by
    simp only [evalActionsM, evalAction, evalActionM_default a, evalActionsM_default rest]
end

end TypedTLA
