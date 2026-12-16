import SpockIR.Mono
import TypedTLA.Mode

/-!
# The IR evaluator, inverted

`evalF` is a structural function on a budget. The simulation reads it backwards: from
`evalF n … x = .ok w` to the evaluations of `x`'s parts and the operation that made `w`. This
file has one inversion lemma for each IR form the lowering emits. Each gives its parts'
evaluations at some budget `m`, which the simulation's induction hypothesis takes at any budget.

The loops of `quant`, `setOf`, `mapOf` and `choose` are characterised once, as list recursions
(`quantL`, `flatM`, `putM`, `List.findM?`), by induction on the domain.
-/

namespace Pipeline.IR

open SpockIR

/-- An IR expression of a kind. The lowering writes type 0 everywhere: `evalF` reads no type of
an expression. -/
abbrev mk (k : ExprKind) : Expr := .mk k 0

/-! ### The error monad -/

section monad
variable {α β : Type}

theorem bind_ok {m : M α} {k : α → M β} {w : β} :
    (m >>= k) = .ok w ↔ ∃ x, m = .ok x ∧ k x = .ok w := by
  cases m <;> simp [bind, Except.bind]

theorem pure_ok {x w : α} : (pure x : M α) = .ok w ↔ x = w := by
  simp [pure, Except.pure]

theorem throw_ok {e : Err} {w : α} : (throw e : M α) = .ok w ↔ False := by
  simp [throw, throwThe, MonadExceptOf.throw]

theorem undef_ok {s : String} {w : α} : (undef s : M α) = .ok w ↔ False := throw_ok
theorem unsup_ok {s : String} {w : α} : (unsup s : M α) = .ok w ↔ False := throw_ok

theorem asBool_ok {v : Val} {b : Bool} : v.asBool = .ok b ↔ v = .bool b := by
  cases v <;> simp [Val.asBool, pure_ok, unsup_ok]
theorem asInt_ok {v : Val} {k : Int} : v.asInt = .ok k ↔ v = .int k := by
  cases v <;> simp [Val.asInt, pure_ok, unsup_ok]
theorem asSet_ok {v : Val} {xs : List Val} : v.asSet = .ok xs ↔ v = .set xs := by
  cases v <;> simp [Val.asSet, pure_ok, unsup_ok]
theorem asSeq_ok {v : Val} {xs : List Val} : v.asSeq = .ok xs ↔ v = .seq xs := by
  cases v <;> simp [Val.asSeq, pure_ok, unsup_ok]
theorem asMap_ok {v : Val} {es : List (Val × Val)} : v.asMap = .ok es ↔ v = .map es := by
  cases v <;> simp [Val.asMap, pure_ok, unsup_ok]

/-- The IR's checked integers are Typed TLA's `inI64`. -/
theorem inI64_iff {k : Int} : TypedTLA.inI64 k ↔ ¬ (k < i64min ∨ k > i64max) := by
  have h : (2 : Int) ^ 63 = 9223372036854775808 := by decide
  unfold TypedTLA.inI64 i64min i64max
  rw [h]; omega

theorem chk_ok {k : Int} {w : Val} (h : chk k = .ok w) : w = .int k ∧ TypedTLA.inI64 k := by
  unfold chk at h
  split at h
  · exact (undef_ok.1 h).elim
  · next hc => exact ⟨(pure_ok.1 h).symm, inI64_iff.2 (by simpa using hc)⟩

/-- An integer in range passes the IR's check. -/
theorem chk_of {k : Int} (h : TypedTLA.inI64 k) : chk k = .ok (.int k) := by
  have := inI64_iff.1 h
  unfold chk
  split
  · next hc => exact absurd (by simpa using hc) this
  · rfl

end monad

/-- Rewrite `… = .ok w` through the monad's operations. -/
macro "msimp" "at" h:ident : tactic =>
  `(tactic| simp only [bind_ok, pure_ok, throw_ok, undef_ok, unsup_ok, asBool_ok, asInt_ok,
      asSet_ok, asSeq_ok, asMap_ok, List.mapM_cons, List.mapM_nil, exists_false, false_and,
      and_false, exists_eq_left, exists_eq_left', exists_eq_right, exists_and_left] at $h:ident)

/-! ### Loops as list recursions -/

/-- `all` (`ex = false`) or `any` over a list, stopping at the first decisive element. -/
def quantL (ex : Bool) (f : Val → M Bool) : List Val → M Bool
  | [] => pure !ex
  | x :: xs => do
    let r ← f x
    if r == ex then pure ex else quantL ex f xs

/-- Every element's values, in order. -/
def flatM (f : Val → M (List Val)) : List Val → M (List Val)
  | [] => pure []
  | x :: xs => do
    let r ← f x
    let rest ← flatM f xs
    pure (r ++ rest)

/-- Put each element's value under it, into `out`. -/
def putM (f : Val → M Val) : List Val → List (Val × Val) → M (List (Val × Val))
  | [], out => pure out
  | x :: xs, out => do
    let v ← f x
    putM f xs (Val.put x v out)

variable {n : Nat} {c : Ctx} {fuel : Nat} {env : Env} {w : Val}

theorem evalF_zero {e : Expr} : evalF 0 c fuel env e = .ok w ↔ False := by
  rw [evalF]; exact throw_ok

theorem quantF_cons {ex : Bool} {l : LocalId} {d : Domain} {rest : List (LocalId × Domain)}
    {body : Expr} :
    quantF (n + 1) c fuel env ex ((l, d) :: rest) body =
      (domainF n c fuel env d >>= quantL ex fun x => quantF n c fuel (env.put l x) ex rest body) := by
  rw [quantF]
  congr 1
  funext xs
  induction xs with
  | nil => simp [quantL]
  | cons x xs ih =>
    simp only [List.forIn_cons, quantL, bind_assoc]
    cases quantF n c fuel (env.put l x) ex rest body with
    | error e => rfl
    | ok r =>
      by_cases hr : (r == ex) = true
      · simp [hr, bind, Except.bind, pure, Except.pure]
      · simp only [hr, bind, Except.bind, pure, Except.pure] at ih ⊢
        exact ih

theorem quantF_one {ex : Bool} {l : LocalId} {d : Domain} {body : Expr} :
    quantF (n + 1) c fuel env ex [(l, d)] body =
      (domainF n c fuel env d >>= quantL ex fun x => quantF n c fuel (env.put l x) ex [] body) :=
  quantF_cons

theorem combosF_cons {l : LocalId} {d : Domain} {rest : List (LocalId × Domain)}
    {f : Env → M (List Val)} :
    combosF (n + 1) c fuel env ((l, d) :: rest) f =
      (domainF n c fuel env d >>= flatM fun x => combosF n c fuel (env.put l x) rest f) := by
  rw [combosF]
  dsimp only
  congr 1
  funext xs
  suffices h : ∀ acc : List Val,
      (do let s ← forIn xs acc (fun x s => do
            let r ← combosF n c fuel (env.put l x) rest f
            pure (ForInStep.yield (s ++ r)))
          pure s) =
        (do let rest ← flatM (fun x => combosF n c fuel (env.put l x) rest f) xs
            pure (acc ++ rest)) by
    have := h []
    simpa using this
  induction xs with
  | nil => intro acc; simp [flatM]
  | cons x xs ih =>
    intro acc
    simp only [List.forIn_cons, flatM, bind_assoc]
    cases combosF n c fuel (env.put l x) rest f with
    | error e => rfl
    | ok r =>
      have := ih (acc ++ r)
      simp only [bind, Except.bind, pure, Except.pure] at this ⊢
      rw [this]
      cases flatM (fun x => combosF n c fuel (env.put l x) rest f) xs <;> simp

theorem combosF_one {l : LocalId} {d : Domain} {f : Env → M (List Val)} :
    combosF (n + 1) c fuel env [(l, d)] f =
      (domainF n c fuel env d >>= flatM fun x => combosF n c fuel (env.put l x) [] f) :=
  combosF_cons

/-- `flatM` succeeds with the same answer under a function that succeeds wherever the first
does, with the same answer. -/
theorem flatM_congr_ok {f g : Val → M (List Val)} (hfg : ∀ x r, f x = .ok r → g x = .ok r) :
    ∀ {xs : List Val} {vals : List Val}, flatM f xs = .ok vals → flatM g xs = .ok vals
  | [], _, h => h
  | x :: xs, vals, h => by
    simp only [flatM] at h ⊢
    obtain ⟨r, hr, h⟩ := bind_ok.1 h
    obtain ⟨rest, hrest, h⟩ := bind_ok.1 h
    rw [hfg x r hr, flatM_congr_ok hfg hrest]
    exact h

/-! ### One lemma per form -/

theorem inv_bool {b : Bool} (h : evalF n c fuel env (mk (.bool b)) = .ok w) : w = .bool b := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n => rw [evalF] at h; exact (pure_ok.1 h).symm

theorem inv_int {k : Int} (h : evalF n c fuel env (mk (.int k)) = .ok w) :
    w = .int k ∧ TypedTLA.inI64 k := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n => rw [evalF] at h; exact chk_ok h

theorem inv_atom {t : TypeId} {i : Nat} (h : evalF n c fuel env (mk (.atom t i)) = .ok w) :
    w = .atom t i := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n => rw [evalF] at h; exact (pure_ok.1 h).symm

theorem inv_const {k : Nat} (h : evalF n c fuel env (mk (.const k)) = .ok w) :
    c.consts[k]? = some w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    split at h
    · next v hv => rw [hv, pure_ok.1 h]
    · exact (unsup_ok.1 h).elim

theorem inv_local {l : LocalId} (h : evalF n c fuel env (mk (.local_ l)) = .ok w) :
    env[l]? = some w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    split at h
    · next v hv => rw [hv, pure_ok.1 h]
    · exact (unsup_ok.1 h).elim

theorem inv_not {a : Expr} (h : evalF n c fuel env (mk (.unary .not a)) = .ok w) :
    ∃ m b, evalF m c fuel env a = .ok (.bool b) ∧ w = .bool (!b) := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨_, ha, b, rfl, rfl⟩ := h
    exact ⟨n, b, ha, rfl⟩

/-- The three short-circuit operators: the second operand is evaluated only when the first is
`go`, and the answer is otherwise `!go`'s image `stop`. -/
theorem inv_and {a b : Expr} (h : evalF n c fuel env (mk (.binary .and a b)) = .ok w) :
    ∃ m x, evalF m c fuel env a = .ok (.bool x) ∧
      if x then ∃ y, evalF m c fuel env b = .ok (.bool y) ∧ w = .bool y else w = .bool false := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨_, ha, x, rfl, h⟩ := h
    refine ⟨n, x, ha, ?_⟩
    cases x
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact (pure_ok.1 h).symm
    · simp only [↓reduceIte] at h ⊢
      msimp at h
      obtain ⟨_, hb, y, rfl, rfl⟩ := h
      exact ⟨y, hb, rfl⟩

theorem inv_or {a b : Expr} (h : evalF n c fuel env (mk (.binary .or a b)) = .ok w) :
    ∃ m x, evalF m c fuel env a = .ok (.bool x) ∧
      if x then w = .bool true else ∃ y, evalF m c fuel env b = .ok (.bool y) ∧ w = .bool y := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨_, ha, x, rfl, h⟩ := h
    refine ⟨n, x, ha, ?_⟩
    cases x
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      msimp at h
      obtain ⟨_, hb, y, rfl, rfl⟩ := h
      exact ⟨y, hb, rfl⟩
    · simp only [↓reduceIte] at h ⊢
      exact (pure_ok.1 h).symm

theorem inv_implies {a b : Expr} (h : evalF n c fuel env (mk (.binary .implies a b)) = .ok w) :
    ∃ m x, evalF m c fuel env a = .ok (.bool x) ∧
      if x then ∃ y, evalF m c fuel env b = .ok (.bool y) ∧ w = .bool y else w = .bool true := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨_, ha, x, rfl, h⟩ := h
    refine ⟨n, x, ha, ?_⟩
    cases x
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact (pure_ok.1 h).symm
    · simp only [↓reduceIte] at h ⊢
      msimp at h
      obtain ⟨_, hb, y, rfl, rfl⟩ := h
      exact ⟨y, hb, rfl⟩

/-- A strict binary operator. -/
theorem inv_binary {op : BinOp} {a b : Expr} (h1 : op ≠ .and) (h2 : op ≠ .or)
    (h3 : op ≠ .implies) (h : evalF n c fuel env (mk (.binary op a b)) = .ok w) :
    ∃ m x y, evalF m c fuel env a = .ok x ∧ evalF m c fuel env b = .ok y ∧
      binaryVals op x y = .ok w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    · msimp at h
      obtain ⟨x, ha, y, hb, h⟩ := h
      exact ⟨n, x, y, ha, hb, h⟩
    all_goals assumption

theorem inv_ite {a t e : Expr} (h : evalF n c fuel env (mk (.ite a t e)) = .ok w) :
    ∃ m b, evalF m c fuel env a = .ok (.bool b) ∧
      evalF m c fuel env (if b then t else e) = .ok w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨_, ha, b, rfl, h⟩ := h
    exact ⟨n, b, ha, by cases b <;> simpa using h⟩

theorem inv_let {l : LocalId} {a b : Expr} (h : evalF n c fuel env (mk (.let_ l a b)) = .ok w) :
    ∃ m v, evalF m c fuel env a = .ok v ∧ evalF m c fuel (env.put l v) b = .ok w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨v, ha, h⟩ := h
    exact ⟨n, v, ha, h⟩

theorem evalsF_zero {es : List Expr} {ws : List Val} :
    evalsF 0 c fuel env es = .ok ws ↔ False := by
  rw [evalsF]; exact throw_ok

/-- The evaluations of an argument list of one. -/
theorem inv_evals1 {a : Expr} {ws : List Val} (h : evalsF n c fuel env [a] = .ok ws) :
    ∃ m x, evalF m c fuel env a = .ok x ∧ ws = [x] := by
  cases n with
  | zero => exact (evalsF_zero.1 h).elim
  | succ n =>
    rw [evalsF] at h
    msimp at h
    obtain ⟨x, ha, rfl⟩ := h
    exact ⟨n, x, ha, rfl⟩

/-- The evaluations of an argument list of two. -/
theorem inv_evals2 {a b : Expr} {ws : List Val} (h : evalsF n c fuel env [a, b] = .ok ws) :
    ∃ m x y, evalF m c fuel env a = .ok x ∧ evalF m c fuel env b = .ok y ∧ ws = [x, y] := by
  cases n with
  | zero => exact (evalsF_zero.1 h).elim
  | succ n =>
    rw [evalsF] at h
    msimp at h
    obtain ⟨x, ha, _, ⟨y, hb, rfl⟩, rfl⟩ := h
    exact ⟨n, x, y, ha, hb, rfl⟩

/-- The evaluations of an argument list of three. -/
theorem inv_evals3 {a b d : Expr} {ws : List Val} (h : evalsF n c fuel env [a, b, d] = .ok ws) :
    ∃ m x y z, evalF m c fuel env a = .ok x ∧ evalF m c fuel env b = .ok y ∧
      evalF m c fuel env d = .ok z ∧ ws = [x, y, z] := by
  cases n with
  | zero => exact (evalsF_zero.1 h).elim
  | succ n =>
    rw [evalsF] at h
    msimp at h
    obtain ⟨x, ha, _, ⟨y, hb, _, ⟨z, hd, rfl⟩, rfl⟩, rfl⟩ := h
    exact ⟨n, x, y, z, ha, hb, hd, rfl⟩

/-- A call of a recursive function of one argument: the body, in a fresh frame, one call
deeper. -/
theorem inv_call1 {f : FnId} {fn : Function} {a : Expr} (hf : c.prog.fns[f]? = some fn)
    (hr : fn.recursive = true) (h : evalF n c fuel env (mk (.call f [a])) = .ok w) :
    ∃ m m' x, evalF m c fuel env a = .ok x ∧ 0 < fuel ∧
      evalF m' c (fuel - 1) (Env.ofArgs [x] fn.locals.length) fn.body = .ok w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    simp only [hf, hr, ↓reduceIte] at h
    msimp at h
    obtain ⟨vals, hv, fuel', hfu, h⟩ := h
    obtain ⟨m, x, ha, rfl⟩ := inv_evals1 hv
    split at hfu
    · exact (throw_ok.1 hfu).elim
    · next h0 =>
      cases pure_ok.1 hfu
      split at h
      · exact (unsup_ok.1 h).elim
      · exact ⟨m, n, x, ha, Nat.pos_of_ne_zero (by simpa using h0), h⟩

/-- A call of any function: its arguments, then its body on a fresh frame, at some recursion
fuel. -/
theorem inv_call {f : FnId} {fn : Function} {args : List Expr} (hf : c.prog.fns[f]? = some fn)
    (h : evalF n c fuel env (mk (.call f args)) = .ok w) :
    ∃ m m' fuel' vals, evalsF m c fuel env args = .ok vals ∧ vals.length = fn.params ∧
      fn.params ≤ fn.locals.length ∧
      evalF m' c fuel' (Env.ofArgs vals fn.locals.length) fn.body = .ok w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    simp only [hf] at h
    have tail : ∀ {vals : List Val} {fuel' : Nat}, evalsF n c fuel env args = .ok vals →
        (if (vals.length != fn.params || decide (fn.params > fn.locals.length)) = true then do
            unsup s!"function {f} takes {fn.params} arguments, given {vals.length}"
            evalF n c fuel' (Env.ofArgs vals fn.locals.length) fn.body
          else evalF n c fuel' (Env.ofArgs vals fn.locals.length) fn.body) = .ok w →
        ∃ m m' fuel' vals, evalsF m c fuel env args = .ok vals ∧ vals.length = fn.params ∧
          fn.params ≤ fn.locals.length ∧
          evalF m' c fuel' (Env.ofArgs vals fn.locals.length) fn.body = .ok w := by
      intro vals fuel' hv h
      split at h
      · exact (unsup_ok.1 (bind_ok.1 h).choose_spec.1).elim
      · next hb =>
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
          Classical.not_not, Nat.not_lt] at hb
        exact ⟨n, n, fuel', vals, hv, hb.1, hb.2, h⟩
    cases hr : fn.recursive <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
    · msimp at h
      obtain ⟨vals, hv, h⟩ := h
      exact tail hv h
    · msimp at h
      obtain ⟨vals, hv, fuel', hfu, h⟩ := h
      exact tail hv h

/-- A call of a function, with the recursion fuel its body runs at: the same for a function
that is not recursive, one less (and some left) for a recursive one. -/
theorem inv_callF {f : FnId} {fn : Function} {args : List Expr} (hf : c.prog.fns[f]? = some fn)
    (h : evalF n c fuel env (mk (.call f args)) = .ok w) :
    ∃ m m' vals, evalsF m c fuel env args = .ok vals ∧ vals.length = fn.params ∧
      fn.params ≤ fn.locals.length ∧ (fn.recursive = true → 0 < fuel) ∧
      evalF m' c (if fn.recursive then fuel - 1 else fuel)
        (Env.ofArgs vals fn.locals.length) fn.body = .ok w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    simp only [hf] at h
    have tail : ∀ {vals : List Val} {fuel' : Nat}, evalsF n c fuel env args = .ok vals →
        (if (vals.length != fn.params || decide (fn.params > fn.locals.length)) = true then do
            unsup s!"function {f} takes {fn.params} arguments, given {vals.length}"
            evalF n c fuel' (Env.ofArgs vals fn.locals.length) fn.body
          else evalF n c fuel' (Env.ofArgs vals fn.locals.length) fn.body) = .ok w →
        vals.length = fn.params ∧ fn.params ≤ fn.locals.length ∧
          evalF n c fuel' (Env.ofArgs vals fn.locals.length) fn.body = .ok w := by
      intro vals fuel' hv h
      split at h
      · exact (unsup_ok.1 (bind_ok.1 h).choose_spec.1).elim
      · next hb =>
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
          Classical.not_not, Nat.not_lt] at hb
        exact ⟨hb.1, hb.2, h⟩
    cases hr : fn.recursive <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
    · msimp at h
      obtain ⟨vals, hv, h⟩ := h
      obtain ⟨h1, h2, h3⟩ := tail hv h
      exact ⟨n, n, vals, hv, h1, h2, ⟨fun h => Bool.noConfusion h, by simpa using h3⟩⟩
    · msimp at h
      obtain ⟨vals, hv, fuel', hfu, h⟩ := h
      split at hfu
      · exact (throw_ok.1 hfu).elim
      · next h0 =>
        cases pure_ok.1 hfu
        obtain ⟨h1, h2, h3⟩ := tail hv h
        exact ⟨n, n, vals, hv, h1, h2, ⟨fun _ => Nat.pos_of_ne_zero (by simpa using h0),
          by simpa using h3⟩⟩

theorem inv_tuple2 {a b : Expr} (h : evalF n c fuel env (mk (.tuple [a, b])) = .ok w) :
    ∃ m x y, evalF m c fuel env a = .ok x ∧ evalF m c fuel env b = .ok y ∧
      w = .tuple [x, y] := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨ws, hs, rfl⟩ := h
    obtain ⟨m, x, y, ha, hb, rfl⟩ := inv_evals2 hs
    exact ⟨m, x, y, ha, hb, rfl⟩

theorem inv_component {a : Expr} {i : Nat}
    (h : evalF n c fuel env (mk (.component a i)) = .ok w) :
    ∃ m fs, evalF m c fuel env a = .ok (.tuple fs) ∧ fs[i]? = some w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨v, ha, h⟩ := h
    split at h
    · next fs =>
      split at h
      · next u hu => exact ⟨n, fs, ha, by rw [hu, pure_ok.1 h]⟩
      · exact (unsup_ok.1 h).elim
    · exact (unsup_ok.1 h).elim

theorem inv_ctor1 {t : TypeId} {i : Nat} {a : Expr}
    (h : evalF n c fuel env (mk (.ctor t i [a])) = .ok w) :
    ∃ m x, evalF m c fuel env a = .ok x ∧ w = .ctor t i [x] := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨ws, hs, rfl⟩ := h
    obtain ⟨m, x, ha, rfl⟩ := inv_evals1 hs
    exact ⟨m, x, ha, rfl⟩

/-- A match on the two constructors of a sum, each binding its field to `d`. -/
theorem inv_match2 {t t' : TypeId} {d : LocalId} {s l r : Expr}
    (h : evalF n c fuel env (mk (.match_ s
      [(.ctor t 0 [.bind d], l), (.ctor t' 1 [.bind d], r)])) = .ok w) :
    ∃ m u i a, evalF m c fuel env s = .ok (.ctor u i [a]) ∧
      ((i = 0 ∧ evalF m c fuel (env.put d a) l = .ok w) ∨
       (i = 1 ∧ evalF m c fuel (env.put d a) r = .ok w)) := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨v, hs, h⟩ := h
    cases v with
    | ctor u i fs =>
      match fs, h with
      | [a], h =>
        match i, h with
        | 0, h =>
          simp only [findArm, matchPat, matchAll] at h
          exact ⟨n, u, 0, a, hs, Or.inl ⟨rfl, by simpa using h⟩⟩
        | 1, h =>
          simp only [findArm, matchPat, matchAll] at h
          exact ⟨n, u, 1, a, hs, Or.inr ⟨rfl, by simpa using h⟩⟩
        | i + 2, h =>
          simp [findArm, matchPat, undef_ok] at h
      | [], h => simp [findArm, matchPat, undef_ok] at h
      | _ :: _ :: _, h => simp [findArm, matchPat, undef_ok] at h
    | _ => simp [findArm, matchPat, undef_ok] at h

theorem inv_set0 (h : evalF n c fuel env (mk (.set [])) = .ok w) : w = .set [] := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨ws, hs, rfl⟩ := h
    cases n with
    | zero => exact (evalsF_zero.1 hs).elim
    | succ n => rw [evalsF] at hs; msimp at hs; subst hs; rfl

theorem inv_set1 {a : Expr} (h : evalF n c fuel env (mk (.set [a])) = .ok w) :
    ∃ m x, evalF m c fuel env a = .ok x ∧ w = .set [x] := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨ws, hs, rfl⟩ := h
    obtain ⟨m, x, ha, rfl⟩ := inv_evals1 hs
    exact ⟨m, x, ha, rfl⟩

theorem inv_seq0 (h : evalF n c fuel env (mk (.seq [])) = .ok w) : w = .seq [] := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨ws, hs, rfl⟩ := h
    cases n with
    | zero => exact (evalsF_zero.1 hs).elim
    | succ n => rw [evalsF] at hs; msimp at hs; subst hs; rfl

theorem inv_seq1 {a : Expr} (h : evalF n c fuel env (mk (.seq [a])) = .ok w) :
    ∃ m x, evalF m c fuel env a = .ok x ∧ w = .seq [x] := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨ws, hs, rfl⟩ := h
    obtain ⟨m, x, ha, rfl⟩ := inv_evals1 hs
    exact ⟨m, x, ha, rfl⟩

theorem inv_map0 (h : evalF n c fuel env (mk (.map [])) = .ok w) : w = .map [] := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    simp only [List.forIn_nil] at h
    msimp at h
    exact h.symm

/-- A built-in of one argument (not `Defined`, not a bit-vector one). -/
theorem inv_builtin1 {b : Builtin} {a : Expr} (hd : b ≠ .defined)
    (hb : ∀ r, b ≠ .bitvec r) (h : evalF n c fuel env (mk (.builtin b [a])) = .ok w) :
    ∃ m x, evalF m c fuel env a = .ok x ∧ builtinVals b [x] = .ok w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    · msimp at h
      obtain ⟨ws, hs, h⟩ := h
      obtain ⟨m, x, ha, rfl⟩ := inv_evals1 hs
      exact ⟨m, x, ha, h⟩
    all_goals first | exact hd | exact fun _ e _ => hd e | exact fun r e => hb r e

/-- A built-in of two arguments. -/
theorem inv_builtin2 {b : Builtin} {a a' : Expr} (hd : b ≠ .defined)
    (hb : ∀ r, b ≠ .bitvec r) (h : evalF n c fuel env (mk (.builtin b [a, a'])) = .ok w) :
    ∃ m x y, evalF m c fuel env a = .ok x ∧ evalF m c fuel env a' = .ok y ∧
      builtinVals b [x, y] = .ok w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    · msimp at h
      obtain ⟨ws, hs, h⟩ := h
      obtain ⟨m, x, y, ha, hb', rfl⟩ := inv_evals2 hs
      exact ⟨m, x, y, ha, hb', h⟩
    all_goals first | exact hd | exact fun _ e _ => hd e | exact fun r e => hb r e

/-- A built-in of three arguments. -/
theorem inv_builtin3 {b : Builtin} {a a' a'' : Expr} (hd : b ≠ .defined)
    (hb : ∀ r, b ≠ .bitvec r) (h : evalF n c fuel env (mk (.builtin b [a, a', a''])) = .ok w) :
    ∃ m x y z, evalF m c fuel env a = .ok x ∧ evalF m c fuel env a' = .ok y ∧
      evalF m c fuel env a'' = .ok z ∧ builtinVals b [x, y, z] = .ok w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    · msimp at h
      obtain ⟨ws, hs, h⟩ := h
      obtain ⟨m, x, y, z, ha, hb', hc, rfl⟩ := inv_evals3 hs
      exact ⟨m, x, y, z, ha, hb', hc, h⟩
    all_goals first | exact hd | exact fun _ e _ => hd e | exact fun r e => hb r e

theorem inv_index {b k : Expr} (h : evalF n c fuel env (mk (.index b k)) = .ok w) :
    ∃ m bv kv, evalF m c fuel env b = .ok bv ∧ evalF m c fuel env k = .ok kv ∧
      ((∃ es, bv = .map es ∧ Val.lookup kv es = some w) ∨
       (∃ xs i, bv = .seq xs ∧ seqPos xs kv = .ok i ∧ w = xs[i]?.getD default)) := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨bv, hb, kv, hk, h⟩ := h
    refine ⟨n, bv, kv, hb, hk, ?_⟩
    split at h
    · next es =>
      split at h
      · next v hv => exact Or.inl ⟨es, rfl, by rw [hv, pure_ok.1 h]⟩
      · exact (undef_ok.1 h).elim
    · next xs =>
      msimp at h
      obtain ⟨i, hi, rfl⟩ := h
      exact Or.inr ⟨xs, i, rfl, hi, rfl⟩
    · exact (unsup_ok.1 h).elim

/-- An update of one key. -/
theorem inv_update1 {b k v : Expr}
    (h : evalF n c fuel env (mk (.update b [([.index k], v)])) = .ok w) :
    ∃ m bv kv vv, evalF m c fuel env b = .ok bv ∧ evalF m c fuel env k = .ok kv ∧
      evalF m c fuel env v = .ok vv ∧ updatePath [.index kv] bv vv = .ok w := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    simp only [List.forIn_cons, List.forIn_nil] at h
    msimp at h
    obtain ⟨bv, hb, h⟩ := h
    obtain ⟨_, ⟨_, ⟨_, ⟨kv, hk, rfl⟩, rfl⟩, vv, hv, u, hu, rfl⟩, h⟩ := h
    have := pure_ok.1 h
    subst this
    exact ⟨n, bv, kv, vv, hb, hk, hv, hu⟩

theorem domainF_set_ok {d : Expr} {xs : List Val}
    (h : domainF n c fuel env (.set d) = .ok xs) : ∃ m, evalF m c fuel env d = .ok (.set xs) := by
  cases n with
  | zero => rw [domainF] at h; exact (throw_ok.1 h).elim
  | succ n =>
    rw [domainF] at h
    msimp at h
    obtain ⟨v, hd, h⟩ := h
    split at h
    · exact ⟨n, by rw [hd, pure_ok.1 h]⟩
    · exact (unsup_ok.1 h).elim

/-- `quantF` with no binder left is the body's truth value. -/
theorem quantF_nil {ex : Bool} {body : Expr} :
    quantF (n + 1) c fuel env ex [] body = (evalF n c fuel env body >>= Val.asBool) := by
  rw [quantF]

/-- A quantifier over one domain. The body is evaluated at one budget for every element. -/
theorem inv_quantD {ex : Bool} {l : LocalId} {d : Domain} {body : Expr}
    (h : evalF n c fuel env (mk (.quant ex [(l, d)] body)) = .ok w) :
    ∃ m m' xs b, domainF m c fuel env d = .ok xs ∧
      quantL ex (fun x => evalF m' c fuel (env.put l x) body >>= Val.asBool) xs = .ok b ∧
      w = .bool b := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨b, h, rfl⟩ := h
    cases n with
    | zero => rw [quantF] at h; exact (throw_ok.1 h).elim
    | succ n =>
      rw [quantF_one] at h
      msimp at h
      obtain ⟨xs, hd, h⟩ := h
      cases n with
      | zero =>
        cases xs with
        | nil => exact ⟨_, 0, [], b, hd, h, rfl⟩
        | cons x xs =>
          rw [quantL, quantF] at h
          exact (throw_ok.1 (bind_ok.1 h).choose_spec.1).elim
      | succ n =>
        simp only [quantF_nil] at h
        exact ⟨_, n, xs, b, hd, h, rfl⟩

/-- A quantifier over several binders is the quantifier over its first binder of the
quantifier over the rest, at a larger budget. -/
theorem quant_split {ex : Bool} {l : LocalId} {d : Domain} {b : LocalId × Domain}
    {rest : List (LocalId × Domain)} {body : Expr} {t : TyId}
    (h : evalF n c fuel env (mk (.quant ex ((l, d) :: b :: rest) body)) = .ok w) :
    evalF (n + 2) c fuel env (mk (.quant ex [(l, d)] (.mk (.quant ex (b :: rest) body) t))) =
      .ok w := by
  match n, h with
  | 0, h0 => exact (evalF_zero.1 h0).elim
  | 1, h1 =>
    rw [evalF] at h1; msimp at h1; obtain ⟨_, h1, _⟩ := h1; rw [quantF] at h1
    exact (throw_ok.1 h1).elim
  | j + 2, h2 =>
    rw [evalF] at h2 ⊢
    msimp at h2
    obtain ⟨r, hr, rfl⟩ := h2
    rw [quantF_cons] at hr
    obtain ⟨xs, hd, hl⟩ := bind_ok.1 hr
    have hd' : domainF (j + 2) c fuel env d = .ok xs := domainF_mono (m := j + 2) (by omega) c fuel env hd not_budget_ok
    have hq : (fun x => quantF (j + 2) c fuel (env.put l x) ex [] (.mk (.quant ex (b :: rest) body) t)) =
        fun x => quantF j c fuel (env.put l x) ex (b :: rest) body := by
      funext x
      rw [quantF_nil, evalF]
      cases quantF j c fuel (env.put l x) ex (b :: rest) body <;> rfl
    simp only [quantF_cons, hd', hq, hl, bind, Except.bind, pure, Except.pure]

/-- A quantifier over one set. -/
theorem inv_quant1 {ex : Bool} {l : LocalId} {d body : Expr}
    (h : evalF n c fuel env (mk (.quant ex [(l, .set d)] body)) = .ok w) :
    ∃ m m' xs b, evalF m c fuel env d = .ok (.set xs) ∧
      quantL ex (fun x => evalF m' c fuel (env.put l x) body >>= Val.asBool) xs = .ok b ∧
      w = .bool b := by
  obtain ⟨_, m', xs, b, hd, h2, rfl⟩ := inv_quantD h
  obtain ⟨m, hd'⟩ := domainF_set_ok hd
  exact ⟨m, m', xs, b, hd', h2, rfl⟩

/-- `combosF` with no binder left is the continuation. -/
theorem combosF_nil {f : Env → M (List Val)} : combosF (n + 1) c fuel env [] f = f env := by
  rw [combosF]

/-- A set comprehension over one domain, filtered or not. -/
theorem inv_setOfD {l : LocalId} {d : Domain} {filter : Option Expr} {v : Expr}
    (h : evalF n c fuel env (mk (.setOf [(l, d)] filter v)) = .ok w) :
    ∃ m m' xs vals, domainF m c fuel env d = .ok xs ∧
      flatM (fun x => match filter with
        | some p => do
          if ← (← evalF m' c fuel (env.put l x) p).asBool then
            return [← evalF m' c fuel (env.put l x) v]
          else return []
        | none => do return [← evalF m' c fuel (env.put l x) v]) xs = .ok vals ∧
      w = .set (Val.normSet vals) := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨vals, h, hw⟩ := h
    have hw : w = .set (Val.normSet vals) := by
      split at hw
      · exact (throw_ok.1 hw).elim
      · exact (pure_ok.1 hw).symm
    cases n with
    | zero => rw [combosF] at h; exact (throw_ok.1 h).elim
    | succ n =>
      rw [combosF_one] at h
      msimp at h
      obtain ⟨xs, hd, h⟩ := h
      cases n with
      | zero =>
        cases xs with
        | nil =>
          rw [flatM, pure_ok] at h
          subst h
          exact ⟨_, 0, [], [], hd, rfl, hw⟩
        | cons x xs =>
          rw [flatM, combosF] at h
          exact (throw_ok.1 (bind_ok.1 h).choose_spec.1).elim
      | succ n =>
        simp only [combosF_nil] at h
        exact ⟨_, n + 1 + 1, xs, vals, hd, h, hw⟩

/-- A set comprehension over two domains: for each element of the first, the flattened values
over the second, at budgets the evaluation chose. -/
theorem inv_setOf2 {l₁ l₂ : LocalId} {d₁ d₂ : Domain} {filter : Option Expr} {v : Expr}
    (h : evalF n c fuel env (mk (.setOf [(l₁, d₁), (l₂, d₂)] filter v)) = .ok w) :
    ∃ m m₂ m' xs vals, domainF m c fuel env d₁ = .ok xs ∧
      flatM (fun x => domainF m₂ c fuel (env.put l₁ x) d₂ >>= flatM fun y =>
        match filter with
        | some p => do
          if ← (← evalF m' c fuel ((env.put l₁ x).put l₂ y) p).asBool then
            return [← evalF m' c fuel ((env.put l₁ x).put l₂ y) v]
          else return []
        | none => do return [← evalF m' c fuel ((env.put l₁ x).put l₂ y) v]) xs = .ok vals ∧
      w = .set (Val.normSet vals) := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨vals, h, hw⟩ := h
    have hw : w = .set (Val.normSet vals) := by
      split at hw
      · exact (throw_ok.1 hw).elim
      · exact (pure_ok.1 hw).symm
    cases n with
    | zero => rw [combosF] at h; exact (throw_ok.1 h).elim
    | succ j =>
      rw [combosF_cons] at h
      obtain ⟨xs, hd, h⟩ := bind_ok.1 h
      refine ⟨_, j - 1, j + 1, xs, vals, hd, flatM_congr_ok (fun x r hx => ?_) h, hw⟩
      cases j with
      | zero => rw [combosF] at hx; exact (throw_ok.1 hx).elim
      | succ i =>
        rw [combosF_one] at hx
        obtain ⟨ys, hy, hx⟩ := bind_ok.1 hx
        simp only [Nat.add_sub_cancel, hy, bind, Except.bind]
        refine flatM_congr_ok (fun y r hr => ?_) hx
        cases i with
        | zero => rw [combosF] at hr; exact (throw_ok.1 hr).elim
        | succ i => rw [combosF_nil] at hr; exact hr

/-- A filtered set comprehension over one set. -/
theorem inv_setOf1 {l : LocalId} {d p v : Expr}
    (h : evalF n c fuel env (mk (.setOf [(l, .set d)] (some p) v)) = .ok w) :
    ∃ m m' xs vals, evalF m c fuel env d = .ok (.set xs) ∧
      flatM (fun x => do
        if ← (← evalF m' c fuel (env.put l x) p).asBool then
          return [← evalF m' c fuel (env.put l x) v]
        else return []) xs = .ok vals ∧
      w = .set (Val.normSet vals) := by
  obtain ⟨_, m', xs, vals, hd, h, hw⟩ := inv_setOfD h
  obtain ⟨m, hd'⟩ := domainF_set_ok hd
  exact ⟨m, m', xs, vals, hd', h, hw⟩

theorem forIn_put (f : Val → M Val) : ∀ (xs : List Val) (acc : List (Val × Val)),
    forIn xs acc (fun x out => do
      let v ← f x
      pure (ForInStep.yield (Val.put x v out))) = putM f xs acc
  | [], acc => by simp [putM]
  | x :: xs, acc => by
    simp only [List.forIn_cons, putM, bind_assoc]
    cases f x with
    | error e => rfl
    | ok v => simpa [bind, Except.bind, pure, Except.pure] using forIn_put f xs _

/-- A map comprehension over one domain. -/
theorem inv_mapOfD {l : LocalId} {d : Domain} {v : Expr}
    (h : evalF n c fuel env (mk (.mapOf l d v)) = .ok w) :
    ∃ m m' xs out, domainF m c fuel env d = .ok xs ∧
      putM (fun x => evalF m' c fuel (env.put l x) v) xs [] = .ok out ∧ w = .map out := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨xs, hd, out, hs, rfl⟩ := h
    exact ⟨_, n, xs, out, hd, (forIn_put _ xs []).symm.trans hs, rfl⟩

/-- A map comprehension over one set. -/
theorem inv_mapOf {l : LocalId} {d v : Expr}
    (h : evalF n c fuel env (mk (.mapOf l (.set d) v)) = .ok w) :
    ∃ m m' xs out, evalF m c fuel env d = .ok (.set xs) ∧
      putM (fun x => evalF m' c fuel (env.put l x) v) xs [] = .ok out ∧ w = .map out := by
  obtain ⟨_, m', xs, out, hd, h2, rfl⟩ := inv_mapOfD h
  obtain ⟨m, hd'⟩ := domainF_set_ok hd
  exact ⟨m, m', xs, out, hd', h2, rfl⟩

/-- A choice from one domain: the first element the predicate accepts. -/
theorem inv_chooseD {l : LocalId} {d : Domain} {p : Expr}
    (h : evalF n c fuel env (mk (.choose l d p)) = .ok w) :
    ∃ m m' xs, domainF m c fuel env d = .ok xs ∧
      xs.findM? (fun x => evalF m' c fuel (env.put l x) p >>= Val.asBool) = .ok (some w) := by
  cases n with
  | zero => exact (evalF_zero.1 h).elim
  | succ n =>
    rw [evalF] at h
    msimp at h
    obtain ⟨xs, hd, found, hf, h⟩ := h
    cases found with
    | none => exact (undef_ok.1 h).elim
    | some x => cases pure_ok.1 h; exact ⟨_, n, xs, hd, hf⟩

/-- A choice from one set. -/
theorem inv_choose {l : LocalId} {d p : Expr}
    (h : evalF n c fuel env (mk (.choose l (.set d) p)) = .ok w) :
    ∃ m m' xs, evalF m c fuel env d = .ok (.set xs) ∧
      xs.findM? (fun x => evalF m' c fuel (env.put l x) p >>= Val.asBool) = .ok (some w) := by
  obtain ⟨_, m', xs, hd, h⟩ := inv_chooseD h
  obtain ⟨m, hd'⟩ := domainF_set_ok hd
  exact ⟨m, m', xs, hd', h⟩

/-! ### Operators and built-ins on values -/

section vals
variable {x y : Val}

/-- The three integer operators that only check for overflow. -/
theorem binaryVals_arith {op : BinOp} {f : Int → Int → Int}
    (hop : ∀ x y, binaryVals op x y = (do chk (f (← x.asInt) (← y.asInt))))
    (h : binaryVals op x y = .ok w) :
    ∃ a b, x = .int a ∧ y = .int b ∧ w = .int (f a b) ∧ TypedTLA.inI64 (f a b) := by
  rw [hop] at h
  msimp at h
  obtain ⟨a, rfl, b, rfl, h⟩ := h
  exact ⟨a, b, rfl, rfl, chk_ok h⟩

theorem binaryVals_add (h : binaryVals .add x y = .ok w) :
    ∃ a b, x = .int a ∧ y = .int b ∧ w = .int (a + b) ∧ TypedTLA.inI64 (a + b) :=
  binaryVals_arith (fun _ _ => rfl) h

theorem binaryVals_sub (h : binaryVals .sub x y = .ok w) :
    ∃ a b, x = .int a ∧ y = .int b ∧ w = .int (a - b) ∧ TypedTLA.inI64 (a - b) :=
  binaryVals_arith (fun _ _ => rfl) h

theorem binaryVals_mul (h : binaryVals .mul x y = .ok w) :
    ∃ a b, x = .int a ∧ y = .int b ∧ w = .int (a * b) ∧ TypedTLA.inI64 (a * b) :=
  binaryVals_arith (fun _ _ => rfl) h

theorem binaryVals_div (h : binaryVals .div x y = .ok w) :
    ∃ a b, x = .int a ∧ y = .int b ∧ b ≠ 0 ∧ w = .int (a.tdiv b) ∧ TypedTLA.inI64 (a.tdiv b) := by
  simp only [binaryVals] at h
  msimp at h
  obtain ⟨b, rfl, h⟩ := h
  split at h
  · exact (undef_ok.1 h).elim
  · next hb =>
    msimp at h
    obtain ⟨a, rfl, h⟩ := h
    exact ⟨a, b, rfl, rfl, by simpa using hb, chk_ok h⟩

theorem binaryVals_rem (h : binaryVals .rem x y = .ok w) :
    ∃ a b, x = .int a ∧ y = .int b ∧ b ≠ 0 ∧ w = .int (a.tmod b) ∧ TypedTLA.inI64 (a.tmod b) := by
  simp only [binaryVals] at h
  msimp at h
  obtain ⟨b, rfl, h⟩ := h
  split at h
  · exact (undef_ok.1 h).elim
  · next hb =>
    msimp at h
    obtain ⟨a, rfl, h⟩ := h
    exact ⟨a, b, rfl, rfl, by simpa using hb, chk_ok h⟩

theorem binaryVals_lt (h : binaryVals .lt x y = .ok w) :
    ∃ a b, x = .int a ∧ y = .int b ∧ w = .bool (decide (a < b)) := by
  simp only [binaryVals] at h
  msimp at h
  obtain ⟨a, rfl, b, rfl, rfl⟩ := h
  exact ⟨a, b, rfl, rfl, rfl⟩

theorem binaryVals_le (h : binaryVals .le x y = .ok w) :
    ∃ a b, x = .int a ∧ y = .int b ∧ w = .bool (decide (a ≤ b)) := by
  simp only [binaryVals] at h
  msimp at h
  obtain ⟨a, rfl, b, rfl, rfl⟩ := h
  exact ⟨a, b, rfl, rfl, rfl⟩

theorem binaryVals_eq (h : binaryVals .eq x y = .ok w) : w = .bool (Val.cmp x y == .eq) := by
  simp only [binaryVals] at h
  exact (pure_ok.1 h).symm

theorem binaryVals_union (h : binaryVals .union x y = .ok w) :
    ∃ xs ys, x = .set xs ∧ y = .set ys ∧ w = .set (Val.normSet (xs ++ ys)) := by
  simp only [binaryVals] at h
  msimp at h
  obtain ⟨xs, rfl, ys, rfl, rfl⟩ := h
  exact ⟨xs, ys, rfl, rfl, rfl⟩

theorem binaryVals_intersect (h : binaryVals .intersect x y = .ok w) :
    ∃ xs ys, x = .set xs ∧ y = .set ys ∧ w = .set (xs.filter (Val.memSorted · ys)) := by
  simp only [binaryVals] at h
  msimp at h
  obtain ⟨ys, rfl, xs, rfl, rfl⟩ := h
  exact ⟨xs, ys, rfl, rfl, rfl⟩

theorem binaryVals_diff (h : binaryVals .diff x y = .ok w) :
    ∃ xs ys, x = .set xs ∧ y = .set ys ∧ w = .set (xs.filter fun v => !Val.memSorted v ys) := by
  simp only [binaryVals] at h
  msimp at h
  obtain ⟨ys, rfl, xs, rfl, rfl⟩ := h
  exact ⟨xs, ys, rfl, rfl, rfl⟩

theorem binaryVals_subset (h : binaryVals .subset x y = .ok w) :
    ∃ xs ys, x = .set xs ∧ y = .set ys ∧ w = .bool (xs.all (Val.memSorted · ys)) := by
  simp only [binaryVals] at h
  msimp at h
  obtain ⟨ys, rfl, xs, rfl, rfl⟩ := h
  exact ⟨xs, ys, rfl, rfl, rfl⟩

theorem binaryVals_concat (h : binaryVals .concat x y = .ok w) :
    ∃ xs ys, x = .seq xs ∧ y = .seq ys ∧ w = .seq (xs ++ ys) := by
  simp only [binaryVals] at h
  msimp at h
  obtain ⟨xs, rfl, ys, rfl, rfl⟩ := h
  exact ⟨xs, ys, rfl, rfl, rfl⟩

theorem builtinVals_keys (h : builtinVals .keys [x] = .ok w) :
    ∃ es, x = .map es ∧ w = .set (es.map (·.1)) := by
  cases x <;> simp [builtinVals, unsup_ok, pure_ok] at h
  exact ⟨_, rfl, h.symm⟩

theorem builtinVals_unionAll (h : builtinVals .unionAll [x] = .ok w) :
    ∃ xss parts, x = .set xss ∧ xss.mapM Val.asSet = .ok parts ∧ w = Val.mkSet parts.flatten := by
  cases x with
  | set xss =>
    simp only [builtinVals] at h
    obtain ⟨parts, hp, hw⟩ := bind_ok.1 h
    exact ⟨xss, parts, rfl, hp, (pure_ok.1 hw).symm⟩
  | _ => simp [builtinVals, unsup_ok] at h

theorem builtinVals_subsets (h : builtinVals .subsets [x] = .ok w) :
    ∃ xs, x = .set xs ∧
      w = .set (((List.range (xs.length + 1)).flatMap (sublistsLen · xs)).map Val.set) := by
  cases x with
  | set xs =>
    simp only [builtinVals] at h
    obtain ⟨l, hl, hw⟩ := bind_ok.1 h
    simp only [subsetsOf] at hl
    split at hl
    · exact (throw_ok.1 hl).elim
    · cases pure_ok.1 hl
      exact ⟨xs, rfl, (pure_ok.1 hw).symm⟩
  | _ => simp [builtinVals, unsup_ok] at h

theorem builtinVals_maps (h : builtinVals .maps [x, y] = .ok w) :
    ∃ ks vs, x = .set ks ∧ y = .set vs ∧
      w = Val.mkSet ((product (ks.map fun _ => vs)).map fun row => Val.map (ks.zip row)) := by
  cases x with
  | set ks =>
    cases y with
    | set vs =>
      simp only [builtinVals] at h
      split at h
      · exact (throw_ok.1 h).elim
      · exact ⟨ks, vs, rfl, rfl, (pure_ok.1 h).symm⟩
    | _ => simp [builtinVals, unsup_ok] at h
  | _ => simp [builtinVals, unsup_ok] at h

theorem builtinVals_head (h : builtinVals .head [x] = .ok w) : ∃ ys, x = .seq (w :: ys) := by
  cases x with
  | seq xs => cases xs <;> simp [builtinVals, undef_ok, pure_ok] at h; exact ⟨_, by rw [h]⟩
  | _ => simp [builtinVals, unsup_ok] at h

theorem builtinVals_tail (h : builtinVals .tail [x] = .ok w) :
    ∃ y ys, x = .seq (y :: ys) ∧ w = .seq ys := by
  cases x with
  | seq xs => cases xs <;> simp [builtinVals, undef_ok, pure_ok] at h; exact ⟨_, _, rfl, h.symm⟩
  | _ => simp [builtinVals, unsup_ok] at h

theorem builtinVals_rangeSet (h : builtinVals .rangeSet [x, y] = .ok w) :
    ∃ lo hi l, x = .int lo ∧ y = .int hi ∧ rangeVals lo hi = .ok l ∧ w = .set l := by
  cases x <;> cases y <;> simp [builtinVals, unsup_ok] at h
  next lo hi =>
    cases hl : rangeVals lo hi with
    | error e => rw [hl] at h; cases h
    | ok l => rw [hl] at h; cases h; exact ⟨lo, hi, l, rfl, rfl, hl, rfl⟩

theorem builtinVals_slice {z : Val} (h : builtinVals .slice [x, y, z] = .ok w) :
    ∃ xs lo hi, x = .seq xs ∧ y = .int lo ∧ z = .int hi ∧ 0 ≤ lo ∧ lo ≤ hi ∧
      hi ≤ xs.length ∧ w = .seq ((xs.drop lo.toNat).take (hi - lo).toNat) := by
  cases x <;> cases y <;> cases z <;> simp [builtinVals, unsup_ok] at h
  rename_i xs lo hi
  split at h
  · exact (undef_ok.1 h).elim
  · next hc =>
    simp only [not_or, Int.not_lt] at hc
    exact ⟨xs, lo, hi, rfl, rfl, rfl, hc.1.1, hc.1.2, by omega, (pure_ok.1 h).symm⟩

end vals

end Pipeline.IR
