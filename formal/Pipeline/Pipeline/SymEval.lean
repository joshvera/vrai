import Pipeline.Model
import Lean.Elab.Tactic

/-!
# Evaluation at a state whose integers and Booleans are not known

A proof certificate (`Pipeline/ProofCert.lean`, F0017) needs what `evalM` and `evalActionM`
give at an encoded state `enc x`, for every `x`: the shape of the value is known, its
integers and Booleans are variables. `evalM`'s own equations do not get there: each matches on
`.ok (.bool true)` and `.ok (.bool false)`, and `simp` stops at `.ok (.bool b)`.

Here each case of `evalM` and `evalActionM` is restated as a function of the results of its
subterms, with one lemma for that function at answers of the expected type:

    evalM_and : evalM c δ ρ (.and a b) = scR false false (evalM c δ ρ a) (evalM c δ ρ b)
    scR_and   : scR false false (.ok (.bool p)) (.ok (.bool q)) = .ok (.bool (p && q))

The
restatement is exact. The lemma at answers asks more than the evaluator does where it
short-circuits: both operands must be answers. `sym_eval` is `simp` with these lemmas and
`omega` for the bounds of checked integers (`chk_ok`).

Covered: the constructors `elabModel` gives a model without sequences, sets of sets, recursive
functions or bit vectors, including matches on sums (`caseR`) and map comprehensions
(`mapOfR`); of set literals, the choice from two Booleans (`evalOneOfList_bool2`). A term with
another constructor is left as it is, and the proof that uses `sym_eval` fails.
-/

namespace Pipeline.SymEval

open TypedTLA

/-! ### Expressions: each case as a function of its subterms' results -/

def ofOpt : Option Val → EvalRes
  | some v => .ok v
  | none => .err

def notR : EvalRes → EvalRes
  | .ok (.bool b) => .ok (.bool (!b))
  | _ => .err

/-- A short-circuit connective: the first operand at `stop` gives `out`, otherwise the second
operand's Boolean. `and` is `scR false false`, `or` is `scR true true`, `imp` is
`scR false true`. -/
def scR (stop out : Bool) : EvalRes → EvalRes → EvalRes
  | .ok (.bool a), r =>
    if a = stop then .ok (.bool out) else
      match r with
      | .ok (.bool b) => .ok (.bool b)
      | _ => .err
  | _, _ => .err

def iteR : EvalRes → EvalRes → EvalRes → EvalRes
  | .ok (.bool true), t, _ => t
  | .ok (.bool false), _, e => e
  | _, _, _ => .err

def eqR : EvalRes → EvalRes → EvalRes
  | .ok v, .ok w => .ok (.bool (decide (v = w)))
  | _, _ => .err

/-- A binary operation on integers. -/
def intR (f : Int → Int → EvalRes) : EvalRes → EvalRes → EvalRes
  | .ok (.int a), .ok (.int b) => f a b
  | _, _ => .err

def bindR : EvalRes → (Val → EvalRes) → EvalRes
  | .ok v, f => f v
  | .err, _ => .err

def pairR : EvalRes → EvalRes → EvalRes
  | .ok v, .ok w => .ok (.pair v w)
  | _, _ => .err

def fstR : EvalRes → EvalRes
  | .ok (.pair v _) => .ok v
  | _ => .err

def sndR : EvalRes → EvalRes
  | .ok (.pair _ v) => .ok v
  | _ => .err

def insR : EvalRes → EvalRes → EvalRes
  | .ok v, .ok (.set xs) => .ok (.set (canonSet (v :: xs)))
  | _, _ => .err

def memR : EvalRes → EvalRes → EvalRes
  | .ok v, .ok (.set xs) => .ok (.bool (decide (v ∈ xs)))
  | _, _ => .err

def idxR : EvalRes → EvalRes → EvalRes
  | .ok (.map es), .ok k => ofOpt (mapLookup es k)
  | _, _ => .err

def updR : EvalRes → EvalRes → EvalRes → EvalRes
  | .ok (.map es), .ok k, .ok v => .ok (.map (updateMapEntries es k v))
  | _, _, _ => .err

def domR : EvalRes → EvalRes
  | .ok (.map es) => .ok (.set (canonSet (mapDomain es)))
  | _ => .err

/-- A map comprehension over a set: the body at each element, in the canonical order. -/
def mapOfR : EvalRes → (Val → EvalRes) → EvalRes
  | .ok (.set xs), f =>
    match evalMapOfList f (canonSet xs) with
    | some es => .ok (.map (sortEntries es))
    | none => .err
  | _, _ => .err

/-- One entry of a map comprehension: the key with the body's answer, before the rest. -/
def mapConsR (x : Val) : EvalRes → Option (List (Val × Val)) → Option (List (Val × Val))
  | .ok v, some rest => some ((x, v) :: rest)
  | _, _ => none

/-- A match on a sum: the left arm at an `inl`'s payload, the right at an `inr`'s. -/
def caseR : EvalRes → (Val → EvalRes) → (Val → EvalRes) → EvalRes
  | .ok (.inl v), f, _ => f v
  | .ok (.inr v), _, g => g v
  | _, _, _ => .err

/-- A quantifier `q` over a set, in the canonical order. -/
def quantR (q : (Val → EvalRes) → List Val → EvalRes) :
    EvalRes → (Val → EvalRes) → EvalRes
  | .ok (.set xs), f => q f (sortVals xs)
  | _, _ => .err

/-- One element of a quantifier's list: the body at `stop` ends it, otherwise the rest
decides. `forall` is `stepR false`, `exists` is `stepR true`. -/
def stepR (stop : Bool) : EvalRes → EvalRes → EvalRes
  | .ok (.bool a), r => if a = stop then .ok (.bool stop) else r
  | _, _ => .err

local macro "ev_close" : tactic => `(tactic| all_goals ((repeat' split) <;> simp_all))

section

variable (c : Cfg) (δ : FnEnv) (ρ : ValEnv)

theorem evalM_var (x : Var) : evalM c δ ρ (.var x) = ofOpt (ρ x) := by
  simp only [evalM, ofOpt] <;> ev_close
theorem evalM_boolLit (b : Bool) : evalM c δ ρ (.boolLit b) = .ok (.bool b) := by
  simp only [evalM]
theorem evalM_intLit (n : Int) : evalM c δ ρ (.intLit n) = c.ints.chk n := by simp only [evalM]
theorem evalM_not (e : Expr) : evalM c δ ρ (.not e) = notR (evalM c δ ρ e) := by
  simp only [evalM, notR] <;> ev_close
theorem evalM_and (a b : Expr) :
    evalM c δ ρ (.and a b) = scR false false (evalM c δ ρ a) (evalM c δ ρ b) := by
  simp only [evalM, scR] <;> ev_close
theorem evalM_or (a b : Expr) :
    evalM c δ ρ (.or a b) = scR true true (evalM c δ ρ a) (evalM c δ ρ b) := by
  simp only [evalM, scR] <;> ev_close
theorem evalM_imp (a b : Expr) :
    evalM c δ ρ (.imp a b) = scR false true (evalM c δ ρ a) (evalM c δ ρ b) := by
  simp only [evalM, scR] <;> ev_close
theorem evalM_ite (a t e : Expr) :
    evalM c δ ρ (.ite a t e) = iteR (evalM c δ ρ a) (evalM c δ ρ t) (evalM c δ ρ e) := by
  simp only [evalM, iteR] <;> ev_close
theorem evalM_eq (a b : Expr) :
    evalM c δ ρ (.eq a b) = eqR (evalM c δ ρ a) (evalM c δ ρ b) := by
  simp only [evalM, eqR] <;> ev_close
theorem evalM_add (a b : Expr) :
    evalM c δ ρ (.add a b) =
      intR (fun x y => c.ints.chk (x + y)) (evalM c δ ρ a) (evalM c δ ρ b) := by
  simp only [evalM, intR] <;> ev_close
theorem evalM_sub (a b : Expr) :
    evalM c δ ρ (.sub a b) =
      intR (fun x y => c.ints.chk (x - y)) (evalM c δ ρ a) (evalM c δ ρ b) := by
  simp only [evalM, intR] <;> ev_close
theorem evalM_mul (a b : Expr) :
    evalM c δ ρ (.mul a b) =
      intR (fun x y => c.ints.chk (x * y)) (evalM c δ ρ a) (evalM c δ ρ b) := by
  simp only [evalM, intR] <;> ev_close
theorem evalM_lt (a b : Expr) :
    evalM c δ ρ (.lt a b) =
      intR (fun x y => .ok (.bool (decide (x < y)))) (evalM c δ ρ a) (evalM c δ ρ b) := by
  simp only [evalM, intR] <;> ev_close
theorem evalM_le (a b : Expr) :
    evalM c δ ρ (.le a b) =
      intR (fun x y => .ok (.bool (decide (x ≤ y)))) (evalM c δ ρ a) (evalM c δ ρ b) := by
  simp only [evalM, intR] <;> ev_close
theorem evalM_letIn (x : Var) (a b : Expr) :
    evalM c δ ρ (.letIn x a b) =
      bindR (evalM c δ ρ a) (fun v => evalM c δ (ρ.extend x v) b) := by
  simp only [evalM, bindR] <;> ev_close
theorem evalM_pair (a b : Expr) :
    evalM c δ ρ (.pair a b) = pairR (evalM c δ ρ a) (evalM c δ ρ b) := by
  simp only [evalM, pairR] <;> ev_close
theorem evalM_fst (a : Expr) : evalM c δ ρ (.fst a) = fstR (evalM c δ ρ a) := by
  simp only [evalM, fstR] <;> ev_close
theorem evalM_snd (a : Expr) : evalM c δ ρ (.snd a) = sndR (evalM c δ ρ a) := by
  simp only [evalM, sndR] <;> ev_close
theorem evalM_inl (a : Expr) :
    evalM c δ ρ (.inl a) = bindR (evalM c δ ρ a) (fun v => .ok (.inl v)) := by
  simp only [evalM, bindR] <;> ev_close
theorem evalM_inr (a : Expr) :
    evalM c δ ρ (.inr a) = bindR (evalM c δ ρ a) (fun v => .ok (.inr v)) := by
  simp only [evalM, bindR] <;> ev_close
theorem evalM_matchSum (s : Expr) (x : Var) (eL : Expr) (y : Var) (eR : Expr) :
    evalM c δ ρ (.matchSum s x eL y eR) =
      caseR (evalM c δ ρ s) (fun v => evalM c δ (ρ.extend x v) eL)
        (fun v => evalM c δ (ρ.extend y v) eR) := by
  simp only [evalM, caseR] <;> ev_close
theorem evalM_mapOf (x : Var) (d b : Expr) :
    evalM c δ ρ (.mapOf x d b) = mapOfR (evalM c δ ρ d) (fun v => evalM c δ (ρ.extend x v) b) := by
  simp only [evalM, mapOfR] <;> ev_close
theorem evalM_rangeSet (a b : Expr) :
    evalM c δ ρ (.rangeSet a b) =
      intR (fun x y => .ok (.set (makeRangeSet x y))) (evalM c δ ρ a) (evalM c δ ρ b) := by
  simp only [evalM, intR] <;> ev_close
theorem evalM_setEmpty : evalM c δ ρ .setEmpty = .ok (.set []) := by simp only [evalM]
theorem evalM_setInsert (a b : Expr) :
    evalM c δ ρ (.setInsert a b) = insR (evalM c δ ρ a) (evalM c δ ρ b) := by
  simp only [evalM, insR] <;> ev_close
theorem evalM_mem (a b : Expr) :
    evalM c δ ρ (.mem a b) = memR (evalM c δ ρ a) (evalM c δ ρ b) := by
  simp only [evalM, memR] <;> ev_close
theorem evalM_mapIdx (a b : Expr) :
    evalM c δ ρ (.mapIdx a b) = idxR (evalM c δ ρ a) (evalM c δ ρ b) := by
  simp only [evalM, idxR, ofOpt] <;> ev_close
theorem evalM_mapUpdate (a b e : Expr) :
    evalM c δ ρ (.mapUpdate a b e) =
      updR (evalM c δ ρ a) (evalM c δ ρ b) (evalM c δ ρ e) := by
  simp only [evalM, updR] <;> ev_close
theorem evalM_mapDom (a : Expr) : evalM c δ ρ (.mapDom a) = domR (evalM c δ ρ a) := by
  simp only [evalM, domR] <;> ev_close
theorem evalM_forallIn (x : Var) (d b : Expr) :
    evalM c δ ρ (.forallIn x d b) =
      quantR evalForallList (evalM c δ ρ d) (fun v => evalM c δ (ρ.extend x v) b) := by
  simp only [evalM, quantR] <;> ev_close
theorem evalM_existsIn (x : Var) (d b : Expr) :
    evalM c δ ρ (.existsIn x d b) =
      quantR evalExistsList (evalM c δ ρ d) (fun v => evalM c δ (ρ.extend x v) b) := by
  simp only [evalM, quantR] <;> ev_close

end

theorem evalForallList_nil (f : Val → EvalRes) : evalForallList f [] = .ok (.bool true) := rfl
theorem evalExistsList_nil (f : Val → EvalRes) : evalExistsList f [] = .ok (.bool false) := rfl
theorem evalForallList_cons (f : Val → EvalRes) (v : Val) (vs : List Val) :
    evalForallList f (v :: vs) = stepR false (f v) (evalForallList f vs) := by
  simp only [evalForallList, stepR] <;> ev_close
theorem evalExistsList_cons (f : Val → EvalRes) (v : Val) (vs : List Val) :
    evalExistsList f (v :: vs) = stepR true (f v) (evalExistsList f vs) := by
  simp only [evalExistsList, stepR] <;> ev_close

/-! ### At answers -/

section

variable (v w : Val) (p q : Bool)

@[simp] theorem ofOpt_some : ofOpt (some v) = .ok v := rfl
@[simp] theorem notR_ok : notR (.ok (.bool p)) = .ok (.bool (!p)) := rfl
@[simp] theorem scR_and :
    scR false false (.ok (.bool p)) (.ok (.bool q)) = .ok (.bool (p && q)) := by
  cases p <;> rfl
@[simp] theorem scR_or : scR true true (.ok (.bool p)) (.ok (.bool q)) = .ok (.bool (p || q)) := by
  cases p <;> rfl
@[simp] theorem scR_imp :
    scR false true (.ok (.bool p)) (.ok (.bool q)) = .ok (.bool (!p || q)) := by
  cases p <;> rfl
@[simp] theorem iteR_ok : iteR (.ok (.bool p)) (.ok v) (.ok w) = .ok (if p then v else w) := by
  cases p <;> rfl
@[simp] theorem eqR_ok : eqR (.ok v) (.ok w) = .ok (.bool (decide (v = w))) := rfl
@[simp] theorem intR_ok (f : Int → Int → EvalRes) (a b : Int) :
    intR f (.ok (.int a)) (.ok (.int b)) = f a b := rfl
@[simp] theorem mapOfR_ok (xs : List Val) (f : Val → EvalRes) :
    mapOfR (.ok (.set xs)) f =
      match evalMapOfList f (canonSet xs) with
      | some es => .ok (.map (sortEntries es))
      | none => .err := rfl
theorem evalMapOfList_nil (f : Val → EvalRes) : evalMapOfList f [] = some [] := rfl
theorem evalMapOfList_cons (f : Val → EvalRes) (x : Val) (xs : List Val) :
    evalMapOfList f (x :: xs) = mapConsR x (f x) (evalMapOfList f xs) := by
  simp only [evalMapOfList, mapConsR] <;> split <;> simp_all
@[simp] theorem mapConsR_ok (x v : Val) (rest : List (Val × Val)) :
    mapConsR x (.ok v) (some rest) = some ((x, v) :: rest) := rfl
@[simp] theorem caseR_inl (f g : Val → EvalRes) : caseR (.ok (.inl v)) f g = f v := rfl
@[simp] theorem caseR_inr (f g : Val → EvalRes) : caseR (.ok (.inr v)) f g = g v := rfl
/-- A match on a sum whose constructor is not known: both arms, under the condition. -/
@[simp] theorem caseR_ite (p : Prop) [Decidable p] (v w : Val) (f g : Val → EvalRes) :
    caseR (.ok (if p then v else w)) f g = if p then caseR (.ok v) f g else caseR (.ok w) f g := by
  split <;> rfl
/-- Two answers under a condition, as one answer: what the arms of a match give. -/
theorem ok_ite (p : Prop) [Decidable p] (v w : Val) :
    (if p then EvalRes.ok v else .ok w) = .ok (if p then v else w) := by
  split <;> rfl
theorem bool_ite (p : Prop) [Decidable p] (a b : Bool) :
    (if p then Val.bool a else .bool b) = .bool (if p then a else b) := by
  split <;> rfl
@[simp] theorem bindR_ok (f : Val → EvalRes) : bindR (.ok v) f = f v := rfl
@[simp] theorem pairR_ok : pairR (.ok v) (.ok w) = .ok (.pair v w) := rfl
@[simp] theorem fstR_ok : fstR (.ok (.pair v w)) = .ok v := rfl
@[simp] theorem sndR_ok : sndR (.ok (.pair v w)) = .ok w := rfl
@[simp] theorem insR_ok (xs : List Val) :
    insR (.ok v) (.ok (.set xs)) = .ok (.set (canonSet (v :: xs))) := rfl
@[simp] theorem memR_ok (xs : List Val) :
    memR (.ok v) (.ok (.set xs)) = .ok (.bool (decide (v ∈ xs))) := rfl
@[simp] theorem idxR_ok (es : List (Val × Val)) :
    idxR (.ok (.map es)) (.ok v) = ofOpt (mapLookup es v) := rfl
@[simp] theorem updR_ok (es : List (Val × Val)) :
    updR (.ok (.map es)) (.ok v) (.ok w) = .ok (.map (updateMapEntries es v w)) := rfl
@[simp] theorem domR_ok (es : List (Val × Val)) :
    domR (.ok (.map es)) = .ok (.set (canonSet (mapDomain es))) := rfl
@[simp] theorem quantR_ok (g : (Val → EvalRes) → List Val → EvalRes) (xs : List Val)
    (f : Val → EvalRes) : quantR g (.ok (.set xs)) f = g f (sortVals xs) := rfl
@[simp] theorem stepR_all : stepR false (.ok (.bool p)) (.ok (.bool q)) = .ok (.bool (p && q)) := by
  cases p <;> rfl
@[simp] theorem stepR_ex : stepR true (.ok (.bool p)) (.ok (.bool q)) = .ok (.bool (p || q)) := by
  cases p <;> rfl

end

/-- A checked integer within the bounds is an answer. -/
theorem chk_ok (n : Int) (h1 : -9223372036854775808 ≤ n) (h2 : n ≤ 9223372036854775807) :
    IntMode.checked64.chk n = .ok (.int n) := by
  simp [IntMode.chk, inI64b, h1, h2]

/-! ### Actions -/

def retR : EvalRes → List Val × Bool
  | .ok v => ([v], false)
  | .err => ([], true)

def bindA : EvalRes → (Val → List Val × Bool) → List Val × Bool
  | .ok v, f => f v
  | .err, _ => ([], true)

def reqR : EvalRes → List Val × Bool → List Val × Bool
  | .ok (.bool true), r => r
  | .ok (.bool false), _ => ([], false)
  | _, _ => ([], true)

def oneR : EvalRes → (Val → List Val × Bool) → List Val × Bool
  | .ok (.set xs), f => evalAction.evalOneOfList f (sortVals xs)
  | _, _ => ([], true)

section

variable (c : Cfg) (ρ : ValEnv)

theorem evalActionM_ret (e : Expr) : evalActionM c ρ (.ret e) = retR (evalM c .empty ρ e) := by
  simp only [evalActionM, retR] <;> ev_close
theorem evalActionM_letAct (x : Var) (e : Expr) (a : Action) :
    evalActionM c ρ (.letAct x e a) =
      bindA (evalM c .empty ρ e) (fun v => evalActionM c (ρ.extend x v) a) := by
  simp only [evalActionM, bindA] <;> ev_close
theorem evalActionM_req (e : Expr) (a : Action) :
    evalActionM c ρ (.req e a) = reqR (evalM c .empty ρ e) (evalActionM c ρ a) := by
  simp only [evalActionM, reqR] <;> ev_close
theorem evalActionM_any (bs : List Action) : evalActionM c ρ (.any bs) = evalActionsM c ρ bs := by
  simp only [evalActionM]
theorem evalActionM_oneOf (x : Var) (d : Expr) (a : Action) :
    evalActionM c ρ (.oneOf x d a) =
      oneR (evalM c .empty ρ d) (fun v => evalActionM c (ρ.extend x v) a) := by
  simp only [evalActionM, oneR] <;> ev_close
theorem evalActionsM_nil : evalActionsM c ρ [] = ([], false) := by simp only [evalActionsM]
theorem evalActionsM_cons (a : Action) (bs : List Action) :
    evalActionsM c ρ (a :: bs) =
      ((evalActionM c ρ a).1 ++ (evalActionsM c ρ bs).1,
        (evalActionM c ρ a).2 || (evalActionsM c ρ bs).2) := by
  simp only [evalActionsM]

end

theorem evalOneOfList_nil (f : Val → List Val × Bool) :
    evalAction.evalOneOfList f [] = ([], false) := rfl
theorem evalOneOfList_cons (f : Val → List Val × Bool) (v : Val) (vs : List Val) :
    evalAction.evalOneOfList f (v :: vs) =
      ((f v).1 ++ (evalAction.evalOneOfList f vs).1,
        (f v).2 || (evalAction.evalOneOfList f vs).2) :=
  rfl

@[simp] theorem retR_ok (v : Val) : retR (.ok v) = ([v], false) := rfl
@[simp] theorem bindA_ok (v : Val) (f : Val → List Val × Bool) : bindA (.ok v) f = f v := rfl
@[simp] theorem reqR_ok (p : Bool) (r : List Val × Bool) :
    reqR (.ok (.bool p)) r = (if p then r.1 else [], p && r.2) := by
  cases p <;> rfl
@[simp] theorem oneR_ok (xs : List Val) (f : Val → List Val × Bool) :
    oneR (.ok (.set xs)) f = evalAction.evalOneOfList f (sortVals xs) := rfl

/-- A choice from a set of two Booleans that are not known, `{b, c}`: one candidate where
they are equal, `false` and then `true` where they are not. -/
theorem evalOneOfList_bool2 (f : Val → List Val × Bool) (b c : Bool) :
    evalAction.evalOneOfList f (sortVals (canonSet (.bool b :: canonSet [.bool c]))) =
      (if b = c then (f (.bool b)).1 else (f (.bool false)).1 ++ (f (.bool true)).1,
       if b = c then (f (.bool b)).2 else (f (.bool false)).2 || (f (.bool true)).2) := by
  cases b <;> cases c <;>
    simp [show sortVals (canonSet [.bool false, .bool false]) = [.bool false] by decide,
      show sortVals (canonSet [.bool false, .bool true]) = [.bool false, .bool true] by decide,
      show sortVals (canonSet [.bool true, .bool false]) = [.bool false, .bool true] by decide,
      show sortVals (canonSet [.bool true, .bool true]) = [.bool true] by decide,
      show canonSet [.bool false] = [.bool false] by decide,
      show canonSet [.bool true] = [.bool true] by decide, evalOneOfList_cons, evalOneOfList_nil]

/-! ### Guarded successors -/

theorem map_ite {α β : Type} (f : α → β) (p : Prop) [Decidable p] (l l' : List α) :
    List.map f (if p then l else l') = if p then List.map f l else List.map f l' := by
  split <;> rfl

theorem map_ite_nil {α β : Type} (f : α → β) (p : Prop) [Decidable p] (l : List α) :
    List.map f (if p then l else []) = if p then List.map f l else [] := by
  split <;> rfl

theorem forall_mem_ite_nil {α : Type} (p : Prop) [Decidable p] (l : List α) (P : α → Prop) :
    (∀ y ∈ (if p then l else []), P y) ↔ (p → ∀ y ∈ l, P y) := by
  split <;> simp [*]

theorem mem_ite {α : Type} (p : Prop) [Decidable p] (l l' : List α) (y : α) :
    y ∈ (if p then l else l') ↔ (p ∧ y ∈ l) ∨ (¬ p ∧ y ∈ l') := by
  split <;> simp [*]

/-! ### Tactics -/

/-- Closes `a = b` with `Eq.refl a`, which the kernel checks and the elaborator does not: for
an equation between closed terms that only evaluation decides. -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, lhs, _) := (← Lean.instantiateMVars (← g.getType)).eq?
    | throwError "kernel_rfl: the goal is not an equation"
  g.assign (← Lean.Meta.mkEqRefl lhs)

/-- Evaluates `evalM` and `evalActionM` at a state whose shape is known and whose integers
and Booleans are not: `simp` with the lemmas above, and `omega` for the bounds of checked
integers, from the hypotheses. The arguments are the definitions to unfold and the facts of
the model at hand: its ranges, its map updates and its encoding. -/
syntax "sym_eval" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

/-- `sym_eval` that also uses the conditions of the `if`s it is under: for a match on a sum
whose constructor is not known (`caseR_ite`), where `elab` reads a constructor's payload under a
guard that the constructor is the one, and its other arms give `false`. -/
syntax "sym_eval_ctx" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

/-- `sym_eval`, with `simp`'s `contextual` switch. -/
syntax "sym_eval_with " term:max " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| sym_eval [$ls,*]) => `(tactic| sym_eval_with false [$ls,*])
  | `(tactic| sym_eval_ctx [$ls,*]) => `(tactic| sym_eval_with true [ok_ite, bool_ite, $ls,*])

macro_rules
  | `(tactic| sym_eval_with $ctx [$ls,*]) => `(tactic|
      simp (config := { maxSteps := 4000000, contextual := $ctx }) (disch := omega) [evalM_var, evalM_boolLit, evalM_intLit, evalM_not, evalM_and,
        evalM_or, evalM_imp, evalM_ite, evalM_eq, evalM_add, evalM_sub, evalM_mul, evalM_lt,
        evalM_le, evalM_letIn, evalM_pair, evalM_fst, evalM_snd, evalM_inl, evalM_inr, evalM_matchSum, evalM_mapOf, evalM_rangeSet,
        evalM_setEmpty, evalM_setInsert, evalM_mem, evalM_mapIdx, evalM_mapUpdate, evalM_mapDom, evalM_forallIn, evalM_existsIn,
        evalForallList_cons, evalExistsList_cons, evalForallList_nil, evalExistsList_nil,
        evalActionM_ret, evalActionM_letAct, evalActionM_req, evalActionM_any,
        evalActionM_oneOf, evalActionsM_nil, evalActionsM_cons, evalOneOfList_nil,
        evalOneOfList_cons, evalMapOfList_nil, evalMapOfList_cons, chk_ok, ValEnv.extend, mapLookup, mapDomain, mem_canonSet, $ls,*])

end Pipeline.SymEval
