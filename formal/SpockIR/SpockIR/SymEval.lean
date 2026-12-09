import SpockIR.Eval
import SpockIR.Rename

/-!
# The evaluator under a symmetry

`evalS` and its companions are `evalF` (`SpockIR.Eval`) as the engine evaluates a model with a
declared symmetry (RFD0007), with the checks that make the answer independent of the names of
the permuted atoms. `evalF` is unchanged. Two theorems justify the definition: a value of
`evalS` is `evalF`'s value (`SpockIR.SymAgree`), and `evalS` commutes with every renaming of
the permuted atoms (`SpockIR.Equivariant`).

What differs from `evalF`:

* **Loops run to their end.** `all`, `any`, `choose`, the comprehensions and `enabled`
  evaluate every element (`allS`, `collectS`). If any element fails the loop fails with
  `symErr`, one `unsupported` error whatever the element's error: the first error in the
  domain's order depends on the names. `Defined` does not catch it.
* **`choose`** answers the only matching element. With several it answers the least only if
  the domain's order is the same under every renaming (`Dom.ord`: a sequence, or a set
  without atoms of a permuted type), and refuses otherwise. `seqOf` refuses a domain whose
  order is not fixed.
* **The order is read only where a renaming keeps it.** `==`, `!=`, `in`, the set operators,
  map keys and update paths check `compat` on their operands; a set literal and a
  comprehension check their elements; every node's value is checked homogeneous (`okVal`).
  Well-typedness is not proved from the IR's types: the checks are dynamic.
* **Built-ins.** On arguments with atoms of a permuted type only `len`, `keys`, `hasKey`,
  `remove`, `push`, `head`, `tail`, `slice`, `elements`, `unionAll`, `maps`; any built-in
  (`min`, `max`, `subsets`, ...) on other arguments, with a canonical answer.
* **Atoms by name.** A literal atom of a permuted type and every atom pattern are refused:
  a pattern compares atoms by index.
* **Type domains** are `Bool`, a range, the atoms of a type, a finite type without sets
  (variants, structs, tuples of these; `typeValsW`), or a finite type whose values hold no
  atom of a permuted type (`fixedVals`). `sumOf` refuses a sum that overflows in
  some order of its terms.

A refusal is an `unsupported` error: inconclusive, as elsewhere in the evaluator.
-/

namespace SpockIR

/-- The types the model's symmetry permutes. -/
def Ctx.perm (c : Ctx) (t : TypeId) : Bool := c.prog.model.symmetry.contains t

/-- The error of a loop that a symmetry runs to its end, when any element fails. It is not
`undefined`, so `Defined` does not catch it: the plain evaluator may never reach the element. -/
def symErr : Err := .unsupported "an element of a loop fails, and a symmetry runs the loop to its end"

/-- Refuse unless `b`. -/
def need (b : Bool) (m : String) : M Unit := if b then pure () else unsup m

/-- A node's value must be homogeneous. -/
def okVal (v : Val) : M Val :=
  if Val.compat v v then pure v else unsup "a value that mixes types"

/-- Two lists related element by element. -/
inductive All₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All₂ R [] []
  | cons {a : α} {b : β} {l₁ : List α} {l₂ : List β} : R a b → All₂ R l₁ l₂ → All₂ R (a :: l₁) (b :: l₂)

theorem All₂.imp {α β : Type} {R S : α → β → Prop} (h : ∀ {a b}, R a b → S a b) :
    ∀ {l₁ : List α} {l₂ : List β}, All₂ R l₁ l₂ → All₂ S l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons r t => .cons (h r) (All₂.imp h t)

/-- Every element's result; `symErr` if any fails. -/
def allS {α β : Type} (f : α → M β) : List α → M (List β)
  | [] => pure []
  | x :: xs => match f x, allS f xs with
    | .ok y, .ok ys => pure (y :: ys)
    | _, _ => throw symErr

/-! ### Patterns and steps without atom patterns -/

mutual
/-- No atom pattern: a pattern compares atoms by index. -/
def Pattern.noAtom : Pattern → Bool
  | .atom _ _ => false
  | .ctor _ _ ps => Pattern.noAtomL ps
  | .tuple ps => Pattern.noAtomL ps
  | .or ps => Pattern.noAtomL ps
  | _ => true

def Pattern.noAtomL : List Pattern → Bool
  | [] => true
  | p :: ps => p.noAtom && Pattern.noAtomL ps
end

mutual
/-- No `match` of the step has an atom pattern. -/
def Step.patsOk : Step → Bool
  | .yield _ | .stop | .random _ _ _ => true
  | .let_ _ _ k | .oneOf _ _ k | .bind _ _ _ k => k.patsOk
  | .any bs => Step.patsOkL bs
  | .ite _ t e => t.patsOk && e.patsOk
  | .match_ _ arms => Step.patsOkA arms

def Step.patsOkL : List Step → Bool
  | [] => true
  | b :: bs => b.patsOk && Step.patsOkL bs

def Step.patsOkA : List (Pattern × Step) → Bool
  | [] => true
  | (p, k) :: arms => p.noAtom && k.patsOk && Step.patsOkA arms
end

/-- The action's body has no atom pattern. -/
def Ctx.actionOk (c : Ctx) (a : ActionId) : Bool :=
  match c.prog.actions[a]? with
  | some act => act.body.patsOk
  | none => true

/-! ### Operators on values -/

def indexVals (bv kv : Val) : M Val :=
  match bv with
  | .map es => match Val.lookup kv es with
    | some v => pure v
    | none => undef "the key isn't in the map"
  | .seq xs => do let i ← seqPos xs kv; pure (xs[i]?.getD default)
  | _ => unsup "an index into a value that isn't a map or a sequence"

/-- `k` is compatible with the keys of the map `m`. -/
def keyOk (k m : Val) : Bool :=
  match m with
  | .map es => es.all fun e => Val.compat k e.1
  | _ => true

/-- `x` is compatible with the elements of the collection `c` (a map's keys). -/
def elemOk (x c : Val) : Bool :=
  match c with
  | .set xs | .seq xs => xs.all (Val.compat x)
  | .map es => es.all fun e => Val.compat x e.1
  | _ => true

def indexS (bv kv : Val) : M Val :=
  if keyOk kv bv then indexVals bv kv else unsup "a key of another type than the map's"

/-- A strict binary operator, refusing operands whose comparison the order does not define. -/
def binaryS (op : BinOp) (x y : Val) : M Val :=
  match op with
  | .eq | .ne | .union | .intersect | .diff | .subset =>
    if Val.compat x y then binaryVals op x y else unsup "operands of two types"
  | .mem => if elemOk x y then binaryVals op x y else unsup "an element of another type"
  | _ => binaryVals op x y

/-- A built-in. On arguments that hold atoms of a permuted type, only those that do not read
the order of a set (`unionAll` and `maps` build a set from sets); on other arguments any,
with its answer checked. -/
def builtinS (P : TypeId → Bool) (b : Builtin) (vs : List Val) : M Val :=
  if vs.any (Val.mentions P) then
    match b, vs with
    | .len, [_] | .keys, [_] | .push, [_, _] | .head, [_] | .tail, [_] | .elements, [_]
    | .slice, [_, _, _] | .unionAll, [_] | .maps, [_, _] =>
      builtinVals b vs
    | .hasKey, [m, k] | .remove, [m, k] =>
      if keyOk k m then builtinVals b vs else unsup "a key of another type than the map's"
    | _, _ => unsup "a built-in on values that hold atoms of a permuted type"
  else do
    let r ← builtinVals b vs
    if Val.canon r && Val.compat r r && !Val.mentions P r then pure r
    else unsup "a built-in's answer that isn't canonical"

def setLitS (vs : List Val) : M Val :=
  if Val.compatA vs vs then pure (Val.mkSet vs) else unsup "a set of values of two types"

/-- The keys along an update path are compatible with the maps they index. -/
def pathOk : List PathV → Val → Bool
  | [], _ => true
  | .field i :: rest, .struct _ fs => match fs[i]? with
    | some x => pathOk rest x
    | none => true
  | .component i :: rest, .tuple fs => match fs[i]? with
    | some x => pathOk rest x
    | none => true
  | .index k :: rest, .map es => (es.all fun e => Val.compat k e.1) &&
    match Val.lookup k es with
    | some old => pathOk rest old
    | none => true
  | .index k :: rest, .seq xs => match seqPos xs k with
    | .ok i => match xs[i]? with
      | some x => pathOk rest x
      | none => true
    | .error _ => true
  | _ :: _, _ => true

def updateS (pv : List PathV) (cur new : Val) : M Val :=
  if pathOk pv cur then updatePath pv cur new >>= okVal
  else unsup "a key of another type than the map's"

/-- The values a binder ranges over, and whether their order is the same under every renaming:
a sequence's, or one without atoms of a permuted type. -/
structure Dom where
  ord : Bool
  xs : List Val

def Dom.of (P : TypeId → Bool) (xs : List Val) : Dom := ⟨!xs.any (Val.mentions P), xs⟩

/-- The values, if each is well-formed and holds no atom of a permuted type: no renaming
changes them or their order. -/
def fixedVals (P : TypeId → Bool) (m : M (List Val)) : M (List Val) := do
  let xs ← m
  if xs.all fun v => Val.canon v && Val.compat v v && !Val.mentions P v then pure xs
  else unsup "a type domain under a symmetry whose values hold atoms of a permuted type"

/-- The values of a finite type without sets in it, as `typeVals` lists them; a structural
definition for the equivariance proof. -/
def enumVals (c : Ctx) : Nat → TyId → M (List Val)
  | 0, _ => throw typeBudgetErr
  | n + 1, t =>
  match c.prog.tys[t]? with
  | some .bool => pure [.bool false, .bool true]
  | some (.range lo hi) => do
    let lo ← (c.consts[lo]?.getD default).asInt
    let hi ← (c.consts[hi]?.getD default).asInt
    rangeVals lo hi
  | some (.defn d) => match c.prog.types[d]? with
    | some { kind := .atoms names, .. } => pure ((List.range names.length).map (Val.atom d))
    | some { kind := .variant ctors, .. } => do
      let parts ← ctors.zipIdx.mapM fun (cn, i) => do
        let doms ← cn.fields.mapM (fun f => enumVals c n f.ty)
        pure ((product doms).map (Val.ctor d i))
      pure parts.flatten
    | some { kind := .struct fields, .. } => do
      let doms ← fields.mapM (fun f => enumVals c n f.ty)
      pure ((product doms).map (Val.struct d))
    | _ => unsup "a type domain over an abstract type"
  | some (.tuple ts) => do
    let doms ← ts.mapM (enumVals c n)
    pure ((product doms).map Val.tuple)
  | _ => unsup "a type domain with a set, or over an infinite or unsupported type"

/-- A type domain that may hold atoms of a permuted type: `typeVals`'s values when they are
the values `enumVals` lists (a finite type without sets: variants, structs and tuples of
`Bool`, ranges and atoms), and form a set; renaming permutes them
(`SpockIR.Equivariant`, `enumVals_closed`). Otherwise only values without such atoms. -/
def typeValsW (c : Ctx) (n : Nat) (t : TyId) : M (List Val) := do
  let xs ← typeVals c n t
  match enumVals c n t with
  | .ok ys =>
    if Val.compatZ xs ys && Val.cmpL xs ys == .eq && Val.canon (.set xs) && Val.compat (.set xs) (.set xs)
    then pure xs else fixedVals c.perm (pure xs)
  | .error _ => fixedVals c.perm (pure xs)

/-- A type domain under a symmetry: `Bool`, a range, the atoms of a type, a finite type
without sets (`typeValsW`), or any finite type whose values hold no atom of a permuted type. -/
def typeValsS (c : Ctx) (n : Nat) (t : TyId) : M (List Val) :=
  match c.prog.tys[t]? with
  | some .bool => typeVals c n t
  | some (.range _ _) => typeVals c n t
  | some (.defn d) => match c.prog.types[d]? with
    | some { kind := .atoms _, .. } => typeVals c n t
    | _ => typeValsW c n t
  | _ => typeValsW c n t

/-- `choose` among the matching elements: the only one; the least when the order is fixed. -/
def chooseS (ord : Bool) (ms : List Val) : M Val :=
  match ms with
  | [] => undef "`choose` found no element"
  | [x] => pure x
  | x :: _ => if ord then pure x else unsup "`choose` with several matches under a symmetry"

def setOfS (vals : List Val) : M Val :=
  if Val.compatA vals vals then
    let out := Val.normSet vals
    if out.length > maxElements then throw (.limit "a set past its size") else pure (.set out)
  else unsup "a set of values of two types"

def Val.isInt : Val → Bool
  | .int _ => true
  | _ => false

def Val.toInt : Val → Int
  | .int n => n
  | _ => 0

/-- A sum that overflows in no order: the positive and the negative parts are in range. -/
def sumS (vals : List Val) : M Val :=
  if vals.all Val.isInt then
    let ns := vals.map Val.toInt
    if (ns.map (max · 0)).sum > i64max || (ns.map (min · 0)).sum < i64min then
      unsup "a sum that can overflow in some order"
    else pure (.int ns.sum)
  else unsup "expected an Int"

/-- Pairwise compatible and different. -/
def strictL : List Val → Bool
  | [] => true
  | x :: xs => xs.all (fun y => Val.compat x y && Val.cmp x y != .eq) && strictL xs

/-- The map with the entries. -/
def mkMap (es : List (Val × Val)) : List (Val × Val) :=
  es.foldl (fun acc e => Val.put e.1 e.2 acc) []

/-- The states of the outcomes, if none failed. -/
def okOuts : Outs → Option (List Val)
  | [] => some []
  | some (.ok () s) :: rest => (okOuts rest).map (s :: ·)
  | _ :: _ => none

/-- Every successor; `symErr` if any outcome failed. -/
def collectS (os : Outs) : M (List Val) :=
  match okOuts os with
  | some ss => pure ss
  | none => throw symErr

/-- The meaning a step program is built with, from an evaluator under a symmetry: a domain's
values, and a callee's successors in full. -/
def Sem.ofS (eval : Env → Expr → M Val) (evals : Env → List Expr → M (List Val))
    (domain : Env → Domain → M Dom) (outsOf : ActionId → List Val → Outs) : Sem :=
  { eval := eval, evals := evals,
    domain := fun env d => do return (← domain env d).xs,
    call := fun a vals => collectS (outsOf a vals) }

/-! ### The evaluator -/

mutual

/-- `evalF` under a symmetry: the same answers (`SpockIR.SymAgree`), refusing more. -/
def evalS : Nat → Ctx → Nat → Env → Expr → M Val
  | 0, _, _, _, _ => throw budgetErr
  | n + 1, c, fuel, env, .mk kind _ =>
  (match kind with
  | .bool b => pure (.bool b)
  | .int k => chk k
  | .atom t i =>
    if c.perm t then unsup "an atom of a permuted type, named" else pure (.atom t i)
  | .const k => match c.consts[k]? with
    | some v => pure v
    | none => unsup s!"constant {k} has no value"
  | .local_ l => match env[l]? with
    | some v => pure v
    | none => unsup s!"no local {l}"
  | .field e i => do fieldVals (← evalS n c fuel env e) i
  | .component e i => do componentVals (← evalS n c fuel env e) i
  | .index b k => do
    let bv ← evalS n c fuel env b
    let kv ← evalS n c fuel env k
    indexS bv kv
  | .unary .not a => do return .bool (!(← (← evalS n c fuel env a).asBool))
  | .unary .neg a => do chk (-(← (← evalS n c fuel env a).asInt))
  | .binary .and a b => do
    if ← (← evalS n c fuel env a).asBool then return .bool (← (← evalS n c fuel env b).asBool)
    else return .bool false
  | .binary .or a b => do
    if ← (← evalS n c fuel env a).asBool then return .bool true
    else return .bool (← (← evalS n c fuel env b).asBool)
  | .binary .implies a b => do
    if ← (← evalS n c fuel env a).asBool then return .bool (← (← evalS n c fuel env b).asBool)
    else return .bool true
  | .binary op a b => do binaryS op (← evalS n c fuel env a) (← evalS n c fuel env b)
  | .builtin .defined [a] => match evalS n c fuel env a with
    | .ok v => pure v
    | .error (.undefined _) => pure (.bool false)
    | .error e => throw e
  | .builtin .defined _ => unsup "Defined takes one argument"
  | .builtin (.bitvec _) _ => unsup "BitVec"
  | .builtin b args => do builtinS c.perm b (← evalsS n c fuel env args)
  | .call f args => do
    let some fn := c.prog.fns[f]? | unsup s!"no function {f}"
    let vals ← evalsS n c fuel env args
    let fuel' ← if fn.recursive then
        (if fuel == 0 then throw (.limit s!"a recursion deeper than {maxDepth} calls")
         else pure (fuel - 1))
      else pure fuel
    if vals.length != fn.params || fn.params > fn.locals.length then
      unsup s!"function {f} takes {fn.params} arguments, given {vals.length}"
    evalS n c fuel' (Env.ofArgs vals fn.locals.length) fn.body
  | .ite cnd t f => do
    if ← (← evalS n c fuel env cnd).asBool then evalS n c fuel env t else evalS n c fuel env f
  | .match_ s arms => do
    let v ← evalS n c fuel env s
    need (arms.all fun a => a.1.noAtom) "an atom pattern under a symmetry"
    match findArm v env arms with
    | some (env', body) => evalS n c fuel env' body
    | none => undef "no arm of the match matches"
  | .let_ l v body => do evalS n c fuel (env.put l (← evalS n c fuel env v)) body
  | .struct t fs => do return .struct t (← evalsS n c fuel env fs)
  | .ctor t i fs => do return .ctor t i (← evalsS n c fuel env fs)
  | .tuple es => do return .tuple (← evalsS n c fuel env es)
  | .set es => do setLitS (← evalsS n c fuel env es)
  | .seq es => do return .seq (← evalsS n c fuel env es)
  | .map es => do
    let mut out : List (Val × Val) := []
    for (k, v) in es do
      let kv ← evalS n c fuel env k
      need (out.all fun e => Val.compat kv e.1) "a key of another type than the map's"
      if (Val.lookup kv out).isSome then undef "a map literal with a key twice"
      out := Val.put kv (← evalS n c fuel env v) out
    return .map out
  | .update b ups => do
    let mut cur ← evalS n c fuel env b
    for (path, v) in ups do
      let pv ← path.mapM fun
        | .field i => pure (PathV.field i)
        | .component i => pure (PathV.component i)
        | .index k => do return PathV.index (← evalS n c fuel env k)
      cur ← updateS pv cur (← evalS n c fuel env v)
    return cur
  | .quant ex bs body => do return .bool (← quantS n c fuel env ex bs body)
  | .choose l d body => do
    let dom ← domainS n c fuel env d
    let ms ← allS (fun x => do
      return (x, ← (← evalS n c fuel (env.put l x) body).asBool)) dom.xs
    chooseS dom.ord ((ms.filter (·.2)).map (·.1))
  | .setOf bs filter v => do
    let vals ← combosS n c fuel env false bs (fun env' => do
      match filter with
      | some f =>
        if ← (← evalS n c fuel env' f).asBool then return [← evalS n c fuel env' v] else return []
      | none => return [← evalS n c fuel env' v])
    setOfS vals
  | .seqOf bs filter v => do
    let vals ← combosS n c fuel env true bs (fun env' => do
      match filter with
      | some f =>
        if ← (← evalS n c fuel env' f).asBool then return [← evalS n c fuel env' v] else return []
      | none => return [← evalS n c fuel env' v])
    pure (.seq vals)
  | .sumOf bs v => do
    let vals ← combosS n c fuel env false bs (fun env' => do return [← evalS n c fuel env' v])
    sumS vals
  | .mapOf l d v => do
    let dom ← domainS n c fuel env d
    need (strictL dom.xs) "a map over elements of two types, or over an element twice"
    let es ← allS (fun x => do return (x, ← evalS n c fuel (env.put l x) v)) dom.xs
    return .map (mkMap es)
  | .enabled a args => do
    let vals ← evalsS n c fuel env args
    let ss ← collectS (outsS n c fuel a vals)
    return .bool (!ss.isEmpty)
  | .bitvec _ => unsup "BitVec") >>= okVal

def evalsS : Nat → Ctx → Nat → Env → List Expr → M (List Val)
  | 0, _, _, _, _ => throw budgetErr
  | n + 1, c, fuel, env, es => es.mapM (evalS n c fuel env)

def domainS : Nat → Ctx → Nat → Env → Domain → M Dom
  | 0, _, _, _, _ => throw budgetErr
  | n + 1, c, fuel, env, .set e => do
    match ← evalS n c fuel env e with
    | .set xs => pure (Dom.of c.perm xs)
    | _ => unsup "a domain that isn't a set"
  | n + 1, c, _, _, .type t => do return Dom.of c.perm (← typeValsS c (n + 1) t)
  | n + 1, c, fuel, env, .seq e => do
    match ← evalS n c fuel env e with
    | .seq xs => pure ⟨true, xs⟩
    | _ => unsup "a sequence domain that isn't a sequence"

/-- `all` or `any`, over every element. -/
def quantS : Nat → Ctx → Nat → Env → Bool → List (LocalId × Domain) → Expr → M Bool
  | 0, _, _, _, _, _, _ => throw budgetErr
  | n + 1, c, fuel, env, _, [], body => do (← evalS n c fuel env body).asBool
  | n + 1, c, fuel, env, ex, (l, d) :: rest, body => do
    let dom ← domainS n c fuel env d
    let rs ← allS (fun x => quantS n c fuel (env.put l x) ex rest body) dom.xs
    return (if ex then rs.any id else rs.all id)

/-- Every combination of the binders, each with `f`'s values. With `ordered`, a domain whose
order depends on atom names is refused. -/
def combosS : Nat → Ctx → Nat → Env → Bool → List (LocalId × Domain) → (Env → M (List Val)) →
    M (List Val)
  | 0, _, _, _, _, _, _ => throw budgetErr
  | _ + 1, _, _, env, _, [], f => f env
  | n + 1, c, fuel, env, ordered, (l, d) :: rest, f => do
    let dom ← domainS n c fuel env d
    need (!ordered || dom.ord) "a sequence over a domain whose order a symmetry changes"
    let parts ← allS (fun x => combosS n c fuel (env.put l x) ordered rest f) dom.xs
    return parts.flatten

/-- The outcomes of `action(args)`'s program. -/
def outsS : Nat → Ctx → Nat → ActionId → List Val → Outs
  | 0, _, _, _, _ => [some (.err budgetErr default)]
  | n + 1, c, fuel, a, args =>
    if c.actionOk a then
      outs (actionD (Sem.ofS (evalS n c fuel) (evalsS n c fuel) (domainS n c fuel)
        (outsS n c fuel)) c a args)
    else [some (.err (.unsupported "an atom pattern under a symmetry") default)]

end

/-- The meaning of expressions that step programs are built with, under a symmetry. -/
def semS (n : Nat) (c : Ctx) (fuel : Nat) : Sem :=
  Sem.ofS (evalS n c fuel) (evalsS n c fuel) (domainS n c fuel) (outsS n c fuel)

theorem outsS_succ (n : Nat) (c : Ctx) (fuel : Nat) (a : ActionId) (args : List Val) :
    outsS (n + 1) c fuel a args =
      if c.actionOk a then outs (actionD (semS n c fuel) c a args)
      else [some (.err (.unsupported "an atom pattern under a symmetry") default)] := by
  rw [outsS]; rfl

/-- The successors of `action(args)` under a symmetry, in the order of the plain evaluator. -/
def runActionS (c : Ctx) (fuel : Nat) (a : ActionId) (args : List Val) : M (List Val) :=
  collectS (outsS budget c fuel a args)

def Ctx.initStatesS (c : Ctx) : M (List Val) := runActionS c maxDepth c.prog.model.init []

def Ctx.successorsS (c : Ctx) (s : Val) : M (List Val) :=
  runActionS c maxDepth c.prog.model.next [s]

/-- The model's function `f` of one state, under a symmetry. -/
def Ctx.predicateS (c : Ctx) (f : FnId) (s : Val) : M Bool := do
  let some fn := c.prog.fns[f]? | unsup s!"no function {f}"
  (← evalS budget c maxDepth ((Env.new fn.locals.length).put 0 s) fn.body).asBool

end SpockIR
