import SpockIR.Syntax
import SpockIR.Value
import Composed.Act

/-!
# A reference evaluator for `spock_ir`

Total and structural, so the kernel can run it; the oracle the engine is diffed against.
Actions denote programs in `Act` (`stepD`), and their successors are read off `Act.eval`
(`SpockIR.Den` proves the reading exact). It follows RFD0001 and
the engine's evaluation contract where the two meet:

* `Int` is checked 64-bit: overflow, division by zero and `i64::MIN / -1` are `undefined`.
* `&&`, `||`, `==>`, `all`, `any` and `enabled` stop as soon as the answer is known, in the
  domain's order, so an error past that point is not raised (`compile.rs:1279-1295`,
  `1671-1690`). Under a declared symmetry the engine evaluates them exhaustively; the harness
  marks such models (walks refuse them anyway).
* A state's evaluation stops at its first error, and the error is the state's answer: its
  partial successors are dropped (`search.rs:1832-1876`).
* Recursion past `maxDepth` calls of recursive functions, sets past `2^24` elements and
  `Subsets` of more than 20 elements are `limit`, which the harness treats as inconclusive.
* Machine integers (`BitVec`), maps of maps as type domains and abstract types are
  `unsupported`, also inconclusive.
-/

namespace SpockIR

inductive Err where
  | undefined (msg : String)
  | limit (msg : String)
  | unsupported (msg : String)
  deriving Inhabited

def Err.kind : Err → String
  | .undefined _ => "undefined"
  | .limit _ => "limit"
  | .unsupported _ => "unsupported"

def Err.msg : Err → String
  | .undefined m | .limit m | .unsupported m => m

abbrev M := Except Err

/-- The error of an evaluation nested past the evaluator's budget (`evalF` and its companions
at budget `0`). -/
def budgetErr : Err := .limit "an evaluation nested past the evaluator's budget"

/-- The error of `typeVals` at budget `0`. -/
def typeBudgetErr : Err := .limit "a type nested past the evaluator's budget"

def undef {α : Type} (m : String) : M α := throw (.undefined m)
def unsup {α : Type} (m : String) : M α := throw (.unsupported m)

def maxDepth : Nat := 100000
def maxElements : Nat := 2 ^ 24
def maxSubsetsOf : Nat := 20

def i64min : Int := -9223372036854775808
def i64max : Int := 9223372036854775807

def chk (n : Int) : M Val :=
  if n < i64min || n > i64max then undef s!"integer overflow: {n}" else pure (.int n)

structure Ctx where
  prog : Program
  consts : Array Val

abbrev Env := Array Val

def Env.new (n : Nat) : Env := Array.replicate n default

def Env.put (env : Env) (l : LocalId) (v : Val) : Env := env.set! l v

/-! ## Fixed-width integers (`u8..u64`, `i8..i64`)

A fixed-width value is the `Int` it denotes (`BitVec::to_int`), so values compare and order as
spock's do. Each operation reads its width and signedness from its operand's IR type and follows
`spock_ir::bitvec`: checked arithmetic and casts are `undefined` outside the type's range,
wrapping arithmetic reduces modulo `2^w`, saturating arithmetic clamps, division truncates
toward zero, checked shifts are `undefined` at a count of `w` or more. -/

/-- A fixed-width type, from its name (`u8`, `i64`): signed, and its width. -/
def bvKind (name : String) : Option (Bool × Nat) := do
  let signed ← match name.front with
    | 'u' => some false | 'i' => some true | _ => none
  let w ← match (name.drop 1).toString with
    | "8" => some 8 | "16" => some 16 | "32" => some 32 | "64" => some 64 | _ => none
  return (signed, w)

def bvLo (k : Bool × Nat) : Int := if k.1 then -(2 ^ (k.2 - 1) : Int) else 0
def bvHi (k : Bool × Nat) : Int := if k.1 then (2 ^ (k.2 - 1) : Int) - 1 else (2 ^ k.2 : Int) - 1

/-- The value of the type `k` with the low `w` bits of `n`. -/
def bvWrap (k : Bool × Nat) (n : Int) : Int :=
  let m := n % (2 ^ k.2 : Int)
  if m > bvHi k then m - (2 ^ k.2 : Int) else m

/-- `n` at the type `k`, `undefined` outside its range (`BitVec::from_int`). -/
def bvFrom (k : Bool × Nat) (n : Int) : M Val :=
  if bvLo k ≤ n ∧ n ≤ bvHi k then pure (.int n) else undef s!"fixed-width overflow: {n}"

/-- The value of a fixed-width literal (`{"type": "u8", "value": "254"}`). -/
def bvLitVal (raw : Lean.Json) : Option Int := do
  let v ← (raw.getObjValAs? String "value").toOption
  if v.startsWith "-" then return -(Int.ofNat (← (v.drop 1).toString.toNat?)) else
    return Int.ofNat (← v.toNat?)

namespace Val
def asBool : Val → M Bool
  | .bool b => pure b
  | _ => unsup "expected a Bool"
def asInt : Val → M Int
  | .int n => pure n
  | _ => unsup "expected an Int"
def asSet : Val → M (List Val)
  | .set xs => pure xs
  | _ => unsup "expected a Set"
def asSeq : Val → M (List Val)
  | .seq xs => pure xs
  | _ => unsup "expected a Seq"
def asMap : Val → M (List (Val × Val))
  | .map es => pure es
  | _ => unsup "expected a Map"
end Val

def product : List (List Val) → List (List Val)
  | [] => [[]]
  | xs :: rest => let tails := product rest; xs.flatMap (fun x => tails.map (x :: ·))

/-- The `k`-element sublists of `xs`, in the lexicographic order of `xs`'s positions. -/
def sublistsLen : Nat → List Val → List (List Val)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (sublistsLen k xs).map (x :: ·) ++ sublistsLen (k + 1) xs

/-- Every subset of a sorted list, each sorted, in spock's order: shorter first, then
element by element, which for a sorted list is `sublistsLen` size by size. -/
def subsetsOf (xs : List Val) : M (List Val) :=
  if xs.length > maxSubsetsOf then throw (.limit s!"the subsets of a set of {xs.length} elements")
  else pure (((List.range (xs.length + 1)).flatMap (sublistsLen · xs)).map Val.set)

def rangeVals (lo hi : Int) : M (List Val) :=
  if hi < lo then pure []
  else if hi - lo + 1 > maxElements then throw (.limit s!"the set {lo}..={hi}")
  else pure ((List.range (hi - lo + 1).toNat).map (fun (i : Nat) => Val.int (lo + (i : Int))))

/-- Every value of a finite type, in spock's order. `n` bounds the nesting of types, so that
a type that contains itself is `limit`, not a loop. -/
def typeVals (c : Ctx) : Nat → TyId → M (List Val)
  | 0, _ => throw typeBudgetErr
  | n + 1, t => do
  match c.prog.tys[t]? with
  | none => unsup s!"no type {t}"
  | some .bool => pure [.bool false, .bool true]
  | some (.range lo hi) => do
    let lo ← (c.consts[lo]?.getD default).asInt
    let hi ← (c.consts[hi]?.getD default).asInt
    rangeVals lo hi
  | some (.defn d) => match c.prog.types[d]? with
    | some { kind := .atoms names, .. } => pure ((List.range names.length).map (Val.atom d))
    | some { kind := .variant ctors, .. } => do
      let mut out := []
      for (ctor, i) in ctors.zipIdx do
        let doms ← ctor.fields.mapM (fun f => typeVals c n f.ty)
        out := out ++ (product doms).map (Val.ctor d i)
      pure out
    | some { kind := .struct fields, .. } => do
      let doms ← fields.mapM (fun f => typeVals c n f.ty)
      pure ((product doms).map (Val.struct d))
    | _ => unsup "a type domain over an abstract type"
  | some (.tuple ts) => do
    let doms ← ts.mapM (typeVals c n)
    pure ((product doms).map Val.tuple)
  | some (.set e) => do subsetsOf (← typeVals c n e)
  | some _ => unsup "a type domain over an infinite or unsupported type"


/-- The fixed-width type of an operand, from its IR type. -/
def bvTyOf (c : Ctx) : Expr → M (Bool × Nat)
  | .mk _ t => match c.prog.tys[t]? with
    | some (.bitvec raw) => match raw.getStr?.toOption.bind bvKind with
      | some k => pure k
      | none => unsup "a fixed-width type"
    | _ => unsup "a fixed-width operand of another type"

/-- The unsigned bits of a fixed-width value. -/
def bvBits (k : Bool × Nat) (a : Int) : Nat := (a % (2 ^ k.2 : Int)).toNat

/-- A fixed-width operation (`spock_ir::bitvec::BvOp`) on evaluated operands. -/
def bvOp (c : Ctx) (op : Lean.Json) (args : List Expr) (vals : List Val) : M Val := do
  let ints ← vals.mapM Val.asInt
  match op, args, ints with
  | .str "ToInt", _, [a] => chk a
  | .str "Not", [x], [a] => return .int (bvWrap (← bvTyOf c x) (-a - 1))
  | .str "Neg", [x], [a] => bvFrom (← bvTyOf c x) (-a)
  | .str "Lt", _, [a, b] => return .bool (decide (a < b))
  | .str "Le", _, [a, b] => return .bool (decide (a ≤ b))
  | .str "Gt", _, [a, b] => return .bool (decide (b < a))
  | .str "Ge", _, [a, b] => return .bool (decide (b ≤ a))
  | _, _, [a] => match op.getObjValAs? String "Cast" with
    | .ok name => match bvKind name with
      | some k => bvFrom k a
      | none => unsup "a fixed-width cast"
    | .error _ => unsup s!"the fixed-width operation {op.compress}"
  | _, x :: _, [a, b] => do
    let k ← bvTyOf c x
    if let .ok ps := op.getObjValAs? (List String) "Arith" then
      let r ← match ps.head? with
        | some "Add" => pure (a + b) | some "Sub" => pure (a - b) | some "Mul" => pure (a * b)
        | _ => unsup "a fixed-width arithmetic operation"
      return ← match ps[1]? with
        | some "Checked" => bvFrom k r
        | some "Wrapping" => pure (.int (bvWrap k r))
        | some "Saturating" => pure (.int (max (bvLo k) (min (bvHi k) r)))
        | _ => unsup "a fixed-width arithmetic mode"
    if let .ok o := op.getObjValAs? String "DivRem" then
      if b == 0 then return ← undef "division by zero"
      let q := Int.tdiv a b
      let _ ← bvFrom k q
      return .int (if o == "Rem" then Int.tmod a b else q)
    if let .ok o := op.getObjValAs? String "Bits" then
      let (ua, ub) := (bvBits k a, bvBits k b)
      match o with
      | "And" => return .int (bvWrap k (Nat.land ua ub))
      | "Or" => return .int (bvWrap k (Nat.lor ua ub))
      | "Xor" => return .int (bvWrap k (Nat.xor ua ub))
      | _ => pure ()
      -- Only shifts check the count (`BitVec::bitwise`).
      let shift ← if o == "WrappingShl" || o == "WrappingShr" then pure (ub % k.2)
        else if ub < k.2 then pure ub else undef s!"shift by {b} at width {k.2}"
      return .int <| match o with
        | "Shl" | "WrappingShl" => bvWrap k (Int.ofNat (ua <<< shift))
        | _ => if k.1 then Int.fdiv a (2 ^ shift : Int) else Int.ofNat (ua >>> shift)
    unsup s!"the fixed-width operation {op.compress}"
  | _, _, _ => unsup s!"the fixed-width operation {op.compress}"

mutual
/-- Match a pattern, binding its locals. -/
def matchPat : Pattern → Val → Env → Option Env
  | .wild, _, env => some env
  | .bind l, v, env => some (env.put l v)
  | .bool b, .bool b', env => if b == b' then some env else none
  | .int n, .int n', env => if n == n' then some env else none
  | .bitvec raw, .int n', env => if bvLitVal raw == some n' then some env else none
  | .atom _ i, .atom _ j, env => if i == j then some env else none
  | .ctor _ i ps, .ctor _ j vs, env =>
    if i == j && ps.length == vs.length then matchAll ps vs env else none
  | .tuple ps, .tuple vs, env => if ps.length == vs.length then matchAll ps vs env else none
  | .or alts, v, env => matchAny alts v env
  | _, _, _ => none

def matchAll : List Pattern → List Val → Env → Option Env
  | [], [], env => some env
  | p :: ps, v :: vs, env => (matchPat p v env).bind (matchAll ps vs)
  | _, _, _ => none

/-- The first alternative that matches. -/
def matchAny : List Pattern → Val → Env → Option Env
  | [], _, _ => none
  | p :: ps, v, env => match matchPat p v env with
    | some env' => some env'
    | none => matchAny ps v env
end

/-- The first arm whose pattern matches, with its bindings. -/
def findArm {β : Type} (v : Val) (env : Env) : List (Pattern × β) → Option (Env × β)
  | [] => none
  | (p, b) :: arms => match matchPat p v env with
    | some env' => some (env', b)
    | none => findArm v env arms

/-- A path step with its index evaluated. -/
inductive PathV where
  | field (i : Nat)
  | component (i : Nat)
  | index (k : Val)

def setAt {α : Type} (xs : List α) (i : Nat) (f : α → M α) : M (List α) :=
  match xs[i]? with
  | none => unsup s!"no field {i}"
  | some x => do return xs.set i (← f x)

def seqPos (xs : List Val) (i : Val) : M Nat := do
  let n ← i.asInt
  if n < 0 || n ≥ xs.length then undef s!"index {n} is out of range for a sequence of length {xs.length}"
  else pure n.toNat

/-- `base` with the value at `path` replaced by `new`. A map key that isn't there is added
when it is the last step, and is an error inside a longer path. -/
def updatePath : List PathV → Val → Val → M Val
  | [], _, new => pure new
  | .field i :: rest, .struct t fs, new => do return .struct t (← setAt fs i (updatePath rest · new))
  | .component i :: rest, .tuple fs, new => do return .tuple (← setAt fs i (updatePath rest · new))
  | .index k :: rest, .map es, new => do
    match rest, Val.lookup k es with
    | [], _ => return .map (Val.put k new es)
    | _, some old => return .map (Val.put k (← updatePath rest old new) es)
    | _, none => undef "the key isn't in the map"
  | .index k :: rest, .seq xs, new => do
    let i ← seqPos xs k
    return .seq (← setAt xs i (updatePath rest · new))
  | _ :: _, _, _ => unsup "an update path that doesn't fit its value"

/-- Field `i` of a struct. -/
def fieldVals (v : Val) (i : Nat) : M Val :=
  match v with
  | .struct _ fs => match fs[i]? with
    | some v => pure v
    | none => unsup s!"no field {i}"
  | _ => unsup "a field of a value that isn't a struct"

/-- Component `i` of a tuple. -/
def componentVals (v : Val) (i : Nat) : M Val :=
  match v with
  | .tuple fs => match fs[i]? with
    | some v => pure v
    | none => unsup s!"no component {i}"
  | _ => unsup "a component of a value that isn't a tuple"

/-- Is `x` an element of `c` (a set, a sequence, or a map's keys)? -/
def memOf (x c : Val) : M Bool :=
  match c with
  | .set xs | .seq xs => pure (Val.memSorted x xs)
  | .map es => pure (Val.lookup x es).isSome
  | _ => unsup "`in` on a value that isn't a collection"

/-- A strict binary operator on its operands' values. -/
def binaryVals (op : BinOp) (x y : Val) : M Val := do
  match op with
  | .eq => return .bool (Val.cmp x y == .eq)
  | .ne => return .bool (Val.cmp x y != .eq)
  | .lt => return .bool ((← x.asInt) < (← y.asInt))
  | .le => return .bool ((← x.asInt) ≤ (← y.asInt))
  | .gt => return .bool ((← x.asInt) > (← y.asInt))
  | .ge => return .bool ((← x.asInt) ≥ (← y.asInt))
  | .add => chk ((← x.asInt) + (← y.asInt))
  | .sub => chk ((← x.asInt) - (← y.asInt))
  | .mul => chk ((← x.asInt) * (← y.asInt))
  | .div => do
    let d ← y.asInt
    if d == 0 then undef "division by zero" else chk ((← x.asInt).tdiv d)
  | .rem => do
    let d ← y.asInt
    if d == 0 then undef "division by zero" else chk ((← x.asInt).tmod d)
  | .union => return Val.mkSet ((← x.asSet) ++ (← y.asSet))
  | .intersect => do
    let ys ← y.asSet
    return .set ((← x.asSet).filter (Val.memSorted · ys))
  | .diff => do
    let ys ← y.asSet
    return .set ((← x.asSet).filter (fun v => !Val.memSorted v ys))
  | .mem => return .bool (← memOf x y)
  | .subset => do
    let ys ← y.asSet
    return .bool ((← x.asSet).all (Val.memSorted · ys))
  | .concat => return .seq ((← x.asSeq) ++ (← y.asSeq))
  | .and | .or | .implies => unsup "a short-circuit operator evaluated strictly"

/-- A built-in on its arguments' values (all but `Defined`, which catches errors). -/
def builtinVals (b : Builtin) (vs : List Val) : M Val := do
  match b, vs with
  | .len, [.set xs] => pure (.int xs.length)
  | .len, [.seq xs] => pure (.int xs.length)
  | .len, [.map es] => pure (.int es.length)
  | .keys, [.map es] => pure (.set (es.map (·.1)))
  | .hasKey, [.map es, k] => pure (.bool (Val.lookup k es).isSome)
  | .remove, [.map es, k] => pure (.map (Val.erase k es))
  | .rangeSet, [.int lo, .int hi] => return .set (← rangeVals lo hi)
  | .rangeSetExcl, [.int lo, .int hi] => return .set (← rangeVals lo (hi - 1))
  | .unionAll, [.set xss] => do
    let parts ← xss.mapM Val.asSet
    return Val.mkSet parts.flatten
  | .subsets, [.set xs] => return .set (← subsetsOf xs)
  | .maps, [.set ks, .set vs] => do
    if vs.length ^ ks.length > maxElements then throw (.limit "the maps between two sets")
    let rows := product (ks.map (fun _ => vs))
    return Val.mkSet (rows.map (fun row => Val.map (ks.zip row)))
  | .push, [.seq xs, x] => pure (.seq (xs ++ [x]))
  | .head, [.seq (x :: _)] => pure x
  | .head, [.seq []] => undef "head of an empty sequence"
  | .tail, [.seq (_ :: rest)] => pure (.seq rest)
  | .tail, [.seq []] => undef "tail of an empty sequence"
  | .slice, [.seq xs, .int lo, .int hi] =>
    if lo < 0 || hi < lo || hi > xs.length then
      undef s!"the slice {lo}..{hi} is out of range for a sequence of length {xs.length}"
    else pure (.seq ((xs.drop lo.toNat).take (hi - lo).toNat))
  | .elements, [.seq xs] => pure (Val.mkSet xs)
  | .min, [.set (x :: _)] => pure x
  | .min, [.set []] => undef "min of an empty set"
  | .max, [.set xs] => match xs.getLast? with
    | some x => pure x
    | none => undef "max of an empty set"
  | .toNat, [.int n] => if n < 0 then undef s!"{n} is not a Nat" else pure (.int n)
  | _, _ => unsup "a built-in applied to values it doesn't take"

/-! ## Actions as `Act` programs

An action's body denotes a program in Vrai's `Act` over the state `Val`, with errors `Err`
and no result: a run that ends in `ok () s` yields the successor `s`. `oneOf` and `any` are
list choices (`Act.pick`), `stop` is the empty choice, an error is `Act.fail`, `yield` sets
the state. Expressions are deterministic and are evaluated while the program is built. The
evaluator does not walk the body: it reads the outcomes of the program off `Act.eval`, in
order (`collect`, `firstOk`). -/

/-- An outcome of an action's program. -/
abbrev Prog := Composed.Act Val Err Unit
abbrev Outs := List (Option (Composed.Out Val Err Unit))

/-- The empty choice: no outcome. -/
def Prog.none : Prog := Composed.Act.pick (.list [])

/-- Go on with `k` on a value, or fail with the error. -/
def Prog.lift {α : Type} (m : M α) (k : α → Prog) : Prog :=
  match m with
  | .ok a => k a
  | .error e => Composed.Act.fail e

/-- Choose one of `xs`, then `k`. -/
def Prog.oneOf {α : Type} (xs : List α) (k : α → Prog) : Prog :=
  Composed.Act.bind (Composed.Act.pick (.list xs)) k

/-- The successors an action's outcomes list, in order: the first error is the answer
(`search.rs:1832-1876`); a search that gave up (never, on these programs) is `limit`. -/
def collect : Outs → M (List Val)
  | [] => pure []
  | none :: _ => throw (.limit "an action whose outcomes cannot be listed")
  | some (.err e _) :: _ => throw e
  | some (.ok () s) :: rest => do return s :: (← collect rest)

/-- Is there a successor, reading the outcomes in order up to the first: an error before it
is the answer, one after it is not raised. -/
def firstOk : Outs → M Bool
  | [] => pure false
  | none :: _ => throw (.limit "an action whose outcomes cannot be listed")
  | some (.err e _) :: _ => throw e
  | some (.ok () _) :: _ => pure true

/-- The arguments of a call in a fresh frame of `n` locals. -/
def Env.ofArgs (vals : List Val) (n : Nat) : Env :=
  vals.zipIdx.foldl (fun en (v, i) => en.put i v) (Env.new n)

/-- Where the outcomes of programs are read from: `Act.eval` with no loop fuel (the programs
have no loops), from any state. -/
def outs (p : Prog) : Outs := Composed.Act.eval 0 p default

/-- What a step's program needs from the expression layer: the meaning of expressions,
domains and called actions (the callee's successors, in full) in an environment. -/
structure Sem where
  eval : Env → Expr → M Val
  evals : Env → List Expr → M (List Val)
  domain : Env → Domain → M (List Val)
  call : ActionId → List Val → M (List Val)

/-- Either program: the outcomes of `p`, then those of `q`. -/
def Prog.or (p q : Prog) : Prog := Prog.oneOf [true, false] fun b => if b then p else q

mutual
/-- **The denotation of a step**: its program in `Act`, by structural recursion on the step,
given the meaning of the expressions in it. -/
def stepD (S : Sem) (env : Env) : Step → Prog
  | .yield e => Prog.lift (S.eval env e) Composed.Act.set
  | .stop => Prog.none
  | .let_ l v k => Prog.lift (S.eval env v) fun x => stepD S (env.put l x) k
  | .oneOf l d k => Prog.lift (S.domain env d) fun xs =>
      Prog.oneOf xs fun x => stepD S (env.put l x) k
  | .any bs => anyD S env bs
  | .ite cnd t f => Prog.lift (do (← S.eval env cnd).asBool) fun b =>
      if b then stepD S env t else stepD S env f
  | .match_ s arms => Prog.lift (S.eval env s) fun v => armsD S env v arms
  | .bind l a args k => Prog.lift (S.evals env args) fun vals =>
      -- The callee's successors are found in full first, as the engine does: its errors
      -- come before any of the continuation's.
      Prog.lift (S.call a vals) fun succs =>
        Prog.oneOf succs fun s => stepD S (env.put l s) k
  | .random l d o => Prog.lift (S.domain env d) fun xs =>
      Prog.lift (xs.mapM fun x => S.eval (env.put l x) o) fun vs =>
        Prog.oneOf vs Composed.Act.set

/-- `any`: each branch's outcomes, in order. -/
def anyD (S : Sem) (env : Env) : List Step → Prog
  | [] => Prog.none
  | b :: bs => Prog.or (stepD S env b) (anyD S env bs)

/-- `match`: the first arm whose pattern matches. -/
def armsD (S : Sem) (env : Env) (v : Val) : List (Pattern × Step) → Prog
  | [] => Composed.Act.fail (.undefined "no arm of the match matches")
  | (p, k) :: arms => match matchPat p v env with
    | some env' => stepD S env' k
    | none => armsD S env v arms
end

/-- The program of `action(args)`; `args` fill its parameters, `self` first. -/
def actionD (S : Sem) (c : Ctx) (a : ActionId) (args : List Val) : Prog :=
  match c.prog.actions[a]? with
  | none => Composed.Act.fail (.unsupported s!"no action {a}")
  | some act =>
    if args.length != act.params || act.params > act.locals.length then
      Composed.Act.fail (.unsupported s!"action {a} takes {act.params} arguments, given {args.length}")
    else stepD S (Env.ofArgs args act.locals.length) act.body

mutual

/-- Evaluate an expression. `n` is the evaluator's budget of nesting, structural so that the
function is total and the kernel can run it; past it the answer is `limit`. `fuel` is
spock's recursion depth, spent by calls of recursive functions only. -/
def evalF : Nat → Ctx → Nat → Env → Expr → M Val
  | 0, _, _, _, _ => throw budgetErr
  | n + 1, c, fuel, env, .mk kind _ =>
  match kind with
  | .bool b => pure (.bool b)
  | .int k => chk k
  | .atom t i => pure (.atom t i)
  | .const k => match c.consts[k]? with
    | some v => pure v
    | none => unsup s!"constant {k} has no value"
  | .local_ l => match env[l]? with
    | some v => pure v
    | none => unsup s!"no local {l}"
  | .field e i => do
    match ← evalF n c fuel env e with
    | .struct _ fs => match fs[i]? with
      | some v => pure v
      | none => unsup s!"no field {i}"
    | _ => unsup "a field of a value that isn't a struct"
  | .component e i => do
    match ← evalF n c fuel env e with
    | .tuple fs => match fs[i]? with
      | some v => pure v
      | none => unsup s!"no component {i}"
    | _ => unsup "a component of a value that isn't a tuple"
  | .index b k => do
    let bv ← evalF n c fuel env b
    let kv ← evalF n c fuel env k
    match bv with
    | .map es => match Val.lookup kv es with
      | some v => pure v
      | none => undef "the key isn't in the map"
    | .seq xs => do let i ← seqPos xs kv; pure (xs[i]?.getD default)
    | _ => unsup "an index into a value that isn't a map or a sequence"
  | .unary .not a => do return .bool (!(← (← evalF n c fuel env a).asBool))
  | .unary .neg a => do chk (-(← (← evalF n c fuel env a).asInt))
  | .binary .and a b => do
    if ← (← evalF n c fuel env a).asBool then return .bool (← (← evalF n c fuel env b).asBool)
    else return .bool false
  | .binary .or a b => do
    if ← (← evalF n c fuel env a).asBool then return .bool true
    else return .bool (← (← evalF n c fuel env b).asBool)
  | .binary .implies a b => do
    if ← (← evalF n c fuel env a).asBool then return .bool (← (← evalF n c fuel env b).asBool)
    else return .bool true
  | .binary op a b => do binaryVals op (← evalF n c fuel env a) (← evalF n c fuel env b)
  | .builtin .defined [a] => match evalF n c fuel env a with
    | .ok v => pure v
    | .error (.undefined _) => pure (.bool false)
    | .error e => throw e
  | .builtin .defined _ => unsup "Defined takes one argument"
  | .builtin (.bitvec op) args => do bvOp c op args (← evalsF n c fuel env args)
  | .builtin b args => do builtinVals b (← evalsF n c fuel env args)
  | .call f args => do
    let some fn := c.prog.fns[f]? | unsup s!"no function {f}"
    let vals ← evalsF n c fuel env args
    let fuel' ← if fn.recursive then
        (if fuel == 0 then throw (.limit s!"a recursion deeper than {maxDepth} calls")
         else pure (fuel - 1))
      else pure fuel
    if vals.length != fn.params || fn.params > fn.locals.length then
      unsup s!"function {f} takes {fn.params} arguments, given {vals.length}"
    evalF n c fuel' (Env.ofArgs vals fn.locals.length) fn.body
  | .ite cnd t f => do
    if ← (← evalF n c fuel env cnd).asBool then evalF n c fuel env t else evalF n c fuel env f
  | .match_ s arms => do
    let v ← evalF n c fuel env s
    match findArm v env arms with
    | some (env', body) => evalF n c fuel env' body
    | none => undef "no arm of the match matches"
  | .let_ l v body => do evalF n c fuel (env.put l (← evalF n c fuel env v)) body
  | .struct t fs => do return .struct t (← evalsF n c fuel env fs)
  | .ctor t i fs => do return .ctor t i (← evalsF n c fuel env fs)
  | .tuple es => do return .tuple (← evalsF n c fuel env es)
  | .set es => do return Val.mkSet (← evalsF n c fuel env es)
  | .seq es => do return .seq (← evalsF n c fuel env es)
  | .map es => do
    let mut out : List (Val × Val) := []
    for (k, v) in es do
      let kv ← evalF n c fuel env k
      if (Val.lookup kv out).isSome then undef "a map literal with a key twice"
      out := Val.put kv (← evalF n c fuel env v) out
    return .map out
  | .update b ups => do
    let mut cur ← evalF n c fuel env b
    for (path, v) in ups do
      let pv ← path.mapM fun
        | .field i => pure (PathV.field i)
        | .component i => pure (PathV.component i)
        | .index k => do return PathV.index (← evalF n c fuel env k)
      cur ← updatePath pv cur (← evalF n c fuel env v)
    return cur
  | .quant ex bs body => do return .bool (← quantF n c fuel env ex bs body)
  | .choose l d body => do
    let xs ← domainF n c fuel env d
    let found ← xs.findM? (fun x => do (← evalF n c fuel (env.put l x) body).asBool)
    match found with
    | some x => pure x
    | none => undef "`choose` found no element"
  | .setOf bs filter v => do
    let vals ← combosF n c fuel env bs (fun env' => do
      match filter with
      | some f =>
        if ← (← evalF n c fuel env' f).asBool then return [← evalF n c fuel env' v] else return []
      | none => return [← evalF n c fuel env' v])
    let out := Val.normSet vals
    if out.length > maxElements then throw (.limit "a set past its size") else pure (.set out)
  | .seqOf bs filter v => do
    -- In the order the binders visit their domains, the first outermost; duplicates kept (F0012).
    let vals ← combosF n c fuel env bs (fun env' => do
      match filter with
      | some f =>
        if ← (← evalF n c fuel env' f).asBool then return [← evalF n c fuel env' v] else return []
      | none => return [← evalF n c fuel env' v])
    pure (.seq vals)
  | .sumOf bs v => do
    -- Every combination counts, equal values each (F0012).
    let vals ← combosF n c fuel env bs (fun env' => do return [← evalF n c fuel env' v])
    let mut total : Int := 0
    for x in vals do
      total := total + (← x.asInt)
      let _ ← chk total
    return .int total
  | .mapOf l d v => do
    let xs ← domainF n c fuel env d
    let mut out : List (Val × Val) := []
    for x in xs do
      out := Val.put x (← evalF n c fuel (env.put l x) v) out
    return .map out
  | .enabled a args => do
    let vals ← evalsF n c fuel env args
    return .bool (← firstOk (outsF n c fuel a vals))
  | .bitvec raw => match bvLitVal raw with
    | some k => pure (.int k)
    | none => unsup "a fixed-width literal"

/-- Evaluate a list of expressions, left to right. -/
def evalsF : Nat → Ctx → Nat → Env → List Expr → M (List Val)
  | 0, _, _, _, _ => throw budgetErr
  | n + 1, c, fuel, env, es => es.mapM (evalF n c fuel env)

/-- The values a binder ranges over, in spock's order. -/
def domainF : Nat → Ctx → Nat → Env → Domain → M (List Val)
  | 0, _, _, _, _ => throw budgetErr
  | n + 1, c, fuel, env, .set e => do
    match ← evalF n c fuel env e with
    | .set xs => pure xs
    | _ => unsup "a domain that isn't a set"
  | n + 1, c, _, _, .type t => typeVals c (n + 1) t
  | n + 1, c, fuel, env, .seq e => do
    match ← evalF n c fuel env e with
    | .seq xs => pure xs
    | _ => unsup "a sequence domain that isn't a sequence"

/-- `all` (`ex = false`) or `any` (`ex = true`), stopping at the first decisive element. -/
def quantF : Nat → Ctx → Nat → Env → Bool → List (LocalId × Domain) → Expr → M Bool
  | 0, _, _, _, _, _, _ => throw budgetErr
  | n + 1, c, fuel, env, _, [], body => do (← evalF n c fuel env body).asBool
  | n + 1, c, fuel, env, ex, (l, d) :: rest, body => do
    for x in (← domainF n c fuel env d) do
      let r ← quantF n c fuel (env.put l x) ex rest body
      if r == ex then return ex
    return !ex

/-- Every combination of the binders, each with `f`'s values, in order. -/
def combosF : Nat → Ctx → Nat → Env → List (LocalId × Domain) → (Env → M (List Val)) →
    M (List Val)
  | 0, _, _, _, _, _ => throw budgetErr
  | _ + 1, _, _, env, [], f => f env
  | n + 1, c, fuel, env, (l, d) :: rest, f => do
    let mut out := []
    for x in (← domainF n c fuel env d) do
      out := out ++ (← combosF n c fuel (env.put l x) rest f)
    return out

/-- The outcomes of `action(args)`'s program, in order. -/
def outsF : Nat → Ctx → Nat → ActionId → List Val → Outs
  | 0, _, _, _, _ => [some (.err budgetErr default)]
  | n + 1, c, fuel, a, args =>
    outs (actionD { eval := evalF n c fuel, evals := evalsF n c fuel, domain := domainF n c fuel,
                    call := fun a vals => collect (outsF n c fuel a vals) } c a args)

end

/-- The evaluator's budget of nesting: far past any evaluation a machine stack holds. An answer
that is not a budget error does not depend on it (`SpockIR.Mono`), and a certificate check
fails on a budget error (`World.total`). -/
def budget : Nat := 2 ^ 32

def eval (c : Ctx) (fuel : Nat) (env : Env) (e : Expr) : M Val := evalF budget c fuel env e

def evalBool (c : Ctx) (fuel : Nat) (env : Env) (e : Expr) : M Bool := do
  (← eval c fuel env e).asBool

def domain (c : Ctx) (fuel : Nat) (env : Env) (d : Domain) : M (List Val) :=
  domainF budget c fuel env d

def combos (c : Ctx) (fuel : Nat) (env : Env) (bs : List (LocalId × Domain))
    (f : Env → M (List Val)) : M (List Val) :=
  combosF budget c fuel env bs f

/-- The meaning of expressions that step programs are built with, at budget `n`. -/
def semAt (n : Nat) (c : Ctx) (fuel : Nat) : Sem :=
  { eval := evalF n c fuel, evals := evalsF n c fuel, domain := domainF n c fuel,
    call := fun a vals => collect (outsF n c fuel a vals) }

theorem outsF_succ (n : Nat) (c : Ctx) (fuel : Nat) (a : ActionId) (args : List Val) :
    outsF (n + 1) c fuel a args = outs (actionD (semAt n c fuel) c a args) := by
  rw [outsF]; rfl

def sem (c : Ctx) (fuel : Nat) : Sem := semAt (budget - 1) c fuel

/-- The program of `action(args)`: its denotation in `Act`. -/
def actionProg (c : Ctx) (fuel : Nat) (a : ActionId) (args : List Val) : Prog :=
  actionD (sem c fuel) c a args

/-- The successors of `action(args)`, in the order the engine emits them, read off `Act.eval`
of the action's program. (`enabled` reads the same outcomes with `firstOk`, inside `evalF`.) -/
def runAction (c : Ctx) (fuel : Nat) (a : ActionId) (args : List Val) : M (List Val) :=
  collect (outs (actionProg c fuel a args))

/-- Evaluate the constants in order: each uses only earlier ones (`spock_types::order`). -/
def Ctx.load (p : Program) : M Ctx := do
  let mut c : Ctx := { prog := p, consts := #[] }
  for k in p.consts do
    match k.value with
    | some e => c := { c with consts := c.consts.push (← eval c maxDepth (Env.new k.locals.length) e) }
    | none => unsup s!"constant {k.name} has no value"
  return c

def Ctx.initStates (c : Ctx) : M (List Val) := runAction c maxDepth c.prog.model.init []

def Ctx.successors (c : Ctx) (s : Val) : M (List Val) :=
  runAction c maxDepth c.prog.model.next [s]

/-- The value of the model's function `f` of one state, `fn(self: State) -> Bool`. -/
def Ctx.predicate (c : Ctx) (f : FnId) (s : Val) : M Bool := do
  let some fn := c.prog.fns[f]? | unsup s!"no function {f}"
  (← eval c maxDepth ((Env.new fn.locals.length).put 0 s) fn.body).asBool

end SpockIR
