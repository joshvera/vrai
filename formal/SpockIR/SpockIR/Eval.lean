import SpockIR.Syntax
import SpockIR.Value

/-!
# A reference evaluator for `spock_ir`

Executable, not yet proved: the oracle the engine is diffed against. It follows RFD0001 and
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

def sortVals (xs : List Val) : List Val := xs.mergeSort (fun a b => Val.cmp a b != .gt)

/-- Every subset of a sorted list, each sorted, in spock's order. -/
def subsetsOf (xs : List Val) : M (List Val) :=
  if xs.length > maxSubsetsOf then throw (.limit s!"the subsets of a set of {xs.length} elements")
  else
    let all := xs.foldr (fun x acc => acc ++ acc.map (x :: ·)) [[]]
    pure (sortVals (all.map Val.set))

def rangeVals (lo hi : Int) : M (List Val) :=
  if hi < lo then pure []
  else if hi - lo + 1 > maxElements then throw (.limit s!"the set {lo}..={hi}")
  else pure ((List.range (hi - lo + 1).toNat).map (fun (i : Nat) => Val.int (lo + (i : Int))))

/-- Every value of a finite type, in spock's order. -/
partial def typeVals (c : Ctx) (t : TyId) : M (List Val) := do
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
        let doms ← ctor.fields.mapM (fun f => typeVals c f.ty)
        out := out ++ (product doms).map (Val.ctor d i)
      pure out
    | some { kind := .struct fields, .. } => do
      let doms ← fields.mapM (fun f => typeVals c f.ty)
      pure ((product doms).map (Val.struct d))
    | _ => unsup "a type domain over an abstract type"
  | some (.tuple ts) => do
    let doms ← ts.mapM (typeVals c)
    pure ((product doms).map Val.tuple)
  | some (.set e) => do subsetsOf (← typeVals c e)
  | some _ => unsup "a type domain over an infinite or unsupported type"

mutual
/-- Match a pattern, binding its locals. -/
partial def matchPat (p : Pattern) (v : Val) (env : Env) : Option Env :=
  match p, v with
  | .wild, _ => some env
  | .bind l, v => some (env.put l v)
  | .bool b, .bool b' => if b == b' then some env else none
  | .int n, .int n' => if n == n' then some env else none
  | .atom _ i, .atom _ j => if i == j then some env else none
  | .ctor _ i ps, .ctor _ j vs =>
    if i == j && ps.length == vs.length then matchAll ps vs env else none
  | .tuple ps, .tuple vs => if ps.length == vs.length then matchAll ps vs env else none
  | .or alts, v => alts.findSome? (fun a => matchPat a v env)
  | _, _ => none

partial def matchAll : List Pattern → List Val → Env → Option Env
  | [], [], env => some env
  | p :: ps, v :: vs, env => (matchPat p v env).bind (matchAll ps vs)
  | _, _, _ => none
end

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
partial def updatePath (base : Val) (path : List PathV) (new : Val) : M Val :=
  match path, base with
  | [], _ => pure new
  | .field i :: rest, .struct t fs => do return .struct t (← setAt fs i (updatePath · rest new))
  | .component i :: rest, .tuple fs => do return .tuple (← setAt fs i (updatePath · rest new))
  | .index k :: rest, .map es => do
    match rest, Val.lookup k es with
    | [], _ => return .map (Val.put k new es)
    | _, some old => return .map (Val.put k (← updatePath old rest new) es)
    | _, none => undef "the key isn't in the map"
  | .index k :: rest, .seq xs => do
    let i ← seqPos xs k
    return .seq (← setAt xs i (updatePath · rest new))
  | _, _ => unsup "an update path that doesn't fit its value"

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

mutual

partial def eval (c : Ctx) (fuel : Nat) (env : Env) (e : Expr) : M Val := do
  let .mk kind _ := e
  match kind with
  | .bool b => pure (.bool b)
  | .int n => chk n
  | .atom t i => pure (.atom t i)
  | .const k => match c.consts[k]? with
    | some v => pure v
    | none => unsup s!"constant {k} has no value"
  | .local_ l => match env[l]? with
    | some v => pure v
    | none => unsup s!"no local {l}"
  | .field e i => match ← eval c fuel env e with
    | .struct _ fs => match fs[i]? with
      | some v => pure v
      | none => unsup s!"no field {i}"
    | _ => unsup "a field of a value that isn't a struct"
  | .component e i => match ← eval c fuel env e with
    | .tuple fs => match fs[i]? with
      | some v => pure v
      | none => unsup s!"no component {i}"
    | _ => unsup "a component of a value that isn't a tuple"
  | .index b k => do
    let bv ← eval c fuel env b
    let kv ← eval c fuel env k
    match bv with
    | .map es => match Val.lookup kv es with
      | some v => pure v
      | none => undef "the key isn't in the map"
    | .seq xs => do let i ← seqPos xs kv; pure (xs[i]?.getD default)
    | _ => unsup "an index into a value that isn't a map or a sequence"
  | .unary .not a => do return .bool (!(← (← eval c fuel env a).asBool))
  | .unary .neg a => do chk (-(← (← eval c fuel env a).asInt))
  | .binary op a b => binary c fuel env op a b
  | .builtin b args => builtin c fuel env b args
  | .call f args => do
    let some fn := c.prog.fns[f]? | unsup s!"no function {f}"
    let vals ← args.mapM (eval c fuel env)
    let fuel' ← if fn.recursive then
        (if fuel == 0 then throw (.limit s!"a recursion deeper than {maxDepth} calls")
         else pure (fuel - 1))
      else pure fuel
    if vals.length != fn.params || fn.params > fn.locals.length then
      unsup s!"function {f} takes {fn.params} arguments, given {vals.length}"
    let env' := vals.zipIdx.foldl (fun en (v, i) => en.put i v) (Env.new fn.locals.length)
    eval c fuel' env' fn.body
  | .ite cnd t f => do
    if ← (← eval c fuel env cnd).asBool then eval c fuel env t else eval c fuel env f
  | .match_ s arms => do
    let v ← eval c fuel env s
    match arms.findSome? (fun (p, body) => (matchPat p v env).map (·, body)) with
    | some (env', body) => eval c fuel env' body
    | none => undef "no arm of the match matches"
  | .let_ l v body => do eval c fuel (env.put l (← eval c fuel env v)) body
  | .struct t fs => do return .struct t (← fs.mapM (eval c fuel env))
  | .ctor t i fs => do return .ctor t i (← fs.mapM (eval c fuel env))
  | .tuple es => do return .tuple (← es.mapM (eval c fuel env))
  | .set es => do return Val.mkSet (← es.mapM (eval c fuel env))
  | .seq es => do return .seq (← es.mapM (eval c fuel env))
  | .map es => do
    let mut out : List (Val × Val) := []
    for (k, v) in es do
      let kv ← eval c fuel env k
      if (Val.lookup kv out).isSome then undef "a map literal with a key twice"
      out := Val.put kv (← eval c fuel env v) out
    return .map out
  | .update b ups => do
    let mut cur ← eval c fuel env b
    for (path, v) in ups do
      let pv ← path.mapM fun
        | .field i => pure (PathV.field i)
        | .component i => pure (PathV.component i)
        | .index k => do return PathV.index (← eval c fuel env k)
      cur ← updatePath cur pv (← eval c fuel env v)
    return cur
  | .quant ex bs body => do return .bool (← quant c fuel env ex bs body)
  | .choose l d body => do
    let xs ← domain c fuel env d
    let found ← xs.findM? (fun x => do (← eval c fuel (env.put l x) body).asBool)
    match found with
    | some x => pure x
    | none => undef "`choose` found no element"
  | .setOf bs filter v => do
    let vals ← combos c fuel env bs (fun env' => do
      match filter with
      | some f => if ← (← eval c fuel env' f).asBool then return [← eval c fuel env' v] else return []
      | none => return [← eval c fuel env' v])
    let out := Val.normSet vals
    if out.length > maxElements then throw (.limit "a set past its size") else pure (.set out)
  | .sumOf bs v => do
    -- Every combination counts, equal values each (F0012).
    let vals ← combos c fuel env bs (fun env' => do return [← eval c fuel env' v])
    let mut total : Int := 0
    for x in vals do
      total := total + (← x.asInt)
      let _ ← chk total
    return .int total
  | .mapOf l d v => do
    let xs ← domain c fuel env d
    let mut out : List (Val × Val) := []
    for x in xs do
      out := Val.put x (← eval c fuel (env.put l x) v) out
    return .map out
  | .enabled a args => do
    let vals ← args.mapM (eval c fuel env)
    return .bool !(← runAction c fuel a vals true).isEmpty
  | .bitvec _ => unsup "BitVec"

partial def evalBool (c : Ctx) (fuel : Nat) (env : Env) (e : Expr) : M Bool := do (← eval c fuel env e).asBool

partial def binary (c : Ctx) (fuel : Nat) (env : Env) (op : BinOp) (a b : Expr) : M Val := do
  match op with
  | .and => if ← evalBool c fuel env a then return .bool (← evalBool c fuel env b) else return .bool false
  | .or => if ← evalBool c fuel env a then return .bool true else return .bool (← evalBool c fuel env b)
  | .implies => if ← evalBool c fuel env a then return .bool (← evalBool c fuel env b) else return .bool true
  | _ => binaryVals op (← eval c fuel env a) (← eval c fuel env b)

partial def builtin (c : Ctx) (fuel : Nat) (env : Env) (b : Builtin) (args : List Expr) : M Val := do
  match b, args with
  | .defined, [a] => match eval c fuel env a with
    | .ok v => pure v
    | .error (.undefined _) => pure (.bool false)
    | .error e => throw e
  | .defined, _ => unsup "Defined takes one argument"
  | .bitvec _, _ => unsup "BitVec"
  | _, _ => builtinVals b (← args.mapM (eval c fuel env))

/-- The values a binder ranges over, in spock's order. -/
partial def domain (c : Ctx) (fuel : Nat) (env : Env) : Domain → M (List Val)
  | .set e => do
    match ← eval c fuel env e with
    | .set xs => pure xs
    | _ => unsup "a domain that isn't a set"
  | .type t => typeVals c t

/-- `all` (`ex = false`) or `any` (`ex = true`), stopping at the first decisive element. -/
partial def quant (c : Ctx) (fuel : Nat) (env : Env) (ex : Bool) :
    List (LocalId × Domain) → Expr → M Bool
  | [], body => evalBool c fuel env body
  | (l, d) :: rest, body => do
    for x in (← domain c fuel env d) do
      let r ← quant c fuel (env.put l x) ex rest body
      if r == ex then return ex
    return !ex

/-- Every combination of the binders, each with `f`'s values, in order. -/
partial def combos (c : Ctx) (fuel : Nat) (env : Env) :
    List (LocalId × Domain) → (Env → M (List Val)) → M (List Val)
  | [], f => f env
  | (l, d) :: rest, f => do
    let mut out := []
    for x in (← domain c fuel env d) do
      out := out ++ (← combos c fuel (env.put l x) rest f)
    return out

/-- The successors of a step, in the order the engine emits them. With `first`, stop at the
first one (`enabled`). -/
partial def steps (c : Ctx) (fuel : Nat) (env : Env) (first : Bool) : Step → M (List Val)
  | .yield e => do return [← eval c fuel env e]
  | .stop => pure []
  | .let_ l v k => do steps c fuel (env.put l (← eval c fuel env v)) first k
  | .oneOf l d k => do
    let mut out := []
    for x in (← domain c fuel env d) do
      if first && !out.isEmpty then break
      out := out ++ (← steps c fuel (env.put l x) first k)
    return out
  | .any bs => do
    let mut out := []
    for b in bs do
      if first && !out.isEmpty then break
      out := out ++ (← steps c fuel env first b)
    return out
  | .ite cnd t f => do
    if ← evalBool c fuel env cnd then steps c fuel env first t else steps c fuel env first f
  | .match_ s arms => do
    let v ← eval c fuel env s
    match arms.findSome? (fun (p, k) => (matchPat p v env).map (·, k)) with
    | some (env', k) => steps c fuel env' first k
    | none => undef "no arm of the match matches"
  | .bind l a args k => do
    let vals ← args.mapM (eval c fuel env)
    let mut out := []
    for s in (← runAction c fuel a vals false) do
      if first && !out.isEmpty then break
      out := out ++ (← steps c fuel (env.put l s) first k)
    return out
  | .random l d o => do
    let mut out := []
    for x in (← domain c fuel env d) do
      out := out ++ [← eval c fuel (env.put l x) o]
    return out

/-- The successors of `action(args)`; `args` fill its parameters, `self` first. -/
partial def runAction (c : Ctx) (fuel : Nat) (a : ActionId) (args : List Val) (first : Bool) :
    M (List Val) := do
  let some act := c.prog.actions[a]? | unsup s!"no action {a}"
  if args.length != act.params || act.params > act.locals.length then
    unsup s!"action {a} takes {act.params} arguments, given {args.length}"
  let env := args.zipIdx.foldl (fun en (v, i) => en.put i v) (Env.new act.locals.length)
  steps c fuel env first act.body

end

/-- Evaluate the constants in order: each uses only earlier ones (`spock_types::order`). -/
def Ctx.load (p : Program) : M Ctx := do
  let mut c : Ctx := { prog := p, consts := #[] }
  for k in p.consts do
    match k.value with
    | some e => c := { c with consts := c.consts.push (← eval c maxDepth (Env.new k.locals.length) e) }
    | none => unsup s!"constant {k.name} has no value"
  return c

def Ctx.initStates (c : Ctx) : M (List Val) := runAction c maxDepth c.prog.model.init [] false

def Ctx.successors (c : Ctx) (s : Val) : M (List Val) :=
  runAction c maxDepth c.prog.model.next [s] false

/-- The value of the model's function `f` of one state, `fn(self: State) -> Bool`. -/
def Ctx.predicate (c : Ctx) (f : FnId) (s : Val) : M Bool := do
  let some fn := c.prog.fns[f]? | unsup s!"no function {f}"
  (← eval c maxDepth ((Env.new fn.locals.length).put 0 s) fn.body).asBool

end SpockIR
