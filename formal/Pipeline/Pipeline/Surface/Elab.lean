import Pipeline.Layout
import Pipeline.FxModel
import Pipeline.Surface.Ast
import Pipeline.Surface.SeqOps
import Pipeline.Temp
import Pipeline.Surface.Handles

/-!
# `elabModel`: a `.spock` file's syntax tree to a Typed TLA model

`elabModel file model` (`elab` in the plan; the word is a Lean keyword) is the definition of
what the safety part of a spock model means. It is
trusted, not proved: `Surface/Diff.lean` tests it state by state against spock's own IR.

The tree is the parser's (unresolved, untyped), so `elab` resolves names and infers the types
it needs to choose a layout. It does not type-check: it is meant for files spock accepts.

* **Records** are right-nested pairs in declared order (`tup`, `fld`).
* **Variants**: constructor `i` of `n` is `inr^i (inl payload)`, the last `inr^(n-1) payload`;
  a constructor without a payload carries `false`. `Option` is the variant `None | Some(T)`.
* **Atoms** of a type are `atomLit 0, 1, ..` in the model's order (from the type's block on,
  when `elabRefine` reads a symmetry); `lo..hi` is a `rangeSet`.
* **Calls** are inlined. A parameter `p` of `f` is bound by `letIn` (`letAct` in an action)
  under the name `f.p`, and a local `x` of `f` is `f.x`, so a caller's names are never
  captured. A recursive function is a `letRec` around each call from outside it, and a
  `call` inside its body; its depth is the model's mode's (`elabCfg`).
* **Constants** are inlined where they are used.
* **Declared types**: the ranges in the state's type become the first invariant.
* **`let x = one_of(maps(D, R))`** is one `oneOf` over `R` per element of a closed `D`, and a
  choice from `setMaps D R` otherwise.
* **Constraints, step properties, the terminal predicate** (M10) go to `Model.constraints`,
  `stepConstraints`, `stepProps` and `terminal`, whose meaning is `SafeC`
  (`Pipeline/Constrained.lean`). A predicate of a step is over `self` and `next`.
* **`len`, `subsets`, `flatten`, `maps(D, R)` as a set** are Typed TLA's `setCard`,
  `powerset`, `bigUnion` and `setMaps`: operations of the core on a set of any size, which
  spend no recursion depth. **A comprehension whose outer binder ranges over a set that
  cannot be written out** is the `bigUnion` of a comprehension. **`enabled(a)`** is the
  action `a` read as a predicate (`enabledOf`). **A match** with nested, literal or tuple
  patterns is read arm by arm.
* **A model without `init` and `next`** has no states; its verdict is `Assumed`.

* **Effects** (M11). `elabModel` inlines a bound interface's handler: an operation is a call
  of the handler's action, and the handler's state is the value of the state's field.
  `elabFx` gives the *effect form* instead (`FxModel`, `Pipeline/FxModel.lean`): the workload
  keeps each operation as `FAct.op "Iface.op" args`, the handler is the model's `ops`, and
  the state's field of the interface (the carrier) holds a placeholder. Both forms come from
  one elaboration (`elabParts`); `FxModel.subst` puts the handler back, and
  `Pipeline/FxLink.lean` proves that this is `formal/Composed`'s handler semantics. In the
  effect form a field `Map<K, I>` of handlers is rejected, and so is a function of the
  workload that reads the handler's state.

What `elab` does not model it rejects with a message, except the settings in
`Elabd.ignored` (liveness, refinement, symmetry, `expect`), which the verdicts `Safe` and
`SafeC` do not speak about. Every function recurses on `fuel`, so the kernel can run `elab`.
-/

namespace Pipeline.Surface

abbrev TExpr := TypedTLA.Expr
abbrev TAction := TypedTLA.Action
abbrev E := Except String

/-- The types `elab` tells apart. A range keeps its bounds (inclusive, closed expressions). -/
inductive Ty where
  | any
  | bool
  | int
  | range (lo hi : TExpr)
  /-- The atoms `base, .., base + count - 1`. -/
  | atoms (name : String) (base count : Nat)
  | set (elem : Ty)
  | map (key val : Ty)
  | seq (elem : Ty)
  | tuple (elems : List Ty)
  | struct (name : String)
  /-- The struct `name` of the used file `mod`, in that file's layout. -/
  | modStruct (mod name : String)
  | variant (name : String)
  | option (elem : Ty)

/-- A type that says nothing yet: an empty literal's, or `None`'s. -/
def Ty.vague : Ty → Bool
  | .any | .set .any | .map .any .any | .option .any | .seq .any => true
  | _ => false

def Ty.pick (a b : Ty) : Ty := if a.vague then b else a

def Ty.describe : Ty → String
  | .any => "an unknown type" | .bool => "Bool" | .int => "Int" | .range .. => "a range"
  | .atoms n .. => n | .set _ => "a Set" | .map .. => "a Map" | .seq _ => "a Seq"
  | .tuple _ => "a tuple" | .struct n => n | .variant n => n | .option _ => "an Option"
  | .modStruct m n => m ++ "::" ++ n

/-- The file, and what the model gives: its atoms and constants. -/
structure Sig where
  items : List Item
  atoms : List (String × List String) := []
  consts : List (String × Expr) := []
  /-- The items of the files this one uses, by the name it uses them under. -/
  mods : List (String × List Item) := []
  /-- The struct the model binds each interface to (`type Net = Bag;`). -/
  handlers : List (String × String) := []
  /-- The first atom of a type, by the type's atoms: the types of a declared symmetry, each in
  an atom block of its own (`elabRefine`). A type not listed starts at `0`. -/
  bases : List (List String × Nat) := []
  /-- The effect form (`elabFx`): a call of a handler's action from outside the handler is an
  operation (`FAct.op`), not the handler's action inlined. -/
  fx : Bool := false

namespace Sig

def typeDefIn (items : List Item) (n : String) : Option TypeDef :=
  items.findSome? fun
    | .type m d => if m = n then some d else none
    | _ => none

/-- The name this file has for the type `t` of the used file `m`. -/
def qualified (m t : String) : String := m ++ "::" ++ t

/-- The used file whose type `n` is, if `n` is `m::T`, and the type. (No string is split: the
kernel runs this.) -/
def foreign (s : Sig) (n : String) : Option (String × List Item × TypeDef) :=
  s.mods.findSome? fun (m, items) => items.findSome? fun
    | .type t d => if qualified m t = n then some (m, items, d) else none
    | _ => none

/-- A type of this file, or `m::T` of a used file. -/
def typeDef (s : Sig) (n : String) : Option TypeDef :=
  (typeDefIn s.items n).orElse fun _ => (s.foreign n).map (·.2.2)

def structDecl (s : Sig) (n : String) : Option (List FieldDecl × List FnItem) :=
  s.items.findSome? fun
    | .struct m fs ds => if m = n then some (fs, ds) else none
    | _ => none

def constDecl (s : Sig) (n : String) : Option TypeExpr :=
  s.items.findSome? fun
    | .const m t _ => if m = n then some t else none
    | _ => none

/-- A free function, or a function of `impl owner`. -/
def fn (s : Sig) (owner : Option String) (n : String) : Option FnItem :=
  s.items.findSome? fun
    | .fn f => if owner.isNone && f.name = n then some f else none
    | .impl t fs => if owner = some t then fs.find? (·.name = n) else none
    | _ => none

/-- The first atom of the type whose atoms are `as`. -/
def baseOf (s : Sig) (as : List String) : Nat := (s.bases.lookup as).getD 0

/-- An atom's type, its type's first atom, its index and its type's size. -/
def atom (s : Sig) (a : String) : Option (String × Nat × Nat × Nat) :=
  s.atoms.findSome? fun (t, as) =>
    (as.zipIdx.find? (·.1 = a)).map fun (_, i) => (t, s.baseOf as, i, as.length)

/-- A struct of a used file: its fields, in order. -/
def foreignStruct (s : Sig) (m n : String) : Option (List FieldDecl) :=
  (s.mods.lookup m).bind fun items => ({ items : Sig }).structDecl n |>.map (·.1)

/-- The interface whose operation a call of an action of `owner` is, from a function of
`caller`: in the effect form, where `owner` is a bound handler and the caller is not it. -/
def opOf (s : Sig) (caller : Option String) (owner : String) : Option String :=
  if s.fx && caller != some owner then (s.handlers.find? (·.2 == owner)).map (·.1) else none

end Sig

/-- In the effect form the handler's state is no value of the workload: a function that reads
it (a field or a function of the handler's struct, outside the handler) is refused. -/
def readsHandler (fn owner member : String) : String :=
  s!"{fn} reads the handler's state ({owner}.{member})"

/-- An operation's name. -/
def opName (iface op : String) : OpName := iface ++ "." ++ op

/-- What `use m { .. }` gives the used file, as entries of a model of it: a type it leaves
open gets the atoms the user's type has, and a constant the user's value. -/
def givenEntries (sig : Sig) (m : String) : E (List ModelEntry) := do
  let some givens := sig.items.findSome? fun
      | .use p alias gs =>
        if (alias.orElse fun _ => p.getLast?) = some m then some gs else none
      | _ => none
    | throw s!"no use of {m}"
  givens.mapM fun
    | .type t (.path [p] []) => match sig.atoms.lookup p with
      | some as => pure (.atoms t as)
      | none => throw s!"use {m}: the type {p} is not a type of atoms"
    | .type t _ => throw s!"use {m}: the type given for {t} is not a name"
    | .const c (.path [x]) => match sig.consts.lookup x with
      | some v => pure (.const c v)
      | none => throw s!"use {m}: no constant {x}"
    | .const c v => pure (.const c v)

/-- What a model gives a file: its atoms and constants, over the file's own defaults. -/
def Sig.ofEntries (items : List Item) (mods : List (String × List Item))
    (entries : List ModelEntry) (bases : List (List String × Nat) := []) (fx : Bool := false) :
    Sig :=
  { items, mods, bases, fx
    handlers := entries.reverse.filterMap fun
      | .handler iface h => some (iface, h)
      | _ => none
    atoms := entries.reverse.filterMap fun
      | .atoms t as => some (t, as)
      | _ => none
    consts := (entries.reverse.filterMap fun
      | .const n v => some (n, v)
      | _ => none) ++ items.filterMap fun
      | .const n _ (some v) => some (n, v)
      | _ => none }

/-- The used file `m`, as this file gives it its types and constants. -/
def Sig.ofMod (s : Sig) (m : String) : E Sig := do
  let some items := s.mods.lookup m | throw s!"the file {m} is not given"
  return Sig.ofEntries items s.mods (← givenEntries s m) s.bases

structure CtorRef where
  ty : String
  index : Nat
  count : Nat
  payload : Payload

def Sig.ctorIn (s : Sig) (ty c : String) : Option CtorRef :=
  match s.typeDef ty with
  | some (.variant cs) =>
    (cs.zipIdx.find? (·.1.name = c)).map fun (d, i) => ⟨ty, i, cs.length, d.payload⟩
  | _ => none

/-- Constructor `c` of the type this file calls `ty`: a variant, or a name for a variant of
this file or of a used file (`type Color = m::Color;`). -/
def Sig.ctorOf (s : Sig) (ty c : String) : Option CtorRef :=
  match typeDefIn s.items ty with
  | some (.alias (.path [n] [])) => s.ctorIn n c
  | some (.alias (.path [m, n] [])) => s.ctorIn (Sig.qualified m n) c
  | _ => s.ctorIn ty c

/-- The variant with a constructor `c`: this file's first, then a used file's. -/
def Sig.ctor (s : Sig) (c : String) : Option CtorRef :=
  (s.items.findSome? fun
    | .type t (.variant _) => s.ctorIn t c
    | _ => none).orElse fun _ =>
  s.mods.findSome? fun (m, items) => items.findSome? fun
    | .type t (.variant _) => s.ctorIn (Sig.qualified m t) c
    | _ => none

/-- Where an expression is elaborated: the function being inlined (`fn`, the prefix of its
locals), its `self`, its locals, and the functions being inlined around it. -/
structure Cx where
  sig : Sig
  fn : String
  selfTy : Option String := none
  self : Option (TExpr × Ty) := none
  vars : List (String × TExpr × Ty) := []
  stack : List String := []
  /-- The recursive functions whose body is being elaborated, each with its result type: a
  call of one is a `call` of the function its `letRec` binds. -/
  recs : List (String × Ty) := []

def Cx.name (cx : Cx) (x : String) : String := cx.fn ++ "." ++ x

def Cx.bind (cx : Cx) (x : String) (t : Ty) : Cx :=
  { cx with vars := (x, .var (cx.name x), t) :: cx.vars }

/-- The context of a constant's value: no locals. -/
def Cx.top (cx : Cx) : Cx := { sig := cx.sig, fn := "const" }

/-- Constructor `i` of `n`. -/
def inject : Nat → Nat → TExpr → TExpr
  | 0, 1, p => p
  | 0, _, p => .inl p
  | i + 1, n + 1, p => .inr (inject i n p)
  | _, 0, p => p

def payloadOf : List TExpr → TExpr
  | [] => .boolLit false
  | es => tup es

/-- A match on a variant: one `(payload variable, body)` per constructor, in order. -/
def matchChain (tmp : String) : TExpr → List (String × TExpr) → TExpr
  | _, [] => .boolLit false
  | s, [(x, b)] => .letIn x s b
  | s, (x, b) :: rest => .matchSum s x b tmp (matchChain tmp (.var tmp) rest)

def decr : TExpr → TExpr
  | .intLit n => .intLit (n - 1)
  | e => .sub e (.intLit 1)

/-- The set `lo..<hi`: `lo..=hi-1` where `hi` is a literal and `hi - 1` a 64-bit integer, and
otherwise `lo..=hi` without `hi`. Under checked integers `hi - 1` errs at the least 64-bit
integer, where spock's `RangeSetExcl` is the empty set. -/
def rangeExcl (lo hi : TExpr) : TExpr :=
  match hi with
  | .intLit n =>
    if TypedTLA.inI64b (n - 1) then .rangeSet lo (.intLit (n - 1))
    else .setDiff (.rangeSet lo hi) (setOf [hi])
  | _ => .setDiff (.rangeSet lo hi) (setOf [hi])

mutual
/-- A value as a literal. -/
def quote : TypedTLA.Val → Option TExpr
  | .bool b => some (.boolLit b)
  | .int n => some (.intLit n)
  | .atom a => some (.atomLit a)
  | .pair a b => do return .pair (← quote a) (← quote b)
  | .inl v => .inl <$> quote v
  | .inr v => .inr <$> quote v
  | .set vs => setOf <$> quoteAll vs
  | _ => none
def quoteAll : List TypedTLA.Val → Option (List TExpr)
  | [] => some []
  | v :: vs => do return (← quote v) :: (← quoteAll vs)
end

/-- The depth of recursive functions: spock's (`SpockIR.maxDepth`; `Surface/Diff.lean` checks
that the two are equal). A deeper call errs, so a verdict about the model excludes it. -/
def recDepth : Nat := 100000

/-- The mode of an elaborated model: checked 64-bit integers, as spock's engine, and spock's
recursion depth. -/
def elabCfg : TypedTLA.Cfg := { ints := .checked64, fuel := recDepth }

/-- The inclusive bounds of the range type `lo..<hi`, whose bounds are closed. Where `hi` is
the least 64-bit integer the type has no value (`1..=0`): `hi - 1` would err. -/
def exclBounds (lo hi : TExpr) : TExpr × TExpr :=
  match TypedTLA.evalM elabCfg .empty (fun _ => none) hi with
  | .ok (.int n) => if TypedTLA.inI64b (n - 1) then (lo, decr hi) else (.intLit 1, .intLit 0)
  | _ => (lo, decr hi)

/-- The elements of a closed set expression, as literals. -/
def closedElems (what : String) (e : TExpr) : E (List TExpr) :=
  match TypedTLA.evalM elabCfg .empty (fun _ => none) e with
  | .ok (.set vs) => match quoteAll vs with
    | some es => pure es
    | none => throw s!"{what}: elements that are not literals"
  | _ => throw s!"{what}: not a closed set"

/-- The sublists of a list. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => let r := subsets xs; r ++ r.map (x :: ·)

/-- The most elements of a type whose subsets a binder may range over. -/
def maxPowerset : Nat := 8

/-- The most values of a tuple, struct or variant type a binder may range over. -/
def maxTyVals : Nat := 4096

/-- The values of a type a binder ranges over. The subsets of a small closed type are written
out. -/
def tyDom : Ty → E TExpr
  | .bool => pure (setOf [.boolLit false, .boolLit true])
  | .range lo hi => pure (.rangeSet lo hi)
  | .atoms _ b n => pure (setOf ((List.range n).map fun i => .atomLit (b + i)))
  | .set t => do
    let elems ← closedElems "a binder over sets" (← tyDom t)
    if elems.length > maxPowerset then throw "a binder over the subsets of a large type"
    pure (setOf ((subsets elems).map setOf))
  | t => throw s!"a binder over the type {t.describe}"

/-- A type whose values no expression leaves: spock does not check a range type's bounds on
set expressions (`self.s | {5}` with `s : Set<0..2>`), so a set over a range may hold values
outside it, and only these types may be counted by enumerating `tyDom`. -/
def Ty.closedValues : Ty → Bool
  | .bool | .atoms .. => true
  | .set t => t.closedValues
  | _ => false

/-- Whether a variant value `v` of `n` constructors is constructor `i`. -/
def isCtor (tmp : String) (n i : Nat) (v : TExpr) : TExpr :=
  matchChain tmp v ((List.range n).map fun k => ("_", .boolLit (k = i)))

/-- An expression of every type that errs when evaluated: `CHOOSE x ∈ {} : TRUE`. -/
def unreachable : TExpr := .choose "_" .setEmpty (.boolLit true)

/-- The payload of `v` if it is constructor `i` of `n`. Every use is guarded by `isCtor`, so
the other constructors' branch is never evaluated; it is `unreachable`, which has the
payload's type, so that the term is well typed (`Model.Typed`). -/
def payloadAt (tmp pv : String) (n i : Nat) (v : TExpr) : TExpr :=
  matchChain tmp v ((List.range n).map fun k =>
    if k = i then (pv, .var pv) else ("_", unreachable))

def isTrueLit : TExpr → Bool
  | .boolLit true => true
  | _ => false

/-- A conjunction that drops `true`. -/
def andAlso (a b : TExpr) : TExpr :=
  if isTrueLit a then b else if isTrueLit b then a else .and a b

def letsE (lets : List (String × TExpr)) (body : TExpr) : TExpr :=
  lets.foldr (fun (x, e) acc => .letIn x e acc) body

def letsA (lets : List (String × TExpr)) (body : TAction) : TAction :=
  lets.foldr (fun (x, e) acc => .letAct x e acc) body

def letsF (lets : List (String × TExpr)) (body : FAct) : FAct :=
  lets.foldr (fun (x, e) acc => .letAct x e acc) body

/-- The error of a call of `f` inside `f`. -/
def recErr (f : String) : String := s!"{f} is recursive"

/-- A binder, elaborated: its variable and domain, the element type, the context with the
pattern's names bound, and the bindings of those names when the binder has a pattern. `typed`:
the domain is a whole type. -/
structure Bound where
  var : String
  dom : TExpr
  ty : Ty
  cx : Cx
  lets : List (String × TExpr) := []
  typed : Bool := false

structure CtorInfo where
  name : String
  fields : List (Option String × Ty)

mutual

/-- Whether a pattern is for constructor `c`, and the payload fields it binds. -/
def patBinds (c : CtorInfo) : Pattern → Option (E (List (Nat × String)))
  | .wild => some (pure [])
  | .path p => if p.getLast? = some c.name then some (pure []) else none
  | .positional p pats =>
    if p.getLast? = some c.name then
      some (do
        if pats.length != c.fields.length then throw s!"pattern {c.name}: wrong number of fields"
        let bs ← pats.zipIdx.mapM fun
          | (.wild, _) => pure none
          | (.path [v], i) => pure (some (i, v))
          | _ => throw s!"pattern {c.name}: a nested pattern"
        pure (bs.filterMap id))
    else none
  | .named p fields _ =>
    if p.getLast? = some c.name then
      some (do
        let bs ← fields.mapM fun (f, pat) => do
          let some (_, i) := c.fields.zipIdx.find? (·.1.1 = some f)
            | throw s!"pattern {c.name}: no field {f}"
          match pat with
          | none => pure (some (i, f))
          | some .wild => pure none
          | some (.path [v]) => pure (some (i, v))
          | some _ => throw s!"pattern {c.name}: a nested pattern"
        pure (bs.filterMap id))
    else none
  | .or alts => patBindsAny c alts
  | _ => some (throw "a match on a literal or tuple pattern")

/-- The first alternative that is for constructor `c`. -/
def patBindsAny (c : CtorInfo) : List Pattern → Option (E (List (Nat × String)))
  | [] => none
  | p :: ps => match patBinds c p with
    | some r => some r
    | none => patBindsAny c ps

end

/-- A literal that takes its type from where it stands. -/
def needsHint : Expr → Bool
  | .set [] => true
  | .path ["None"] => true
  | _ => false

/-- A type expression of the used file `m`, as this file writes it: the used file's own types
become `m::T`. A range becomes `Int`: its bounds are the used file's constants, and a type of
a used file only tells `elab` a layout here. -/
def qualify (m : String) (items : List Item) : Nat → TypeExpr → TypeExpr
  | 0, t => t
  | fuel + 1, t => match t with
    | .path [n] [] =>
      let own := items.any fun
        | .type k _ => k = n
        | .struct k _ _ => k = n
        | _ => false
      if own then .path [m, n] [] else t
    | .path p args => .path p (args.map (qualify m items fuel))
    | .tuple ts => .tuple (ts.map (qualify m items fuel))
    | .range .. => .path ["Int"] []

def fuelErr {α : Type} : E α := throw "elaboration ran out of fuel (a recursive definition?)"

/-- Where a step's value goes: its expected type, and what is done with it. A step of the
model returns it (`ret`); a step of an action called in a `let` goes on with the block. -/
structure Out where
  ty : Ty
  k : TExpr → FAct := .ret

/-- An action without an operation, as every action is outside the effect form. -/
def plainOf (what : String) (a : FAct) : E TAction :=
  match a.plain with
  | some a => pure a
  | none => throw s!"{what} performs an operation"

mutual
/-- Whether an action has a step, as a predicate: spock's `enabled(a)`. The parts are read in
the action's order and the reading stops at the first step found, as the IR's `enabled`
does: `any` is a disjunction and a choice an `exists`. The step's value is evaluated, so an
error in it is an error of the predicate. -/
def enabledOf : TAction → TExpr
  | .ret e => .letIn "_" e (.boolLit true)
  | .letAct x e a => .letIn x e (enabledOf a)
  | .req c a => .and c (enabledOf a)
  | .any bs => enabledAny bs
  | .oneOf x d a => .existsIn x d (enabledOf a)
def enabledAny : List TAction → TExpr
  | [] => .boolLit false
  | [a] => enabledOf a
  | a :: as => .or (enabledOf a) (enabledAny as)
end

mutual

def resolveTy : Nat → Cx → TypeExpr → E Ty
  | 0, _, _ => fuelErr
  | fuel + 1, cx, t => do
    match t with
    | .tuple ts => return .tuple (← ts.mapM (resolveTy fuel cx))
    | .range lo hi inclusive =>
      let (l, _) ← elabE fuel cx.top .int lo
      let (h, _) ← elabE fuel cx.top .int hi
      if inclusive then return .range l h
      let (l, h) := exclBounds l h
      return .range l h
    | .path ["Bool"] [] => return .bool
    | .path ["Int"] [] => return .int
    | .path ["Set"] [a] => return .set (← resolveTy fuel cx a)
    | .path ["Seq"] [a] => return .seq (← resolveTy fuel cx a)
    | .path ["Option"] [a] => return .option (← resolveTy fuel cx a)
    | .path ["Map"] [k, v] => return .map (← resolveTy fuel cx k) (← resolveTy fuel cx v)
    | .path ["Self"] [] => match cx.selfTy with
      | some s => return .struct s
      | none => throw "Self outside an impl"
    | .path [n] [] =>
      match cx.sig.handlers.lookup n with
      | some h => return .struct h
      | none =>
      match cx.sig.atoms.lookup n with
      | some as => return .atoms n (cx.sig.baseOf as) as.length
      | none =>
      match cx.sig.typeDef n with
      | some (.alias a) => resolveTy fuel cx a
      | some (.variant _) => return .variant n
      | some .atoms => throw s!"the model gives no atoms for {n}"
      | none =>
      match cx.sig.structDecl n with
      | some _ => return .struct n
      | none => throw s!"unknown type {n}"
    | .path [m, n] [] =>
      -- A type of a used file: a variant keeps its name, an alias is followed, and a struct
      -- or a type the user gives is opaque (its values are built in that file's layout).
      match cx.sig.mods.lookup m with
      | some items => match Sig.typeDefIn items n with
        | some (.variant _) => return .variant (Sig.qualified m n)
        | some (.alias a) => resolveTy fuel cx (qualify m items fuel a)
        | _ => return if (cx.sig.foreignStruct m n).isSome then .modStruct m n else .any
      | none => throw s!"unsupported type {m}::{n}"
    | .path p _ => throw s!"unsupported type {"::".intercalate p}"

/-- A variant type's constructors and their payload types. -/
def ctorsOf : Nat → Cx → Ty → E (List CtorInfo)
  | 0, _, _ => fuelErr
  | fuel + 1, cx, t => do
    match t with
    | .option a => return [⟨"None", []⟩, ⟨"Some", [(none, a)]⟩]
    | .variant n =>
      let home (t : TypeExpr) : TypeExpr := match cx.sig.foreign n with
        | some (m, items, _) => qualify m items fuel t
        | none => t
      match cx.sig.typeDef n with
      | some (.variant cs) => cs.mapM fun c => do
        match c.payload with
        | .none => return ⟨c.name, []⟩
        | .positional ts =>
          return ⟨c.name, ← ts.mapM fun t => do return (none, ← resolveTy fuel cx (home t))⟩
        | .named fs =>
          return ⟨c.name, ← fs.mapM fun f => do return (some f.name, ← resolveTy fuel cx (home f.ty))⟩
      | _ => throw s!"{n} is not a variant"
    | t => throw s!"a match on {t.describe}"

/-- The values of a finite type, as literals: those of `tyDom`, and the tuples, structs and
variants of such types, at most `maxTyVals` of them. -/
def tyVals : Nat → Cx → Ty → E (List TExpr)
  | 0, _, _ => fuelErr
  | fuel + 1, cx, t => do
    -- The lists of one value per type of `ts`.
    let prod (ts : List Ty) : E (List (List TExpr)) := do
      let cols ← ts.mapM (tyVals fuel cx)
      if cols.foldl (fun n c => n * c.length) 1 > maxTyVals then
        throw s!"a binder over the type {t.describe}, which has too many values"
      return cols.foldr (fun col acc => col.flatMap fun v => acc.map (v :: ·)) [[]]
    match t with
    | .tuple ts => return (← prod ts).map tup
    | .struct s => match cx.sig.structDecl s with
      | some (decls, _) =>
        return (← prod (← decls.mapM fun d => resolveTy fuel cx d.ty)).map tup
      | none => throw s!"unknown struct {s}"
    | .variant _ | .option _ =>
      let ctors ← ctorsOf fuel cx t
      let per ← ctors.zipIdx.mapM fun (c, i) => do
        return (← prod (c.fields.map (·.2))).map fun vs => inject i ctors.length (payloadOf vs)
      return per.flatten
    | t => closedElems "a binder over a type" (← tyDom t)

/-- A pattern matched against the value `v` (a variable or a projection) of type `t`: whether
it matches, the bindings of its names in order, and the context with them bound. -/
def matchPat : Nat → Cx → Pattern → TExpr → Ty → E (TExpr × List (String × TExpr) × Cx)
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, cx, pat, v, t => do
    let tmp := cx.name "__m"
    let ctorOf (p : Path) : E (Option (Nat × Nat × CtorInfo)) := do
      match t with
      | .variant _ | .option _ =>
        let ctors ← ctorsOf fuel cx t
        return (ctors.zipIdx.find? fun (c, _) => p.getLast? = some c.name).map fun (c, i) =>
          (i, ctors.length, c)
      | _ => return none
    -- The sub-patterns of constructor `i`, on its payload.
    let payload (i n : Nat) (c : CtorInfo) (subs : List (Nat × Pattern)) :
        E (TExpr × List (String × TExpr) × Cx) := do
      let pv := cx.name s!"__p{fuel}"
      let mut cond := .boolLit true
      let mut lets := []
      let mut cx' := cx
      for (j, sub) in subs do
        let some (_, ft) := c.fields[j]? | throw s!"pattern {c.name}: no field {j}"
        let (c1, l1, cx1) ← matchPat fuel cx' sub (fld j c.fields.length (.var pv)) ft
        cond := andAlso cond c1
        lets := lets ++ l1
        cx' := cx1
      let bindP := (pv, payloadAt tmp pv n i v)
      let inner := if isTrueLit cond then cond else .letIn bindP.1 bindP.2 cond
      return (andAlso (if n = 1 then .boolLit true else isCtor tmp n i v) inner,
              if lets.isEmpty then [] else bindP :: lets, cx')
    match pat with
    | .wild => return (.boolLit true, [], cx)
    | .int n => return (.eq v (.intLit n), [], cx)
    | .bool b => return (.eq v (.boolLit b), [], cx)
    | .path p =>
      match ← ctorOf p, p with
      | some (i, n, c), _ => payload i n c []
      | none, [x] => return (.boolLit true, [(cx.name x, v)], cx.bind x t)
      | none, p => throw s!"pattern: unknown constructor {"::".intercalate p}"
    | .positional p pats =>
      let some (i, n, c) ← ctorOf p | throw s!"pattern: unknown constructor {"::".intercalate p}"
      if pats.length != c.fields.length then throw s!"pattern {c.name}: wrong number of fields"
      payload i n c (pats.zipIdx.map fun (q, j) => (j, q))
    | .named p fields _ =>
      let some (i, n, c) ← ctorOf p | throw s!"pattern: unknown constructor {"::".intercalate p}"
      let subs ← fields.mapM fun (f, q) => do
        let some (_, j) := c.fields.zipIdx.find? (·.1.1 = some f)
          | throw s!"pattern {c.name}: no field {f}"
        pure (j, q.getD (.path [f]))
      payload i n c subs
    | .tuple pats =>
      let .tuple ts := t | throw s!"a tuple pattern on {t.describe}"
      if pats.length != ts.length then throw "a tuple pattern of the wrong length"
      let mut cond := .boolLit true
      let mut lets := []
      let mut cx' := cx
      for (q, j) in pats.zipIdx do
        let (c1, l1, cx1) ← matchPat fuel cx' q (fld j ts.length v) (ts.getD j .any)
        cond := andAlso cond c1
        lets := lets ++ l1
        cx' := cx1
      return (cond, lets, cx')
    | .or _ => throw "an or-pattern outside a match"
    | .bitvec _ => throw "a bit vector"

/-- A binder `x in s` or `x: T`, or one with a pattern that always matches. -/
def bindOne : Nat → Cx → Binder → E Bound
  | 0, _, _ => fuelErr
  | fuel + 1, cx, .mk pat dom => do
    let (d, t, typed) ← match dom with
      | .in_ e => do
        let (d, dt) ← elabE fuel cx .any e
        match dt with
        | .set t => pure (d, t, false)
        | t => throw s!"a binder over {t.describe}"
      | .type t => do
        let t ← resolveTy fuel cx t
        match t with
        | .variant _ | .option _ | .tuple _ | .struct _ =>
          -- A variant, a tuple or a struct of finite types: its values, written out.
          pure (setOf (← tyVals fuel cx t), t, true)
        | t => pure (← tyDom t, t, true)
    match pat with
    | .path [x] => return { var := cx.name x, dom := d, ty := t, cx := cx.bind x t, typed }
    | .wild => return { var := "_", dom := d, ty := t, cx, typed }
    | pat =>
      let x := cx.name s!"__b{fuel}"
      let (cond, lets, cx') ← matchPat fuel cx pat (.var x) t
      if !isTrueLit cond then throw "a binder with a pattern that may not match"
      return { var := x, dom := d, ty := t, cx := cx', lets, typed }

/-- Arguments bound to a function's parameters: the bindings, and the parameters as locals. -/
def bindArgs : Nat → Cx → Cx → FnItem → List Arg → E (List (String × TExpr) × Cx)
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, cx, callee, f, args => do
    if args.length != f.params.length then throw s!"{f.name}: wrong number of arguments"
    let bound ← (f.params.zip args).mapM fun (.mk p pty, .mk _ a) => do
      let t ← resolveTy fuel callee pty
      let (e, _) ← elabE fuel cx t a
      pure (p, e, t)
    return (bound.map fun (p, e, _) => (callee.name p, e),
            bound.foldl (fun c (p, _, t) => c.bind p t) callee)

/-- The context of `f`'s body, called from `cx` on `self`, and `self`'s binding if it needs
one. -/
def calleeCx : Nat → Cx → Option String → FnItem → Option (TExpr × Ty) →
    E (List (String × TExpr) × Cx)
  | 0, _, _, _, _ => fuelErr
  | _ + 1, cx, owner, f, self => do
    if cx.stack.contains f.name then throw (recErr f.name)
    let base : Cx := { sig := cx.sig, fn := f.name, selfTy := owner, stack := f.name :: cx.stack,
                       recs := cx.recs }
    match f.selfParam, self with
    | false, _ => return ([], base)
    | true, some (.var x, t) => return ([], { base with self := some (.var x, t) })
    | true, some (e, t) =>
      return ([(base.name "self", e)], { base with self := some (.var (base.name "self"), t) })
    | true, none => throw s!"{f.name} needs a receiver"

/-- `f(args)` in an expression, inlined. -/
def inlineE : Nat → Cx → Option String → FnItem → Option (TExpr × Ty) → List Arg → E (TExpr × Ty)
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, cx, owner, f, self, args => do
    if f.kind == .action then throw s!"the action {f.name} called in an expression"
    let .mk stmts tail := f.body
    -- The context of a body that takes `self` and the parameters under their own names.
    let own : Cx := { sig := cx.sig, fn := f.name, selfTy := owner, stack := f.name :: cx.stack,
                      recs := cx.recs }
    let own : Cx := match f.selfParam, self with
      | true, some (_, t) => { own with self := some (.var (own.name "self"), t) }
      | _, _ => own
    -- The names the body takes `self` and its parameters under, and the arguments of this
    -- call as one tuple, evaluated where the call is.
    let packed : E (List String × TExpr) := do
      let (bound, _) ← bindArgs fuel cx own f args
      let binds ← match f.selfParam, self with
        | true, some (e, _) => pure ((own.name "self", e) :: bound)
        | true, none => throw s!"{f.name} needs a receiver"
        | false, _ => pure bound
      return (binds.map (·.1), tup (binds.map (·.2)))
    match cx.recs.lookup f.name with
    | some t => return (.call f.name (← packed).2, t)
    | none =>
    let once : E (TExpr × Ty) := do
      let (selfBind, callee) ← calleeCx fuel cx owner f self
      let (bound, callee') ← bindArgs fuel cx callee f args
      let ret ← resolveTy fuel callee f.ret
      let (body, t) ← elabBlockE fuel callee' ret stmts tail
      return (letsE (selfBind ++ bound) body, ret.pick t)
    match once with
    | .ok r => return r
    | .error e =>
      if e != recErr f.name then throw e
      -- A recursive function: `letRec` of its body, which takes one tuple and names its
      -- components as the parameters, around this call. The body is elaborated once; a call
      -- inside it is a `call`.
      let ret ← resolveTy fuel own f.ret
      let params ← f.params.mapM fun (.mk p pty) => do return (p, ← resolveTy fuel own pty)
      let own := params.foldl (fun c (p, t) => c.bind p t) own
      let (b, t) ← elabBlockE fuel { own with recs := (f.name, ret) :: cx.recs } ret stmts tail
      let (names, arg) ← packed
      let x := own.name "__args"
      let unpack := names.zipIdx.map fun (y, i) => (y, fld i names.length (.var x))
      return (.letRec f.name x (letsE unpack b) (.call f.name arg), ret.pick t)

def elabBlockE : Nat → Cx → Ty → List Stmt → Expr → E (TExpr × Ty)
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, cx, exp, stmts, tail => do
    match stmts with
    | [] => elabE fuel cx exp tail
    | .let_ (.path [x]) ty v :: rest =>
      let hint ← match ty with
        | some t => resolveTy fuel cx t
        | none => pure .any
      let (e, t) ← elabE fuel cx hint v
      let (b, bt) ← elabBlockE fuel (cx.bind x (hint.pick t)) exp rest tail
      return (.letIn (cx.name x) e b, bt)
    | .let_ pat ty v :: rest =>
      let hint ← match ty with
        | some t => resolveTy fuel cx t
        | none => pure .any
      let (e, t) ← elabE fuel cx hint v
      let tmp := cx.name s!"__l{fuel}"
      let (cond, lets, cx') ← matchPat fuel cx pat (.var tmp) (hint.pick t)
      if !isTrueLit cond then throw "a let with a pattern that may not match"
      let (b, bt) ← elabBlockE fuel cx' exp rest tail
      return (.letIn tmp e (letsE lets b), bt)
    | .require _ :: _ | .requireLet .. :: _ => throw "require in a function"

/-- `all` or `exists` over binders, outermost first. -/
def elabQuant : Nat → Cx → Bool → List Binder → Block → E TExpr
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, cx, isAll, binders, body => do
    match binders, body with
    | [], .mk stmts tail => return (← elabBlockE fuel cx .bool stmts tail).1
    | b :: bs, body =>
      let b ← bindOne fuel cx b
      let inner := letsE b.lets (← elabQuant fuel b.cx isAll bs body)
      return if isAll then .forallIn b.var b.dom inner else .existsIn b.var b.dom inner

/-- The union of `leaf` over binders. A binder over a type whose values can be written out is
unrolled, and its set, if it has one, is tested for each value; over any other set it is
`bigUnion` of a comprehension. -/
def elabUnion : Nat → Cx → List Binder → (Cx → E (TExpr × Ty)) → E (TExpr × Ty)
  | 0, _, _, _ => fuelErr
  | fuel + 1, cx, binders, leaf => do
    match binders with
    | [] => leaf cx
    | b :: bs =>
      let b ← bindOne fuel cx b
      let (inner, t) ← elabUnion fuel b.cx bs leaf
      -- A binder over a type ranges over its values; one over a set only over a type no
      -- value leaves (`Ty.closedValues`).
      match (if b.typed || b.ty.closedValues then tyDom b.ty else throw "") >>=
          closedElems "a comprehension's outer binder" with
      | .error _ =>
        -- A type that is not enumerable: the union of the inner sets, one per element.
        return (.bigUnion (.comp b.var b.dom (.boolLit true) (letsE b.lets inner)), t)
      | .ok elems =>
      let d := cx.name s!"__d{fuel}"
      let parts := elems.map fun c =>
        let part := .letIn b.var c (letsE b.lets inner)
        if b.typed then part else .ite (.mem c (.var d)) part .setEmpty
      let u := parts.foldr (fun p acc => .setUnion p acc) .setEmpty
      return (if b.typed then u else .letIn d b.dom u, t)

/-- A sequence comprehension, appended to `acc`. Each binder ranges over a sequence literal,
in order, or over a closed set (a range or a type), in the order of its values. -/
def elabSeqOf : Nat → Cx → Ty → Expr → List Binder → Option Expr → TExpr → E (TExpr × Ty)
  | 0, _, _, _, _, _, _ => fuelErr
  | fuel + 1, cx, hint, value, binders, filter, acc => do
    let a := cx.name s!"__q{fuel}"
    match binders with
    | [] =>
      let (v, t) ← elabE fuel cx hint value
      let pushed := Seq.push (.var a) v
      match filter with
      | some f =>
        return (.letIn a acc (.ite (← elabE fuel cx .bool f).1 pushed (.var a)), .seq (hint.pick t))
      | none => return (.letIn a acc pushed, .seq (hint.pick t))
    | .mk (.path [x]) dom :: bs =>
      let (elems, t) ← match dom with
        | .in_ (.seq es) => do
          let rs ← es.mapM (elabE fuel cx .any)
          pure (rs.map (·.1), rs.foldl (fun acc r => acc.pick r.2) .any)
        | dom => do
          let b ← bindOne fuel cx (.mk (.path [x]) dom)
          pure (← closedElems "a sequence comprehension" b.dom, b.ty)
      let cx' := cx.bind x t
      let mut acc := acc
      let mut ty := .seq hint
      for e in elems do
        let (r, rt) ← elabSeqOf fuel cx' hint value bs filter (.var a)
        acc := .letIn a acc (.letIn (cx.name x) e r)
        ty := rt
      return (acc, ty)
    | _ => throw "a sequence comprehension with a pattern"

/-- A match, arm by arm: the first arm whose pattern matches the value `v` of type `st`.
Patterns may be nested, literals or tuples (`matchPat`). spock's matches are exhaustive, so
the value after the last arm is never taken: it errs. -/
def elabArms : Nat → Cx → Ty → TExpr → Ty → List Arm → E (TExpr × Ty)
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, cx, exp, v, st, arms => do
    match arms with
    | [] => return (Seq.undef, exp)
    | .mk (.or alts) body :: rest =>
      elabArms fuel cx exp v st (alts.map (Arm.mk · body) ++ rest)
    | .mk pat body :: rest =>
      let (cond, lets, cx') ← matchPat fuel cx pat v st
      let (b, t) ← elabE fuel cx' exp body
      if isTrueLit cond then return (letsE lets b, t)
      let (r, rt) ← elabArms fuel cx (exp.pick t) v st rest
      return (.ite cond (letsE lets b) r, t.pick rt)

/-- A match on a variant: for each constructor, its first arm. A match with a nested, literal
or tuple pattern is read arm by arm (`elabArms`). -/
def elabMatch : Nat → Cx → Ty → Expr → List Arm → E (TExpr × Ty)
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, cx, exp, scrut, arms => do
    let (s, st) ← elabE fuel cx .any scrut
    let flat := elabCtorMatch fuel cx exp s st arms
    match flat with
    | .ok r => return r
    | .error _ =>
      let sv := cx.name s!"__ms{fuel}"
      let (b, t) ← elabArms fuel cx exp (.var sv) st arms
      return (.letIn sv s b, t)

/-- A match on the variant value `s` whose patterns are constructors with variables. -/
def elabCtorMatch : Nat → Cx → Ty → TExpr → Ty → List Arm → E (TExpr × Ty)
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, cx, exp, s, st, arms => do
    let ctors ← ctorsOf fuel cx st
    let pv := cx.name "__p"
    let branches ← ctors.mapM fun c => do
      let some (binds, body) := arms.findSome? fun (.mk pat body) =>
          (patBinds c pat).map (·, body)
        | throw s!"a match without an arm for {c.name}"
      let binds ← binds
      let fieldTy (i : Nat) : Ty := match c.fields[i]? with
        | some (_, t) => t
        | none => .any
      let cx' := binds.foldl (fun cx (i, v) => cx.bind v (fieldTy i)) cx
      let (b, t) ← elabE fuel cx' exp body
      let b := binds.foldr (fun (i, v) acc =>
        .letIn (cx.name v) (fld i c.fields.length (.var pv)) acc) b
      pure ((if binds.isEmpty then "_" else pv, b), t)
    let t := branches.foldl (fun acc (_, t) => acc.pick t) exp
    return (matchChain (cx.name "__m") s (branches.map (·.1)), t)

def elabE : Nat → Cx → Ty → Expr → E (TExpr × Ty)
  | 0, _, _, _ => fuelErr
  | fuel + 1, cx, exp, e => do
    match e with
    | .bool b => return (.boolLit b, .bool)
    | .int n => return (.intLit n, .int)
    | .selfValue => match cx.self with
      | some r => return r
      | none => throw "self outside a method"
    | .path [x] =>
      match cx.vars.lookup x with
      | some r => return r
      | none =>
      match cx.sig.consts.lookup x with
      | some v =>
        let declared ← match cx.sig.constDecl x with
          | some t => resolveTy fuel cx.top t
          | none => pure exp
        let (c, t) ← elabE fuel cx.top declared v
        return (c, declared.pick t)
      | none =>
      match cx.sig.atom x with
      | some (t, b, i, n) => return (.atomLit (b + i), .atoms t b n)
      | none =>
      if x = "None" then return (inject 0 2 (payloadOf []), exp.pick (.option .any)) else
      let expected : Option CtorRef := match exp with
        | .variant n => cx.sig.ctorIn n x
        | _ => none
      match expected.orElse fun _ => cx.sig.ctor x with
      | some c => return (inject c.index c.count (payloadOf []), .variant c.ty)
      | none => throw s!"unknown name {x}"
    | .path [t, x] =>
      match cx.sig.ctorOf t x with
      | some c => return (inject c.index c.count (payloadOf []), .variant c.ty)
      | none => throw s!"unknown name {t}::{x}"
    | .path [m, t, x] =>
      match cx.sig.ctorIn (Sig.qualified m t) x with
      | some c => return (inject c.index c.count (payloadOf []), .variant c.ty)
      | none => throw s!"unknown name {m}::{t}::{x}"
    | .tuple es =>
      let hints : List Ty := match exp with
        | .tuple ts => ts
        | _ => []
      let rs ← es.zipIdx.mapM fun (e, i) => elabE fuel cx (hints.getD i .any) e
      return (tup (rs.map (·.1)), .tuple (rs.map (·.2)))
    | .set es =>
      match es, exp with
      | [], .map k v => return (.mapEmpty, .map k v)
      | [], .set t => return (.setEmpty, .set t)
      | [], _ => return (.setEmpty, .set .any)
      | es, exp =>
        let hint : Ty := match exp with
          | .set t => t
          | _ => .any
        let rs ← es.mapM (elabE fuel cx hint)
        return (setOf (rs.map (·.1)), .set (rs.foldl (fun acc r => acc.pick r.2) hint))
    | .setOf value binders filter =>
      let some last := binders.getLast? | throw "a set comprehension without a binder"
      let hint : Ty := match exp with
        | .set t => t
        | _ => .any
      -- The binders before the last are unrolled; the last is the comprehension's.
      elabUnion fuel cx binders.dropLast fun cx => do
        let b ← bindOne fuel cx last
        let pred ← match filter with
          | some f => (·.1) <$> elabE fuel b.cx .bool f
          | none => pure (.boolLit true)
        let (v, t) ← elabE fuel b.cx hint value
        return (.comp b.var b.dom (letsE b.lets pred) (letsE b.lets v), .set t)
    | .map entries =>
      let (kh, vh) : Ty × Ty := match exp with
        | .map k v => (k, v)
        | _ => (.any, .any)
      let rs ← entries.mapM fun (k, v) => do
        let (k, kt) ← elabE fuel cx kh k
        let (v, vt) ← elabE fuel cx vh v
        pure (k, v, kt, vt)
      let ty : Ty := match rs with
        | (_, _, kt, vt) :: _ => .map (kh.pick kt) (vh.pick vt)
        | [] => .map kh vh
      return (rs.foldl (fun m (k, v, _, _) => .mapUpdate m k v) .mapEmpty, ty)
    | .mapOf (.path [k]) value [.mk (.path [x]) dom] =>
      if k != x then throw "a map comprehension whose key is not its binder" else
      let b ← bindOne fuel cx (.mk (.path [x]) dom)
      let vh : Ty := match exp with
        | .map _ v => v
        | _ => .any
      let (v, vt) ← elabE fuel b.cx vh value
      return (.mapOf b.var b.dom v, .map b.ty (vh.pick vt))
    | .mapOf (.tuple keys) value binders =>
      -- `{ (x, y) -> v for x in a, y in b }`: a map over the set of the tuples.
      let names := binders.filterMap fun
        | .mk (.path [x]) _ => some x
        | _ => none
      if names.length != binders.length || keys.length != names.length ||
          !(keys.zip names).all (fun (k, x) => match k with
            | .path [y] => y == x
            | _ => false) || names.length < 2 then
        throw "a map comprehension whose key is not its binders"
      let (dom, dt) ← elabE fuel cx .any (.setOf (.tuple keys) binders none)
      let .set (.tuple ts) := dt | throw "a map comprehension whose key is not its binders"
      let p := cx.name s!"__k{fuel}"
      let cx' := (names.zip ts).foldl (fun c (x, t) => c.bind x t) cx
      let vh : Ty := match exp with
        | .map _ v => v
        | _ => .any
      let (v, vt) ← elabE fuel cx' vh value
      let lets := names.zipIdx.map fun (x, i) => (cx.name x, fld i names.length (.var p))
      return (.mapOf p dom (letsE lets v), .map (.tuple ts) (vh.pick vt))
    | .mapOf .. => throw "a map comprehension whose key is not its binder"
    | .struct [m, n] fields none =>
      -- A struct of a used file, in that file's field order.
      match cx.sig.foreignStruct m n with
      | some decls =>
        let vs ← decls.mapM fun d => do
          match fields.lookup d.name with
          | some (some v) =>
            let items := (cx.sig.mods.lookup m).getD []
            return (← elabE fuel cx (← resolveTy fuel cx (qualify m items fuel d.ty)) v).1
          | some none => match cx.vars.lookup d.name with
            | some (e, _) => pure e
            | none => throw s!"no local {d.name} for the field"
          | none => throw s!"{m}::{n}: no value for the field {d.name}"
        return (tup vs, .modStruct m n)
      | none => throw s!"unknown struct {m}::{n}"
    | .struct p fields base =>
      let name ← match p with
        | ["Self"] => match cx.selfTy with
          | some s => pure s
          | none => throw "Self outside an impl"
        | [n] => pure n
        | p => throw s!"unknown struct {"::".intercalate p}"
      let given (decls : List FieldDecl) (n : Nat) (b : Option TExpr) : E (List TExpr) :=
        decls.zipIdx.mapM fun (d, i) => do
          match fields.lookup d.name with
          | some (some v) => return (← elabE fuel cx (← resolveTy fuel cx d.ty) v).1
          | some none => match cx.vars.lookup d.name with
            | some (e, _) => pure e
            | none => throw s!"no local {d.name} for the field"
          | none => match b with
            | some b => pure (fld i n b)
            | none => throw s!"{name}: no value for the field {d.name}"
      match cx.sig.structDecl name with
      | some (decls, _) =>
        match base with
        | none => return (tup (← given decls decls.length none), .struct name)
        | some b =>
          match ← elabE fuel cx (.struct name) b with
          | (.var x, _) => return (tup (← given decls decls.length (some (.var x))), .struct name)
          | (b, _) =>
            let tmp := cx.name "__base"
            return (.letIn tmp b (tup (← given decls decls.length (some (.var tmp)))), .struct name)
      | none =>
        match cx.sig.ctor name, base with
        | some ⟨ty, i, n, .named decls⟩, none =>
          return (inject i n (payloadOf (← given decls decls.length none)), .variant ty)
        | _, _ => throw s!"unknown struct {name}"
    | .call (.path ["Some"]) [.mk _ a] =>
      let hint : Ty := match exp with
        | .option t => t
        | _ => .any
      let (v, t) ← elabE fuel cx hint a
      return (inject 1 2 v, .option (hint.pick t))
    | .call (.path ["maps"]) [.mk _ d, .mk _ r] =>
      -- The set of the maps from `d` to `r`.
      let (d, dt) ← elabE fuel cx .any d
      let (r, rt) ← elabE fuel cx .any r
      match dt, rt with
      | .set k, .set v => return (.setMaps d r, .set (.map k v))
      | _, _ => throw "maps of something that is not two sets"
    | .call (.path ["enabled"]) [.mk _ a] =>
      -- Whether the action has a step: `elabA`'s action, read as a predicate.
      return (enabledOf (← plainOf "the action of enabled" (← elabA fuel cx { ty := .any } a)), .bool)
    | .call (.path p) args =>
      let ctor := match p with
        | [c] => cx.sig.ctor c
        | [t, c] => cx.sig.ctorOf t c
        | _ => none
      match ctor with
      | some ⟨ty, i, n, .positional ts⟩ =>
        if args.length != ts.length then throw s!"{"::".intercalate p}: wrong number of fields" else
        let rs ← (ts.zip args).mapM fun (t, .mk _ a) => do
          return (← elabE fuel cx (← resolveTy fuel cx t) a).1
        return (inject i n (payloadOf rs), .variant ty)
      | some _ => throw s!"{"::".intercalate p} is not a constructor with positional fields"
      | none =>
      match p with
      | [f] => match cx.sig.fn none f with
        | some fn => inlineE fuel cx none fn none args
        | none => throw s!"unsupported call {f}"
      | [t, f] =>
        let owner := if t = "Self" then cx.selfTy.getD t else (cx.sig.handlers.lookup t).getD t
        match cx.sig.fn (some owner) f with
        | some fn => inlineE fuel cx (some owner) fn none args
        | none => throw s!"unsupported call {t}::{f}"
      | p => throw s!"unsupported call {"::".intercalate p}"
    | .call .. => throw "a call of an expression"
    | .method recv m args =>
      let (r, rt) ← elabE fuel cx .any recv
      let arg (i : Nat) (hint : Ty) : E TExpr := match args[i]? with
        | some (.mk _ a) => (·.1) <$> elabE fuel cx hint a
        | none => throw s!"{m}: missing argument"
      let arity (n : Nat) : E Unit :=
        if args.length = n then pure () else throw s!"{m}: wrong number of arguments"
      -- A set bound once, for a sugar that mentions it several times.
      let once (s : TExpr) (k : TExpr → TExpr) : TExpr := match s with
        | .var x => k (.var x)
        | s => .letIn (cx.name "__s") s (k (.var (cx.name "__s")))
      match rt, m with
      | .struct s, _ =>
        if (cx.sig.opOf cx.selfTy s).isSome then throw (readsHandler cx.fn s m) else
        match cx.sig.fn (some s) m with
        | some f => inlineE fuel cx (some s) f (some (r, rt)) args
        | none => throw s!"{s} has no method {m}"
      | .modStruct mod s, _ =>
        -- A function of a used file's struct, elaborated as that file's: with the types and
        -- constants this file gives it. Its result must mean the same in both files.
        let fsig ← cx.sig.ofMod mod
        match fsig.fn (some s) m with
        | some f =>
          if !args.isEmpty then throw s!"{mod}::{s}::{m}: a method of a used file with arguments"
          let (v, t) ← inlineE fuel { sig := fsig, fn := cx.fn } (some s) f (some (r, .struct s)) []
          match t with
          | .bool | .int => return (v, t)
          | t => throw s!"{mod}::{s}::{m} returns {t.describe}"
        | none => throw s!"{mod}::{s} has no method {m}"
      | .map k v, "update" => arity 2; return (.mapUpdate r (← arg 0 k) (← arg 1 v), rt)
      | .map _ _, "keys" => arity 0; match rt with
        | .map k _ => return (.mapDom r, .set k)
        | _ => throw "keys"
      | .map k _, "contains_key" => arity 1; return (.mem (← arg 0 k) (.mapDom r), .bool)
      | .map _ _, "is_empty" => arity 0; return (.eq r .mapEmpty, .bool)
      | .set _, "is_empty" => arity 0; return (.eq r .setEmpty, .bool)
      | .set t, "contains" => arity 1; return (.mem (← arg 0 t) r, .bool)
      | .set _, "len" => arity 0; return (.setCard r, .int)
      | .map _ _, "len" => arity 0; return (.setCard (.mapDom r), .int)
      | .set _, "subsets" => arity 0; return (.powerset r, .set rt)
      | .map k _, "remove" =>
        arity 1
        let (x, m) := (cx.name "__x", cx.name "__m")
        return (.letIn m r (.mapOf x (.setDiff (.mapDom (.var m)) (setOf [← arg 0 k]))
          (.mapIdx (.var m) (.var x))), rt)
      | .set t, "min" =>
        arity 0
        let (x, y) := (cx.name "__x", cx.name "__y")
        return (once r fun s => .choose x s (.forallIn y s (.le (.var x) (.var y))), t)
      | .set t, "max" =>
        arity 0
        let (x, y) := (cx.name "__x", cx.name "__y")
        return (once r fun s => .choose x s (.forallIn y s (.le (.var y) (.var x))), t)
      | .set (.set t), "flatten" => arity 0; return (.bigUnion r, .set t)
      | .seq _, "len" => arity 0; return (Seq.len r, .int)
      | .seq _, "is_empty" => arity 0; return (Seq.isEmpty r, .bool)
      | .seq t, "head" => arity 0; return (Seq.head r, t)
      | .seq _, "tail" => arity 0; return (Seq.tail r, rt)
      | .seq t, "push" => arity 1; return (Seq.push r (← arg 0 t), rt)
      | .seq t, "elements" =>
        arity 0; return (Seq.elems (cx.name "__a") (cx.name "__i") r, .set t)
      | .seq t, "update" =>
        arity 2
        -- The sequence with element `i` replaced; an error unless `0 ≤ i < len`, as the
        -- slices are.
        let (q, i) := (cx.name "__q", cx.name "__i")
        return (.letIn q r (.letIn i (← arg 0 .int) (Seq.concat
          (Seq.slice (.var q) (.intLit 0) (.var i))
          (Seq.concat (Seq.lit [← arg 1 t])
            (Seq.slice (.var q) (.add (.var i) (.intLit 1)) (Seq.len (.var q)))))), rt)
      | .seq _, "slice" =>
        arity 2
        return (Seq.slice r (← arg 0 .int) (← arg 1 .int), rt)
      | t, m => throw s!"unsupported method {m} on {t.describe}"
    | .field base f =>
      let (b, bt) ← elabE fuel cx .any base
      match bt with
      | .struct s =>
        if (cx.sig.opOf cx.selfTy s).isSome then throw (readsHandler cx.fn s f) else
        match cx.sig.structDecl s with
        | some (decls, derived) =>
          match decls.zipIdx.find? (·.1.name = f) with
          | some (d, i) => return (fld i decls.length b, ← resolveTy fuel cx d.ty)
          | none => match derived.find? (·.name = f) with
            | some d => inlineE fuel cx (some s) d (some (b, bt)) []
            | none => throw s!"{s} has no field {f}"
        | none => throw s!"unknown struct {s}"
      | .modStruct m s => match cx.sig.foreignStruct m s with
        | some decls =>
          match decls.zipIdx.find? (·.1.name = f) with
          | some (d, i) =>
            let items := (cx.sig.mods.lookup m).getD []
            return (fld i decls.length b, ← resolveTy fuel cx (qualify m items fuel d.ty))
          | none => throw s!"{m}::{s} has no field {f}"
        | none => throw s!"unknown struct {m}::{s}"
      | t => throw s!"the field {f} of {t.describe}"
    | .component base i =>
      let (b, bt) ← elabE fuel cx .any base
      match bt with
      | .tuple ts => return (fld i ts.length b, ts.getD i .any)
      | t => throw s!"a component of {t.describe}"
    | .index base k =>
      let (b, bt) ← elabE fuel cx .any base
      match bt with
      | .map kt vt => return (.mapIdx b (← elabE fuel cx kt k).1, vt)
      | .seq t => return (Seq.idx b (← elabE fuel cx .int k).1, t)
      | t => throw s!"an index into {t.describe}"
    | .unary .not a => return (.not (← elabE fuel cx .bool a).1, .bool)
    | .unary .neg (.int n) => return (.intLit (-n), .int)
    | .unary .neg a => return (.sub (.intLit 0) (← elabE fuel cx .int a).1, .int)
    | .binary op l r =>
      let both (hint : Ty) : E (TExpr × TExpr × Ty) := do
        if needsHint l then
          let (b, tb) ← elabE fuel cx hint r
          let (a, ta) ← elabE fuel cx tb l
          pure (a, b, ta.pick tb)
        else
          let (a, ta) ← elabE fuel cx hint l
          let (b, tb) ← elabE fuel cx ta r
          pure (a, b, ta.pick tb)
      match op with
      | .and => let (a, b, _) ← both .bool; return (.and a b, .bool)
      | .or => let (a, b, _) ← both .bool; return (.or a b, .bool)
      | .implies => let (a, b, _) ← both .bool; return (.imp a b, .bool)
      | .eq => let (a, b, _) ← both .any; return (.eq a b, .bool)
      | .ne => let (a, b, _) ← both .any; return (.not (.eq a b), .bool)
      | .lt => let (a, b, _) ← both .int; return (.lt a b, .bool)
      | .le =>
        let (a, b, t) ← both .int
        match t with
        | .set _ =>
          -- Subset.
          let (x, s) := (cx.name "__x", cx.name "__s")
          return (.letIn s b (.forallIn x a (.mem (.var x) (.var s))), .bool)
        | _ => return (.le a b, .bool)
      | .gt => let (a, b, _) ← both .int; return (.lt b a, .bool)
      | .ge => let (a, b, _) ← both .int; return (.le b a, .bool)
      | .add => let (a, b, _) ← both .int; return (.add a b, .int)
      | .mul => let (a, b, _) ← both .int; return (.mul a b, .int)
      | .div => let (a, b, _) ← both .int; return (.div a b, .int)
      | .rem => let (a, b, _) ← both .int; return (.mod a b, .int)
      | .sub =>
        let (a, b, t) ← both exp
        match t with
        | .set _ => return (.setDiff a b, t)
        | .int | .range .. => return (.sub a b, .int)
        | t => throw s!"- on {t.describe}"
      | .union =>
        let (a, b, t) ← both exp
        match t with
        | .set _ => return (.setUnion a b, t)
        | t => throw s!"| on {t.describe}"
      | .intersect =>
        let (a, b, t) ← both exp
        match t with
        | .set _ => return (.setInter a b, t)
        | t => throw s!"& on {t.describe}"
      | .in_ =>
        let (b, tb) ← elabE fuel cx .any r
        match tb with
        | .set t => return (.mem (← elabE fuel cx t l).1 b, .bool)
        | .map k _ => return (.mem (← elabE fuel cx k l).1 (.mapDom b), .bool)
        | t => throw s!"in on {t.describe}"
      | .concat =>
        let (a, b, t) ← both exp
        match t with
        | .seq _ => return (Seq.concat a b, t)
        | t => throw s!"++ on {t.describe}"
      | .xor | .shl | .shr => throw "a bit-vector operator"
    | .range lo hi inclusive =>
      let (l, _) ← elabE fuel cx .int lo
      let (h, _) ← elabE fuel cx .int hi
      return (if inclusive then .rangeSet l h else rangeExcl l h, .set .int)
    | .if_ c (.mk stmts tail) (some otherwise) =>
      let (c, _) ← elabE fuel cx .bool c
      let (a, ta) ← elabBlockE fuel cx exp stmts tail
      let (b, tb) ← elabE fuel cx (exp.pick ta) otherwise
      return (.ite c a b, ta.pick tb)
    | .if_ _ _ none => throw "an if without an else"
    | .match_ scrut arms => elabMatch fuel cx exp scrut arms
    | .block (.mk stmts tail) => elabBlockE fuel cx exp stmts tail
    | .quant .all binders body => return (← elabQuant fuel cx true binders body, .bool)
    | .quant .exists_ binders body => return (← elabQuant fuel cx false binders body, .bool)
    | .quant .choose [b] (.mk stmts tail) =>
      let b ← bindOne fuel cx b
      let (p, _) ← elabBlockE fuel b.cx .bool stmts tail
      return (.choose b.var b.dom (letsE b.lets p), b.ty)
    | .quant .choose _ _ => throw "choose with several binders"
    | .quant .sum [b] (.mk stmts tail) =>
      -- A sum over a closed set, written out as spock's engine adds: from 0, one summand at a
      -- time in the order of the set's values (`closedElems` gives them in that order), so
      -- that each partial sum is checked where the engine checks it.
      let b ← bindOne fuel cx b
      let elems ← closedElems "sum" b.dom
      let (v, _) ← elabBlockE fuel b.cx .int stmts tail
      return (elems.foldl (fun acc c => .add acc (.letIn b.var c (letsE b.lets v))) (.intLit 0), .int)
    | .quant .sum _ _ => throw "sum with several binders"
    | .seq es =>
      let hint : Ty := match exp with
        | .seq t => t
        | _ => .any
      let rs ← es.mapM (elabE fuel cx hint)
      return (Seq.lit (rs.map (·.1)), .seq (rs.foldl (fun acc r => acc.pick r.2) hint))
    | .seqOf value binders filter =>
      let hint : Ty := match exp with
        | .seq t => t
        | _ => .any
      elabSeqOf fuel cx hint value binders filter (Seq.lit [])
    | .bitvec _ => throw "a bit vector"
    | .hole => throw "a hole"
    | .path p => throw s!"unknown name {"::".intercalate p}"
    | .any .. => throw "any in an expression"
    | .random .. => throw "random"
    | .within .. => throw "within"
    | .closure .. => throw "a closure"

/-- A call of an action of `owner`, inlined: each of its steps goes on with `k`. -/
def inlineA : Nat → Cx → String → FnItem → Option (TExpr × Ty) → List Arg → (TExpr → FAct) →
    E FAct
  | 0, _, _, _, _, _, _ => fuelErr
  | fuel + 1, cx, owner, f, self, args, k => do
    let (selfBind, callee) ← calleeCx fuel cx (some owner) f self
    let (bound, callee') ← bindArgs fuel cx callee f args
    let .mk stmts tail := f.body
    let body ← elabBlockA fuel callee' { ty := ← resolveTy fuel callee f.ret, k } stmts tail
    return letsF (selfBind ++ bound) body

/-- `let pat = a(args); rest` where `a` is an action (of an effect's handler, say): for each
step of `a`, its value bound to `pat` and then the rest of the block. `none` if the value is
not a call of an action. A function of the same name as one being inlined is refused
(`calleeCx`), so the names of `a` do not hide the block's. -/
def elabLetCall : Nat → Cx → Out → Pattern → Expr → List Stmt → Expr → E (Option FAct)
  | 0, _, _, _, _, _, _ => fuelErr
  | fuel + 1, cx, st, pat, v, rest, tail => do
    let called : Option (String × FnItem × Option (TExpr × Ty) × List Arg) ← match v with
      | .method recv m args => do
        match elabE fuel cx .any recv with
        | .ok (r, .struct s) => pure ((cx.sig.fn (some s) m).map fun f => (s, f, some (r, .struct s), args))
        | _ => pure none
      | .call (.path [t, f]) args =>
        let owner := if t = "Self" then cx.selfTy.getD t else (cx.sig.handlers.lookup t).getD t
        pure ((cx.sig.fn (some owner) f).map fun fn => (owner, fn, none, args))
      | _ => pure none
    match called with
    | some (owner, f, self, args) =>
      if f.kind != .action then return none
      let ret ← resolveTy fuel { sig := cx.sig, fn := f.name, selfTy := some owner } f.ret
      let tmp := cx.name s!"__l{fuel}"
      let (cond, lets, cx') ← matchPat fuel cx pat (.var tmp) ret
      if !isTrueLit cond then throw "a let with a pattern that may not match"
      let after ← elabBlockA fuel cx' st rest tail
      match cx.sig.opOf cx.selfTy owner with
      | some iface =>
        -- An operation: its arguments, its result bound, and `preE` where the source has
        -- the handle. The receiver is not evaluated: the handler's state is not a value.
        let callee : Cx := { sig := cx.sig, fn := f.name, selfTy := some owner }
        let (bound, _) ← bindArgs fuel cx callee f args
        let res := cx.name s!"__r{fuel}"
        let value ← match ret with
          | .struct _ => pure preE
          | .tuple (_ :: _ :: _) => pure (.pair preE (.var res))
          | _ => throw s!"the operation {f.name} returns neither its handler nor a pair with it"
        return some (.op (opName iface f.name) (tup (bound.map (·.2))) res
          (.letAct tmp value (letsF lets after)))
      | none =>
      return some (← inlineA fuel cx owner f self args fun v => .letAct tmp v (letsF lets after))
    | none => return none

/-- `any binders { arms }` or `any binders { block }`. -/
def elabAny : Nat → Cx → Out → List Binder → AnyBody → E FAct
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, cx, st, binders, body => do
    match binders, body with
    | [], .arms arms => return .any (← arms.mapM (elabA fuel cx st))
    | [], .block (.mk stmts tail) => elabBlockA fuel cx st stmts tail
    | .mk (.path [x]) (.in_ (.call (.path ["maps"]) args)) :: bs, body =>
      -- `any x in maps(D, R)` is `let x = one_of(maps(D, R))`.
      elabBlockA fuel cx st
        [.let_ (.path [x]) none (.call (.path ["one_of"]) [.mk none (.call (.path ["maps"]) args)])]
        (.any bs body)
    | b :: bs, body =>
      let b ← bindOne fuel cx b
      return .oneOf b.var b.dom (letsF b.lets (← elabAny fuel b.cx st bs body))

def elabBlockA : Nat → Cx → Out → List Stmt → Expr → E FAct
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, cx, st, stmts, tail => do
    match stmts with
    | [] => elabA fuel cx st tail
    | .let_ (.path [x]) _ (.call (.path ["one_of"]) [.mk _ (.call (.path ["maps"]) [.mk _ d, .mk _ r])])
        :: rest =>
      -- One choice from `r` for each element of the closed set `d`, then the map.
      let (d, dt) ← elabE fuel cx .any d
      let (r, rt) ← elabE fuel cx .any r
      let (kt, vt) : Ty × Ty := match dt, rt with
        | .set k, .set v => (k, v)
        | _, _ => (.any, .any)
      -- Keys that depend on the state: a choice from the set of the maps.
      let .ok keys := closedElems "maps" d
        | return .oneOf (cx.name x) (.setMaps d r)
            (← elabBlockA fuel (cx.bind x (.map kt vt)) st rest tail)
      let pick (i : Nat) : String := cx.name s!"{x}#{i}"
      let m := keys.zipIdx.foldl (fun m (k, i) => .mapUpdate m k (.var (pick i))) .mapEmpty
      let body ← elabBlockA fuel (cx.bind x (.map kt vt)) st rest tail
      return keys.zipIdx.foldr (fun (_, i) acc => .oneOf (pick i) r acc) (.letAct (cx.name x) m body)
    | .let_ (.path [x]) _ (.call (.path ["one_of"]) [.mk _ s]) :: rest =>
      let (s, t) ← elabE fuel cx .any s
      match t with
      | .set t => return .oneOf (cx.name x) s (← elabBlockA fuel (cx.bind x t) st rest tail)
      | t => throw s!"one_of over {t.describe}"
    | .let_ pat ty v :: rest =>
      if let some a ← elabLetCall fuel cx st pat v rest tail then return a
      let hint ← match ty with
        | some t => resolveTy fuel cx t
        | none => pure .any
      let (e, t) ← elabE fuel cx hint v
      if let .path [x] := pat then
        return .letAct (cx.name x) e (← elabBlockA fuel (cx.bind x (hint.pick t)) st rest tail)
      let tmp := cx.name s!"__l{fuel}"
      let (cond, lets, cx') ← matchPat fuel cx pat (.var tmp) (hint.pick t)
      if !isTrueLit cond then throw "a let with a pattern that may not match"
      return .letAct tmp e (letsF lets (← elabBlockA fuel cx' st rest tail))
    | .require c :: rest =>
      return .req (← elabE fuel cx .bool c).1 (← elabBlockA fuel cx st rest tail)
    | .requireLet pat v :: rest =>
      -- The step is disabled where the pattern does not match.
      let (e, t) ← elabE fuel cx .any v
      let tmp := cx.name s!"__l{fuel}"
      let (cond, lets, cx') ← matchPat fuel cx pat (.var tmp) t
      return .letAct tmp e (.req cond (letsF lets (← elabBlockA fuel cx' st rest tail)))

/-- An expression where a step is expected: a choice, a block, a call of an action of
`self`, a conditional, or the next state. -/
def elabA : Nat → Cx → Out → Expr → E FAct
  | 0, _, _, _ => fuelErr
  | fuel + 1, cx, st, e => do
    let ret : E FAct := do return st.k (← elabE fuel cx st.ty e).1
    match e with
    | .any binders body => elabAny fuel cx st binders body
    | .block (.mk stmts tail) => elabBlockA fuel cx st stmts tail
    | .if_ c (.mk stmts tail) (some otherwise) =>
      let (c, _) ← elabE fuel cx .bool c
      return .any [.req c (← elabBlockA fuel cx st stmts tail),
                   .req (.not c) (← elabA fuel cx st otherwise)]
    | .method recv m args =>
      -- An action of `self`, or of a closure's parameter that stands for the state.
      let state : Option (TExpr × Ty) := match recv with
        | .selfValue => cx.self
        | .path [x] => cx.vars.lookup x
        | _ => none
      match state with
      | some (s, .struct owner) => match cx.sig.fn (some owner) m with
        | some f =>
          if f.kind == .action then inlineA fuel cx owner f (some (s, .struct owner)) args st.k
          else ret
        | none => ret
      | _ => ret
    | .match_ scrut arms =>
      -- One guarded branch per constructor: its first arm, as a step.
      let (s, sty) ← elabE fuel cx .any scrut
      let ctors ← ctorsOf fuel cx sty
      let (sv, pv, tmp) := (cx.name "__s", cx.name "__p", cx.name "__m")
      let branches ← ctors.zipIdx.mapM fun (c, i) => do
        let some (binds, body) := arms.findSome? fun (.mk pat body) =>
            (patBinds c pat).map (·, body)
          | throw s!"a match without an arm for {c.name}"
        let binds ← binds
        let fieldTy (i : Nat) : Ty := match c.fields[i]? with
          | some (_, t) => t
          | none => .any
        let cx' := binds.foldl (fun cx (i, v) => cx.bind v (fieldTy i)) cx
        let b ← elabA fuel cx' st body
        let b := binds.foldr (fun (j, v) acc =>
          .letAct (cx.name v) (fld j c.fields.length (.var pv)) acc) b
        let b := if binds.isEmpty then b else
          .letAct pv (payloadAt tmp pv ctors.length i (.var sv)) b
        pure (.req (isCtor tmp ctors.length i (.var sv)) b)
      return .letAct sv s (.any branches)
    | .random .. => throw "random"
    | _ => ret

end

/-- A fairness setting: a list of `weakly_fair(a)` and `strongly_fair(a)`, where `a` is an
action of the state or a closure over the state, each possibly under `all x: D { .. }` (one
condition per element of the closed domain `D`), or a function that returns such a list. -/
def elabFair : Nat → Cx → Ty → Expr → E (List (Bool × FAct))
  | 0, _, _, _ => fuelErr
  | fuel + 1, cx, st, e => do
    match e with
    | .seq es => return (← es.mapM (elabFair fuel cx st)).flatten
    | .block (.mk [] tail) => elabFair fuel cx st tail
    | .call (.path [kind]) [.mk none a] =>
      let strong ← match kind with
        | "weakly_fair" => pure false
        | "strongly_fair" => pure true
        | k => throw s!"fairness: {k}"
      let self : TExpr × Ty := (.var "self", st)
      match a, st with
      | .path [owner, f], _ => match cx.sig.fn (some owner) f with
        | some fn =>
          if fn.kind != .action || !fn.selfParam || !fn.params.isEmpty then
            throw s!"fairness: {f} is not an action of the state without parameters"
          return [⟨strong, ← inlineA fuel cx owner fn (some (.var "self", .struct owner)) [] .ret⟩]
        | none => throw s!"fairness: no action {owner}::{f}"
      | .closure [.mk x _] body, _ =>
        return [⟨strong, ← elabA fuel { cx with vars := (x, self) :: cx.vars } { ty := st } body⟩]
      | _, _ => throw "fairness: not an action or a closure over the state"
    | .quant .all [] (.mk [] body) => elabFair fuel cx st body
    | .quant .all (b :: bs) body =>
      let b ← bindOne fuel cx b
      let elems ← closedElems "fairness" b.dom
      let inner ← elabFair fuel b.cx st (.quant .all bs body)
      return (elems.map fun v => inner.map fun c =>
        (c.1, .letAct b.var v (letsF b.lets c.2))).flatten
    | .path [owner, f] => match cx.sig.fn (some owner) f with
      | some fn =>
        if fn.selfParam || !fn.params.isEmpty then throw s!"fairness: {f} takes parameters"
        let .mk stmts tail := fn.body
        if !stmts.isEmpty then throw s!"fairness: {f} has statements"
        elabFair fuel { cx with fn := fn.name, selfTy := some owner } st tail
      | none => throw s!"fairness: no function {owner}::{f}"
    | _ => throw "fairness: not a list of fairness conditions"

/-- The ranges a value of type `t` must lie in, as a predicate of `v`; `none` if there are
none. spock reports a state outside its declared types (RFD0001). -/
def tyOk (cx : Cx) : Nat → Ty → TExpr → E (Option TExpr)
  | 0, _, _ => fuelErr
  | fuel + 1, t, v => do
    let x := s!"type_ok.{fuel}"
    let fields (ts : List Ty) : E (Option TExpr) := do
      let ps ← ts.zipIdx.mapM fun (t, i) => tyOk cx fuel t (fld i ts.length v)
      match ps.filterMap id with
      | [] => pure none
      | ps => pure (some (ands ps))
    match t with
    | .any | .bool | .int | .atoms .. | .modStruct .. => return none
    | .range lo hi => return some (.mem v (.rangeSet lo hi))
    | .set t => return (← tyOk cx fuel t (.var x)).map (.forallIn x v ·)
    | .map k w =>
      match (← [tyOk cx fuel k (.var x), tyOk cx fuel w (.mapIdx v (.var x))].mapM id).filterMap id with
      | [] => return none
      | ps => return some (.forallIn x (.mapDom v) (ands ps))
    | .option t => return (← tyOk cx fuel t (.var x)).map (.matchSum v "_" (.boolLit true) x ·)
    | .tuple ts => fields ts
    | .struct s => match cx.sig.structDecl s with
      | some (decls, _) => fields (← decls.mapM fun d => resolveTy fuel cx d.ty)
      | none => throw s!"unknown struct {s}"
    | .seq t =>
      return (← tyOk cx fuel t (.var x)).map
        (.forallIn x (Seq.elems s!"type_ok.s{fuel}" s!"type_ok.i{fuel}" v) ·)
    | .variant n =>
      -- Per constructor, the ranges of its payload's fields.
      let ctors ← ctorsOf fuel cx (.variant n)
      let pv := s!"type_ok.p{fuel}"
      let ps ← ctors.mapM fun c => do
        let fs ← c.fields.zipIdx.mapM fun ((_, t), j) =>
          tyOk cx fuel t (fld j c.fields.length (.var pv))
        pure (fs.filterMap id)
      if ps.all (·.isEmpty) then return none
      return some (matchChain s!"type_ok.m{fuel}" v (ps.map fun fs =>
        if fs.isEmpty then ("_", .boolLit true) else (pv, ands fs)))

/-- The model's entries, after its base's and with a `spec` entry replaced by the spec's. -/
def entriesOf (items : List Item) : Nat → String → E (List ModelEntry)
  | 0, _ => fuelErr
  | fuel + 1, name => do
    let some (base, entries) := items.findSome? fun
        | .model n b es => if n = name then some (b, es) else none
        | _ => none
      | throw s!"no model {name}"
    let inherited ← match base with
      | some b => entriesOf items fuel b
      | none => pure []
    let own ← entries.mapM fun
      | .spec [s] => match items.findSome? fun
          | .spec n es => if n = s then some es else none
          | _ => none with
        | some es => pure es
        | none => throw s!"no spec {s}"
      | .spec p => throw s!"the spec {"::".intercalate p} of another file"
      | e => pure [e]
    return inherited ++ own.flatten

/-- The name of the invariant made from the declared types; not an identifier, so no function
of the file has it. -/
def typesName : String := "(declared types)"

/-- What `elab` made of a model. -/
structure Elabd where
  model : Model
  /-- The state struct's name. -/
  state : String
  sig : Sig
  /-- The model's invariants by name, `typesName` first if the state's type has ranges. -/
  invNames : List String
  /-- The model's properties of the form `eventually(always(State::p))`, as `(name, p)`, when
  its fairness is exactly `[weakly_fair(next)]`: what `Stab` states. -/
  stabs : List (String × TExpr)
  /-- The model's temporal properties, by name (`Pipeline/Props.lean`), and why each of the
  others is not modelled. -/
  props : List (String × Temp) := []
  propErrs : List (String × String) := []
  /-- Settings the model has that no verdict speaks about. -/
  ignored : List String
  /-- The model's properties of the form `leads_to(State::p, State::q)`, as `(name, p, q)`,
  when its fairness is modelled: what `LeadsToFC` (`Pipeline/Constrained.lean`) states, under
  that fairness and the model's constraints. -/
  leads : List (String × TExpr × TExpr) := []
  /-- The conjuncts of the model's `inductive` invariant (F0017), which only `spock prove`
  reads: the declared types first, as in `invs`. `none` where one does not elaborate. -/
  inductiveInv : Option (List TExpr) := none
  /-- The names of the model's `constraints`, `step_constraints` and `step_properties`, in
  the order of `Model`'s lists, and of its `terminal`. -/
  constraintNames : List String := []
  stepConstraintNames : List String := []
  stepPropNames : List String := []
  terminalName : Option String := none

/-- Settings `elab` drops: liveness, refinement, symmetry (which does not change what is
reachable up to renaming), the expected outcome, and what only `spock prove` reads: the
inductive invariant and the rankings (F0017), which do not change the model's meaning. -/
def ignoredKeys : List String :=
  ["properties", "fairness", "symmetry", "expect", "inductive", "rankings"]

def modelKeys : List String :=
  ["init", "next", "invariants", "assumptions", "deadlock", "constraints", "step_constraints",
   "step_properties", "terminal"]

def defaultFuel : Nat := 400

/-- `Owner::f`, a function of the state's `impl`. -/
def implFn (sig : Sig) (what : String) : Expr → E (String × FnItem)
  | .path [owner, f] => match sig.fn (some owner) f with
    | some fn => pure (owner, fn)
    | none => throw s!"{what}: no function {owner}::{f}"
  | _ => throw s!"{what}: not a path Owner::f"

def refsOf (what : String) : Option Expr → E (List Expr)
  | none => pure []
  | some (.seq es) => pure es
  | some _ => throw s!"{what}: not a list"

/-- A function of the state, `Owner::f` with `fn f(self) -> ty`, over `self`. -/
def elabStateFn (sig : Sig) (fuel : Nat) (ty : Ty) (ref : Expr) : E TExpr := do
  let (owner, f) ← implFn sig "predicate" ref
  if !f.selfParam || !f.params.isEmpty then throw s!"{f.name}: not a function of the state"
  let cx : Cx := { sig, fn := f.name, selfTy := some owner,
                   self := some (.var "self", .struct owner), stack := [f.name] }
  let .mk stmts tail := f.body
  return (← elabBlockE fuel cx ty stmts tail).1

/-- A predicate of the state, `Owner::f` with `fn f(self) -> Bool`, over `self`. -/
def elabPred (sig : Sig) (fuel : Nat) (ref : Expr) : E TExpr := elabStateFn sig fuel .bool ref

/-- A predicate of a step, `Owner::f` with `fn f(self, next: State) -> Bool`, over `self` and
`next` (`Model.env2`). Its parameter may have any name. -/
def elabStepPred (sig : Sig) (fuel : Nat) (ref : Expr) : E TExpr := do
  let (owner, f) ← implFn sig "predicate" ref
  let [.mk x _] := f.params | throw s!"{f.name}: not a predicate of a step"
  if !f.selfParam then throw s!"{f.name}: not a predicate of a step"
  let st : Ty := .struct owner
  let cx : Cx := { sig, fn := f.name, selfTy := some owner, self := some (.var "self", st),
                   vars := [(x, .var "next", st)], stack := [f.name] }
  let .mk stmts tail := f.body
  return (← elabBlockE fuel cx .bool stmts tail).1

/-- A temporal property's formula (`spock_ir::Temporal`): `always`, `eventually`, `leads_to`,
`!`, `&&`, `||` and `==>` of formulas; `all` and `exists` over binders; and closures over the
state `st`, `|s| p` a predicate of a state and `|s, next| p` of a step, over `self` (and
`next`) and the binders, and `Owner::f`, a function of either kind. Past, branching and probabilistic operators are refused. -/
def elabTemp : Nat → Cx → String → Expr → E Temp
  | 0, _, _, _ => fuelErr
  | fuel + 1, cx, st, e => do
    let sub := elabTemp fuel cx st
    let isState : TypeExpr → Bool
      | .path [n] [] => n == st || n == "Self"
      | _ => false
    match e with
    | .call (.path ["always"]) [.mk none a] => return .always (← sub a)
    | .call (.path ["eventually"]) [.mk none a] => return .eventually (← sub a)
    | .call (.path ["leads_to"]) [.mk none a, .mk none b] => return .leadsTo (← sub a) (← sub b)
    | .call (.path [f]) _ => throw s!"the temporal operator {f}"
    | .unary .not a => return .not (← sub a)
    | .binary .and a b => return .and (← sub a) (← sub b)
    | .binary .or a b => return .or (← sub a) (← sub b)
    | .binary .implies a b => return .imp (← sub a) (← sub b)
    | .block (.mk [] a) => sub a
    -- `Owner::f`: a predicate of the state (`fn f(self) -> Bool`) or of a step
    -- (`fn f(self, next: State) -> Bool`)
    | .path [owner, f] =>
      let some fn := cx.sig.fn (some owner) f | throw s!"no function {owner}::{f}"
      match fn.params with
      | [] => return .state (← elabPred cx.sig fuel e)
      | [_] => return .step (← elabStepPred cx.sig fuel e)
      | _ => throw s!"{f}: a predicate with parameters"
    | .quant q binders (.mk [] tail) =>
      let isAll ← match q with
        | .all => pure true
        | .exists_ => pure false
        | _ => throw "a temporal formula under choose or sum"
      match binders with
      | [] => sub tail
      | b :: bs =>
        let b ← bindOne fuel cx b
        if !b.lets.isEmpty then throw "a temporal binder with a pattern"
        let inner ← elabTemp fuel b.cx st (.quant q bs (.mk [] tail))
        return if isAll then .all b.var b.dom inner else .any b.var b.dom inner
    | .closure [.mk x tx] body =>
      if !isState tx then throw "a closure of a temporal formula not over the state"
      let cx' := { cx with self := none, vars := (x, .var "self", .struct st) :: cx.vars }
      return .state (← elabE fuel cx' .bool body).1
    | .closure [.mk x tx, .mk y ty] body =>
      if !isState tx || !isState ty then
        throw "a closure of a temporal formula not over the state"
      let cx' := { cx with self := none
                           vars := (y, .var "next", .struct st) :: (x, .var "self", .struct st) ::
                             cx.vars }
      return .step (← elabE fuel cx' .bool body).1
    | _ => throw "a temporal formula of another form"

/-- Property `ref` of a model, `Owner::f` with `fn f() -> Temporal`: its name and formula. -/
def elabProp (sig : Sig) (fuel : Nat) (st : String) (ref : Expr) : E (String × Temp) := do
  let (owner, f) ← implFn sig "properties" ref
  if f.selfParam || !f.params.isEmpty then throw s!"{f.name}: a property with parameters"
  let .mk stmts tail := f.body
  if !stmts.isEmpty then throw s!"{f.name}: a property with statements"
  let cx : Cx := { sig, fn := f.name, selfTy := some owner, stack := [f.name] }
  return (f.name, ← elabTemp fuel cx st tail)

/-- The files a file may name: those it uses under another name, then every file of `deps`
(by module name), which holds the files that the used files use. -/
def modsOf (items : List Item) (deps : List (String × File)) : List (String × List Item) :=
  (items.filterMap fun
    | .use m (some alias) _ => (m.getLast?.bind fun k => deps.lookup k).map fun (f : File) =>
      (alias, f.items)
    | _ => none) ++ deps.map fun (m, f) => (m, f.items)

/-- What both readings of a model share: its actions as `FAct`s (without an operation unless
`sig.fx`), and its predicates over `self`. -/
structure Parts where
  sig : Sig
  state : String
  init : FAct
  next : FAct
  assumes : List TExpr
  invs : List TExpr
  invNames : List String
  deadlock : Bool
  stabs : List (String × TExpr)
  /-- The model's temporal properties, by name, and why each of the others is not modelled. -/
  props : List (String × Temp) := []
  propErrs : List (String × String) := []
  /-- The fairness conditions, or `none` where they are not modelled. -/
  fair : Option (List (Bool × FAct))
  ignored : List String
  leads : List (String × TExpr × TExpr) := []
  /-- The model's `inductive` list (F0017), or `none` where one of its predicates does not
  elaborate. -/
  inductiveInv : Option (List TExpr) := none
  /-- A model without `init` and `next`: it has no states, and no declared types to check. -/
  stateless : Bool := false
  /-- Constraints, step properties and the terminal predicate (M10), and their names. -/
  constraints : List TExpr := []
  stepConstraints : List TExpr := []
  stepProps : List TExpr := []
  terminal : Option TExpr := none
  constraintNames : List String := []
  stepConstraintNames : List String := []
  stepPropNames : List String := []
  terminalName : Option String := none

/-- The parts of a model, from a file's items and a model's (or a spec's) entries. -/
def elabParts (items : List Item) (entries : List ModelEntry) (deps : List (String × File))
    (fuel : Nat) (fx : Bool) (bases : List (List String × Nat) := []) : E Parts := do
  let setting (k : String) : Option Expr := entries.reverse.findSome? fun
    | .set key v => if key = k then some v else none
    | _ => none
  for e in entries do
    match e with
    | .set key _ =>
      unless modelKeys.contains key || ignoredKeys.contains key do
        throw s!"the model setting {key}"
    | _ => pure ()
  let sig := Sig.ofEntries items (modsOf items deps) entries bases fx
  -- assumptions: closed predicates
  let assumes ← (← refsOf "assumptions" (setting "assumptions")).mapM fun ref => do
    let f ← match ref with
      | .path [f] => match sig.fn none f with
        | some fn => pure fn
        | none => throw s!"assumptions: no function {f}"
      | r => (·.2) <$> implFn sig "assumptions" r
    if f.selfParam || !f.params.isEmpty then throw s!"the assumption {f.name} takes parameters"
    let .mk stmts tail := f.body
    return (← elabBlockE fuel { sig, fn := f.name, stack := [f.name] } .bool stmts tail).1
  let deadlock ← match setting "deadlock" with
    | none => pure true
    | some (.bool b) => pure b
    | some _ => throw "deadlock: not a Boolean"
  -- A model without `init` and `next` has no states: spock checks its assumptions only, and
  -- refuses a setting that would check nothing. Its verdict is `Assumed`, not `Safe`.
  if (setting "init").isNone && (setting "next").isNone &&
      entries.all (fun
        | .set key _ => key == "assumptions" || key == "deadlock" || key == "expect"
        | .refines _ => false
        | _ => true) then
    return { sig, state := "", init := .any [], next := .any [], assumes, invs := []
             invNames := [], deadlock, stabs := [], fair := some [], stateless := true
             ignored := if (setting "expect").isSome then ["expect"] else [] }
  -- init
  let some initRef := setting "init" | throw "the model has no init"
  let (state, initFn) ← implFn sig "init" initRef
  if initFn.selfParam || !initFn.params.isEmpty then throw "init takes parameters"
  let st : Ty := .struct state
  let .mk stmts tail := initFn.body
  let initCx : Cx := { sig, fn := initFn.name, selfTy := some state, stack := [initFn.name] }
  let init ← elabBlockA fuel initCx { ty := st } stmts tail
  -- next
  let some nextRef := setting "next" | throw "the model has no next"
  let (owner, nextFn) ← implFn sig "next" nextRef
  if owner != state then throw "next is not an action of the state"
  if !nextFn.selfParam || !nextFn.params.isEmpty then throw "next takes parameters"
  let .mk stmts tail := nextFn.body
  let nextCx : Cx :=
    { initCx with fn := nextFn.name, self := some (.var "self", st), stack := [nextFn.name] }
  let next ← elabBlockA fuel nextCx { ty := st } stmts tail
  -- invariants
  let invRefs ← refsOf "invariants" (setting "invariants")
  let invs ← invRefs.mapM (elabPred sig fuel)
  let invNames ← invRefs.mapM fun r => do return (← implFn sig "invariants" r).2.name
  -- the inductive invariant (F0017): read, not part of the model's meaning
  let inductiveInv := (do (← refsOf "inductive" (setting "inductive")).mapM (elabPred sig fuel)
    : E (List TExpr)).toOption
  -- liveness: `eventually(always(p))` under weak fairness of `next`
  let wfNext := match setting "fairness", nextRef with
    | some (.seq [.call (.path ["weakly_fair"]) [.mk none (.path a)]]), .path b => a == b
    | _, _ => false
  let propRefs ← refsOf "properties" (setting "properties")
  let stabs := if !wfNext then [] else propRefs.filterMap fun ref =>
    match implFn sig "properties" ref with
    | .ok (_, f) => match f.body with
      | .mk [] (.call (.path ["eventually"]) [.mk none (.call (.path ["always"]) [.mk none p])]) =>
        match elabPred sig fuel p with
        | .ok φ => some (f.name, φ)
        | .error _ => none
      | _ => none
    | .error _ => none
  -- temporal properties (`Pipeline/Props.lean`), each on its own: one that is not modelled
  -- leaves the others
  let (props, propErrs) := propRefs.foldl (fun (ok, errs) ref =>
    let name := match ref with
      | .path p => p.getLastD "?"
      | _ => "?"
    match elabProp sig fuel state ref with
    | .ok p => (ok ++ [p], errs)
    | .error e => (ok, errs ++ [(name, e)])) (([] : List (String × Temp)), ([] : List (String × String)))
  -- constraints, step properties and the terminal predicate (`Pipeline/Constrained.lean`)
  let constraints ← (← refsOf "constraints" (setting "constraints")).mapM (elabPred sig fuel)
  let stepConstraints ←
    (← refsOf "step_constraints" (setting "step_constraints")).mapM (elabStepPred sig fuel)
  let stepProps ←
    (← refsOf "step_properties" (setting "step_properties")).mapM (elabStepPred sig fuel)
  let terminal ← (setting "terminal").mapM (elabPred sig fuel)
  let names (key : String) : E (List String) := do
    (← refsOf key (setting key)).mapM fun r => (·.2.name) <$> implFn sig key r
  let plain := constraints.isEmpty && stepConstraints.isEmpty && stepProps.isEmpty &&
    terminal.isNone
  -- `Stab` is about the model without constraints: none is stated of a model that has them.
  let stabs := if plain then stabs else []
  -- fairness: per action, weak or strong; dropped (and listed in `ignored`) where not modelled
  let fair : Option (List (Bool × FAct)) := match setting "fairness" with
    | none => some []
    | some e => (elabFair fuel { nextCx with fn := "fair", stack := [] } st e).toOption
  -- liveness: `leads_to(p, q)` of two predicates of the state, under the model's fairness
  let leads := if fair.isNone then [] else propRefs.filterMap fun ref =>
    match implFn sig "properties" ref with
    | .ok (_, f) => match f.body with
      | .mk [] (.call (.path ["leads_to"]) [.mk none p, .mk none q]) =>
        match elabPred sig fuel p, elabPred sig fuel q with
        | .ok φ, .ok ψ => some (f.name, φ, ψ)
        | _, _ => none
      | _ => none
    | .error _ => none
  let ignored := (entries.filterMap fun
    | .set key _ =>
      if key == "fairness" then (if fair.isSome then none else some key)
      else if key == "properties" then (if propErrs.isEmpty && fair.isSome then none else some key)
      else if ignoredKeys.contains key then some key
      else none
    | .refines _ => some "refines"
    | _ => none).eraseDups
  return { sig, state, init, next, assumes, invs, invNames, deadlock, stabs, fair, ignored, leads
           props, propErrs
           inductiveInv, constraints, stepConstraints, stepProps, terminal
           constraintNames := ← names "constraints"
           stepConstraintNames := ← names "step_constraints"
           stepPropNames := ← names "step_properties"
           terminalName := ← (setting "terminal").mapM fun r =>
             (·.2.name) <$> implFn sig "terminal" r }

/-- A model from a file's items and a model's (or a spec's) entries: a handler's actions are
inlined where they are called. -/
def elabEntries (items : List Item) (entries : List ModelEntry) (deps : List (String × File) := [])
    (fuel : Nat := defaultFuel) (bases : List (List String × Nat) := []) : E Elabd := do
  let c ← elabParts items entries deps fuel false bases
  let typeOk ← if c.stateless then pure none else
    tyOk { sig := c.sig, fn := "type_ok" } fuel (.struct c.state) (.var "self")
  let fairness ← (c.fair.getD []).mapM fun (strong, a) => do
    return (⟨strong, ← plainOf "a fairness action" a⟩ : Fair)
  return {
    model := { assumes := c.assumes, init := ← plainOf "init" c.init
               next := ← plainOf "next" c.next, deadlock := c.deadlock
               invs := typeOk.toList ++ c.invs, fairness, cfg := elabCfg
               constraints := c.constraints, stepConstraints := c.stepConstraints
               stepProps := c.stepProps, terminal := c.terminal }
    state := c.state, sig := c.sig, stabs := c.stabs, ignored := c.ignored, leads := c.leads
    props := c.props, propErrs := c.propErrs
    inductiveInv := c.inductiveInv.map fun (l : List TExpr) => typeOk.toList ++ l
    constraintNames := c.constraintNames, stepConstraintNames := c.stepConstraintNames
    stepPropNames := c.stepPropNames, terminalName := c.terminalName
    invNames := (typeOk.map fun _ => typesName).toList ++ c.invNames }

/-- The name of the invariant made from the declared types of the handler's state. -/
def handlerTypesName : String := "(declared types of the handler)"

/-- What `elabFx` made of a model. -/
structure FxElabd where
  model : FxModel
  /-- The state struct's name, its carrier field's index, and its number of fields. -/
  state : String
  carrier : Nat
  fields : Nat
  sig : Sig
  /-- The names of `model.invs`, then of `model.hinvs`. -/
  invNames : List String
  /-- The names of `model.props`, and why each of the other properties is not modelled. -/
  propNames : List String := []
  propErrs : List (String × String) := []
  ignored : List String

/-- The carrier: the one field of the state whose type is a bound interface. A field of type
`Map<K, I>` (one handler per key) is not in the effect form. -/
def carrierOf (sig : Sig) (state : String) : E (Nat × String × List FieldDecl) := do
  let some (decls, _) := sig.structDecl state | throw s!"unknown struct {state}"
  let isIface : TypeExpr → Option String
    | .path [n] [] => if (sig.handlers.lookup n).isSome then some n else none
    | _ => none
  for d in decls do
    match d.ty with
    | .path ["Map"] [_, v] =>
      if (isIface v).isSome then throw s!"the field {d.name} holds a handler per key"
    | _ => pure ()
  match decls.zipIdx.filterMap fun (d, i) => (isIface d.ty).map (i, ·) with
  | [(i, iface)] => return (i, iface, decls)
  | [] => throw "the state has no field of a bound interface"
  | _ => throw "the state has two fields of an interface"

/-- The handler's action for one operation, over `hV` and `aV`: its parameters are the
components of `aV`, and each of its steps returns the pair of the handler's next state and
the operation's result (`preE` for an operation that returns its handler alone). -/
def elabOp (sig : Sig) (fuel : Nat) (owner : String) (f : FnItem) : E TAction := do
  let cx : Cx := { sig, fn := f.name, selfTy := some owner, stack := [f.name],
                   self := if f.selfParam then some (.var hV, .struct owner) else none }
  let n := f.params.length
  let tys ← f.params.mapM fun (.mk _ t) => resolveTy fuel cx t
  let lets := f.params.zipIdx.map fun (.mk p _, j) => (cx.name p, fld j n (.var aV))
  let cx' := (f.params.zip tys).foldl (fun c (.mk p _, t) => c.bind p t) cx
  let ret ← resolveTy fuel cx f.ret
  let k : TExpr → FAct ← match ret with
    | .struct _ => pure fun v => .ret (.pair v preE)
    | .tuple (_ :: _ :: _) => pure .ret
    | _ => throw s!"the operation {f.name} returns neither its handler nor a pair with it"
  let .mk stmts tail := f.body
  plainOf s!"the handler's action {f.name}"
    (letsF lets (← elabBlockA fuel cx' { ty := ret, k } stmts tail))

/-- **The effect form of a model**: the workload with its operations (`FxModel.init`,
`next`, `fairness`), the model's handler (`FxModel.ops`: per operation of each bound
interface, the action of the struct it is bound to), the invariants and the temporal
properties over the workload's state, and the declared types of the handler's state. In the workload's state the carrier
field holds `preE`; so does every local the source binds to a handle. -/
def elabFxEntries (items : List Item) (entries : List ModelEntry) (deps : List (String × File) := [])
    (fuel : Nat := defaultFuel) : E FxElabd := do
  let c ← elabParts items entries deps fuel true
  if c.stateless then throw "a model without states has no effect form"
  if !(c.constraints.isEmpty && c.stepConstraints.isEmpty && c.stepProps.isEmpty &&
      c.terminal.isNone) then
    throw "the effect form of a model with constraints, step properties or a terminal predicate"
  let (carrier, ifaceName, decls) ← carrierOf c.sig c.state
  let n := decls.length
  let tyCx : Cx := { sig := c.sig, fn := "type_ok" }
  let tys ← decls.mapM fun d => resolveTy fuel tyCx d.ty
  let dataOk := (← tys.zipIdx.mapM fun (t, i) =>
    if i == carrier then pure none else tyOk tyCx fuel t (fld i n (.var "self"))).filterMap id
  let handlerOk ← match tys[carrier]? with
    | some t => tyOk tyCx fuel t (.var hV)
    | none => pure none
  -- a model that inherits a binding and rebinds the interface has both: the last one counts
  let bound := c.sig.handlers.foldl (fun acc (b : String × String) =>
    if acc.any (·.1 == b.1) then acc else acc ++ [b]) []
  let ops ← (bound.mapM fun (iface, owner) => do
    let some opDecls := items.findSome? fun
        | .interface m ops => if m = iface then some ops else none
        | _ => none
      | throw s!"no interface {iface}"
    opDecls.mapM fun o => do
      let some f := c.sig.fn (some owner) o.name | throw s!"{owner} has no action {o.name}"
      return (opName iface o.name, ← elabOp c.sig fuel owner f))
  -- the source uses its handle linearly, so the ambient reading is its own (`Handles`)
  let some carrierDecl := decls[carrier]? | throw "the carrier field"
  let opDecls := (items.findSome? fun
      | .interface m ops => if m = ifaceName then some ops else none
      | _ => none).getD []
  let hcx : Handles.Cx := {
    state := c.state, carrier := carrierDecl.name, iface := ifaceName
    ops := (opDecls.filter (·.selfParam)).map (·.name)
    handlerNames := bound.map (·.1) ++ bound.map (·.2)
    acts := (items.filterMap fun
      | .impl t fs => if t = c.state then some fs else none
      | .struct t _ ds => if t = c.state then some ds else none
      | _ => none).flatten }
  let sets := entries.filterMap fun
    | .set k v => some (k, v)
    | _ => none
  let initActs := (sets.lookup "init").map (Handles.settingActs hcx fuel) |>.getD []
  let others := (sets.filter (·.1 != "init")).flatMap fun (_, v) => Handles.settingActs hcx fuel v
  Handles.check hcx initActs.head? (initActs.drop 1 ++ others) (sets.map (·.2)) fuel
  let some fairness := c.fair | throw "the model's fairness is not modelled"
  let typeOk := if dataOk.isEmpty then [] else [ands dataOk]
  return {
    model := { ops := ops.flatten, assumes := c.assumes, init := c.init, next := c.next
               invs := typeOk ++ c.invs, hinvs := handlerOk.toList
               deadlock := c.deadlock, fairness, props := c.props.map (·.2), cfg := elabCfg }
    state := c.state, carrier, fields := n, sig := c.sig, ignored := c.ignored
    propNames := c.props.map (·.1), propErrs := c.propErrs
    invNames := typeOk.map (fun _ => typesName) ++ c.invNames ++
      handlerOk.toList.map fun _ => handlerTypesName }

def elabFull (file : File) (name : String) (fuel : Nat := defaultFuel)
    (deps : List (String × File) := []) : E Elabd := do
  elabEntries file.items (← entriesOf file.items fuel name) deps fuel

/-- **The meaning of the safety part of model `name` of a `.spock` file.** -/
def elabModel (file : File) (name : String) (fuel : Nat := defaultFuel) : E Model :=
  (·.model) <$> elabFull file name fuel

/-- What `elabRefine` made of one refinement of a model. -/
structure Refined where
  /-- The model, with its fairness. -/
  model : Model
  /-- The spec it refines, with its fairness, as a model of the used file. -/
  spec : Model
  /-- The mapping, over `self`: a state of `spec` in the used file's layout. -/
  map : TExpr
  /-- The model's declared symmetry, when `elabRefine` reads it: the atom blocks it permutes,
  each with its number of atoms. -/
  sym : List (Nat × Nat) := []

/-- The atoms of the types that a model's `symmetry` setting names, in its order. -/
def symmetryOf (entries : List ModelEntry) : E (List (List String)) := do
  let atoms := entries.reverse.filterMap fun
    | .atoms t as => some (t, as)
    | _ => none
  let refs ← refsOf "symmetry" (entries.reverse.findSome? fun
    | .set key v => if key = "symmetry" then some v else none
    | _ => none)
  refs.mapM fun
    | .path [t] => match atoms.lookup t with
      | some as => pure as
      | none => throw s!"symmetry: {t} is not a type of atoms"
    | _ => throw "symmetry: not a type's name"

/-- The atom blocks of a model's `symmetry`: type `i` of the setting gets the atoms from
`(i + 1) * blockSize` on. Gives each type's atoms with their base, for `elabEntries`, and each
block with its number of atoms. With `blockSize = 0` the setting is not read. -/
def symBlocks (entries : List ModelEntry) (blockSize : Nat) :
    E (List (List String × Nat) × List (Nat × Nat)) := do
  let blocks ← if blockSize = 0 then pure [] else symmetryOf entries
  return (blocks.zipIdx.map fun (as, i) => (as, (i + 1) * blockSize),
          blocks.zipIdx.map fun (as, i) => (i + 1, as.length))

/-- **The meaning of refinement `k` of model `name`**: `refines = [.., m::spec via State::f, ..]`.
`deps` are the files the model's file uses, by module name. A fairness setting that `elab`
does not model, on either side, is an error here, not ignored.

The model may have constraints, step properties or a terminal predicate; the spec may not.
`ElabRefines` and the checkers of `Surface/Verify.lean` are about a `Model.plain` model and
say so; `ElabRefinesC` is refinement of the constrained system (`ConstrainedRefines`).

With `blockSize > 0` it reads the model's `symmetry`: type `i` of the setting gets the atoms
from `(i + 1) * blockSize` on, in the model and in the spec, so that a renaming of one type's
atoms is a permutation of one block, and `Refined.sym` lists the blocks. The reachable states
are the same up to that numbering. With `blockSize = 0` the setting is not read. -/
def elabRefine (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0)
    (fuel : Nat := defaultFuel) (blockSize : Nat := 0) : E Refined := do
  let entries ← entriesOf file.items fuel name
  let (bases, sym) ← symBlocks entries blockSize
  let c ← elabEntries file.items entries deps fuel bases
  if c.ignored.contains "fairness" then throw "the model's fairness is not modelled"
  let refs := (entries.reverse.findSome? fun
    | .refines rs => some rs
    | _ => none).getD []
  let some r := refs[k]? | throw s!"{name} has no refinement {k}"
  let [m, specName] := r.spec | throw s!"the spec {"::".intercalate r.spec} is not m::spec"
  let some used := deps.lookup m | throw s!"the file {m} is not given"
  let some specEntries := used.items.findSome? fun
      | .spec n es => if n = specName then some es else none
      | _ => none
    | throw s!"{m} has no spec {specName}"
  let a ← elabEntries used.items ((← givenEntries c.sig m) ++ specEntries) deps fuel bases
  if a.ignored.contains "fairness" then throw "the spec's fairness is not modelled"
  if !a.model.plain then throw "refinement to a spec with constraints or step properties"
  let (owner, f) ← implFn c.sig "refines" (.path r.map)
  if !f.selfParam || !f.params.isEmpty then throw s!"{f.name}: not a function of the state"
  let cx : Cx := { sig := c.sig, fn := f.name, selfTy := some owner,
                   self := some (.var "self", .struct owner), stack := [f.name] }
  let .mk stmts tail := f.body
  return { model := c.model, spec := a.model, map := (← elabBlockE fuel cx .any stmts tail).1
           sym }

def elabFxFull (file : File) (name : String) (fuel : Nat := defaultFuel)
    (deps : List (String × File) := []) : E FxElabd := do
  elabFxEntries file.items (← entriesOf file.items fuel name) deps fuel

/-- **The meaning of model `name` of a `.spock` file as a model with effects.** -/
def elabFx (file : File) (name : String) (fuel : Nat := defaultFuel) : E FxModel :=
  (·.model) <$> elabFxFull file name fuel

/-- What `elabRefineFx` made of one refinement of a model with effects. -/
structure FxRefined where
  model : FxModel
  spec : Model
  /-- The mapping, over the workload's state. The verdict is about `fxMap map`. -/
  map : TExpr
  /-- The carrier field's index and the state's number of fields. -/
  carrier : Nat
  fields : Nat

/-- **Refinement `k` of model `name`, in the effect form.** The spec is elaborated as by
`elabRefine`; the mapping is a function of the workload's state. -/
def elabRefineFx (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0)
    (fuel : Nat := defaultFuel) : E FxRefined := do
  let entries ← entriesOf file.items fuel name
  let c ← elabFxEntries file.items entries deps fuel
  let refs := (entries.reverse.findSome? fun
    | .refines rs => some rs
    | _ => none).getD []
  let some r := refs[k]? | throw s!"{name} has no refinement {k}"
  let [m, specName] := r.spec | throw s!"the spec {"::".intercalate r.spec} is not m::spec"
  let some used := deps.lookup m | throw s!"the file {m} is not given"
  let some specEntries := used.items.findSome? fun
      | .spec n es => if n = specName then some es else none
      | _ => none
    | throw s!"{m} has no spec {specName}"
  let a ← elabEntries used.items ((← givenEntries c.sig m) ++ specEntries) deps fuel
  if a.ignored.contains "fairness" then throw "the spec's fairness is not modelled"
  if !a.model.plain then throw "refinement to a spec with constraints or step properties"
  let (owner, f) ← implFn c.sig "refines" (.path r.map)
  if !f.selfParam || !f.params.isEmpty then throw s!"{f.name}: not a function of the state"
  let cx : Cx := { sig := c.sig, fn := f.name, selfTy := some owner,
                   self := some (.var "self", .struct owner), stack := [f.name] }
  let .mk stmts tail := f.body
  return { model := c.model, spec := a.model, map := (← elabBlockE fuel cx .any stmts tail).1
           carrier := c.carrier, fields := c.fields }

/-- The models a file declares. -/
def modelNames (file : File) : List String :=
  file.items.filterMap fun
    | .model n _ _ => some n
    | _ => none

end Pipeline.Surface
