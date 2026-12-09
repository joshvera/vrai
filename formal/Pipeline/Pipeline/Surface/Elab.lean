import Pipeline.Layout
import Pipeline.Surface.Ast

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
* **Atoms** of a type are `atomLit 0, 1, ..` in the model's order; `lo..hi` is a `rangeSet`.
* **Calls** are inlined. A parameter `p` of `f` is bound by `letIn` (`letAct` in an action)
  under the name `f.p`, and a local `x` of `f` is `f.x`, so a caller's names are never
  captured; a recursive function is rejected.
* **Constants** are inlined where they are used.
* **Declared types**: the ranges in the state's type become the first invariant.
* **`let x = one_of(maps(D, R))`** is one `oneOf` over `R` per element of `D`, which must be
  closed; **`s.len()`** is a sum over the values of an enumerable element type.

What `elab` does not model it rejects with a message, except the settings in
`Elabd.ignored` (liveness, refinement, symmetry, `expect`), which the verdict `Safe` does
not speak about. Every function recurses on `fuel`, so the kernel can run `elab`.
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
  | atoms (name : String) (count : Nat)
  | set (elem : Ty)
  | map (key val : Ty)
  | seq (elem : Ty)
  | tuple (elems : List Ty)
  | struct (name : String)
  | variant (name : String)
  | option (elem : Ty)

/-- A type that says nothing yet: an empty literal's, or `None`'s. -/
def Ty.vague : Ty → Bool
  | .any | .set .any | .map .any .any | .option .any => true
  | _ => false

def Ty.pick (a b : Ty) : Ty := if a.vague then b else a

def Ty.describe : Ty → String
  | .any => "an unknown type" | .bool => "Bool" | .int => "Int" | .range .. => "a range"
  | .atoms n _ => n | .set _ => "a Set" | .map .. => "a Map" | .seq _ => "a Seq"
  | .tuple _ => "a tuple" | .struct n => n | .variant n => n | .option _ => "an Option"

/-- The file, and what the model gives: its atoms and constants. -/
structure Sig where
  items : List Item
  atoms : List (String × List String) := []
  consts : List (String × Expr) := []
  /-- The items of the files this one uses, by the name it uses them under. -/
  mods : List (String × List Item) := []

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

/-- An atom's type, index and its type's size. -/
def atom (s : Sig) (a : String) : Option (String × Nat × Nat) :=
  s.atoms.findSome? fun (t, as) =>
    (as.zipIdx.find? (·.1 = a)).map fun (_, i) => (t, i, as.length)

/-- A struct of a used file: its fields, in order. -/
def foreignStruct (s : Sig) (m n : String) : Option (List FieldDecl) :=
  (s.mods.lookup m).bind fun items => ({ items : Sig }).structDecl n |>.map (·.1)

end Sig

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

/-- A value as a literal. -/
def quote : TypedTLA.Val → Option TExpr
  | .bool b => some (.boolLit b)
  | .int n => some (.intLit n)
  | .atom a => some (.atomLit a)
  | _ => none

/-- The elements of a closed set expression, as literals. -/
def closedElems (what : String) (e : TExpr) : E (List TExpr) :=
  match TypedTLA.eval (fun _ => none) e with
  | .ok (.set vs) => match vs.mapM quote with
    | some es => pure es
    | none => throw s!"{what}: elements that are not literals"
  | _ => throw s!"{what}: not a closed set"

/-- The values of a type a binder ranges over. -/
def tyDom : Ty → E TExpr
  | .bool => pure (setOf [.boolLit false, .boolLit true])
  | .range lo hi => pure (.rangeSet lo hi)
  | .atoms _ n => pure (setOf ((List.range n).map .atomLit))
  | t => throw s!"a binder over the type {t.describe}"

/-- The number of elements of the set `s`, all of them among `elems`. -/
def cardOf (elems : List TExpr) (s : TExpr) : TExpr :=
  elems.foldr (fun e acc => .add (.ite (.mem e s) (.intLit 1) (.intLit 0)) acc) (.intLit 0)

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

mutual

def resolveTy : Nat → Cx → TypeExpr → E Ty
  | 0, _, _ => fuelErr
  | fuel + 1, cx, t => do
    match t with
    | .tuple ts => return .tuple (← ts.mapM (resolveTy fuel cx))
    | .range lo hi inclusive =>
      let (l, _) ← elabE fuel cx.top .int lo
      let (h, _) ← elabE fuel cx.top .int hi
      return .range l (if inclusive then h else decr h)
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
      match cx.sig.atoms.lookup n with
      | some as => return .atoms n as.length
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
        | _ => return .any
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

/-- A binder `x in s` or `x: T`: its variable, its domain, and the context with it bound. -/
def bindOne : Nat → Cx → Binder → E (String × TExpr × Cx)
  | 0, _, _ => fuelErr
  | fuel + 1, cx, .mk pat dom => do
    let (d, t) ← match dom with
      | .in_ e => do
        let (d, dt) ← elabE fuel cx .any e
        match dt with
        | .set t => pure (d, t)
        | t => throw s!"a binder over {t.describe}"
      | .type t => do
        let t ← resolveTy fuel cx t
        match t with
        | .variant _ =>
          -- A variant whose constructors carry nothing: its constructors.
          let ctors ← ctorsOf fuel cx t
          if ctors.any (!·.fields.isEmpty) then throw s!"a binder over the type {t.describe}"
          pure (setOf ((List.range ctors.length).map fun i =>
            inject i ctors.length (payloadOf [])), t)
        | t => pure (← tyDom t, t)
    match pat with
    | .path [x] => return (cx.name x, d, cx.bind x t)
    | .wild => return ("_", d, cx)
    | _ => throw "a binder with a pattern"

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
    if cx.stack.contains f.name then throw s!"{f.name} is recursive"
    let base : Cx := { sig := cx.sig, fn := f.name, selfTy := owner, stack := f.name :: cx.stack }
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
    let (selfBind, callee) ← calleeCx fuel cx owner f self
    let (bound, callee') ← bindArgs fuel cx callee f args
    let ret ← resolveTy fuel callee f.ret
    let .mk stmts tail := f.body
    let (body, t) ← elabBlockE fuel callee' ret stmts tail
    return ((selfBind ++ bound).foldr (fun (x, e) acc => .letIn x e acc) body, ret.pick t)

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
    | .let_ .. :: _ => throw "a let with a pattern"
    | .require _ :: _ | .requireLet .. :: _ => throw "require in a function"

/-- `all` or `exists` over binders, outermost first. -/
def elabQuant : Nat → Cx → Bool → List Binder → Block → E TExpr
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, cx, isAll, binders, body => do
    match binders, body with
    | [], .mk stmts tail => return (← elabBlockE fuel cx .bool stmts tail).1
    | b :: bs, body =>
      let (x, d, cx') ← bindOne fuel cx b
      let inner ← elabQuant fuel cx' isAll bs body
      return if isAll then .forallIn x d inner else .existsIn x d inner

/-- A match on a variant: for each constructor, its first arm. -/
def elabMatch : Nat → Cx → Ty → Expr → List Arm → E (TExpr × Ty)
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, cx, exp, scrut, arms => do
    let (s, st) ← elabE fuel cx .any scrut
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
      | some (t, i, n) => return (.atomLit i, .atoms t n)
      | none =>
      if x = "None" then return (inject 0 2 (payloadOf []), exp.pick (.option .any)) else
      let expected : Option CtorRef := match exp with
        | .variant n => cx.sig.ctorIn n x
        | _ => none
      match expected.orElse fun _ => cx.sig.ctor x with
      | some c => return (inject c.index c.count (payloadOf []), .variant c.ty)
      | none => throw s!"unknown name {x}"
    | .path [t, x] =>
      match cx.sig.ctorIn t x with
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
    | .setOf value [b] filter =>
      let (x, d, cx') ← bindOne fuel cx b
      let pred ← match filter with
        | some f => (·.1) <$> elabE fuel cx' .bool f
        | none => pure (.boolLit true)
      let hint : Ty := match exp with
        | .set t => t
        | _ => .any
      let (v, t) ← elabE fuel cx' hint value
      return (.comp x d pred v, .set t)
    | .setOf .. => throw "a set comprehension with several binders"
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
      let (x', d, cx') ← bindOne fuel cx (.mk (.path [x]) dom)
      let vh : Ty := match exp with
        | .map _ v => v
        | _ => .any
      let (v, vt) ← elabE fuel cx' vh value
      let kt : Ty := match cx'.vars.lookup x with
        | some (_, t) => t
        | none => .any
      return (.mapOf x' d v, .map kt (vh.pick vt))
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
        return (tup vs, .any)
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
    | .call (.path p) args =>
      let ctor := match p with
        | [c] => cx.sig.ctor c
        | [t, c] => cx.sig.ctorIn t c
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
        let owner := if t = "Self" then cx.selfTy.getD t else t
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
      | .struct s, _ => match cx.sig.fn (some s) m with
        | some f => inlineE fuel cx (some s) f (some (r, rt)) args
        | none => throw s!"{s} has no method {m}"
      | .map k v, "update" => arity 2; return (.mapUpdate r (← arg 0 k) (← arg 1 v), rt)
      | .map _ _, "keys" => arity 0; match rt with
        | .map k _ => return (.mapDom r, .set k)
        | _ => throw "keys"
      | .map k _, "contains_key" => arity 1; return (.mem (← arg 0 k) (.mapDom r), .bool)
      | .map _ _, "is_empty" => arity 0; return (.eq r .mapEmpty, .bool)
      | .set _, "is_empty" => arity 0; return (.eq r .setEmpty, .bool)
      | .set t, "contains" => arity 1; return (.mem (← arg 0 t) r, .bool)
      | .set t, "len" =>
        arity 0
        let elems ← closedElems "len" (← tyDom t)
        return (once r (cardOf elems), .int)
      | .map k _, "len" =>
        arity 0
        let elems ← closedElems "len" (← tyDom k)
        return (once (.mapDom r) (cardOf elems), .int)
      | .set t, "min" =>
        arity 0
        let (x, y) := (cx.name "__x", cx.name "__y")
        return (once r fun s => .choose x s (.forallIn y s (.le (.var x) (.var y))), t)
      | .set t, "max" =>
        arity 0
        let (x, y) := (cx.name "__x", cx.name "__y")
        return (once r fun s => .choose x s (.forallIn y s (.le (.var y) (.var x))), t)
      | t, m => throw s!"unsupported method {m} on {t.describe}"
    | .field base f =>
      let (b, bt) ← elabE fuel cx .any base
      match bt with
      | .struct s => match cx.sig.structDecl s with
        | some (decls, derived) =>
          match decls.zipIdx.find? (·.1.name = f) with
          | some (d, i) => return (fld i decls.length b, ← resolveTy fuel cx d.ty)
          | none => match derived.find? (·.name = f) with
            | some d => inlineE fuel cx (some s) d (some (b, bt)) []
            | none => throw s!"{s} has no field {f}"
        | none => throw s!"unknown struct {s}"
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
      | .le => let (a, b, _) ← both .int; return (.le a b, .bool)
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
      | .concat => throw "sequence concatenation"
      | .xor | .shl | .shr => throw "a bit-vector operator"
    | .range lo hi inclusive =>
      let (l, _) ← elabE fuel cx .int lo
      let (h, _) ← elabE fuel cx .int hi
      return (.rangeSet l (if inclusive then h else decr h), .set .int)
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
      let (x, d, cx') ← bindOne fuel cx b
      let (p, _) ← elabBlockE fuel cx' .bool stmts tail
      let t : Ty := match b, cx'.vars with
        | .mk (.path [_]) _, (_, _, t) :: _ => t
        | _, _ => .any
      return (.choose x d p, t)
    | .quant .choose _ _ => throw "choose with several binders"
    | .quant .sum _ _ => throw "sum"
    | .seq _ | .seqOf .. => throw "a sequence"
    | .bitvec _ => throw "a bit vector"
    | .hole => throw "a hole"
    | .path p => throw s!"unknown name {"::".intercalate p}"
    | .any .. => throw "any in an expression"
    | .random .. => throw "random"
    | .within .. => throw "within"
    | .closure .. => throw "a closure"

end

mutual

/-- `self.a(args)` in an action, inlined. -/
def inlineA : Nat → Cx → String → FnItem → (TExpr × Ty) → List Arg → E TAction
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, cx, owner, f, self, args => do
    let (selfBind, callee) ← calleeCx fuel cx (some owner) f (some self)
    let (bound, callee') ← bindArgs fuel cx callee f args
    let .mk stmts tail := f.body
    let body ← elabBlockA fuel callee' (.struct owner) stmts tail
    return (selfBind ++ bound).foldr (fun (x, e) acc => .letAct x e acc) body

/-- `any binders { arms }` or `any binders { block }`. -/
def elabAny : Nat → Cx → Ty → List Binder → AnyBody → E TAction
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
      let (x, d, cx') ← bindOne fuel cx b
      return .oneOf x d (← elabAny fuel cx' st bs body)

def elabBlockA : Nat → Cx → Ty → List Stmt → Expr → E TAction
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, cx, st, stmts, tail => do
    match stmts with
    | [] => elabA fuel cx st tail
    | .let_ (.path [x]) _ (.call (.path ["one_of"]) [.mk _ (.call (.path ["maps"]) [.mk _ d, .mk _ r])])
        :: rest =>
      -- One choice from `r` for each element of the closed set `d`, then the map.
      let (d, dt) ← elabE fuel cx .any d
      let (r, rt) ← elabE fuel cx .any r
      let keys ← closedElems "maps" d
      let (kt, vt) : Ty × Ty := match dt, rt with
        | .set k, .set v => (k, v)
        | _, _ => (.any, .any)
      let pick (i : Nat) : String := cx.name s!"{x}#{i}"
      let m := keys.zipIdx.foldl (fun m (k, i) => .mapUpdate m k (.var (pick i))) .mapEmpty
      let body ← elabBlockA fuel (cx.bind x (.map kt vt)) st rest tail
      return keys.zipIdx.foldr (fun (_, i) acc => .oneOf (pick i) r acc) (.letAct (cx.name x) m body)
    | .let_ (.path [x]) _ (.call (.path ["one_of"]) [.mk _ s]) :: rest =>
      let (s, t) ← elabE fuel cx .any s
      match t with
      | .set t => return .oneOf (cx.name x) s (← elabBlockA fuel (cx.bind x t) st rest tail)
      | t => throw s!"one_of over {t.describe}"
    | .let_ (.path [x]) ty v :: rest =>
      let hint ← match ty with
        | some t => resolveTy fuel cx t
        | none => pure .any
      let (e, t) ← elabE fuel cx hint v
      return .letAct (cx.name x) e (← elabBlockA fuel (cx.bind x (hint.pick t)) st rest tail)
    | .let_ .. :: _ => throw "a let with a pattern"
    | .require c :: rest =>
      return .req (← elabE fuel cx .bool c).1 (← elabBlockA fuel cx st rest tail)
    | .requireLet .. :: _ => throw "require let"

/-- An expression where a step is expected: a choice, a block, a call of an action of
`self`, a conditional, or the next state. -/
def elabA : Nat → Cx → Ty → Expr → E TAction
  | 0, _, _, _ => fuelErr
  | fuel + 1, cx, st, e => do
    let ret : E TAction := do return .ret (← elabE fuel cx st e).1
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
        | some f => if f.kind == .action then inlineA fuel cx owner f (s, .struct owner) args else ret
        | none => ret
      | _ => ret
    | .match_ scrut arms =>
      -- One guarded branch per constructor: its first arm, as a step.
      let (s, sty) ← elabE fuel cx .any scrut
      let ctors ← ctorsOf fuel cx sty
      let (sv, pv, tmp) := (cx.name "__s", cx.name "__p", cx.name "__m")
      let chain (f : Nat → String × TExpr) : TExpr :=
        matchChain tmp (.var sv) ((List.range ctors.length).map f)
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
          .letAct pv (chain fun k => if k = i then (pv, .var pv) else ("_", .boolLit false)) b
        pure (.req (chain fun k => ("_", .boolLit (k = i))) b)
      return .letAct sv s (.any branches)
    | .random .. => throw "random"
    | _ => ret

end

/-- A fairness setting: a list of `weakly_fair(a)` and `strongly_fair(a)`, where `a` is an
action of the state or a closure over the state, each possibly under `all x: D { .. }` (one
condition per element of the closed domain `D`), or a function that returns such a list. -/
def elabFair : Nat → Cx → Ty → Expr → E (List Fair)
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
          return [⟨strong, ← inlineA fuel cx owner fn (.var "self", .struct owner) []⟩]
        | none => throw s!"fairness: no action {owner}::{f}"
      | .closure [.mk x _] body, _ =>
        return [⟨strong, ← elabA fuel { cx with vars := (x, self) :: cx.vars } st body⟩]
      | _, _ => throw "fairness: not an action or a closure over the state"
    | .quant .all [] (.mk [] body) => elabFair fuel cx st body
    | .quant .all (b :: bs) body =>
      let (x, d, cx') ← bindOne fuel cx b
      let elems ← closedElems "fairness" d
      let inner ← elabFair fuel cx' st (.quant .all bs body)
      return (elems.map fun v => inner.map fun c => { c with act := .letAct x v c.act }).flatten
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
    | .any | .bool | .int | .atoms .. => return none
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
    | .seq t => match ← tyOk cx fuel t (.var x) with
      | none => return none
      | some _ => throw "a range inside a Seq in the state's type"
    | .variant n =>
      let ctors ← ctorsOf fuel cx (.variant n)
      let ps ← ctors.mapM fun c => c.fields.mapM fun (_, t) => tyOk cx fuel t (.var x)
      if (ps.flatten.filterMap id).isEmpty then return none
      else throw s!"a range inside the variant {n} in the state's type"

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
  /-- Settings the model has that neither `Safe` nor `stabs` speaks about. -/
  ignored : List String

/-- Settings `elab` drops: liveness, refinement, symmetry (which does not change what is
reachable up to renaming) and the expected outcome. -/
def ignoredKeys : List String := ["properties", "fairness", "symmetry", "expect"]

def modelKeys : List String := ["init", "next", "invariants", "assumptions", "deadlock"]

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

/-- A predicate of the state, `Owner::f` with `fn f(self) -> Bool`, over `self`. -/
def elabPred (sig : Sig) (fuel : Nat) (ref : Expr) : E TExpr := do
  let (owner, f) ← implFn sig "predicate" ref
  if !f.selfParam || !f.params.isEmpty then throw s!"{f.name}: not a predicate of the state"
  let cx : Cx := { sig, fn := f.name, selfTy := some owner,
                   self := some (.var "self", .struct owner), stack := [f.name] }
  let .mk stmts tail := f.body
  return (← elabBlockE fuel cx .bool stmts tail).1

/-- The files a file may name: those it uses under another name, then every file of `deps`
(by module name), which holds the files that the used files use. -/
def modsOf (items : List Item) (deps : List (String × File)) : List (String × List Item) :=
  (items.filterMap fun
    | .use m (some alias) _ => (m.getLast?.bind fun k => deps.lookup k).map fun (f : File) =>
      (alias, f.items)
    | _ => none) ++ deps.map fun (m, f) => (m, f.items)

/-- A model from a file's items and a model's (or a spec's) entries. -/
def elabEntries (items : List Item) (entries : List ModelEntry) (deps : List (String × File) := [])
    (fuel : Nat := defaultFuel) : E Elabd := do
  let setting (k : String) : Option Expr := entries.reverse.findSome? fun
    | .set key v => if key = k then some v else none
    | _ => none
  for e in entries do
    match e with
    | .set key _ =>
      unless modelKeys.contains key || ignoredKeys.contains key do
        throw s!"the model setting {key}"
    | .handler .. => throw "an effect handler"
    | _ => pure ()
  let defaults := items.filterMap fun
    | .const n _ (some v) => some (n, v)
    | _ => none
  let sig : Sig := {
    items
    mods := modsOf items deps
    atoms := entries.reverse.filterMap fun
      | .atoms t as => some (t, as)
      | _ => none
    consts := (entries.reverse.filterMap fun
      | .const n v => some (n, v)
      | _ => none) ++ defaults }
  -- init
  let some initRef := setting "init" | throw "the model has no init"
  let (state, initFn) ← implFn sig "init" initRef
  if initFn.selfParam || !initFn.params.isEmpty then throw "init takes parameters"
  let st : Ty := .struct state
  let .mk stmts tail := initFn.body
  let initCx : Cx := { sig, fn := initFn.name, selfTy := some state, stack := [initFn.name] }
  let init ← elabBlockA fuel initCx st stmts tail
  -- next
  let some nextRef := setting "next" | throw "the model has no next"
  let (owner, nextFn) ← implFn sig "next" nextRef
  if owner != state then throw "next is not an action of the state"
  if !nextFn.selfParam || !nextFn.params.isEmpty then throw "next takes parameters"
  let .mk stmts tail := nextFn.body
  let nextCx : Cx :=
    { initCx with fn := nextFn.name, self := some (.var "self", st), stack := [nextFn.name] }
  let next ← elabBlockA fuel nextCx st stmts tail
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
  -- invariants
  let invRefs ← refsOf "invariants" (setting "invariants")
  let invs ← invRefs.mapM (elabPred sig fuel)
  let invNames ← invRefs.mapM fun r => do return (← implFn sig "invariants" r).2.name
  let typeOk ← tyOk { sig, fn := "type_ok" } fuel st (.var "self")
  let deadlock ← match setting "deadlock" with
    | none => pure true
    | some (.bool b) => pure b
    | some _ => throw "deadlock: not a Boolean"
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
  let live := wfNext && !propRefs.isEmpty && stabs.length == propRefs.length
  -- fairness: per action, weak or strong; dropped (and listed in `ignored`) where not modelled
  let fair : Option (List Fair) := match setting "fairness" with
    | none => some []
    | some e => (elabFair fuel { nextCx with fn := "fair", stack := [] } st e).toOption
  let ignored := (entries.filterMap fun
    | .set key _ =>
      if key == "fairness" then (if fair.isSome then none else some key)
      else if ignoredKeys.contains key && !(live && key == "properties") then some key
      else none
    | .refines _ => some "refines"
    | _ => none).eraseDups
  return {
    model := { assumes, init, next, deadlock, invs := typeOk.toList ++ invs,
               fairness := fair.getD [] }
    state, sig, stabs, ignored
    invNames := (typeOk.map fun _ => typesName).toList ++ invNames }

def elabFull (file : File) (name : String) (fuel : Nat := defaultFuel)
    (deps : List (String × File) := []) : E Elabd := do
  elabEntries file.items (← entriesOf file.items fuel name) deps fuel

/-- **The meaning of the safety part of model `name` of a `.spock` file.** -/
def elabModel (file : File) (name : String) (fuel : Nat := defaultFuel) : E Model :=
  (·.model) <$> elabFull file name fuel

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

/-- What `elabRefine` made of one refinement of a model. -/
structure Refined where
  /-- The model, with its fairness. -/
  model : Model
  /-- The spec it refines, with its fairness, as a model of the used file. -/
  spec : Model
  /-- The mapping, over `self`: a state of `spec` in the used file's layout. -/
  map : TExpr

/-- **The meaning of refinement `k` of model `name`**: `refines = [.., m::spec via State::f, ..]`.
`deps` are the files the model's file uses, by module name. A fairness setting that `elab`
does not model, on either side, is an error here, not ignored. -/
def elabRefine (file : File) (deps : List (String × File)) (name : String) (k : Nat := 0)
    (fuel : Nat := defaultFuel) : E Refined := do
  let entries ← entriesOf file.items fuel name
  let c ← elabEntries file.items entries deps fuel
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
  let a ← elabEntries used.items ((← givenEntries c.sig m) ++ specEntries) deps fuel
  if a.ignored.contains "fairness" then throw "the spec's fairness is not modelled"
  let (owner, f) ← implFn c.sig "refines" (.path r.map)
  if !f.selfParam || !f.params.isEmpty then throw s!"{f.name}: not a function of the state"
  let cx : Cx := { sig := c.sig, fn := f.name, selfTy := some owner,
                   self := some (.var "self", .struct owner), stack := [f.name] }
  let .mk stmts tail := f.body
  return { model := c.model, spec := a.model, map := (← elabBlockE fuel cx .any stmts tail).1 }

/-- The models a file declares. -/
def modelNames (file : File) : List String :=
  file.items.filterMap fun
    | .model n _ _ => some n
    | _ => none

end Pipeline.Surface
