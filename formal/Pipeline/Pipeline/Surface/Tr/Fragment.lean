import Pipeline.Surface.Tr.FragmentSyntax

/-!
# Experimental F0019 / #248 source judgment

The input is parsed syntax. Check byte ranges and identifier shapes separately
from typing. File discovery and fidelity to the original bytes remain trusted.
No Rust lowering verdict or span-indexed table is consulted. The one unit
has no uses, effects or handles. An explicit spec names
init and next. The model selects that spec and one constraint and invariant.
There is no default case accepting an unexamined request.

Count the file as the root, then each item, constructor, field declaration,
function, parameter, type expression, block, statement, arm, pattern, entry
and expression occurrence. A block expression contains a block. Identifiers
and paths label nodes, as do field labels, operators and source positions.
Lists and options are containers. The statements in a block are siblings.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface

structure Size where
  nodes : Nat
  depth : Nat
  deriving Repr, DecidableEq

def node (children : List Size) : Size :=
  ⟨1 + (children.map (·.nodes)).sum, 1 + children.foldl (fun h s => max h s.depth) 0⟩

def leaf : Size := node []

inductive SortTy where
  | bool | int | tag (owner : String) | state
  deriving DecidableEq, BEq, Repr

abbrev Env := List (String × SortTy)

structure Schema where
  state : String
  enums : List (String × List String)
  fields : Env

def short (x : String) : Bool :=
  !x.isEmpty && x.utf8ByteSize ≤ 32 && x.toList.all (·.toNat < 128)

def one (p : Path) : Option String := do
  let [x] := p.segments | none
  guard (short x.text)
  return x.text

def typeName (t : TypeExpr) : Option String := do
  let .mk (.path p []) _ := t | none
  one p

/-- These spellings are legal declarations. In type position they denote
fixed-width integers, which are outside the scalar fragment. -/
def fixedWidth (x : String) : Bool :=
  (x.startsWith "u" || x.startsWith "i") &&
    ["8", "16", "32", "64"].contains (x.drop 1).toString

def Schema.resolve (s : Schema) (self : Bool) (t : TypeExpr) : Option SortTy := do
  match ← typeName t with
  | "Int" => return .int
  | "Bool" => return .bool
  | "Self" => guard self; return .state
  | x =>
    guard (!fixedWidth x)
    if x == s.state then return .state
    guard ((s.enums.lookup x).isSome)
    return .tag x

/-- A bare tag needs a unique owner unless the context determines it.
Qualified tags and patterns never refer to local variables. -/
def constructor (s : Schema) (p : Path) (want : Option SortTy) : Option SortTy := do
  match p.segments.map (·.text) with
  | [owner, x] =>
    guard ((← s.enums.lookup owner).contains x)
    return .tag owner
  | [x] =>
    let owners := (s.enums.filter (fun e => e.2.contains x)).map Prod.fst
    if let some (.tag t) := want then
      if owners.contains t then return .tag t
    -- These two names need an expected variant or an explicit owner.
    guard (x != "None" && x != "Some")
    let [t] := owners | none
    return .tag t
  | _ => none

def resolveValue (s : Schema) (env : Env) (p : Path) (want : Option SortTy) : Option SortTy := do
  if let [x] := p.segments then
    if let some t := env.lookup x.text then return t
  constructor s p want

structure Typed where
  ty : SortTy
  size : Size

/-- The action flag permits guards, choices and matches only in step positions. -/
abbrev Infer := Env → Bool → Option SortTy → Expr → Option Typed

def block (s : Schema) (method : Bool) (infer : Infer) (env : Env) (action : Bool)
    (want : Option SortTy) (b : Block) : Option Typed := do
  let .mk stmts tail _ := b
  let mut locals := env
  let mut sizes := []
  for stmt in stmts do
    match stmt with
    | .let_ (.mk (.path p) _) ann v _ =>
      let x ← one p
      let expected ← ann.mapM (s.resolve method)
      let value ← infer locals false expected v
      guard (expected.all (· == value.ty))
      locals := (x, value.ty) :: locals
      sizes := node ([leaf, value.size] ++ ann.toList.map (fun _ => leaf)) :: sizes
    | .require cond _ =>
      guard action
      let c ← infer locals false (some .bool) cond
      guard (c.ty == .bool)
      sizes := node [c.size] :: sizes
    | _ => none
  let result ← infer locals action want tail
  return ⟨result.ty, node (result.size :: sizes)⟩

def binary (op : BinaryOp) (l r : SortTy) : Option SortTy := do
  guard (l == r)
  match op, l with
  | .eq, .state => none
  | .eq, _ | .lt, .int | .and, .bool => return .bool
  | .add, .int | .sub, .int => return .int
  | _, _ => none

def record (s : Schema) (method : Bool) (infer : Infer) (env : Env) (path : Path)
    (fields : List (Ident × Option Expr)) : Option Typed := do
  let name ← one path
  guard (if name == "Self" then method else name == s.state)
  guard (fields.length == s.fields.length && (fields.map (·.1.text)).Nodup)
  let sizes ← fields.mapM fun (id, value) => do
    let t ← s.fields.lookup id.text
    match value with
    | some e =>
      let v ← infer env false (some t) e
      guard (v.ty == t)
      return v.size
    | none =>
      guard (resolveValue s env ⟨[id], id.span⟩ (some t) == some t)
      return leaf
  return ⟨.state, node sizes⟩

def casesOf (s : Schema) (infer : Infer) (env : Env) (scrut : Expr)
    (arms : List Arm) : Option Typed := do
  let v ← infer env false none scrut
  let .tag _ := v.ty | none
  let .mk (.mk .wild _) _ _ :: rest := arms.reverse | none
  guard (!rest.isEmpty)
  for .mk p _ _ in rest do
    let .mk (.path path) _ := p | none
    guard (constructor s path (some v.ty) == some v.ty)
  let sizes ← arms.mapM fun (.mk _ body _) => do
    let out ← infer env true (some .state) body
    guard (out.ty == .state)
    return node [leaf, out.size]
  return ⟨.state, node (v.size :: sizes)⟩

/-- In a single file only bare None (also inside an empty block) asks
the other operand for its type. Some as a nullary name does not. -/
def needsContext : Nat → Expr → Bool
  | 0, _ => false
  | _+1, .mk (.path ⟨[x], _⟩) _ => x.text == "None"
  | n+1, .mk (.block (.mk [] e _)) _ => needsContext n e
  | _, _ => false

def i64 (n : Int) : Bool := -9223372036854775808 ≤ n && n ≤ 9223372036854775807

/-- One descent per nested expression, a subset of the syntax nodes on a
root-to-leaf path. The independent file depth check includes the other nodes. -/
def expr (s : Schema) (method : Bool) : Nat → Infer
  | 0 => fun _ _ _ _ => none
  | d + 1 => fun env action want (.mk k _) => do
    let child := expr s method d
    match k with
    | .bool _ => return ⟨.bool, leaf⟩
    | .int n => guard (i64 n); return ⟨.int, leaf⟩
    | .unary .neg (.mk (.int n) _) =>
      guard (0 ≤ n && i64 n && i64 (-n))
      return ⟨.int, node [leaf]⟩
    | .selfValue => return ⟨← env.lookup "self", leaf⟩
    | .path p => return ⟨← resolveValue s env p want, leaf⟩
    | .field base field =>
      let v ← child env false (some .state) base
      guard (v.ty == .state)
      return ⟨← s.fields.lookup field.text, node [v.size]⟩
    | .unary .not e =>
      let v ← child env false (some .bool) e
      guard (v.ty == .bool)
      return ⟨.bool, node [v.size]⟩
    | .binary op lhs rhs =>
      let (l, r) ← if op == .eq && needsContext d lhs && !needsContext d rhs then do
        let r ← child env false none rhs
        pure (← child env false (some r.ty) lhs, r)
      else do
        let l ← child env false none lhs
        pure (l, ← child env false (some l.ty) rhs)
      return ⟨← binary op l.ty r.ty, node [l.size, r.size]⟩
    | .block b =>
      let v ← block s method child env action want b
      return ⟨v.ty, node [v.size]⟩
    | .struct p [] fs none => record s method child env p fs
    | .any [] (.arms alts) =>
      guard (action && !alts.isEmpty && alts.length ≤ 8)
      let sizes ← alts.mapM fun alt => do
        let a ← child env true (some .state) alt
        guard (a.ty == .state)
        return a.size
      return ⟨.state, node sizes⟩
    | .match_ scrut arms =>
      guard action
      casesOf s child env scrut arms
    | _ => none

def schema (r : StructItem) (types : List TypeItem) : Option Schema := do
  guard (r.typeParams.isEmpty && r.derived.isEmpty && !r.fields.isEmpty &&
    r.fields.length ≤ 8 && types.length ≤ 8)
  let names := r.name.text :: types.map (·.name.text)
  -- Declaration uniqueness is independent of type-expression precedence.
  let reserved := ["Bool", "Int", "Nat", "Set", "Map", "Seq", "Option", "Temporal", "Fairness"]
  guard (names.Nodup && names.all (fun n => short n && !reserved.contains n))
  let enums ← types.mapM fun t => do
    let .variant cs := t.def_ | none
    let tags := cs.map (·.name.text)
    guard (t.typeParams.isEmpty && !tags.isEmpty && tags.length ≤ 8 && tags.Nodup &&
      tags.all short && cs.all (fun c => match c.payload with
        | .none | .named [] | .positional [] => true
        | .named (_ :: _) | .positional (_ :: _) => false))
    return (t.name.text, tags)
  let s : Schema := ⟨r.name.text, enums, []⟩
  guard (r.fields.map (·.name.text)).Nodup
  let fields ← r.fields.mapM fun f => do
    let ty ← s.resolve false f.ty
    guard (short f.name.text && ty != .state)
    return (f.name.text, ty)
  return { s with fields }

structure Binding where
  path : List String
  decl : FnItem

structure Requests where
  init : Binding
  next : Binding
  constraint : Binding
  invariant : Binding

structure Source extends Requests where
  layout : Schema
  size : Size

/-- Each request must occur exactly once. Only predicates may use a
singleton list. Count it as a separate expression when present. -/
def reference (fs : List Binding) (es : List ModelEntry) (key : String)
    (predicate : Bool) : Option (Binding × Size) := do
  let [v] := es.filterMap (fun
    | .set k v _ => if k.text == key then some v else none
    | _ => none) | none
  let (path, size) ← match v with
    | .mk (.path p) _ => pure (p, leaf)
    | .mk (.seq [.mk (.path p) _]) _ => do guard predicate; pure (p, node [leaf])
    | _ => none
  let some f := fs.find? (·.path == path.segments.map (·.text)) | none
  return (f, node [size])

def deadlocks (es : List ModelEntry) : List Size :=
  es.filterMap fun
    | .set k (.mk (.bool true) _) _ => if k.text == "deadlock" then some (node [leaf]) else none
    | _ => none

def requests (fs : List Binding) (spec : SpecItem) (model : ModelItem) :
    Option (Requests × Size × Size) := do
  guard (short spec.name.text && short model.name.text && model.base.isNone)
  let es := model.entries
  let specs := es.filterMap fun | .spec p _ => some p | _ => none
  let [p] := specs | none
  guard (one p == some spec.name.text)
  let (i, si) ← reference fs spec.entries "init" false
  let (n, sn) ← reference fs spec.entries "next" false
  let (c, sc) ← reference fs es "constraints" true
  let (v, sv) ← reference fs es "invariants" true
  let deadlock := deadlocks es
  -- All slots have distinct keys. These equalities rule out any leftover entry,
  -- including unsupported requests, even empty fairness or properties lists.
  guard (spec.entries.length == 2 && deadlock.length ≤ 1 && es.length == 3 + deadlock.length)
  guard (i.decl.kind == .action && n.decl.kind == .action &&
    c.decl.kind == .fn && v.decl.kind == .fn && i.path != n.path)
  guard (fs.all fun f => [i.path, n.path, c.path, v.path].contains f.path)
  return (⟨i, n, c, v⟩, node [si, sn], node (leaf :: sc :: sv :: deadlock))

/-- Init is closed. Every other entry has exactly the state in scope,
either the receiver or its single named parameter. -/
def functionSize (s : Schema) (q : Requests) (method : Bool) (f : FnItem) : Option Size := do
  guard (short f.name.text && !f.isSpec && f.typeParams.isEmpty)
  let action := f.kind == .action
  let result := if action then SortTy.state else SortTy.bool
  guard (s.resolve method f.ret == some result)
  let path := (if method then [s.state] else []) ++ [f.name.text]
  let (env, params) ← match f.selfParam, f.params with
    | none, [] => pure ([], [])
    | some ⟨.move, _⟩, [] => do
      guard method
      pure ([("self", SortTy.state)], [leaf])
    | none, [.mk x t _] => do
      guard (short x.text && s.resolve method t == some .state)
      pure ([(x.text, SortTy.state)], [node [leaf]])
    | _, _ => none
  guard (env.isEmpty == (path == q.init.path))
  let body ← block s method (expr s method 16) env action (some result) f.body
  guard (body.ty == result)
  return node (leaf :: body.size :: params)

/-- Resolve declarations independently of their order. No catch-all for
unexamined syntax, even in unused declarations or in the spec. -/
def read (g : Graph) (model : String) : Option Source := do
  let [file] := g.files | none
  let items := file.ast.items
  let [r] := items.filterMap (fun | .struct r => some r | _ => none) | none
  let [sp] := items.filterMap (fun | .spec sp => some sp | _ => none) | none
  let [m] := items.filterMap (fun | .model m => some m | _ => none) | none
  guard (m.name.text == model && g.models == [model])
  let ts := items.filterMap fun | .type t => some t | _ => none
  let s ← schema r ts
  let fs : List Binding := items.flatMap fun
    | .impl i => i.items.map fun f => ⟨[i.ty.text, f.name.text], f⟩
    | .fn f => [⟨[f.name.text], f⟩]
    | _ => []
  guard (fs.map (·.path)).Nodup
  let (q, specSize, modelSize) ← requests fs sp m
  let sizes ← items.mapM fun
    | .type t => do
      let .variant cs := t.def_ | none
      return node (cs.map fun _ => leaf)
    | .struct _ => some (node (r.fields.map fun _ => node [leaf]))
    | .impl i => do
      guard (i.ty.text == s.state && i.typeParams.isEmpty &&
        i.traitPath.isNone && i.traitArgs.isEmpty && i.tyArgs.isEmpty)
      return node (← i.items.mapM (functionSize s q true))
    | .fn f => functionSize s q false f
    | .spec _ => some specSize
    | .model _ => some modelSize
    | _ => none
  return ⟨q, s, node sizes⟩

def Valid (g : Graph) (m : String) (src : Source) : Prop :=
  read g m = some src ∧ wellFormed g ∧ src.size.nodes ≤ 256 ∧ src.size.depth ≤ 16

def bounded (g : Graph) (m : String) : Option Source :=
  (read g m).filter fun src => wellFormed g && src.size.nodes ≤ 256 && src.size.depth ≤ 16

theorem bounded_iff {g : Graph} {m : String} {src : Source} :
    bounded g m = some src ↔ Valid g m src := by
  simp [bounded, Option.filter_eq_some_iff, Valid, and_assoc]

end Pipeline.Surface.Tr.Fragment
