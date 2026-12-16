/-!
# The `.spock` surface syntax (F0019)

A mirror of `spock_syntax::ast` (the Vrai repo's `spock/crates/spock_syntax/src/ast.rs`): the
tree as the parser writes it, names unresolved and nothing typed. Spans are kept, as byte ranges
of their file, for diagnostics and for comparing per-expression types with the IR (D0.5).

Every Rust type with a `kind` and a `span` (`Expr`, `TypeExpr`, `Pattern`) is an inductive with
one constructor `mk kind span`, so that the whole tree is one mutual block. `Box` is transparent.
`spock_syntax::ast::Change` and `PathStep` belong to traces, not files, and are not mirrored.
-/

namespace Surface

structure Span where
  lo : Nat
  hi : Nat
  deriving Repr, BEq, Inhabited

structure Ident where
  text : String
  span : Span
  deriving Repr, BEq, Inhabited

structure Path where
  segments : List Ident
  span : Span
  deriving Repr, BEq, Inhabited

inductive UnaryOp | not | neg
  deriving Repr, BEq, Inhabited

inductive BinaryOp
  | implies | or | and | eq | ne | lt | le | gt | ge | in_ | union | intersect | xor | shl | shr
  | add | sub | concat | mul | div | rem
  deriving Repr, BEq, Inhabited

inductive Quant | all | exists_ | choose | sum
  deriving Repr, BEq, Inhabited

inductive FnKind | fn | action
  deriving Repr, BEq, Inhabited

inductive ClosureStyle | fn | pipe
  deriving Repr, BEq, Inhabited

mutual
  inductive TypeExpr where
    | mk (kind : TypeExprKind) (span : Span)
  inductive TypeExprKind where
    | path (p : Path) (args : List TypeExpr)
    | anyTrait (p : Path) (args : List TypeExpr)
    | fnType (params : List TypeExpr) (ret : TypeExpr)
    | tuple (elems : List TypeExpr)
    | range (lo hi : Expr) (inclusive : Bool)
  inductive Expr where
    | mk (kind : ExprKind) (span : Span)
  inductive ExprKind where
    | bool (b : Bool)
    | int (n : Int)
    /-- Preserve the parser's exact decimal spelling and optional width suffix. -/
    | floatLit (raw : String)
    | charLit (value : Char)
    | strLit (value : String)
    | bitVec (lit : String)
    | path (p : Path)
    | genericPath (path : Path) (typeArgs : List TypeExpr) (member : Option Ident)
    | selfValue
    | hole
    | tuple (elems : List Expr)
    | set (elems : List Expr)
    | setOf (value : Expr) (binders : List Binder) (filter : Option Expr)
    | map (entries : List (Expr × Expr))
    | mapOf (key value : Expr) (binders : List Binder)
    | seq (elems : List Expr)
    | seqOf (value : Expr) (binders : List Binder) (filter : Option Expr)
    | struct (path : Path) (typeArgs : List TypeExpr) (fields : List (Ident × Option Expr)) (base : Option Expr)
    | call (callee : Expr) (args : List Arg)
    | method (receiver : Expr) (method : Ident) (args : List Arg)
    | field (base : Expr) (field : Ident)
    | component (base : Expr) (index : Nat) (indexSpan : Span)
    | index (base index : Expr)
    | unary (op : UnaryOp) (operand : Expr)
    | binary (op : BinaryOp) (lhs rhs : Expr)
    | range (lo hi : Expr) (inclusive : Bool)
    | if_ (cond : Expr) (then_ : Block) (otherwise : Option Expr)
    | match_ (scrutinee : Expr) (arms : List Arm)
    /-- Keep the entire ordered list separate from the unguarded fragment. No consumer
    of ordinary matches can mistake a guarded arm for an unconditional one. -/
    | guardedMatch (scrutinee : Expr) (arms : List (Arm × Option Expr))
    | try_ (operand : Expr)
    | block (b : Block)
    | within (changes : Nat) (body : Block)
    | quant (q : Quant) (binders : List Binder) (body : Block)
    | any (binders : List Binder) (body : AnyBody)
    | random (name : Ident) (set : Expr) (outcome : Block)
    | closure (params : List Param) (body : Expr)
    /-- Closures outside the named, explicitly typed predicate fragment. -/
    | lambda (style : ClosureStyle) (params : List ClosureParam) (ret : Option TypeExpr) (body : Expr)
  inductive ClosureParam where
    | mk (pattern : Pattern) (ty : Option TypeExpr) (span : Span)
  inductive Block where
    | mk (stmts : List Stmt) (tail : Expr) (span : Span)
  inductive Stmt where
    | let_ (pattern : Pattern) (ty : Option TypeExpr) (value : Expr) (span : Span)
    | require (cond : Expr) (span : Span)
    | requireLet (pattern : Pattern) (value : Expr) (span : Span)
  inductive Arg where
    | mk (name : Option Ident) (value : Expr)
  inductive AnyBody where
    | arms (arms : List Expr)
    | block (b : Block)
  inductive Binder where
    | mk (pattern : Pattern) (domain : Domain) (span : Span)
  inductive Domain where
    | in_ (e : Expr)
    | type (t : TypeExpr)
  inductive Arm where
    | mk (pattern : Pattern) (body : Expr) (span : Span)
  inductive Param where
    | mk (name : Ident) (ty : TypeExpr) (span : Span)
  inductive Pattern where
    | mk (kind : PatternKind) (span : Span)
  inductive PatternKind where
    | wild
    | path (p : Path)
    | int (n : Int)
    | bitVec (lit : String)
    | bool (b : Bool)
    | positional (p : Path) (args : List Pattern)
    | named (p : Path) (fields : List (Ident × Option Pattern)) (rest : Bool)
    | tuple (elems : List Pattern)
    | or (alts : List Pattern)
end

instance : Inhabited Expr := ⟨.mk .hole ⟨0, 0⟩⟩
instance : Inhabited TypeExpr := ⟨.mk (.tuple []) ⟨0, 0⟩⟩
instance : Inhabited Pattern := ⟨.mk .wild ⟨0, 0⟩⟩
instance : Inhabited Block := ⟨.mk [] default ⟨0, 0⟩⟩

structure FieldDecl where
  name : Ident
  ty : TypeExpr
  span : Span

inductive Payload where
  | none
  | positional (tys : List TypeExpr)
  | named (fields : List FieldDecl)

structure CtorDecl where
  name : Ident
  payload : Payload
  span : Span

inductive TypeDef where
  | atoms
  | variant (ctors : List CtorDecl)
  | alias (ty : TypeExpr)

inductive SelfMode | move | borrow
  deriving Repr, BEq, Inhabited

/-- `self` or `&self`, where written. -/
structure SelfParam where
  mode : SelfMode
  span : Span

structure FnItem where
  isSpec : Bool
  kind : FnKind
  name : Ident
  selfParam : Option SelfParam
  params : List Param
  ret : TypeExpr
  body : Block
  span : Span
  typeParams : List Ident := []

structure Refinement where
  spec : Path
  map : Path
  span : Span

inductive ModelEntry where
  | atoms (ty : Ident) (atoms : List Ident) (span : Span)
  | const (name : Ident) (value : Expr) (span : Span)
  | set (key : Ident) (value : Expr) (span : Span)
  | spec (spec : Path) (span : Span)
  | refines (refinements : List Refinement) (span : Span)
  /-- `type Net = Bag;` or `type Net<N> = Bag<N>;`: pins a trait's implementation, or binds an
  interface to its handler struct (F0014). -/
  | type (ty : Path) (tyArgs : List TypeExpr) (target : TypeExpr) (span : Span)

inductive Given where
  | type (name : Ident) (ty : TypeExpr) (span : Span)
  | const (name : Ident) (value : Expr) (span : Span)

structure ModulePath where
  dirs : List Ident
  file : Ident
  span : Span

structure UseSelect where
  name : Ident
  alias : Option Ident
  span : Span

inductive UseImports where
  | path
  | glob
  | list (items : List UseSelect)

structure UseItem where
  module : ModulePath
  alias : Option Ident
  imports : UseImports
  givens : List Given
  span : Span

structure ConstItem where
  name : Ident
  ty : TypeExpr
  value : Option Expr
  span : Span

structure TypeItem where
  name : Ident
  typeParams : List Ident
  def_ : TypeDef
  span : Span

structure StructItem where
  name : Ident
  typeParams : List Ident
  fields : List FieldDecl
  derived : List FnItem
  span : Span

/-- `T: A + B` in an impl's type parameters: `T` must implement the pure traits `A` and `B`. -/
structure Bound where
  param : Ident
  traits : List Path

structure ImplItem where
  typeParams : List Ident
  /-- The bounds written on `typeParams` (`impl<T: Crdt> ..`), in order. -/
  bounds : List Bound := []
  /-- `impl Trait<A> for T`, if implementing a trait. -/
  traitPath : Option Path
  traitArgs : List TypeExpr
  ty : Ident
  tyArgs : List TypeExpr
  items : List FnItem
  span : Span

structure SpecItem where
  name : Ident
  entries : List ModelEntry
  span : Span

structure ModelItem where
  name : Ident
  base : Option Ident
  entries : List ModelEntry
  span : Span

structure OpDecl where
  name : Ident
  kind : FnKind
  selfParam : Option Span
  /-- `fn m(&self) -> T`: a read of the handler. -/
  read : Bool
  /-- `spec fn m(&self) -> T`. -/
  spec : Bool
  params : List Param
  ret : TypeExpr
  span : Span

structure InterfaceItem where
  name : Ident
  ops : List OpDecl
  span : Span

structure TraitMethod where
  isSpec : Bool
  kind : FnKind
  name : Ident
  selfParam : Option SelfParam
  params : List Param
  ret : TypeExpr
  span : Span

/-- Only `effect` opts into F0014. An absent JSON keyword denotes a plain trait. -/
inductive TraitKeyword | trait | effect
  deriving Repr, BEq, Inhabited

/-- `effect Net<Node, Msg> { action init() -> Self; ... }`, or a pure `trait`. -/
structure TraitItem where
  keyword : TraitKeyword := .trait
  name : Ident
  typeParams : List Ident
  items : List TraitMethod
  /-- A pure trait's laws, `law name(a: Self, ..) { cond }`, in order (`Surface.Pure`). -/
  laws : List FnItem := []
  span : Span

/-- Driver declarations are syntax, never model settings or proof obligations. -/
inductive TestValue where
  | str (value : String) (span : Span)
  | int (value : Int) (span : Span)
  | bool (value : Bool) (span : Span)
  | path (value : Path)
  | call (callee : Ident) (arg : Path) (span : Span)
  | map (entries : List (Ident × TestValue)) (span : Span)
  | list (items : List TestValue) (span : Span)

structure TestEntry where
  key : Ident
  value : TestValue
  span : Span

structure TestItem where
  name : Ident
  base : Option Ident
  entries : List TestEntry
  span : Span

inductive Item where
  | test (t : TestItem)
  | use (u : UseItem)
  | const (c : ConstItem)
  | type (t : TypeItem)
  | struct (s : StructItem)
  | trait (t : TraitItem)
  | impl (i : ImplItem)
  | fn (f : FnItem)
  | spec (s : SpecItem)
  | model (m : ModelItem)
  | interface (i : InterfaceItem)

/-- `(interface, handler)` if this is `type I = H;` with plain names on both sides
(`spock_syntax::ast::ModelEntry::handler`). -/
def ModelEntry.handler? : ModelEntry → Option (Ident × Ident)
  | .type ⟨[i], _⟩ [] (.mk (.path ⟨[h], _⟩ []) _) _ => some (i, h)
  | _ => none

structure File where
  items : List Item

/-- One file of a source graph: its path, its module path under the root (none for an entry
outside the root), and its tree. -/
structure SourceFile where
  path : String
  module : Option String
  ast : File

/-- What `ast_dump` writes for an entry: the root, the entry's models, whether `lower.rs` accepts
each (`none`) or its first error, and every file the entry reads, the entry first. -/
structure Graph where
  entry : String
  root : String
  models : List String
  lowered : List (String × Option String)
  files : List SourceFile

/-- The recursion depth of `check`'s functions (and the effect rewrite before it) on a tree or a
type: far beyond any written model, and a bound that makes every function total (F0019 S4e).
Reaching it is an error in `check`; the effect rewrite leaves a deeper subtree as it is. -/
def checkDepth : Nat := 100000

end Surface
