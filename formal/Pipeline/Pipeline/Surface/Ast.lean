/-!
# The syntax tree of a `.spock` file

`spock_syntax::ast` (`crates/spock_syntax/src/ast.rs`), constructor for constructor, as the
parser returns it: names are unresolved and nothing is typed. Spans are dropped; an identifier
is a `String` and a path the list of its segments. `tools/spock/ast_dump.rs` writes the tree as
JSON and `Surface/Decode.lean` reads it.
-/

namespace Pipeline.Surface

abbrev Path := List String

inductive UnaryOp where
  | not | neg
  deriving Repr, DecidableEq

inductive BinaryOp where
  | implies | or | and | eq | ne | lt | le | gt | ge | in_ | union | intersect | xor | shl | shr
  | add | sub | concat | mul | div | rem
  deriving Repr, DecidableEq

inductive Quant where
  | all | exists_ | choose | sum
  deriving Repr, DecidableEq

inductive FnKind where
  | fn | action
  deriving Repr, DecidableEq

inductive Pattern where
  | wild
  | path (p : Path)
  | int (n : Int)
  | bitvec (s : String)
  | bool (b : Bool)
  | positional (p : Path) (args : List Pattern)
  | named (p : Path) (fields : List (String × Option Pattern)) (rest : Bool)
  | tuple (elems : List Pattern)
  | or (alts : List Pattern)
  deriving Repr

mutual
  inductive TypeExpr where
    | path (p : Path) (args : List TypeExpr)
    | tuple (elems : List TypeExpr)
    | range (lo hi : Expr) (inclusive : Bool)

  inductive Domain where
    | in_ (e : Expr)
    | type (t : TypeExpr)

  inductive Binder where
    | mk (pattern : Pattern) (domain : Domain)

  inductive Stmt where
    | let_ (pattern : Pattern) (ty : Option TypeExpr) (value : Expr)
    | require (cond : Expr)
    | requireLet (pattern : Pattern) (value : Expr)

  inductive Block where
    | mk (stmts : List Stmt) (tail : Expr)

  inductive Arg where
    | mk (name : Option String) (value : Expr)

  inductive Arm where
    | mk (pattern : Pattern) (body : Expr)

  inductive AnyBody where
    | arms (arms : List Expr)
    | block (b : Block)

  inductive Param where
    | mk (name : String) (ty : TypeExpr)

  inductive Expr where
    | bool (b : Bool)
    | int (n : Int)
    | bitvec (s : String)
    | path (p : Path)
    | selfValue
    | hole
    | tuple (elems : List Expr)
    | set (elems : List Expr)
    | setOf (value : Expr) (binders : List Binder) (filter : Option Expr)
    | map (entries : List (Expr × Expr))
    | mapOf (key value : Expr) (binders : List Binder)
    | seq (elems : List Expr)
    | seqOf (value : Expr) (binders : List Binder) (filter : Option Expr)
    | struct (p : Path) (fields : List (String × Option Expr)) (base : Option Expr)
    | call (callee : Expr) (args : List Arg)
    | method (receiver : Expr) (method : String) (args : List Arg)
    | field (base : Expr) (field : String)
    | component (base : Expr) (index : Nat)
    | index (base index : Expr)
    | unary (op : UnaryOp) (operand : Expr)
    | binary (op : BinaryOp) (lhs rhs : Expr)
    | range (lo hi : Expr) (inclusive : Bool)
    | if_ (cond : Expr) (then_ : Block) (otherwise : Option Expr)
    | match_ (scrutinee : Expr) (arms : List Arm)
    | block (b : Block)
    | within (changes : Nat) (body : Block)
    | quant (q : Quant) (binders : List Binder) (body : Block)
    | any (binders : List Binder) (body : AnyBody)
    | random (name : String) (set : Expr) (outcome : Block)
    | closure (params : List Param) (body : Expr)
end

deriving instance Repr for TypeExpr, Domain, Binder, Stmt, Block, Arg, Arm, AnyBody, Param, Expr

structure FieldDecl where
  name : String
  ty : TypeExpr
  deriving Repr

structure FnItem where
  kind : FnKind
  name : String
  selfParam : Bool
  params : List Param
  ret : TypeExpr
  body : Block
  deriving Repr

inductive Payload where
  | none
  | positional (tys : List TypeExpr)
  | named (fields : List FieldDecl)
  deriving Repr

structure CtorDecl where
  name : String
  payload : Payload
  deriving Repr

inductive TypeDef where
  | atoms
  | variant (ctors : List CtorDecl)
  | alias (t : TypeExpr)
  deriving Repr

structure Refinement where
  spec : Path
  map : Path
  deriving Repr

inductive ModelEntry where
  | atoms (ty : String) (atoms : List String)
  | const (name : String) (value : Expr)
  | set (key : String) (value : Expr)
  | spec (spec : Path)
  | refines (refinements : List Refinement)
  | handler (iface handler : String)
  deriving Repr

inductive Given where
  | type (name : String) (ty : TypeExpr)
  | const (name : String) (value : Expr)
  deriving Repr

structure OpDecl where
  name : String
  selfParam : Bool
  params : List Param
  ret : TypeExpr
  /-- A read of the handler (`fn m(&self)`, `action m(&self)`, `spec fn`): it leaves the
  handler as it is, so it is not an operation. -/
  read : Bool := false
  deriving Repr

inductive Item where
  | use (module : List String) (alias : Option String) (givens : List Given)
  | const (name : String) (ty : TypeExpr) (value : Option Expr)
  | type (name : String) (def_ : TypeDef)
  | struct (name : String) (fields : List FieldDecl) (derived : List FnItem)
  | impl (ty : String) (items : List FnItem)
  | fn (f : FnItem)
  | spec (name : String) (entries : List ModelEntry)
  | model (name : String) (base : Option String) (entries : List ModelEntry)
  | interface (name : String) (ops : List OpDecl)
  deriving Repr

structure File where
  items : List Item
  deriving Repr

end Pipeline.Surface
