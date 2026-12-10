import Lean.Data.Json

/-!
# `spock_ir`, mirrored

The IR the Spock engine runs (`crates/spock_ir/src/lib.rs`), constructor for constructor, so
that a Lean evaluator can be diffed against the engine. Ids are indices (`Nat`); spans are
dropped. Machine integers (`BitVec`) are kept as raw JSON for now: four corpus models use them.
-/

namespace SpockIR

open Lean (Json)

/-- A raw JSON field as Lean source, for programs written out as Lean terms (`spockcert
--lean`). Nothing that a certificate check reads is raw JSON. -/
instance : Repr Json := ⟨fun j _ =>
  .text s!"((Lean.Json.parse {repr j.compress}).toOption.getD Lean.Json.null)"⟩

abbrev TyId := Nat
abbrev TypeId := Nat
abbrev ConstId := Nat
abbrev FnId := Nat
abbrev ActionId := Nat
abbrev LocalId := Nat

/-- `spock_ir::Type`. -/
inductive Ty where
  | bool
  | int
  | range (lo hi : ConstId)
  | nat
  | defn (t : TypeId)
  | set (elem : TyId)
  | map (key val : TyId)
  | seq (elem : TyId)
  | tuple (elems : List TyId)
  | bitvec (raw : Json)
  deriving Repr

structure Field where
  name : String
  ty : TyId
  deriving Repr

structure Ctor where
  name : String
  fields : List Field
  deriving Repr

inductive TypeDefKind where
  | struct (fields : List Field)
  | variant (ctors : List Ctor)
  | atoms (names : List String)
  | abstract
  deriving Repr

structure TypeDef where
  name : String
  kind : TypeDefKind
  deriving Repr

structure Local where
  name : String
  ty : TyId
  deriving Repr

inductive UnOp where
  | not | neg
  deriving DecidableEq, Repr

inductive BinOp where
  | and | or | implies | eq | ne | lt | le | gt | ge | add | sub | mul | div | rem
  | union | intersect | diff | mem | subset | concat
  deriving DecidableEq, Repr

inductive Builtin where
  | len | keys | hasKey | remove | rangeSet | rangeSetExcl | unionAll | subsets | maps | push
  | head | tail | slice | elements | min | max | toNat | defined
  | bitvec (raw : Json)
  deriving Repr

inductive Pattern where
  | wild
  | bind (l : LocalId)
  | bool (b : Bool)
  | int (n : Int)
  | atom (t : TypeId) (i : Nat)
  | ctor (t : TypeId) (i : Nat) (args : List Pattern)
  | tuple (elems : List Pattern)
  | or (alts : List Pattern)
  | bitvec (raw : Json)
  deriving Repr

mutual
  /-- `spock_ir::Expr`: a kind and its type. -/
  inductive Expr where
    | mk (kind : ExprKind) (ty : TyId)

  inductive Domain where
    | set (e : Expr)
    | type (t : TyId)
    /-- A sequence's elements in order, duplicates kept (F0012). -/
    | seq (e : Expr)

  inductive PathStep where
    | field (i : Nat)
    | component (i : Nat)
    | index (e : Expr)

  inductive ExprKind where
    | bool (b : Bool)
    | int (n : Int)
    | atom (t : TypeId) (i : Nat)
    | const (c : ConstId)
    | local_ (l : LocalId)
    | field (e : Expr) (i : Nat)
    | component (e : Expr) (i : Nat)
    | index (e k : Expr)
    | unary (op : UnOp) (e : Expr)
    | binary (op : BinOp) (a b : Expr)
    | builtin (b : Builtin) (args : List Expr)
    | call (f : FnId) (args : List Expr)
    | ite (c t e : Expr)
    | match_ (scrut : Expr) (arms : List (Pattern × Expr))
    | let_ (l : LocalId) (value body : Expr)
    | struct (t : TypeId) (fields : List Expr)
    | ctor (t : TypeId) (i : Nat) (args : List Expr)
    | tuple (elems : List Expr)
    | set (elems : List Expr)
    | seq (elems : List Expr)
    | map (entries : List (Expr × Expr))
    | update (base : Expr) (updates : List (List PathStep × Expr))
    | quant (exists_ : Bool) (binders : List (LocalId × Domain)) (body : Expr)
    | choose (l : LocalId) (d : Domain) (body : Expr)
    | setOf (binders : List (LocalId × Domain)) (filter : Option Expr) (value : Expr)
    | mapOf (l : LocalId) (d : Domain) (value : Expr)
    | seqOf (binders : List (LocalId × Domain)) (filter : Option Expr) (value : Expr)
    | sumOf (binders : List (LocalId × Domain)) (value : Expr)
    | enabled (a : ActionId) (args : List Expr)
    | bitvec (raw : Json)
end

deriving instance Repr for Expr, Domain, PathStep, ExprKind

/-- `spock_ir::Step`: the body of an action. -/
inductive Step where
  | yield (e : Expr)
  | stop
  | let_ (l : LocalId) (value : Expr) (k : Step)
  | oneOf (l : LocalId) (d : Domain) (k : Step)
  | any (branches : List Step)
  | ite (c : Expr) (t e : Step)
  | match_ (scrut : Expr) (arms : List (Pattern × Step))
  | bind (l : LocalId) (a : ActionId) (args : List Expr) (k : Step)
  | random (l : LocalId) (d : Domain) (outcome : Expr)
  deriving Repr

structure Const where
  name : String
  ty : TyId
  locals : List Local
  value : Option Expr
  deriving Repr

structure Function where
  name : String
  params : Nat
  locals : List Local
  ret : TyId
  body : Expr
  recursive : Bool
  deriving Repr

structure Action where
  name : String
  params : Nat
  locals : List Local
  body : Step
  deriving Repr

/-- `spock_ir::Fairness`: weak or strong fairness of `action(self, args)` for every combination
of the binders (locals of a frame of `locals` slots); a step counts when it changes the
function `changes` of the state, or the state. -/
structure Fairness where
  action : ActionId
  args : List Expr
  binders : List (LocalId × Domain)
  locals : Nat
  strong : Bool
  changes : Option FnId
  deriving Repr

/-- `spock_ir::Refinement`: the model refines the spec with actions `init` and `next` under
the mapping `map`, with the spec's fairness. -/
structure Refinement where
  map : FnId
  init : ActionId
  next : ActionId
  fairness : List Fairness
  deriving Repr

/-- `spock_ir::Model`. Temporal properties are kept as raw JSON: nothing here evaluates them.
Fairness is kept both raw (for the round trip) and decoded (`fair`), and so are the
refinements (`refinements`, absent from IR older than F0014). -/
structure Model where
  name : String
  init : ActionId
  next : ActionId
  hidden : List ActionId
  log : Option ActionId
  assumptions : List FnId
  invariants : List FnId
  inductive_ : List FnId
  stepProperties : List FnId
  constraints : List FnId
  stepConstraints : List FnId
  properties : Json
  fairness : Json
  symmetry : List TypeId
  view : Option FnId
  deadlock : Bool
  terminal : Option FnId
  fair : List Fairness
  refinements : List Refinement
  deriving Repr

structure Program where
  tys : Array Ty
  types : Array TypeDef
  consts : Array Const
  fns : Array Function
  actions : Array Action
  state : TypeId
  model : Model
  deriving Repr

/-- The model's own step properties. spock's front end also lists one synthesized function per
refinement (`refines m::spec via State::f`), which refinement checking owns. -/
def Program.ownStepProps (p : Program) : List FnId :=
  p.model.stepProperties.filter fun f => match p.fns[f]? with
    | some fn => !fn.name.startsWith "refines "
    | none => true

end SpockIR
