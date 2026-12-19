import Frame
import ModelScalar

/-! Independent interpretation of the resolved fragment. Resolution orders
fields by declaration and binds each call argument to its formal. No
checker, translated expression, recording state or search in these rules.
Values, finite collection primitives and the value environment are shared. -/
namespace F0029.Machine
open TypedTLA

/-- Source types keep the identity of each declaration. Only lowering
forgets names. The distinguished atom domain is the first binding. -/
inductive Shape where
  | bool | int | nat | atom | seqInt
  | named (key : String) (repr : Shape)
  | pair (left right : Shape)
  | sum (left right : Shape)
  | set (element : Shape)
  | map (key value : Shape)
  deriving DecidableEq, Repr

def Shape.core : Shape → Ty
  | .bool => .bool
  | .int | .nat => .int
  | .seqInt => .seq .int
  | .atom => .atom
  | .named _ t => t.core
  | .pair t u => .pair t.core u.core
  | .sum t u => .sum t.core u.core
  | .set t => .set t.core
  | .map k t => .map k.core t.core

def ofScalar : Raw.Scalar → Shape
  | .int => .int
  | .nat => .nat
  | .bool => .bool

def ofRaw : Raw.Ty → Shape
  | .scalar k => ofScalar k
  | .seqInt => .seqInt

def Shape.scalar? : Shape → Option Raw.Scalar
  | .int => some .int
  | .nat => some .nat
  | .bool => some .bool
  | _ => none

/-- The generic request is selected from the actual file and member.
It survives resolution, along with the instantiated lexical scope. -/
structure Target where
  graph : Surface.Graph
  key : Raw.Provider.Instance
  context : Raw.Provider.Context
  origin : Raw.Provider.Origin (Raw.Provider.specialize graph) key context

/-- The subset of the caller's parameters available to a scalar
argument, before any of the callee's formals come into scope. -/
structure Argument where
  value : Surface.Expr
  dst : Raw.Scalar
  params : List Surface.Param
  env : Raw.Env
  formals : Raw.Provider.Formals params env

inductive Site where
  | inline (e : Surface.Expr)
  | argument (actual : Argument)
  | instanceBody (target : Target)

def Site.raw : Site → Surface.Expr
  | .inline e => e
  | .argument a => a.value
  | .instanceBody t => t.context.body.value

def Site.hint : Site → Option Raw.Ty
  | .inline _ => none
  | .argument a => some (.scalar a.dst)
  | .instanceBody t => some (.scalar t.context.dst)

def Site.eval (ρ : ValEnv) : Site → EvalRes
  | .inline e => Raw.observeRaw (fun _ => false) false ρ e
  | .argument a => Raw.observeRaw (Raw.naturals a.env) (Raw.natHint (some (.scalar a.dst))) ρ a.value
  | .instanceBody t =>
    Raw.observeRaw (Raw.naturals t.context.env) (Raw.natHint (some (.scalar t.context.dst)))
      ρ t.context.body.value

/-- After resolution field positions are paths in a right-nested record.
An atom binder ranges over the selected declaration's labels in order. -/
inductive Term where
  | piece (site : Site)
  | widen (x : Term)
  | inl (other : Shape) (x : Term)
  | inr (other : Shape) (x : Term)
  | negate (x : Term)
  | conj (x y : Term)
  | disj (x y : Term)
  | brand (key : String) (e : Term)
  | ascribe (t : Shape) (e : Term)
  | union (left right : Term)
  | emptySet (element : Shape)
  | singleton (e : Term)
  | insert (element set : Term)
  | member (element set : Term)
  | join (x y : Term)
  | left (e : Term)
  | right (e : Term)
  | eq (x y : Term)
  | implies (x y : Term)
  | sub (x y : Term)
  | range (lo hi : Term)
  | lt (x y : Term)
  | add (x y : Term)
  | index (table key : Term)
  | update (table key value : Term)
  | len (table : Term)
  | atomAt (i : Nat)
  | emptyMap (k t : Shape)
  | times (a b : Term)
  | quot (a b : Term)
  | rem (a b : Term)
  | power (a : Term)
  | flatten (a : Term)
  | keys (a : Term)
  | allMaps (a b : Term)
  | collectSet (x : String) (d p a : Term)
  | pick (x : String) (d p : Term)
  | primary
  | carrier (key : String) (size : Nat)
  | diff (x y : Term)
  | inter (x y : Term)
  | card (e : Term)
  | select (test yes no : Term)
  | unbrand (key : String) (e : Term)
  | casesOnSum (e : Term) (x : String) (l : Term) (y : String) (r : Term)
  | bind (x : String) (v body : Term)
  | all (x : String) (d body : Term)
  | tabulate (x : String) (d body : Term)

-- Generated leaves use the same expression producer as source leaves.
def Term.name (x : String) := Term.piece (.inline (Raw.path ⟨x,default⟩ default default))
def Term.int (z : Int) := Term.piece (.inline (.mk (.int z) default))
def Term.flag (b : Bool) := Term.piece (.inline (.mk (.bool b) default))

inductive Step where
  | give (state : Term)
  | require (condition : Term) (tail : Step)
  | call (method formal : String) (param : Shape) (argument : Term) (body : Step)
  | letVal (x : String) (value : Term) (body : Step)
  | either (first second : Step)
  | over (x : String) (domain : Term) (body : Step)

def domain : List Nat → List Val
  | [] => []
  | k :: ks => canonSet (.atom k :: domain ks)

def every (f : Val → EvalRes) : List Val → EvalRes
  | [] => .ok (.bool true)
  | v :: vs =>
    match f v with
    | .ok (.bool false) => .ok (.bool false)
    | .ok (.bool true) => every f vs
    | _ => .err

def rows (f : Val → EvalRes) : List Val → Option (List (Val × Val))
  | [] => some []
  | v :: vs =>
    match f v, rows f vs with
    | .ok w, some rest => some ((v,w) :: rest)
    | _, _ => none

def buildSet (p f : Val → EvalRes) : List Val → Option (List Val)
  | [] => some []
  | x :: xs => match p x with
    | .ok (.bool false) => buildSet p f xs
    | .ok (.bool true) => match f x, buildSet p f xs with
      | .ok y, some ys => some (y :: ys)
      | _, _ => none
    | _ => none

def selectFirst (p : Val → EvalRes) : List Val → EvalRes
  | [] => .err
  | x :: xs => match p x with
    | .ok (.bool false) => selectFirst p xs
    | .ok (.bool true) => .ok x
    | _ => .err

def Term.eval (n : Nat) (ρ : ValEnv) : Term → EvalRes
  | .piece p => p.eval ρ
  | .widen e => e.eval n ρ
  | .inl _ a => match a.eval n ρ with | .ok v => .ok (.inl v) | .err => .err
  | .inr _ a => match a.eval n ρ with | .ok v => .ok (.inr v) | .err => .err
  | .negate a => match a.eval n ρ with | .ok (.bool b) => .ok (.bool (!b)) | _ => .err
  | .conj a b =>
    match a.eval n ρ with
    | .ok (.bool false) => .ok (.bool false)
    | .ok (.bool true) => match b.eval n ρ with | .ok (.bool v) => .ok (.bool v) | _ => .err
    | _ => .err
  | .disj a b =>
    match a.eval n ρ with
    | .ok (.bool true) => .ok (.bool true)
    | .ok (.bool false) => match b.eval n ρ with | .ok (.bool v) => .ok (.bool v) | _ => .err
    | _ => .err
  | .brand _ e | .ascribe _ e => e.eval n ρ
  | .union a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok (.set xs), .ok (.set ys) => .ok (.set (canonSet (xs ++ ys)))
    | _, _ => .err
  | .emptySet _ => .ok (.set [])
  | .singleton e =>
    match e.eval n ρ with
    | .ok v => .ok (.set [v])
    | .err => .err
  | .insert e s =>
    match e.eval n ρ, s.eval n ρ with
    | .ok v, .ok (.set xs) => .ok (.set (canonSet (v :: xs)))
    | _, _ => .err
  | .member e s =>
    match e.eval n ρ, s.eval n ρ with
    | .ok v, .ok (.set xs) => .ok (.bool (decide (v ∈ xs)))
    | _, _ => .err
  | .join a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok x, .ok y => .ok (.pair x y)
    | _, _ => .err
  | .left a => match a.eval n ρ with | .ok (.pair v _) => .ok v | _ => .err
  | .right a => match a.eval n ρ with | .ok (.pair _ v) => .ok v | _ => .err
  | .eq a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok x, .ok y => .ok (.bool (decide (x = y)))
    | _, _ => .err
  | .implies a b =>
    match a.eval n ρ with
    | .ok (.bool false) => .ok (.bool true)
    | .ok (.bool true) => match b.eval n ρ with | .ok (.bool v) => .ok (.bool v) | _ => .err
    | _ => .err
  | .sub a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok (.int x), .ok (.int y) => Raw.literal (x-y)
    | _, _ => .err
  | .range a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok (.int x), .ok (.int y) => .ok (.set (makeRangeSet x y))
    | _, _ => .err
  | .lt a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok (.int x), .ok (.int y) => .ok (.bool (decide (x < y)))
    | _, _ => .err
  | .add a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok (.int x), .ok (.int y) => Raw.literal (x+y)
    | _, _ => .err
  | .index a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok (.map m), .ok k => match mapLookup m k with | some v => .ok v | none => .err
    | _, _ => .err
  | .update a b c =>
    match a.eval n ρ, b.eval n ρ, c.eval n ρ with
    | .ok (.map m), .ok k, .ok v => .ok (.map (updateMapEntries m k v))
    | _, _, _ => .err
  | .len a =>
    match a.eval n ρ with
    | .ok (.map m) => .ok (.int (canonSet (mapDomain m)).length)
    | _ => .err
  | .atomAt i => .ok (.atom i)
  | .emptyMap _ _ => .ok (.map [])
  | .times a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok (.int x), .ok (.int y) => Raw.literal (x*y)
    | _, _ => .err
  | .quot a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok (.int x), .ok (.int y) => if y = 0 then .err else Raw.literal (Int.tdiv x y)
    | _, _ => .err
  | .rem a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok (.int x), .ok (.int y) => if y = 0 then .err else Raw.literal (Int.tmod x y)
    | _, _ => .err
  | .power a =>
    match a.eval n ρ with
    | .ok (.set xs) => .ok (.set (powersetVals (canonSet xs)))
    | _ => .err
  | .flatten a =>
    match a.eval n ρ with
    | .ok (.set xs) => match flattenSets xs with | some vs => .ok (.set (canonSet vs)) | none => .err
    | _ => .err
  | .keys a =>
    match a.eval n ρ with
    | .ok (.map xs) => .ok (.set (canonSet (mapDomain xs)))
    | _ => .err
  | .allMaps a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok (.set xs), .ok (.set ys) => .ok (.set (mapsVals (canonSet xs) (canonSet ys)))
    | _, _ => .err
  | .collectSet x d p a =>
    match d.eval n ρ with
    | .ok (.set vs) =>
      match buildSet (fun v => p.eval n (ρ.extend x v)) (fun v => a.eval n (ρ.extend x v)) vs with
      | some xs => .ok (.set (canonSet xs))
      | none => .err
    | _ => .err
  | .pick x d p =>
    match d.eval n ρ with
    | .ok (.set vs) => selectFirst (fun v => p.eval n (ρ.extend x v)) (sortVals vs)
    | _ => .err
  | .primary => .ok (.set (domain (List.range n)))
  | .carrier _ count => .ok (.set (domain (List.range count)))
  | .diff a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok (.set xs), .ok (.set ys) => .ok (.set (canonSet (xs.filter fun x => decide (x ∉ ys))))
    | _, _ => .err
  | .inter a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok (.set xs), .ok (.set ys) => .ok (.set (canonSet (xs.filter fun x => decide (x ∈ ys))))
    | _, _ => .err
  | .card a =>
    match a.eval n ρ with
    | .ok (.set xs) => .ok (.int ((canonSet xs).length : Int))
    | _ => .err
  | .select c a b =>
    match c.eval n ρ with
    | .ok (.bool true) => a.eval n ρ
    | .ok (.bool false) => b.eval n ρ
    | _ => .err
  | .unbrand _ e => e.eval n ρ
  | .casesOnSum e x l y r =>
    match e.eval n ρ with
    | .ok (.inl v) => l.eval n (ρ.extend x v)
    | .ok (.inr v) => r.eval n (ρ.extend y v)
    | _ => .err
  | .bind x e b =>
    match e.eval n ρ with
    | .ok v => b.eval n (ρ.extend x v)
    | .err => .err
  | .all x d b =>
    match d.eval n ρ with
    | .ok (.set xs) => every (fun v => b.eval n (ρ.extend x v)) (sortVals xs)
    | _ => .err
  | .tabulate x d b =>
    match d.eval n ρ with
    | .ok (.set xs) =>
      match rows (fun v => b.eval n (ρ.extend x v)) (canonSet xs) with
      | some kvs => .ok (.map (sortEntries kvs))
      | none => .err
    | _ => .err

abbrev Outcomes := List Val × Bool

def together (r s : Outcomes) : Outcomes := (r.1 ++ s.1, r.2 || s.2)

def collect (f : Val → Outcomes) : List Val → Outcomes
  | [] => ([], false)
  | v :: vs => together (f v) (collect f vs)

def Step.run (n : Nat) (ρ : ValEnv) : Step → Outcomes
  | .give s => match s.eval n ρ with | .ok v => ([v],false) | .err => ([],true)
  | .require e b =>
    match e.eval n ρ with
    | .ok (.bool true) => b.run n ρ
    | .ok (.bool false) => ([],false)
    | _ => ([],true)
  | .letVal x arg b | .call _ x _ arg b =>
    match arg.eval n ρ with
    | .ok v => b.run n (ρ.extend x v)
    | .err => ([],true)
  | .either a b => together (a.run n ρ) (b.run n ρ)
  | .over x d b =>
    match d.eval n ρ with
    | .ok (.set xs) => collect (fun v => b.run n (ρ.extend x v)) (sortVals xs)
    | _ => ([],true)

end F0029.Machine
