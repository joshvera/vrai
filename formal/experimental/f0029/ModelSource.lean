import Frame
import TypedTLA.Mode

/-! Independent interpretation of the resolved fragment. Resolution orders
fields by declaration and binds each call argument to its formal. No
checker, translated expression, recording state or search in these rules.
Values, finite collection primitives and the value environment are shared. -/
namespace F0029.Machine
open TypedTLA

/-- Source types keep the identity of each declaration. Only lowering
forgets names. The distinguished atom domain is the first binding. -/
inductive Shape where
  | bool | int | atom
  | named (key : String) (repr : Shape)
  | pair (left right : Shape)
  | sum (left right : Shape)
  | set (element : Shape)
  | map (key value : Shape)
  deriving DecidableEq, Repr

def Shape.core : Shape → Ty
  | .bool => .bool
  | .int => .int
  | .atom => .atom
  | .named _ t => t.core
  | .pair t u => .pair t.core u.core
  | .sum t u => .sum t.core u.core
  | .set t => .set t.core
  | .map k t => .map k.core t.core

/-- After resolution field positions are paths in a right-nested record.
An atom binder ranges over the selected declaration's labels in order. -/
inductive Term where
  | name (x : String)
  | int (n : Int)
  | flag (b : Bool)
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
  | add (x y : Term)
  | index (table key : Term)
  | update (table key value : Term)
  | len (table : Term)
  | all (x : String) (body : Term)
  | tabulate (x : String) (body : Term)

inductive Step where
  | give (state : Term)
  | require (condition : Term) (tail : Step)
  | call (method formal : String) (argument : Term) (body : Step)
  | either (first second : Step)
  | over (x : String) (domain : Term) (body : Step)
  | each (x : String) (body : Step)

def number (z : Int) : EvalRes :=
  if -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807 then .ok (.int z) else .err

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

def Term.eval (n : Nat) (ρ : ValEnv) : Term → EvalRes
  | .name x => match ρ x with | some v => .ok v | none => .err
  | .int z => number z
  | .flag b => .ok (.bool b)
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
    | .ok (.int x), .ok (.int y) => number (x-y)
    | _, _ => .err
  | .range a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok (.int x), .ok (.int y) => .ok (.set (makeRangeSet x y))
    | _, _ => .err
  | .add a b =>
    match a.eval n ρ, b.eval n ρ with
    | .ok (.int x), .ok (.int y) => number (x+y)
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
  | .all x b => every (fun v => b.eval n (ρ.extend x v)) (sortVals (domain (List.range n)))
  | .tabulate x b =>
    match rows (fun v => b.eval n (ρ.extend x v)) (canonSet (domain (List.range n))) with
    | some kvs => .ok (.map (sortEntries kvs))
    | none => .err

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
  | .call _ x arg b =>
    match arg.eval n ρ with
    | .ok v => b.run n (ρ.extend x v)
    | .err => ([],true)
  | .either a b => together (a.run n ρ) (b.run n ρ)
  | .over x d b =>
    match d.eval n ρ with
    | .ok (.set xs) => collect (fun v => b.run n (ρ.extend x v)) (sortVals xs)
    | _ => ([],true)
  | .each x b => collect (fun v => b.run n (ρ.extend x v)) (sortVals (domain (List.range n)))

end F0029.Machine
