import Frame
import TypedTLA.Mode

/-! Independent interpretation of the resolved fragment. Resolution orders
fields by declaration and binds each call argument to its formal. No
checker, translated expression, recording state or search in these rules.
Values, finite collection primitives and the value environment are shared. -/
namespace F0029.Machine
open TypedTLA

inductive Tag where
  | first | second | third

def Tag.value : Tag → Val
  | .first => .inl (.bool false)
  | .second => .inr (.inl (.bool false))
  | .third => .inr (.inr (.bool false))

/-- After resolution field positions are paths in a right-nested record.
An atom binder ranges over the selected declaration's labels in order. -/
inductive Term where
  | name (x : String)
  | int (n : Int)
  | flag (b : Bool)
  | tag (i : Tag)
  | join (x y : Term)
  | left (e : Term)
  | right (e : Term)
  | eq (x y : Term)
  | implies (x y : Term)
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
  | .tag i => .ok i.value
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
  | .each x b => collect (fun v => b.run n (ρ.extend x v)) (sortVals (domain (List.range n)))

end F0029.Machine
