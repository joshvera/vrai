import Pipeline.Surface.Meaning

/-!
# Hoisting the literals that hold permuted atoms

The evaluator under a symmetry refuses a literal atom of a permuted type, and the front ends
write a type's domain, and a model's constant, as a literal. `hoistModel` replaces every
maximal literal that holds an atom of a permuted block (a set of atoms, the quorums) by a
constant, one per value: the model, the spec and the mapping then name one list of constants
(`SymModel`, `IR.SymRefine`). Like the front ends, `hoist` is a definition, not a theorem. A
constant that the symmetry does not fix (a literal that names one atom of a permuted type) is
rejected by the check (`tableOk`), never trusted.
-/

namespace Pipeline.Surface

/-- A literal: built from constants alone. -/
def isLit : TExpr → Bool
  | .boolLit _ | .intLit _ | .atomLit _ | .setEmpty | .mapEmpty => true
  | .pair a b | .setInsert a b => isLit a && isLit b
  | .inl a | .inr a => isLit a
  | .mapUpdate m k v => isLit m && isLit k && isLit v
  | _ => false

/-- The literal holds an atom from `lo` on: an atom of a permuted block. -/
def litPerm (lo : Nat) : TExpr → Bool
  | .atomLit a => lo ≤ a
  | .pair a b | .setInsert a b => litPerm lo a || litPerm lo b
  | .inl a | .inr a => litPerm lo a
  | .mapUpdate m k v => litPerm lo m || litPerm lo k || litPerm lo v
  | _ => false

/-- The constants made so far: value, name and literal. -/
abbrev Consts := List (TypedTLA.Val × String × TExpr)

/-- A rewriting that makes constants. -/
abbrev Hoist (α : Type) := Consts → α × Consts

/-- The constant for a literal: the one with its value, or a new one. -/
def constFor (e : TExpr) : Hoist TExpr := fun tbl =>
  match TypedTLA.eval (fun _ => none) e with
  | .ok v => match tbl.find? (fun c => eqBy TypedTLA.Val.cmp c.1 v) with
    | some c => (.var c.2.1, tbl)
    | none => let x := s!"const.{tbl.length}"; (.var x, tbl ++ [(v, x, e)])
  | .err => (e, tbl)

namespace Hoist

def map1 {α β : Type} (c : α → β) (a : Hoist α) : Hoist β := fun t =>
  let r := a t; (c r.1, r.2)

def map2 {α β γ : Type} (c : α → β → γ) (a : Hoist α) (b : Hoist β) : Hoist γ := fun t =>
  let r := a t; let q := b r.2; (c r.1 q.1, q.2)

def map3 {α β γ δ : Type} (c : α → β → γ → δ) (a : Hoist α) (b : Hoist β) (d : Hoist γ) :
    Hoist δ := fun t =>
  let r := a t; let q := b r.2; let p := d q.2; (c r.1 q.1 p.1, p.2)

end Hoist

open Hoist in
/-- Replace the maximal literals that hold an atom of a permuted block by constants. -/
def hoistE (lo : Nat) (e : TExpr) : Hoist TExpr :=
  if isLit e && litPerm lo e then constFor e else
  match e with
  | .not a => map1 .not (hoistE lo a)
  | .bvNot a => map1 .bvNot (hoistE lo a)
  | .fst a => map1 .fst (hoistE lo a)
  | .snd a => map1 .snd (hoistE lo a)
  | .inl a => map1 .inl (hoistE lo a)
  | .inr a => map1 .inr (hoistE lo a)
  | .mapDom a => map1 .mapDom (hoistE lo a)
  | .setCard a => map1 .setCard (hoistE lo a)
  | .bigUnion a => map1 .bigUnion (hoistE lo a)
  | .powerset a => map1 .powerset (hoistE lo a)
  | .head a => map1 .head (hoistE lo a)
  | .tail a => map1 .tail (hoistE lo a)
  | .seqLen a => map1 .seqLen (hoistE lo a)
  | .and a b => map2 .and (hoistE lo a) (hoistE lo b)
  | .or a b => map2 .or (hoistE lo a) (hoistE lo b)
  | .imp a b => map2 .imp (hoistE lo a) (hoistE lo b)
  | .eq a b => map2 .eq (hoistE lo a) (hoistE lo b)
  | .add a b => map2 .add (hoistE lo a) (hoistE lo b)
  | .sub a b => map2 .sub (hoistE lo a) (hoistE lo b)
  | .mul a b => map2 .mul (hoistE lo a) (hoistE lo b)
  | .div a b => map2 .div (hoistE lo a) (hoistE lo b)
  | .mod a b => map2 .mod (hoistE lo a) (hoistE lo b)
  | .lt a b => map2 .lt (hoistE lo a) (hoistE lo b)
  | .le a b => map2 .le (hoistE lo a) (hoistE lo b)
  | .bvArith m op a b => map2 (.bvArith m op) (hoistE lo a) (hoistE lo b)
  | .bvDivRem r a b => map2 (.bvDivRem r) (hoistE lo a) (hoistE lo b)
  | .bvBitwise op a b => map2 (.bvBitwise op) (hoistE lo a) (hoistE lo b)
  | .bvCmp s a b => map2 (.bvCmp s) (hoistE lo a) (hoistE lo b)
  | .letIn x a b => map2 (.letIn x) (hoistE lo a) (hoistE lo b)
  | .pair a b => map2 .pair (hoistE lo a) (hoistE lo b)
  | .setInsert a b => map2 .setInsert (hoistE lo a) (hoistE lo b)
  | .rangeSet a b => map2 .rangeSet (hoistE lo a) (hoistE lo b)
  | .mem a b => map2 .mem (hoistE lo a) (hoistE lo b)
  | .setUnion a b => map2 .setUnion (hoistE lo a) (hoistE lo b)
  | .setInter a b => map2 .setInter (hoistE lo a) (hoistE lo b)
  | .setDiff a b => map2 .setDiff (hoistE lo a) (hoistE lo b)
  | .setMaps a b => map2 .setMaps (hoistE lo a) (hoistE lo b)
  | .mapIdx a b => map2 .mapIdx (hoistE lo a) (hoistE lo b)
  | .seqAppend a b => map2 .seqAppend (hoistE lo a) (hoistE lo b)
  | .seqIdx a b => map2 .seqIdx (hoistE lo a) (hoistE lo b)
  | .forallIn x a b => map2 (.forallIn x) (hoistE lo a) (hoistE lo b)
  | .existsIn x a b => map2 (.existsIn x) (hoistE lo a) (hoistE lo b)
  | .mapOf x a b => map2 (.mapOf x) (hoistE lo a) (hoistE lo b)
  | .choose x a b => map2 (.choose x) (hoistE lo a) (hoistE lo b)
  | .ite a b c => map3 .ite (hoistE lo a) (hoistE lo b) (hoistE lo c)
  | .mapUpdate a b c => map3 .mapUpdate (hoistE lo a) (hoistE lo b) (hoistE lo c)
  | .comp x a b c => map3 (.comp x) (hoistE lo a) (hoistE lo b) (hoistE lo c)
  | .matchSum a x b y c => map3 (.matchSum · x · y ·) (hoistE lo a) (hoistE lo b) (hoistE lo c)
  | e => fun t => (e, t)

/-- `hoistE` on each of a list. -/
def hoistEs (lo : Nat) : List TExpr → Hoist (List TExpr)
  | [] => fun t => ([], t)
  | e :: es => Hoist.map2 List.cons (hoistE lo e) (hoistEs lo es)

mutual
/-- `hoistE` on the expressions of an action. -/
def hoistA (lo : Nat) : TAction → Hoist TAction
  | .ret e => Hoist.map1 .ret (hoistE lo e)
  | .letAct x e a => Hoist.map2 (.letAct x) (hoistE lo e) (hoistA lo a)
  | .req c a => Hoist.map2 .req (hoistE lo c) (hoistA lo a)
  | .any bs => Hoist.map1 .any (hoistAs lo bs)
  | .oneOf x d a => Hoist.map2 (.oneOf x) (hoistE lo d) (hoistA lo a)
def hoistAs (lo : Nat) : List TAction → Hoist (List TAction)
  | [] => fun t => ([], t)
  | a :: as => Hoist.map2 List.cons (hoistA lo a) (hoistAs lo as)
end

/-- `hoistA` on the actions of a list of fairness conditions. -/
def hoistFair (lo : Nat) : List Fair → Hoist (List Fair)
  | [] => fun t => ([], t)
  | f :: fs => Hoist.map2 (fun a fs => ⟨f.strong, a⟩ :: fs) (hoistA lo f.act) (hoistFair lo fs)

/-- `hoistE` and `hoistA` on the parts of a model that `Safe` and `Refines` read. The mode
(`Model.cfg`) is the model's. Constraints, step properties and a terminal predicate stay as
they are: the checks on representatives reject a model that has them (`Model.plain`). -/
def hoistModel (lo : Nat) (M : Model) : Hoist Model := fun t =>
  let as := hoistEs lo M.assumes t
  let i := hoistA lo M.init as.2
  let n := hoistA lo M.next i.2
  let is := hoistEs lo M.invs n.2
  let fs := hoistFair lo M.fairness is.2
  ({ M with assumes := as.1, init := i.1, next := n.1, invs := is.1, fairness := fs.1 }, fs.2)

end Pipeline.Surface
