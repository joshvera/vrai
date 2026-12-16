import Pipeline.Constrained
import TypedTLA.Symmetry

/-! Experimental F0023. Check the full finite graph of a translated model before
quotienting it. Search supplies an untrusted cover. No reduced search, positive
safety result, or Rust permutation table is an input to this test. -/
namespace Pipeline.Ledger.Symmetry
open TypedTLA

/-- Adjacent transpositions generate each symmetric group. They include
Spock's first swap and their product gives its rotation. -/
abbrev Swap := Nat × Nat

def generators (blocks : List (Nat × Nat)) : List Swap :=
  blocks.flatMap fun (b,n) =>
    (List.range (n-1)).map fun i => (atomOf b i, atomOf b (i+1))

mutual
def exchange (g : Swap) : Val → Val
  | .atom a => .atom (if a == g.1 then g.2 else if a == g.2 then g.1 else a)
  | .pair x y => .pair (exchange g x) (exchange g y)
  | .inl x => .inl (exchange g x)
  | .inr x => .inr (exchange g x)
  | .seq xs => .seq (many g xs)
  | .set xs => .set (canonSet (many g xs))
  | .map xs => .map (sortEntries (entries g xs))
  | x => x
def many (g : Swap) : List Val → List Val
  | [] => []
  | x :: xs => exchange g x :: many g xs
def entries (g : Swap) : List (Val × Val) → List (Val × Val)
  | [] => []
  | (k,v) :: xs => (exchange g k, exchange g v) :: entries g xs
end

/-- Compare every predicate separately. Even two identical errors fail. -/
def agrees (M : Model) (a b : ValEnv) (p : Expr) : Bool :=
  match M.ev a p, M.ev b p with
  | .ok (.bool x), .ok (.bool y) => x == y
  | _, _ => false

def stateTests (M : Model) (s u : Val) : Bool :=
  (M.invs ++ M.constraints ++ M.terminal.toList).all (agrees M (Model.env s) (Model.env u))

def image (g : Swap) (xs ys : List Val) : Bool :=
  xs.all fun x => memB (exchange g x) ys && eqBy Val.cmp (exchange g (exchange g x)) x

def actionTests (M : Model) (g : Swap) (s u : Val) (a : Action) : Bool :=
  let x := M.evA (Model.env s) a
  let y := M.evA (Model.env u) a
  !x.2 && !y.2 && image g x.1 y.1

/-- Also check the raw candidates, including excluded successors on which
SafeC checks invariants, and the directed step predicates with both endpoints renamed. -/
def rawTests (M : Model) (g : Swap) (s : Val) : Bool :=
  let u := exchange g s
  actionTests M g s u M.next &&
  M.fairness.all (fun f => actionTests M g s u f.act) &&
  (M.evA (Model.env s) M.next).1.all fun v =>
    let w := exchange g v
    (M.stepProps ++ M.stepConstraints).all (agrees M (Model.env2 s v) (Model.env2 u w)) &&
    (M.inModel s v == some true || stateTests M v w)

def closed (M : Model) (t : VTree) : Bool :=
  !(initsC M).isEmpty && (initsC M).all (fun s => t.mem s) &&
  t.all fun s => (succsC M s).all fun v => t.mem v

def stable (M : Model) (t : VTree) (g : Swap) : Bool :=
  (initsC M).all (fun s => memB (exchange g s) (initsC M)) &&
  t.all fun s =>
    let u := exchange g s
    t.mem u && eqBy Val.cmp (exchange g u) s &&
    ((succsC M s).all fun v => memB (exchange g v) (succsC M u)) &&
    (checkAtC M t s == checkAtC M t u)

def initialTests (M : Model) (g : Swap) : Bool :=
  let i := M.evA (fun _ => none) M.init
  !i.2 && image g i.1 i.1 && i.1.all fun s => stateTests M s (exchange g s)

def check (M : Model) (t : VTree) (gs : List Swap) : Bool :=
  !gs.isEmpty && M.assumes.all (fun e => isTrue (M.ev (fun _ => none) e)) &&
  closed M t && gs.all fun g =>
    initialTests M g && (t.all fun s => stateTests M s (exchange g s)) &&
    t.all (rawTests M g) && stable M t g

end Pipeline.Ledger.Symmetry
