import Lean
import Lia.Kernel

/-!
# Certificate data

`lia_data% "file"` reads the integer stream `spock-lia --lean` writes and elaborates it to a
closed term of type `Problem × Trie Atom × List Step`, built from constructors and raw literals
(long lists as `List.flatten` of chunks, to keep the kernel's recursion shallow). The decoding
is untrusted: the theorem is about the term it produces.
-/

namespace Lia

open Lean Elab Meta

private def chunk : Nat := 256

/-- `[x₁, …, xₙ] : List α`, chunked through `List.flatten` when long. -/
partial def mkList (α : Expr) (xs : Array Expr) : Expr :=
  let mk (ys : Array Expr) : Expr :=
    ys.foldr (fun y acc => mkApp3 (mkConst ``List.cons [0]) α y acc) (mkApp (mkConst ``List.nil [0]) α)
  if xs.size ≤ chunk then mk xs
  else
    let parts := (List.range ((xs.size + chunk - 1) / chunk)).toArray.map fun i =>
      mk (xs.extract (i * chunk) ((i + 1) * chunk))
    let listα := mkApp (mkConst ``List [0]) α
    mkApp2 (mkConst ``List.flatten [0]) α (mkList listα parts)

def mkInt (i : Int) : Expr :=
  match i with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

structure Reader where
  xs : Array Int
  pos : Nat := 0

abbrev RM := StateT Reader (Except String)

def next : RM Int := do
  let r ← get
  if h : r.pos < r.xs.size then
    set { r with pos := r.pos + 1 }
    return r.xs[r.pos]
  else throw "lia_data: unexpected end of data"

def nextNat : RM Nat := do return (← next).toNat

def natT : Expr := mkConst ``Nat
def intT : Expr := mkConst ``Int

def readNats (n : Nat) : RM Expr := do
  let mut a := #[]
  for _ in [0:n] do a := a.push (mkRawNatLit (← nextNat))
  return mkList natT a

def readAtom : RM Expr := do
  let n ← nextNat
  let pairT := mkApp2 (mkConst ``Prod [0, 0]) natT intT
  let mut a := #[]
  for _ in [0:n] do
    let v ← nextNat
    let c ← next
    a := a.push (mkApp4 (mkConst ``Prod.mk [0, 0]) natT intT (mkRawNatLit v) (mkInt c))
  let k ← next
  return mkApp2 (mkConst ``Atom.mk) (mkList pairT a) (mkInt k)

/-- A trie of `Expr` values as an `Expr` of type `Trie α`. -/
partial def trieExpr (α : Expr) : Trie Expr → Expr
  | .nil => mkApp (mkConst ``Trie.nil) α
  | .node v l r =>
    let ov := match v with
      | some e => mkApp2 (mkConst ``Option.some [0]) α e
      | none => mkApp (mkConst ``Option.none [0]) α
    mkApp4 (mkConst ``Trie.node) α ov (trieExpr α l) (trieExpr α r)

def readAll : RM Expr := do
  let nd ← nextNat
  let nk ← nextNat
  let mut defs : Trie Expr := .nil
  for _ in [0:nk] do
    let v ← nextNat
    let t ← nextNat
    match t with
    | 0 => defs := defs.insert F v (mkConst ``Def.free)
    | 1 => defs := defs.insert F v (mkApp (mkConst ``Def.atom) (← readAtom))
    | _ =>
      let na ← nextNat
      defs := defs.insert F v (mkApp (mkConst ``Def.and) (← readNats na))
  let nr ← nextNat
  let mut roots : Trie Expr := .nil
  for _ in [0:nr] do
    let i ← nextNat
    roots := roots.insert F i (mkRawNatLit (← nextNat))
  let problem := mkApp3 (mkConst ``Problem.mk) (trieExpr (mkConst ``Def) defs) (mkRawNatLit nd)
    (trieExpr (mkConst ``Nat) roots)
  let ne ← nextNat
  let mut extra : Trie Expr := .nil
  for j in [0:ne] do extra := extra.insert F (nd + j) (← readAtom)
  let ns ← nextNat
  let mut steps := #[]
  for _ in [0:ns] do
    let t ← nextNat
    let sid ← nextNat
    let nl ← nextNat
    let lits ← readNats nl
    if t == 0 then
      let nh ← nextNat
      let mut hs := #[]
      for _ in [0:nh] do
        match ← nextNat with
        | 0 => hs := hs.push (mkApp (mkConst ``Hint.db) (mkRawNatLit (← nextNat)))
        | 1 =>
          let v ← nextNat
          hs := hs.push (mkApp2 (mkConst ``Hint.gate) (mkRawNatLit v) (mkRawNatLit (← nextNat)))
        | _ => hs := hs.push (mkApp (mkConst ``Hint.root) (mkRawNatLit (← nextNat)))
      steps := steps.push (mkApp3 (mkConst ``Step.rup) (mkRawNatLit sid) lits (mkList (mkConst ``Hint) hs))
    else
      let mults ← readNats nl
      steps := steps.push (mkApp3 (mkConst ``Step.theory) (mkRawNatLit sid) lits mults)
  let atomT := mkConst ``Atom
  let stepT := mkConst ``Step
  let trieA := mkApp (mkConst ``Trie) atomT
  let listS := mkApp (mkConst ``List [0]) stepT
  let inner := mkApp4 (mkConst ``Prod.mk [0, 0]) trieA listS (trieExpr atomT extra) (mkList stepT steps)
  return mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Problem) (mkApp2 (mkConst ``Prod [0, 0]) trieA listS)
    problem inner

elab "lia_data% " s:str : term => do
  let txt ← IO.FS.readFile s.getString
  let mut xs : Array Int := #[]
  for line in txt.splitOn "\n" do
    for w in line.splitOn " " do
      if w ≠ "" then xs := xs.push w.toInt!
  match (readAll.run' { xs }) with
  | .ok e => return e
  | .error msg => throwError msg

/-- The certificate's claim, checked by the kernel. -/
abbrev Refutes (d : Problem × Trie Atom × List Step) : Prop :=
  checkK d.1 d.2.1 d.2.2 = true

theorem refutes_sound {d : Problem × Trie Atom × List Step} (h : Refutes d) :
    ∀ x σ, ¬ Models d.1 x σ :=
  check_sound (by rw [← checkK_eq]; exact h)

end Lia
