import InductionClaims
import ParametricLogic

/- Propose equations, logical obligations and proof terms from the
resolved expressions. The kernel checks the equations against actual
source evaluation at symbolic size. No names from the input are spliced. -/
namespace F0029.Induction.Parametric
open Columns Machine TypedTLA

structure Test where
  raw : String
  claim : String
  proof : String

abbrev Locals := List (String × String)

def localKey (env : Locals) : Machine.Term → Build String
  | .piece (.inline (.mk (.path ⟨[x],_⟩) _)) =>
    match env.lookup x.text with
    | some k => .ok k
    | none => .error "unknown index"
  | _ => .error "expected index binder"

def valOf (e : Machine.Term) : Build Val := do
  let .ok v := fixed 0 [] e | throw "expected closed value"
  return v

def testRead (env : Locals) (a b : Machine.Term) (member : Bool) : Build Test := do
  let .index _ k := a | throw "expected table read"
  let i ← localKey env k
  let (value,op,cond,lemmaName) ← if member then do
    let .set vs ← valOf b | throw "expected fixed set"
    let xs := list (← vs.mapM literal)
    pure (xs,"memR", "∈", "mem")
  else do pure (← literal (← valOf b),"eqR","=","eq")
  let rhs := if member then app "Val.set" value else value
  let get := "(ofOpt (mapLookup m v" ++ i ++ "))"
  return ⟨app op get (app "EvalRes.ok" rhs),prop ("f i" ++ i) cond value,
    "(Reflect." ++ lemmaName ++ " t i" ++ i ++ " " ++ value ++ ")"⟩

def connective (a b : Test) (conj : Bool) : Test :=
  ⟨app (if conj then "andR" else "orR") a.raw b.raw,
   prop a.claim (if conj then "∧" else "∨") b.claim,
   app (if conj then "Reflect.both" else "Reflect.either") a.proof b.proof⟩

partial def predicate (env : Locals) : Machine.Term → Build Test
  | .eq a b => testRead env a b false
  | .member a b => testRead env a b true
  | .conj a b => do pure (connective (← predicate env a) (← predicate env b) true)
  | .disj a b => do pure (connective (← predicate env a) (← predicate env b) false)
  | .negate e => do
    let a ← predicate env e
    return ⟨app "notR" a.raw,"(¬ " ++ a.claim ++ ")",app "Reflect.neg" a.proof⟩
  | .all x .primary e => do
    let i := toString env.length
    let a ← predicate ((x,i)::env) e
    let body := "(fun v" ++ i ++ " => " ++ a.raw ++ ")"
    return ⟨app "every" body "(sortVals (atoms n))",
      "(∀ i" ++ i ++ " : Fin n, " ++ a.claim ++ ")",
      "(Reflect.all (n := n) (g := " ++ body ++ ") (fun i" ++ i ++
        " => let v" ++ i ++ " := key i" ++ i ++ "; " ++ a.proof ++ "))"⟩
  | _ => throw "unsupported quantified predicate"

structure Branches where
  raw : String
  proof : Code
  obligations : Code

partial def branches (env : Locals) (path : List Bool) : Machine.Step → Build Branches
  | .letVal x a b | .call _ x _ a b => do
    branches ((x,← localKey env a)::env) path b
  | .either l r => do
    let a ← branches env (path ++ [false]) l
    let b ← branches env (path ++ [true]) r
    return ⟨app "together" a.raw b.raw, ["apply AllResults.both"] ++ a.proof ++ b.proof,
      a.obligations ++ b.obligations⟩
  | .require e (.give (.update _ k v)) => do
    let i ← localKey env k
    let a ← literal (← valOf v)
    let g ← predicate env e
    let name := suffixId "keep" path
    let vc := "theorem " ++ name ++ " {n : Nat} (f : Fin n → Val) (i0 : Fin n) " ++
      "(prior : invariant f) (enabled : " ++ g.claim ++ ") : invariant (write f i" ++ i ++
      " " ++ a ++ ") := by preserve_pair prior enabled"
    let post := "([Val.map (updateMapEntries m v" ++ i ++ " " ++ a ++ ")],false)"
    return ⟨app "reqR" g.raw post,
      ["refine Reflect.guard " ++ g.proof ++ " ?_", "intro enabled",
       "exact AllResults.give (asserted (reads n h) (t.store i" ++ i ++ " " ++ a ++
         ") (" ++ name ++ " f i0 prior enabled))"], [vc]⟩
  | _ => throw "expected guarded single-key write"

def generate (c : Checked g name) (steps : Bool) : Build (Code × Nat) := do
  let [.all x .primary (.all y .primary body)] := c.source.checks | throw "expected one binary universal"
  let p ← predicate [] (.all x .primary (.all y .primary body))
  let .give (.tabulate _ .primary e) := c.source.entry | throw "expected uniform initialization"
  let a ← literal (← valOf e)
  let .over z .primary action := c.source.plan.next | throw "expected one actor binding"
  let b ← branches [(z,"0")] [] action
  let count := b.obligations.length
  if steps then
    return (b.obligations ++ [
      "theorem step (n : Nat) (h : 0 < n) : Preservation (instanceAtSize n h) (represented n) ∧ " ++
      "Safety (instanceAtSize n h) (represented n) := by\n" ++
      "  apply advance (reads n h) (exactAt n h).terminal\n  intro m f t prior\n" ++
      "  rw [next_eq]\n  apply actors\n  intro i0\n  " ++ String.intercalate "\n  " b.proof],count)
  return ([
    "def invariant {n : Nat} (f : Fin n → Val) : Prop := " ++ p.claim,
    "theorem reads (n : Nat) (h : 0 < n) : Reads (instanceAtSize n h) (@invariant n) := by\n" ++
      "  intro m f t\n  refine Reflect.reads (r := " ++ p.raw ++ ") (by unfold Source.observations; rw [instanceSize]; kernel_rfl) ?_\n" ++
      "  exact " ++ p.proof,
    "theorem base (n : Nat) (h : 0 < n) : Initialization (instanceAtSize n h) (represented n) := by\n" ++
      "  apply start (reads n h) (a := " ++ a ++ ") (by kernel_rfl) (by kernel_rfl) (by unfold Source.initial; rw [instanceSize]; kernel_rfl)\n" ++
      "  simp [invariant]",
    "theorem next_eq (n : Nat) (h : 0 < n) (m : Entries) : " ++
      "(instanceAtSize n h).source.successors (.map m) = collect (fun v0 => " ++ b.raw ++
      ") (sortVals (atoms n)) := by\n  unfold Source.successors\n  rw [instanceSize]\n  kernel_rfl"
    ],count)

end F0029.Induction.Parametric
