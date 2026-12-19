import InductionRules

/- Untrusted first-order symbolic evaluation. All expressions printed by
this module have to match the independent interpreter by kernel equality.
Only fixed syntax and natural positions enter the generated syntax. -/
namespace F0029.Induction.Columns
open Machine TypedTLA
abbrev Build := Except String

def list (xs : List String) := "[" ++ String.intercalate "," xs ++ "]"
def tuple (xs : List String) := "(" ++ String.intercalate "," xs ++ ")"
def atom (i : Nat) := "(Val.atom " ++ toString i ++ ")"
def prop (a op b : String) := "(" ++ a ++ " " ++ op ++ " " ++ b ++ ")"
def boolR (p : String) := "(.ok (.bool (decide " ++ p ++ ")))"
def app (f a : String) (b := "") := "(" ++ f ++ " " ++ a ++ " " ++ b ++ ")"

inductive Cell where
  | pair (l r : Cell)
  | table (items : List Cell)
  | set (xs : String) (bound : Nat)
  | elt (i : Nat)
  | value (s : String)
  | predicate (r p : String)
  | range (size : Nat)
  | choice (p : String) (a b : Cell)
  | card (xs : String)
  | checked (result : String)

partial def Cell.raw : Cell → String
  | .pair l r => app "Val.pair" l.raw r.raw
  | .table vs => app "Val.map" (list (vs.zipIdx.map fun (v,i) => tuple [atom i,v.raw]))
  | .set s _ => app "Val.set" s
  | .elt i => atom i
  | .value s => s
  | .range n => app "Val.set" (list ((List.range n).map atom))
  | .card xs => "(Val.int (canonSet " ++ xs ++ ").length)"
  | .choice p a b => "(if " ++ p ++ " then " ++ a.raw ++ " else " ++ b.raw ++ ")"
  -- Only return generation may bind the result after proving success.
  | .checked _ => "missingColumn"
  | .predicate _ p => app "Val.bool" (app "decide" p)

partial def Cell.fields : Cell → List String
  | .pair a b => a.fields ++ b.fields
  | .table vs => vs.flatMap Cell.fields
  | .set xs _ => [xs]
  | .choice p (.set a _) (.set b _) => ["(if " ++ p ++ " then " ++ a ++ " else " ++ b ++ ")"]
  | a => [a.raw]

def Cell.items : Cell → Build String
  | .set s _ => .ok s
  | .range n => .ok (list ((List.range n).map atom))
  | _ => .error "expected a set"

def Cell.test : Cell → Build (String × String)
  | .predicate r p => .ok (r,p)
  | _ => .error "expected a Boolean"

structure Schema where
  first : Nat
  other : List (String × Nat)

def schema (c : Checked g name) : Schema :=
  ⟨c.source.size, c.source.frame.header.domains.map fun d => (d.name.text,d.labels.length)⟩

def Schema.count (s : Schema) : Shape → Build Nat
  | .atom => .ok s.first
  | .named key .atom => (match (s.other.lookup key) with | some v => .ok v | none => .error "unresolved carrier")
  | _ => .error "non-atom carrier"

partial def skeleton (s : Schema) : Shape → Build Cell
  | .pair l r => return .pair (← skeleton s l) (← skeleton s r)
  | .map k v => return .table (List.replicate (← s.count k) (← skeleton s v))
  | .set k => return .set "" (← s.count k)
  | .seq .. => throw "sequence column"
  | _ => return .value ""

partial def types : Cell → List String
  | .pair a b => types a ++ types b
  | .table vs => vs.flatMap types
  | .set .. => ["List Val"]
  | _ => ["Val"]

partial def fill (v : Cell) : StateM (List String) Cell := do
  match v with
  | .pair a b => return .pair (← fill a) (← fill b)
  | .table vs => return .table (← vs.mapM fill)
  | _ =>
    let x := (← get).headD "missingColumn"
    modify List.tail
    if let .set _ n := v then return .set x n
    return .value x

def columns (s : Cell) : Cell :=
  let n := (types s).length
  let xs := (List.range n).map fun i =>
    "x" ++ String.join (List.replicate i ".2") ++ (if i+1 = n then "" else ".1")
  (fill s).run' xs

abbrev Env := List (String × Cell)
def binary (op : String) (a b : Cell) : Build Cell := do
  let (r,p) ← a.test
  let (s,q) ← b.test
  let logic := match op with | "andR" => "∧" | "orR" => "∨" | _ => "→"
  return .predicate (app op r s) (prop p logic q)

def primitive (p : String) := Cell.predicate (boolR p) p

def integer (p : Site) : Build String := do
  let .ok (.int k) := p.eval (fun _ => none) | throw "expected closed integer"
  return "(" ++ toString k ++ ")"

partial def symbolic (n : Nat) (ρ : Env) : Machine.Term → Build Cell
  | .piece (.inline (.mk (.path ⟨[x],_⟩) _)) =>
    (match (ρ.lookup x.text) with | some v => .ok v | none => .error "unbound variable")
  | .piece p => do
    match p.eval (fun _ => none) with
    | .ok (.bool b) => return .value (app "Val.bool" (toString b))
    | .ok (.int i) => return .value (app "Val.int" ("(" ++ toString i ++ ")"))
    | _ => throw "open scalar"
  | .brand _ a | .ascribe _ a | .unbrand _ a => symbolic n ρ a
  | .inl _ a => return .value (app "Val.inl" (← symbolic n ρ a).raw)
  | .inr _ a => return .value (app "Val.inr" (← symbolic n ρ a).raw)
  | .primary => return .range n
  | .carrier _ k => return .range k
  | .bind x a b => do symbolic n ((x,← symbolic n ρ a)::ρ) b
  | .join a b => return .pair (← symbolic n ρ a) (← symbolic n ρ b)
  | .left a => do
    let .pair v _ ← symbolic n ρ a | throw "left projection"
    return v
  | .right a => do
    let .pair _ v ← symbolic n ρ a | throw "right projection"
    return v
  | .len a => do
    let .table vs ← symbolic n ρ a | throw "length of non-total map"
    return .value (app "Val.int" (toString vs.length))
  | .add a (.piece p) => do
    let .value v ← symbolic n ρ a | throw "expected scalar read"
    return .checked (app "addLiteral" v (← integer p))
  | .sub (.piece p) a => do
    let .value v ← symbolic n ρ a | throw "expected scalar read"
    return .checked (app "subFrom" (← integer p) v)
  | .index a k => do
    let .table vs ← symbolic n ρ a | throw "expected total map"
    let .elt i ← symbolic n ρ k | throw "dynamic map index"
    let some v := vs[i]? | throw "map bound"
    return v
  | .update a k u => do
    let .table vs ← symbolic n ρ a | throw "update on non-map"
    let .elt i ← symbolic n ρ k | throw "dynamic update index"
    if i >= vs.length then throw "update outside domain"
    return .table (vs.set i (← symbolic n ρ u))
  | .select c a b => do
    let (_,p) ← (← symbolic n ρ c).test
    return .choice p (← symbolic n ρ a) (← symbolic n ρ b)
  | .union a b => do
    let l ← (← symbolic n ρ a).items
    let r ← (← symbolic n ρ b).items
    return .set (app "canonSet" (prop l "++" r)) 0
  | .diff a b => do
    let l ← (← symbolic n ρ a).items
    let r ← (← symbolic n ρ b).items
    return .set ("(canonSet (List.filter (fun z => decide (z ∉ " ++ r ++ ")) " ++ l ++ "))") 0
  | .inter a b => do
    let l ← (← symbolic n ρ a).items
    let r ← (← symbolic n ρ b).items
    return .set ("(canonSet (List.filter (fun z => decide (z ∈ " ++ r ++ ")) " ++ l ++ "))") 0
  | .tabulate x d b => do
    let .range k ← symbolic n ρ d | throw "non-carrier tabulation"
    return .table (← (List.range k).mapM fun j => symbolic n ((x,.elt j)::ρ) b)
  | .eq a b => do
    let u ← symbolic n ρ a
    let v ← symbolic n ρ b
    let p := prop u.raw "=" v.raw
    if let .card xs := u then
      if v.raw == app "Val.int" "(0)" then return .predicate (boolR p) (prop xs "=" "[]")
    return primitive p
  | .member a (.range (.piece lo) (.piece hi)) => do
    let xs := app "makeRangeSet" (← integer lo) (← integer hi)
    return primitive (prop (← symbolic n ρ a).raw "∈" xs)
  | .member a b => return primitive (prop (← symbolic n ρ a).raw "∈" (← (← symbolic n ρ b).items))
  | .lt (.piece p) a => do
    let .card xs ← symbolic n ρ a | throw "expected set cardinality"
    return primitive (prop (← integer p) "<" ("((canonSet " ++ xs ++ ").length : Int)"))
  | .negate a => do
    let (r,p) ← (← symbolic n ρ a).test
    return .predicate (app "notR" r) ("(¬ " ++ p ++ ")")
  | .conj a b => do binary "andR" (← symbolic n ρ a) (← symbolic n ρ b)
  | .disj a b => do binary "orR" (← symbolic n ρ a) (← symbolic n ρ b)
  | .implies a b => do binary "impR" (← symbolic n ρ a) (← symbolic n ρ b)
  | .emptySet _ => return .set "[]" 0
  | .singleton a => return .set (list [(← symbolic n ρ a).raw]) 0
  | .insert a b => return .set (app "canonSet" (prop (← symbolic n ρ a).raw "::" (← (← symbolic n ρ b).items))) 0
  | .card a => return .card (← (← symbolic n ρ a).items)
  | .all x d body => do
    let .range k ← symbolic n ρ d | throw "dynamic quantifier requires a domain proof"
    let mut r := "(.ok (.bool true))"
    let mut p := "True"
    for i in (List.range k).reverse do
      let (a,b) ← (← symbolic n ((x,.elt i)::ρ) body).test
      r := app "onBoth" a r
      p := prop b "∧" p
    return .predicate r p
  | _ => throw "unsupported expression"

end F0029.Induction.Columns
