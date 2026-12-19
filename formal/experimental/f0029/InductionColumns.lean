import InductionRules

/- Untrusted first-order symbolic evaluation. All expressions printed by
this module have to match the independent interpreter by kernel equality.
Only fixed syntax, numeric literals and positions enter the generated syntax. -/
namespace F0029.Induction.Columns
open Machine TypedTLA
abbrev Build := Except String

def list (xs : List String) := "[" ++ String.intercalate "," xs ++ "]"
def tuple (xs : List String) := "(" ++ String.intercalate "," xs ++ ")"
def atom (i : Nat) := "(Val.atom " ++ toString i ++ ")"
def prop (a op b : String) := "(" ++ a ++ " " ++ op ++ " " ++ b ++ ")"
def boolR (p : String) := "(.ok (.bool (decide " ++ p ++ ")))"
def app (f a : String) (b := "") := "(" ++ f ++ " " ++ a ++ " " ++ b ++ ")"

/-- A key is a source value, independent of its position in a table. -/
inductive Key where
  | atom (i : Nat)
  | int (i : Int)
  | flag (b : Bool)
  deriving BEq

def Key.ofVal : Val → Build Key
  | .atom i => .ok (.atom i)
  | .int i => .ok (.int i)
  | .bool b => .ok (.flag b)
  | _ => .error "expected a scalar key"

def Key.val : Key → Val
  | .atom i => .atom i
  | .int i => .int i
  | .flag b => .bool b

def Key.raw : Key → String
  | .atom i => Columns.atom i
  | .int i => app "Val.int" ("(" ++ toString i ++ ")")
  | .flag b => app "Val.bool" (toString b)

def atoms (size : Nat) := (List.range size).map Key.atom

inductive Cell where
  | pair (l r : Cell)
  | table (items : List (Key × Cell))
  | set (xs : String) (bound : Nat)
  | symbolicSet (xs : String)
  | tag (v : String) (allowed : List String)
  | elt (key : Key)
  | value (s : String)
  | flag (b : String)
  | number (z : String)
  | arithmetic (z : String)
  | write (table : Cell) (key : Key) (value post : Cell)
  | predicate (r p : String)
  | range (keys : List Key)
  | choice (p : String) (a b : Cell)
  | card (xs : String)
  | checked (result : String)

partial def Cell.raw : Cell → String
  | .pair l r => app "Val.pair" l.raw r.raw
  | .table vs => app "Val.map" (list (vs.map fun (k,v) => tuple [k.raw,v.raw]))
  | .set s _ | .symbolicSet s => app "Val.set" s
  | .elt k => k.raw
  | .value s | .tag s _ => s
  | .flag b => app "Val.bool" b
  | .number z => app "Val.int" z
  | .range ks => app "Val.set" (list (ks.map Key.raw))
  | .card xs => "(Val.int (canonSet " ++ xs ++ ").length)"
  | .choice p a b => "(if " ++ p ++ " then " ++ a.raw ++ " else " ++ b.raw ++ ")"
  -- Only return generation may bind the result after proving success.
  | .checked _ | .arithmetic _ | .write .. => "missingColumn"
  | .predicate _ p => app "Val.bool" (app "decide" p)

partial def Cell.fields : Cell → List String
  | .pair a b => a.fields ++ b.fields
  | .table vs => vs.flatMap fun kv => kv.2.fields
  | .set xs _ | .symbolicSet xs => [xs]
  | .choice p (.set a _) (.set b _) => ["(if " ++ p ++ " then " ++ a ++ " else " ++ b ++ ")"]
  | .flag b | .number b => [b]
  | .elt (.int z) => ["(" ++ toString z ++ ")"]
  | .elt (.flag b) => [toString b]
  | .predicate _ p => [app "decide" p]
  | a => [a.raw]

def Cell.items : Cell → Build String
  | .set s _ | .symbolicSet s => .ok s
  | .range ks => .ok (list (ks.map Key.raw))
  | _ => .error "expected a set"

def Cell.test : Cell → Build (String × String)
  | .predicate r p => .ok (r,p)
  | .flag b => .ok (app "EvalRes.ok" (app "Val.bool" b), prop b "=" "true")
  | .elt (.flag b) => .ok (app "EvalRes.ok" (app "Val.bool" (toString b)),
    if b then "True" else "False")
  | .value _ => .error "induction cannot test a Boolean scalar directly. Write flag == true for flag or flag == false for !flag"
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

-- Candidate values for a nullary sum. The base and preservation proofs
-- must establish membership. The representation alone implies no such fact.
def tags : Shape → Build (List String)
  | .bool => return ["(Val.bool false)"]
  | .sum l r => return (← tags l).map (app "Val.inl" ·) ++ (← tags r).map (app "Val.inr" ·)
  | _ => throw "expected a nullary sum"

-- Use the first initializer to propose integer keys, then check exact
-- representation of every start. Never infer table width from an index.
partial def skeleton (s : Schema) : Shape → Option Val → Build Cell
  | .pair l r, some (.pair a b) => return .pair (← skeleton s l a) (← skeleton s r b)
  | .pair l r, _ => return .pair (← skeleton s l none) (← skeleton s r none)
  | .map .int v, some (.map entries) => do
    let keys ← entries.mapM fun (k,_) => do
      let .int i := k | throw "non-integer key"
      return Key.int i
    if keys.isEmpty || keys.eraseDups.length != keys.length then throw "empty or duplicate keys"
    let cell ← match v with
      | .named _ t => do pure (Cell.tag "" (← tags t))
      | _ => skeleton s v none
    return .table (keys.map (·,cell))
  | .map k v, _ => do
    let cell ← skeleton s v none
    return .table ((atoms (← s.count k)).map (·,cell))
  | .set .int, _ | .set (.named _ (.sum ..)), _ => return .symbolicSet ""
  | .set k, _ => return .set "" (← s.count k)
  | .bool, _ => return .flag ""
  | .int, _ => return .number ""
  | .seq .., _ => throw "sequence column"
  | _, _ => return .value ""

partial def types : Cell → List String
  | .pair a b => types a ++ types b
  | .table vs => vs.flatMap fun kv => types kv.2
  | .set .. | .symbolicSet .. => ["List Val"]
  | .flag _ => ["Bool"]
  | .number _ => ["Int"]
  | _ => ["Val"]

partial def fill (v : Cell) : StateM (List String) Cell := do
  match v with
  | .pair a b => return .pair (← fill a) (← fill b)
  | .table vs => return .table (← vs.mapM fun (k,item) => do pure (k, ← fill item))
  | _ =>
    let x := (← get).headD "missingColumn"
    modify List.tail
    if let .set _ n := v then return .set x n
    if let .symbolicSet _ := v then return .symbolicSet x
    if let .flag _ := v then return .flag x
    if let .number _ := v then return .number x
    if let .tag _ ts := v then return .tag x ts
    return .value x

def columns (s : Cell) : Cell :=
  let n := (types s).length
  let xs := (List.range n).map fun i =>
    "x" ++ String.join (List.replicate i ".2") ++ (if i+1 = n then "" else ".1")
  (fill s).run' xs

def stateColumns (c : Checked g name) : Build Cell := do
  return columns (← skeleton (schema c) c.source.plan.state c.source.initial.1.head?)

abbrev Env := List (String × Cell)

-- Substitute only known binder values. Kernel equality of the enclosing
-- equations must independently confirm each folded key and arithmetic check.
def fixed (n : Nat) (ρ : Env) (e : Machine.Term) : EvalRes :=
  e.eval n fun x => match ρ.lookup x with
    | some (.elt k) => some k.val
    | _ => none

def keyOf (n : Nat) (ρ : Env) (e : Machine.Term) : Build Key := do
  let .ok k := fixed n ρ e | throw "dynamic or faulting key"
  Key.ofVal k

def quantifier (tests : List (String × String)) : Cell :=
  let (r,p) := tests.foldr (fun (a,b) (r,p) => (app "onBoth" a r, prop b "∧" p))
    ("(.ok (.bool true))","True")
  .predicate r p

def binary (op : String) (a b : Cell) : Build Cell := do
  let (r,p) ← a.test
  let (s,q) ← b.test
  let logic := match op with | "andR" => "∧" | "orR" => "∨" | _ => "→"
  return .predicate (app op r s) (prop p logic q)

def primitive (p : String) := Cell.predicate (boolR p) p

def comparisonLimit :=
  "induction cannot order integer expressions here. Use explicit equality cases for a fixed finite range or try --experimental-certify=finite"

def integer (p : Site) : Build String := do
  let .ok (.int k) := p.eval (fun _ => none) | throw "expected closed integer"
  return "(" ++ toString k ++ ")"

def Cell.integerTerm : Cell → Build String
  | .number z => return z
  | .elt (.int z) => return "(" ++ toString z ++ ")"
  | .card xs => return "((canonSet " ++ xs ++ ").length : Int)"
  | _ => throw comparisonLimit

partial def symbolic (n : Nat) (ρ : Env) : Machine.Term → Build Cell
  | .piece (.inline (.mk (.path ⟨[x],_⟩) _)) =>
    (match (ρ.lookup x.text) with | some v => .ok v | none => .error "unbound variable")
  | .piece p => do
    match p.eval (fun _ => none) with
    | .ok (.bool b) => return .flag (toString b)
    | .ok (.int i) => return .number ("(" ++ toString i ++ ")")
    | _ => throw "open scalar"
  | .brand _ a | .ascribe _ a | .unbrand _ a => symbolic n ρ a
  | .inl _ a => return .value (app "Val.inl" (← symbolic n ρ a).raw)
  | .inr _ a => return .value (app "Val.inr" (← symbolic n ρ a).raw)
  | .casesOnSum e x l y r => do
    let v ← symbolic n ρ e
    let arg := "payload" ++ toString ρ.length
    let arm := fun key body => do
      let (test,_) ← (← symbolic n ((key,.value arg)::ρ) body).test
      pure ("(fun " ++ arg ++ " => " ++ test ++ ")")
    let test := "(inspectSum " ++ v.raw ++ " " ++ (← arm x l) ++ " " ++ (← arm y r) ++ ")"
    return .predicate test (prop test "=" "(EvalRes.ok (Val.bool true))")
  | .primary => return .range (atoms n)
  | .carrier _ k => return .range (atoms k)
  | t@(.range ..) => do
    let .ok (.set ks) := fixed n ρ t | throw "dynamic interval"
    return .range (← ks.mapM Key.ofVal)
  | .keys a => do
    let .table vs ← symbolic n ρ a | throw "keys of non-table"
    return .range (vs.map Prod.fst)
  | t@(.bind x a b) => do
    if let .ok (.set ks) := fixed n ρ t then return .range (← ks.mapM Key.ofVal)
    symbolic n ((x,← symbolic n ρ a)::ρ) b
  | .join a b => return .pair (← symbolic n ρ a) (← symbolic n ρ b)
  | .left a => do
    let .pair v _ ← symbolic n ρ a | throw "left projection"
    return v
  | .right a => do
    let .pair _ v ← symbolic n ρ a | throw "right projection"
    return v
  | .len a => do
    let .table vs ← symbolic n ρ a | throw "length of non-total map"
    return .number (toString vs.length)
  | .add a (.piece p) => do
    let u ← symbolic n ρ a
    if let .number z := u then return .arithmetic (prop z "+" (← integer p))
    let .value v := u | throw "expected scalar read"
    return .checked (app "addLiteral" v (← integer p))
  | .sub (.piece p) a => do
    let u ← symbolic n ρ a
    if let .number z := u then return .arithmetic (prop (← integer p) "-" z)
    let .value v := u | throw "expected scalar read"
    return .checked (app "subFrom" (← integer p) v)
  | .index a k => do
    let .table vs ← symbolic n ρ a | throw "expected total map"
    let key ← keyOf n ρ k
    -- A missing read in a return must fail when enabled. Leave the
    -- failure in the step equation and require success under the guard.
    let some v := vs.lookup key | return .checked "EvalRes.err"
    return v
  | .update a k u => do
    let .table vs ← symbolic n ρ a | throw "update on non-map"
    let key ← keyOf n ρ k
    let i := vs.findIdx (·.1 == key)
    if i >= vs.length then throw "update outside domain"
    let v ← symbolic n ρ u
    let post := Cell.table (vs.set i (key,v))
    -- A source update evaluates the value before changing the map. Keep
    -- this evaluation order when the new value can fail.
    match v with
    | .arithmetic _ | .checked _ | .predicate .. | .choice .. =>
      return .write (.table vs) key v post
    | _ => return post
  | .select c a b => do
    if let .ok (.bool takeLeft) := fixed n ρ c then
      return ← symbolic n ρ (if takeLeft then a else b)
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
    let .range ks ← symbolic n ρ d | throw "non-carrier tabulation"
    return .table (← ks.mapM fun j => do pure (j, ← symbolic n ((x,.elt j)::ρ) b))
  | .eq a b => do
    let u ← symbolic n ρ a
    let v ← symbolic n ρ b
    let p := prop u.raw "=" v.raw
    if let .card xs := u then
      if v.raw == app "Val.int" "(0)" then return .predicate (boolR p) (prop xs "=" "[]")
    return primitive p
  | .member a (.range lo hi) => do
    let .ok (.int l) := fixed n ρ lo | throw "expected closed lower bound"
    let .ok (.int h) := fixed n ρ hi | throw "expected closed upper bound"
    let xs := app "makeRangeSet" ("(" ++ toString l ++ ")") ("(" ++ toString h ++ ")")
    return primitive (prop (← symbolic n ρ a).raw "∈" xs)
  | .member a b => do
    let v ← symbolic n ρ a
    let d ← symbolic n ρ b
    if let .elt key := v then
      if let .range ks := d then return primitive (if ks.contains key then "True" else "False")
    return primitive (prop v.raw "∈" (← d.items))
  | t@(.lt a b) => do
    if let .ok (.bool v) := fixed n ρ t then return .flag (toString v)
    let x ← (← symbolic n ρ a).integerTerm
    let y ← (← symbolic n ρ b).integerTerm
    return primitive (prop x "<" y)
  | .negate a => do
    let (r,p) ← (← symbolic n ρ a).test
    return .predicate (app "notR" r) ("(¬ " ++ p ++ ")")
  -- Only a successful closed test can suppress an operand. In particular
  -- an absent row lookup during partial evaluation is not Boolean false.
  -- If the right side runs, retain the connective's Boolean result check.
  -- For example, every on a symbolic set can still return an error.
  | .conj a b => do
    if let .ok (.bool false) := fixed n ρ a then return .flag "false"
    binary "andR" (← symbolic n ρ a) (← symbolic n ρ b)
  | .disj a b => do
    if let .ok (.bool true) := fixed n ρ a then return .flag "true"
    binary "orR" (← symbolic n ρ a) (← symbolic n ρ b)
  | .implies a b => do
    if let .ok (.bool false) := fixed n ρ a then return .flag "true"
    binary "impR" (← symbolic n ρ a) (← symbolic n ρ b)
  | .emptySet _ => return .set "[]" 0
  | .singleton a => return .set (list [(← symbolic n ρ a).raw]) 0
  | .insert a b => return .set (app "canonSet" (prop (← symbolic n ρ a).raw "::" (← (← symbolic n ρ b).items))) 0
  | .card a => return .card (← (← symbolic n ρ a).items)
  | .all x d body => do
    match ← symbolic n ρ d with
    | .range ks =>
      return quantifier (← ks.mapM fun k => do (← symbolic n ((x,.elt k)::ρ) body).test)
    | .symbolicSet s =>
      let arg := "item" ++ toString ρ.length
      let (r,p) ← (← symbolic n ((x,.value arg)::ρ) body).test
      return .predicate ("(every (fun " ++ arg ++ " => " ++ r ++ ") (sortVals " ++ s ++ "))")
        ("(∀ " ++ arg ++ " ∈ " ++ s ++ ", " ++ p ++ ")")
    | _ => throw "dynamic quantifier requires a domain proof"
  | _ => throw "unsupported expression"

end F0029.Induction.Columns
