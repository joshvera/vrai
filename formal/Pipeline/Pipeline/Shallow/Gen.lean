import Pipeline.Model

/-!
# The shallow model of an elaborated model, as Lean source (F0017 M2b, S2 and S3)

A partial evaluator of `TypedTLA` expressions and actions at a state whose integers and
Booleans are fields of a structure `St`, and the writer of the module that a `ShallowCert`
(`Pipeline/ShallowCert.lean`) is built from: `St`, `enc`, `inits`, the constraint `C`, the
invariant `I`, the invariants `H`, and `succs`.

Nothing here is trusted. The proof of a model states that its `init`, `next`, constraint and
invariants evaluate to these at `enc x`, and the kernel checks those equations; a wrong term
here makes a proof fail, not a wrong theorem.

* **Layout** (`Lay`): read off the initial states. A Boolean or an integer is a field; a pair
  is its two parts; a map keeps its keys, and each value is laid out; a sum is a Boolean tag
  (`true` for `inr`) and the layouts of both payloads, where a payload that is `.bool false` in
  every initial state is the unit of an enumeration and has no field. Sets and sequences are
  refused.
* **Symbolic values** (`SV`): integers and Booleans are terms over the fields (`T`); a sum
  with a symbolic tag is `tag`; a set is a list of concrete elements, each with a guard.
  A range whose bounds are not literals ranges over the interval of its bounds, which comes from
  the declared types (`Bounds`), each element guarded by the range's bounds.
* **Arithmetic is mathematical.** The equations show that no step overflows, under `C`, `I`.
-/

namespace Pipeline.Shallow

open TypedTLA

/-! ### Terms over the fields -/

/-- An integer or Boolean term over the fields of `St`. -/
inductive T where
  | lit (n : Int)
  | blit (b : Bool)
  | ifld (name : String)
  | bfld (name : String)
  /-- A Boolean variable of an initial choice (`Pipeline.Shallow.allOk_oneOf_shape`). -/
  | bvar (name : String)
  | add (a b : T)
  | sub (a b : T)
  | mul (a b : T)
  | ite (c a b : T)
  | not (a : T)
  | and (a b : T)
  | or (a b : T)
  | ieq (a b : T)
  | beq (a b : T)
  | le (a b : T)
  | lt (a b : T)
  deriving Inhabited, BEq, Repr

namespace T

def tt : T := .blit true
def ff : T := .blit false

def mkNot : T → T
  | .blit b => .blit (!b)
  | .not a => a
  | a => .not a

def mkAnd : T → T → T
  | .blit true, b => b
  | a, .blit true => a
  | .blit false, _ => ff
  | _, .blit false => ff
  | a, b => .and a b

def mkOr : T → T → T
  | .blit false, b => b
  | a, .blit false => a
  | .blit true, _ => tt
  | _, .blit true => tt
  | a, b => .or a b

def mkImp (a b : T) : T := mkOr (mkNot a) b

def mkAdd : T → T → T
  | .lit a, .lit b => .lit (a + b)
  | a, .lit 0 => a
  | .lit 0, b => b
  | a, b => .add a b

def mkSub : T → T → T
  | .lit a, .lit b => .lit (a - b)
  | a, .lit 0 => a
  | a, b => .sub a b

def mkMul : T → T → T
  | .lit a, .lit b => .lit (a * b)
  | a, .lit 1 => a
  | .lit 1, b => b
  | _, .lit 0 => .lit 0
  | .lit 0, _ => .lit 0
  | a, b => .mul a b

def mkIte : T → T → T → T
  | .blit true, a, _ => a
  | .blit false, _, b => b
  | c, a, b => if a == b then a else .ite c a b

def mkIeq : T → T → T
  | .lit a, .lit b => .blit (a == b)
  | a, b => if a == b then tt else .ieq a b

def mkBeq : T → T → T
  | .blit a, .blit b => .blit (a == b)
  | a, .blit true => a
  | .blit true, b => b
  | a, .blit false => mkNot a
  | .blit false, b => mkNot b
  | a, b => if a == b then tt else .beq a b

def mkLe : T → T → T
  | .lit a, .lit b => .blit (decide (a ≤ b))
  | a, b => if a == b then tt else .le a b

def mkLt : T → T → T
  | .lit a, .lit b => .blit (decide (a < b))
  | a, b => if a == b then ff else .lt a b

/-- An integer as Lean source. -/
def intLit (n : Int) : String := if n < 0 then s!"({n})" else s!"{n}"

mutual
/-- An integer term as Lean source. -/
partial def int (x : String) : T → String
  | .lit n => intLit n
  | .ifld f => s!"{x}.{f}"
  | .add a b => s!"({int x a} + {int x b})"
  | .sub a b => s!"({int x a} - {int x b})"
  | .mul a b => s!"({int x a} * {int x b})"
  | .ite c a b => s!"(if {prop x c} then {int x a} else {int x b})"
  | t => s!"(sorry /- not an integer: {repr t} -/)"

/-- A Boolean term as a Lean `Bool`. -/
partial def bool (x : String) : T → String
  | .blit b => s!"{b}"
  | .bfld f => s!"{x}.{f}"
  | .bvar v => v
  | .not a => s!"(!{bool x a})"
  | .and a b => s!"({bool x a} && {bool x b})"
  | .or a b => s!"({bool x a} || {bool x b})"
  | .ite c a b => s!"(if {prop x c} then {bool x a} else {bool x b})"
  | t => s!"(decide {prop x t})"

/-- A Boolean term as a Lean `Prop`. -/
partial def prop (x : String) : T → String
  | .blit true => "True"
  | .blit false => "False"
  | .bfld f => s!"{x}.{f} = true"
  | .bvar v => s!"{v} = true"
  | .not (.bfld f) => s!"{x}.{f} = false"
  | .not (.bvar v) => s!"{v} = false"
  | .not a => s!"¬{prop x a}"
  | .and a b => s!"({prop x a} ∧ {prop x b})"
  | .or (.not a) b => s!"({prop x a} → {prop x b})"
  | .or a b => s!"({prop x a} ∨ {prop x b})"
  | .ieq a b => s!"({int x a} = {int x b})"
  | .beq a b => s!"({bool x a} = {bool x b})"
  | .le a b => s!"({int x a} ≤ {int x b})"
  | .lt a b => s!"({int x a} < {int x b})"
  | .ite c a b => s!"(if {prop x c} then {prop x a} else {prop x b})"
  | t => s!"(sorry /- not a proposition: {repr t} -/)"
end

/-- The integer fields a term mentions. -/
partial def ifields : T → List String
  | .ifld f => [f]
  | .lit _ | .blit _ | .bfld _ | .bvar _ => []
  | .add a b | .sub a b | .mul a b | .and a b | .or a b | .ieq a b | .beq a b | .le a b
  | .lt a b => ifields a ++ ifields b
  | .ite c a b => ifields c ++ ifields a ++ ifields b
  | .not a => ifields a

end T

/-! ### Layout -/

/-- How a state value is laid out in `St`'s fields. -/
inductive Lay where
  | int (name : String)
  | bool (name : String)
  /-- The unit payload of an enumeration's constructor: `.bool false`, no field. -/
  | unit
  | pair (a b : Lay)
  /-- A sum: the tag field (`true` for `inr`) and the layouts of the two payloads. `none`
  where no initial state shows that side; it is then taken to be a unit. -/
  | sum (tag : String) (l r : Option Lay)
  | map (entries : List (Val × Lay))
  deriving Inhabited

/-- A key of a map in a field's name. -/
def keyName : Val → String
  | .int n => if n < 0 then s!"m{-n}" else s!"{n}"
  | .bool b => s!"{b}"
  | .atom a => s!"{a}"
  | _ => "k"

mutual
/-- The layout of a value at the path `p`, if it is in the fragment. A sum's payload of
`.bool false` is read as a unit. -/
partial def Lay.ofVal (p : String) : Val → Except String Lay
  | .int _ => pure (.int p)
  | .bool _ => pure (.bool p)
  | .pair a b => return .pair (← Lay.ofVal (p ++ "a") a) (← Lay.ofVal (p ++ "b") b)
  | .inl v => return .sum p (some (← payload (p ++ "l") v)) none
  | .inr v => return .sum p none (some (← payload (p ++ "r") v))
  | .map es => return .map (← es.mapM fun (k, v) => do
      return (k, ← Lay.ofVal (p ++ "_" ++ keyName k) v))
  | .set _ => throw s!"{p}: a set in the state"
  | .seq _ => throw s!"{p}: a sequence in the state"
  | _ => throw s!"{p}: a value outside the fragment"

partial def payload (p : String) : Val → Except String Lay
  | .bool false => pure .unit
  | v => Lay.ofVal p v
end

/-- Two layouts of the same path, joined: a sum takes the payloads either shows. -/
partial def Lay.join : Lay → Lay → Except String Lay
  | .int a, .int _ => pure (.int a)
  | .bool a, .bool _ => pure (.bool a)
  | .unit, .unit => pure .unit
  | .bool a, .unit | .unit, .bool a => pure (.bool a)
  | .pair a b, .pair c d => return .pair (← a.join c) (← b.join d)
  | .sum t l r, .sum _ l' r' => return .sum t (← opt l l') (← opt r r')
  | .map es, .map es' => do
    unless es.length == es'.length do throw "a map whose keys change"
    return .map (← (es.zip es').mapM fun ((k, a), (_, b)) => return (k, ← a.join b))
  | _, _ => throw "two initial states laid out differently"
where
  opt : Option Lay → Option Lay → Except String (Option Lay)
    | some a, some b => some <$> a.join b
    | a, none => pure a
    | none, b => pure b

/-- The fields, in order, as `(name, isInt)`. -/
partial def Lay.fields : Lay → List (String × Bool)
  | .int n => [(n, true)]
  | .bool n => [(n, false)]
  | .unit => []
  | .pair a b => a.fields ++ b.fields
  | .sum t l r => (t, false) :: ((l.map Lay.fields).getD [] ++ (r.map Lay.fields).getD [])
  | .map es => es.flatMap (·.2.fields)

/-- A sum in the layout whose payload has fields: a constructor's arguments, or the tag of a
variant of more than two constructors. -/
partial def Lay.hasPayload : Lay → Bool
  | .pair a b => a.hasPayload || b.hasPayload
  | .sum _ l r => [l, r].any fun
    | some p => !p.fields.isEmpty
    | none => false
  | .map es => es.any (·.2.hasPayload)
  | _ => false

/-- `enc` as Lean source, at the structure variable `x`. -/
partial def Lay.enc (x : String) : Lay → String
  | .int n => s!"(.int {x}.{n})"
  | .bool n => s!"(.bool {x}.{n})"
  | .unit => "(.bool false)"
  | .pair a b => s!"(.pair {a.enc x} {b.enc x})"
  | .sum t l r => s!"(if {x}.{t} then .inr {(r.getD .unit).enc x} else .inl {(l.getD .unit).enc x})"
  | .map es =>
    "(.map [" ++ ", ".intercalate (es.map fun (k, l) => s!"({reprStr k}, {l.enc x})") ++ "])"

/-- `dec` as Lean source: each field, read off the value at `path`, Lean source of an
`Option Val`; a field the value does not have reads as `0` or `false`. -/
partial def Lay.dec (path : String) : Lay → List (String × String)
  | .int n => [(n, s!"((({path}).bind Val.int?).getD 0)")]
  | .bool n => [(n, s!"((({path}).bind Val.bool?).getD false)")]
  | .unit => []
  | .pair a b => a.dec s!"({path}).bind Val.fst?" ++ b.dec s!"({path}).bind Val.snd?"
  | .sum t l r => (t, s!"((({path}).bind Val.tag?).getD false)") ::
      ((l.map (·.dec s!"({path}).bind Val.left?")).getD [] ++
        (r.map (·.dec s!"({path}).bind Val.right?")).getD [])
  | .map es => (es.zip (List.range es.length)).flatMap fun ((_, l), i) =>
      l.dec s!"({path}).bind (Val.entry? {i})"

/-! ### Symbolic values -/

/-- What evaluation met that the proof needs facts about: the literal ranges, and the ranges
whose bounds are terms. -/
structure Facts where
  ranges : List (Int × Int) := []
  symRanges : List (T × T) := []
  deriving Inhabited

/-- The generator's monad: facts collected, and an error for what is outside the fragment. -/
abbrev G := StateT Facts (Except String)

/-- A value at a symbolic state. -/
inductive SV where
  | int (t : T)
  | bool (t : T)
  | unit
  | pair (a b : SV)
  | inl (a : SV)
  | inr (a : SV)
  /-- `inr r` where `b`, else `inl l`. -/
  | tag (b : T) (l r : SV)
  | map (es : List (Val × SV))
  /-- A set of concrete elements, each in it where its guard holds. -/
  | set (es : List (T × Val))
  deriving Inhabited

/-- The shape of a symbolic value, for errors. -/
partial def SV.shape : SV → String
  | .int _ => "int"
  | .bool _ => "bool"
  | .unit => "unit"
  | .pair a b => s!"({a.shape}, {b.shape})"
  | .inl a => s!"inl {a.shape}"
  | .inr a => s!"inr {a.shape}"
  | .tag _ l r => s!"tag[{l.shape} | {r.shape}]"
  | .map es => s!"map{es.length}"
  | .set es => s!"set{es.length}"

/-- A concrete value as a symbolic one. -/
partial def SV.ofVal : Val → SV
  | .int n => .int (.lit n)
  | .bool b => .bool (.blit b)
  | .pair a b => .pair (ofVal a) (ofVal b)
  | .inl a => .inl (ofVal a)
  | .inr a => .inr (ofVal a)
  | .map es => .map (es.map fun (k, v) => (k, ofVal v))
  | .set es => .set (es.map fun v => (T.tt, v))
  | _ => .unit

/-- A symbolic value that is concrete. -/
partial def SV.toVal? : SV → Option Val
  | .int (.lit n) => some (.int n)
  | .bool (.blit b) => some (.bool b)
  | .unit => some (.bool false)
  | .pair a b => return .pair (← a.toVal?) (← b.toVal?)
  | .inl a => return .inl (← a.toVal?)
  | .inr a => return .inr (← a.toVal?)
  | .map es => return .map (← es.mapM fun (k, v) => return (k, ← v.toVal?))
  | .set es => if es.all (·.1 == T.tt) then some (.set (es.map (·.2))) else none
  | _ => none

/-- The state `x` laid out by `l`. -/
partial def Lay.sv : Lay → SV
  | .int n => .int (.ifld n)
  | .bool n => .bool (.bfld n)
  | .unit => .unit
  | .pair a b => .pair a.sv b.sv
  | .sum t l r => .tag (.bfld t) (l.getD .unit).sv (r.getD .unit).sv
  | .map es => .map (es.map fun (k, l) => (k, l.sv))

/-- `v` where `c` holds, else the default of each of its fields (`0`, `false`): the payload of
a constructor that may not be the one, so that a state's fields of the other constructor are
the defaults, as `Lay.assign` gives them for a known constructor. -/
partial def guardSV (c : T) : SV → SV
  | .int t => .int (T.mkIte c t (.lit 0))
  | .bool t => .bool (T.mkIte c t (.blit false))
  | .pair a b => .pair (guardSV c a) (guardSV c b)
  | .inl a => .inl (guardSV c a)
  | .inr a => .inr (guardSV c a)
  | .tag b l r => .tag (T.mkIte c b (.blit false)) (guardSV c l) (guardSV c r)
  | .map es => .map (es.map fun (k, v) => (k, guardSV c v))
  | v => v

/-- The field assignments that lay out a symbolic value as a state: `(name, source)`. -/
partial def Lay.assign (x : String) : Lay → SV → Except String (List (String × String))
  | .int n, .int t => pure [(n, T.int x t)]
  | .bool n, .bool t => pure [(n, T.bool x t)]
  | .bool n, .unit => pure [(n, "false")]
  | .unit, _ => pure []
  | .pair a b, .pair u v => return (← a.assign x u) ++ (← b.assign x v)
  | .sum t l r, .inl u => return (t, "false") :: ((← side l u) ++ (← junk r))
  | .sum t l r, .inr u => return (t, "true") :: ((← junk l) ++ (← side r u))
  | .sum t l r, .tag b u v =>
    return (t, T.bool x b) :: ((← side l (guardSV (T.mkNot b) u)) ++ (← side r (guardSV b v)))
  | .map es, .map vs => do
    unless es.length == vs.length do throw "a map whose keys change"
    return (← (es.zip vs).mapM fun ((_, l), (_, v)) => l.assign x v).flatten
  | _, _ => throw "a successor laid out differently from the initial states"
where
  side : Option Lay → SV → Except String (List (String × String))
    | some l, v => l.assign x v
    | none, _ => pure []
  junk : Option Lay → Except String (List (String × String))
    | some l => pure (l.fields.map fun (n, isInt) => (n, if isInt then "0" else "false"))
    | none => pure []

/-- Two values of the same shape, `a` where `c`, else `b`. -/
partial def merge (c : T) : SV → SV → G SV
  | .int a, .int b => pure (.int (T.mkIte c a b))
  | .bool a, .bool b => pure (.bool (T.mkIte c a b))
  | .unit, .unit => pure .unit
  | .unit, .bool (.blit false) | .bool (.blit false), .unit => pure .unit
  | .unit, .bool t => pure (.bool (T.mkIte c (.blit false) t))
  | .bool t, .unit => pure (.bool (T.mkIte c t (.blit false)))
  | .pair a b, .pair a' b' => return .pair (← merge c a a') (← merge c b b')
  | .inl a, .inl b => return .inl (← merge c a b)
  | .inr a, .inr b => return .inr (← merge c a b)
  | .inr r, .inl l => pure (.tag c l r)
  | .inl l, .inr r => pure (.tag (T.mkNot c) l r)
  | .tag b l r, .tag b' l' r' =>
    return .tag (T.mkIte c b b') (← merge c l l') (← merge c r r')
  | .tag b l r, .inl l' => return .tag (T.mkAnd c b) (← merge c l l') r
  | .tag b l r, .inr r' => return .tag (T.mkOr (T.mkNot c) b) l (← merge c r r')
  | .inl l, .tag b l' r => return .tag (T.mkAnd (T.mkNot c) b) (← merge c l l') r
  | .inr r, .tag b l r' => return .tag (T.mkOr c b) l (← merge c r r')
  | .map es, .map es' => do
    unless es.length == es'.length do throw "an `if` over maps with different keys"
    return .map (← (es.zip es').mapM fun ((k, a), (_, b)) => return (k, ← merge c a b))
  | .set es, .set es' => pure (.set (setJoin (es.map fun (g, v) => (T.mkAnd c g, v))
      (es'.map fun (g, v) => (T.mkAnd (T.mkNot c) g, v))))
  -- `false` is what `elab` gives a match's other arms where it reads one constructor's
  -- payload (under a guard that the constructor is the one): the payload is the value
  | a, .bool (.blit false) => pure a
  | .bool (.blit false), b => pure b
  | a, b => throw s!"an `if` over values of different shapes: {a.shape} and {b.shape}"
where
  setJoin (a b : List (T × Val)) : List (T × Val) := b.foldl (fun acc (g, v) => ins acc g v) a
  ins (acc : List (T × Val)) (g : T) (v : Val) : List (T × Val) :=
    if acc.any (fun (_, w) => decide (w = v)) then
      acc.map fun (h, w) => if decide (w = v) then (T.mkOr h g, w) else (h, w)
    else
      sorted (acc ++ [(g, v)])
  sorted (l : List (T × Val)) : List (T × Val) :=
    let vs := sortVals (l.map (·.2))
    vs.filterMap fun v => l.find? fun (_, w) => decide (w = v)

/-- Equality of two symbolic values. -/
partial def svEq : SV → SV → G T
  | .int a, .int b => pure (T.mkIeq a b)
  | .bool a, .bool b => pure (T.mkBeq a b)
  | .unit, .unit => pure T.tt
  | .unit, .bool t | .bool t, .unit => pure (T.mkNot t)
  | .pair a b, .pair a' b' => return T.mkAnd (← svEq a a') (← svEq b b')
  | .inl a, .inl b | .inr a, .inr b => svEq a b
  | .inl _, .inr _ | .inr _, .inl _ => pure T.ff
  | .tag b l r, .tag b' l' r' =>
    return T.mkAnd (T.mkBeq b b') (T.mkIte b (← svEq r r') (← svEq l l'))
  | .tag b l r, .inl l' | .inl l', .tag b l r => do
    let _ := r
    return T.mkAnd (T.mkNot b) (← svEq l l')
  | .tag b l r, .inr r' | .inr r', .tag b l r => do
    let _ := l
    return T.mkAnd b (← svEq r r')
  | .map es, .map es' => do
    unless es.length == es'.length do return T.ff
    (es.zip es').foldlM (fun acc ((k, a), (k', b)) => do
      if decide (k = k') then return T.mkAnd acc (← svEq a b) else return T.ff) T.tt
  | .set _, .set _ => throw "equality of sets"
  | _, _ => throw "equality of values of different shapes"

/-! ### Evaluation -/

/-- The interval of each integer field, from the declared types. -/
abbrev Bounds := List (String × Int × Int)

/-- The interval of an integer term, where the fields it mentions have one. -/
partial def interval (bs : Bounds) : T → Option (Int × Int)
  | .lit n => some (n, n)
  | .ifld f => (bs.lookup f)
  | .add a b => do let (l, h) ← interval bs a; let (l', h') ← interval bs b; pure (l + l', h + h')
  | .sub a b => do let (l, h) ← interval bs a; let (l', h') ← interval bs b; pure (l - h', h - l')
  | .ite _ a b => do
    let (l, h) ← interval bs a; let (l', h') ← interval bs b; pure (min l l', max h h')
  | _ => none

abbrev Env := List (String × SV)

structure Ctx where
  bounds : Bounds
  env : Env := []

def Ctx.bind (c : Ctx) (x : String) (v : SV) : Ctx := { c with env := (x, v) :: c.env }

def asInt : SV → G T
  | .int t => pure t
  | _ => throw "not an integer"

def asBool : SV → G T
  | .bool t => pure t
  | _ => throw "not a Boolean"

def asSet : SV → G (List (T × Val))
  | .set es => pure es
  | .map _ => throw "a map where a set is expected"
  | _ => throw "not a set"

/-- The elements `lo..=hi`, each guarded by the bounds. -/
def rangeSV (c : Ctx) (lo hi : T) : G SV := do
  match lo, hi with
  | .lit l, .lit h =>
    modify fun f => { f with ranges := (l, h) :: f.ranges }
    return .set ((List.range (h - l + 1).toNat).map fun (i : Nat) =>
      (T.tt, .int (l + (i : Int))))
  | _, _ =>
    modify fun f => { f with symRanges := (lo, hi) :: f.symRanges }
    let some (l, _) := interval c.bounds lo | throw "a range whose lower bound has no interval"
    let some (_, h) := interval c.bounds hi | throw "a range whose upper bound has no interval"
    return .set ((List.range (h - l + 1).toNat).filterMap fun (i : Nat) =>
      let n : Int := l + (i : Int)
      let v := T.lit n
      let g := T.mkAnd (T.mkLe lo v) (T.mkLe v hi)
      if g == T.ff then none else some (g, .int n))

/-- A choice from the empty set (the front ends' `unreachable`): the branch of a match or a
conditional that a well-typed term never evaluates. Where the guard is symbolic, the other
branch stands for the whole term: at a state where this branch would be taken the deep model
errs, and the generated proof that the shallow model agrees with it fails there. -/
def isUnreachable : Expr → Bool
  | .choose _ .setEmpty _ => true
  | _ => false

mutual
partial def ev (c : Ctx) : Expr → G SV
  | .var x => match c.env.lookup x with
    | some v => pure v
    | none => throw s!"the variable {x}"
  | .boolLit b => pure (.bool (.blit b))
  | .intLit n => pure (.int (.lit n))
  | .not a => return .bool (T.mkNot (← asBool (← ev c a)))
  | .and a b => return .bool (T.mkAnd (← asBool (← ev c a)) (← asBool (← ev c b)))
  | .or a b => return .bool (T.mkOr (← asBool (← ev c a)) (← asBool (← ev c b)))
  | .imp a b => return .bool (T.mkImp (← asBool (← ev c a)) (← asBool (← ev c b)))
  | .ite g a b => do
    let g ← asBool (← ev c g)
    match g with
    | .blit true => ev c a
    | .blit false => ev c b
    | _ =>
      if isUnreachable a then ev c b
      else if isUnreachable b then ev c a
      else merge g (← ev c a) (← ev c b)
  | .eq a b => return .bool (← svEq (← ev c a) (← ev c b))
  | .add a b => return .int (T.mkAdd (← asInt (← ev c a)) (← asInt (← ev c b)))
  | .sub a b => return .int (T.mkSub (← asInt (← ev c a)) (← asInt (← ev c b)))
  | .mul a b => return .int (T.mkMul (← asInt (← ev c a)) (← asInt (← ev c b)))
  | .lt a b => return .bool (T.mkLt (← asInt (← ev c a)) (← asInt (← ev c b)))
  | .le a b => return .bool (T.mkLe (← asInt (← ev c a)) (← asInt (← ev c b)))
  | .letIn x a b => do ev (c.bind x (← ev c a)) b
  | .pair a b => return .pair (← ev c a) (← ev c b)
  | .fst a => do match ← ev c a with
    | .pair u _ => pure u
    | _ => throw "fst of a non-pair"
  | .snd a => do match ← ev c a with
    | .pair _ v => pure v
    | _ => throw "snd of a non-pair"
  | .inl a => return .inl (← ev c a)
  | .inr a => return .inr (← ev c a)
  | .matchSum s x eL y eR => do match ← ev c s with
    | .inl u => ev (c.bind x u) eL
    | .inr v => ev (c.bind y v) eR
    | .tag b u v =>
      if isUnreachable eL then ev (c.bind y v) eR
      else if isUnreachable eR then ev (c.bind x u) eL
      else merge b (← ev (c.bind y v) eR) (← ev (c.bind x u) eL)
    | _ => throw "a match on a non-sum"
  | .setEmpty => pure (.set [])
  | .setInsert e s => do
    let some v := (← ev c e).toVal? | throw "a set element that is not concrete"
    return .set (merge.setJoin [(T.tt, v)] (← asSet (← ev c s)))
  | .rangeSet lo hi => do rangeSV c (← asInt (← ev c lo)) (← asInt (← ev c hi))
  | .mem e s => do
    let v ← ev c e
    let es ← asSet (← ev c s)
    let t ← es.foldlM (fun (acc : T) (g, w) => do
      return T.mkOr acc (T.mkAnd g (← svEq v (SV.ofVal w)))) T.ff
    return .bool t
  | .setUnion a b => do
    return .set (merge.setJoin (← asSet (← ev c a)) (← asSet (← ev c b)))
  | .setInter a b => do
    let es ← asSet (← ev c a); let es' ← asSet (← ev c b)
    return .set (es.filterMap fun (g, v) => (es'.find? fun (_, w) => decide (w = v)).map
      fun (g', _) => (T.mkAnd g g', v))
  | .setDiff a b => do
    let es ← asSet (← ev c a); let es' ← asSet (← ev c b)
    return .set (es.map fun (g, v) => match es'.find? fun (_, w) => decide (w = v) with
      | some (g', _) => (T.mkAnd g (T.mkNot g'), v)
      | none => (g, v))
  | .mapEmpty => pure (.map [])
  | .mapIdx m k => do
    let .map es ← ev c m | throw "an index of a non-map"
    let kv ← ev c k
    match kv.toVal? with
    | some kv => match es.find? fun (k', _) => decide (k' = kv) with
      | some (_, v) => pure v
      | none => throw "an index outside the map"
    | none => match es.reverse with
      | [] => throw "an index of an empty map"
      | (_, last) :: rest => rest.foldlM (fun acc (k', v) => do
          merge (← svEq kv (SV.ofVal k')) v acc) last
  | .mapUpdate m k v => do
    let .map es ← ev c m | throw "an update of a non-map"
    let kv ← ev c k
    let nv ← ev c v
    match kv.toVal? with
    | some kv => return .map (es.map fun (k', w) => if decide (k' = kv) then (k', nv) else (k', w))
    | none => return .map (← es.mapM fun (k', w) => do
        return (k', ← merge (← svEq kv (SV.ofVal k')) nv w))
  | .mapDom m => do
    let .map es ← ev c m | throw "the domain of a non-map"
    return .set (es.map fun (k, _) => (T.tt, k))
  | .forallIn x d b => do
    let es ← asSet (← ev c d)
    return .bool (← es.foldlM (fun (acc : T) (g, v) => do
      return T.mkAnd acc (T.mkImp g (← asBool (← ev (c.bind x (SV.ofVal v)) b)))) T.tt)
  | .existsIn x d b => do
    let es ← asSet (← ev c d)
    return .bool (← es.foldlM (fun (acc : T) (g, v) => do
      return T.mkOr acc (T.mkAnd g (← asBool (← ev (c.bind x (SV.ofVal v)) b)))) T.ff)
  | .mapOf x d b => do
    let es ← asSet (← ev c d)
    unless es.all (·.1 == T.tt) do throw "a map over a set with symbolic membership"
    return .map (← es.mapM fun (_, v) => return (v, ← ev (c.bind x (SV.ofVal v)) b))
  | e => throw s!"an expression outside the fragment: {(repr e).pretty.take 60}"

/-- An action's successors, each with the guards under which it is one, outermost first. -/
partial def evA (c : Ctx) : Action → G (List (List T × SV))
  | .ret e => return [([], ← ev c e)]
  | .letAct x e a => do evA (c.bind x (← ev c e)) a
  | .req g a => do
    let g ← asBool (← ev c g)
    if g == T.ff then return []
    let rs ← evA c a
    return if g == T.tt then rs else rs.map fun (gs, v) => (g :: gs, v)
  | .any bs => return (← bs.mapM (evA c)).flatten
  | .oneOf x (.setInsert e₁ (.setInsert e₂ .setEmpty)) a => do
    -- a choice from two Booleans that may not be known (`SymEval.evalOneOfList_bool2`)
    match ← ev c e₁, ← ev c e₂ with
    | .bool b, .bool b' =>
      if (SV.bool b).toVal?.isSome && (SV.bool b').toVal?.isSome then
        oneOfSet c x (.setInsert e₁ (.setInsert e₂ .setEmpty)) a
      else
        let eq := T.mkBeq b b'
        let guard (g : T) (rs : List (List T × SV)) :=
          if g == T.ff then [] else if g == T.tt then rs else rs.map fun (gs, w) => (g :: gs, w)
        let same ← evA (c.bind x (.bool b)) a
        let f ← evA (c.bind x (.bool T.ff)) a
        let t ← evA (c.bind x (.bool T.tt)) a
        return guard eq same ++ guard (T.mkNot eq) (f ++ t)
    | _, _ => oneOfSet c x (.setInsert e₁ (.setInsert e₂ .setEmpty)) a
  | .oneOf x d a => oneOfSet c x d a

/-- A choice from a set whose elements are known. -/
partial def oneOfSet (c : Ctx) (x : String) (d : Expr) (a : Action) : G (List (List T × SV)) := do
    let es ← asSet (← ev c d)
    return (← es.mapM fun (g, v) => do
      if g == T.ff then return []
      let rs ← evA (c.bind x (SV.ofVal v)) a
      return if g == T.tt then rs else rs.map fun (gs, w) => (g :: gs, w)).flatten
end

/-! ### Bounds from the declared types -/

/-- The disjuncts of a term. -/
partial def disjuncts : T → List T
  | .or a b => disjuncts a ++ disjuncts b
  | t => [t]

/-- The conjuncts of a term. -/
partial def conjuncts : T → List T
  | .and a b => conjuncts a ++ conjuncts b
  | t => [t]

/-- The interval one conjunct gives a field: `lo ≤ f ∧ f ≤ hi`, or `f = n₁ ∨ … ∨ f = nₖ`
(a membership in a literal range). -/
def boundOf (t : T) : Option (String × Int × Int) :=
  match t with
  | .and (.le (.lit l) (.ifld f)) (.le (.ifld f') (.lit h)) =>
    if f == f' then some (f, l, h) else none
  | _ =>
    let ds := (disjuncts t).map fun
      | .ieq (.ifld f) (.lit n) | .ieq (.lit n) (.ifld f) => some (f, n)
      | _ => none
    match ds.reduceOption, ds.all Option.isSome with
    | (f, n) :: rest, true =>
      if rest.all (·.1 == f) then
        some (f, rest.foldl (fun m (_, k) => min m k) n, rest.foldl (fun m (_, k) => max m k) n)
      else none
    | _, _ => none

/-- The intervals the conjuncts of a term give the integer fields. -/
def boundsOf (t : T) : Bounds :=
  ((conjuncts t).filterMap boundOf).foldl
    (fun acc (f, l, h) => if (acc.lookup f).isSome then acc else acc ++ [(f, l, h)]) []

end Pipeline.Shallow
