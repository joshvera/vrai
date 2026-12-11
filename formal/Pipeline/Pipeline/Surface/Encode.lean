import Pipeline.Layout
import Pipeline.Surface.Meaning

/-!
# The surface encoding's term builders

How a construct of the surface language is written as a Typed TLA term: constructors and
matches of variants, `lo..<hi`, literals of values, and `enabled`. The front end writes these
terms, and the lowering check (`Lowering/*`) lifts spock's IR into the same shapes.
-/

namespace Pipeline.Surface


/-- Constructor `i` of `n`. -/
def inject : Nat → Nat → TExpr → TExpr
  | 0, 1, p => p
  | 0, _, p => .inl p
  | i + 1, n + 1, p => .inr (inject i n p)
  | _, 0, p => p

def payloadOf : List TExpr → TExpr
  | [] => .boolLit false
  | es => tup es

/-- A match on a variant: one `(payload variable, body)` per constructor, in order. -/
def matchChain (tmp : String) : TExpr → List (String × TExpr) → TExpr
  | _, [] => .boolLit false
  | s, [(x, b)] => .letIn x s b
  | s, (x, b) :: rest => .matchSum s x b tmp (matchChain tmp (.var tmp) rest)

def decr : TExpr → TExpr
  | .intLit n => .intLit (n - 1)
  | e => .sub e (.intLit 1)

/-- The set `lo..<hi`: `lo..=hi-1` where `hi` is a literal and `hi - 1` a 64-bit integer, and
otherwise `lo..=hi` without `hi`. Under checked integers `hi - 1` errs at the least 64-bit
integer, where spock's `RangeSetExcl` is the empty set. -/
def rangeExcl (lo hi : TExpr) : TExpr :=
  match hi with
  | .intLit n =>
    if TypedTLA.inI64b (n - 1) then .rangeSet lo (.intLit (n - 1))
    else .setDiff (.rangeSet lo hi) (setOf [hi])
  | _ => .setDiff (.rangeSet lo hi) (setOf [hi])

mutual
/-- A value as a literal. -/
def quote : TypedTLA.Val → Option TExpr
  | .bool b => some (.boolLit b)
  | .int n => some (.intLit n)
  | .atom a => some (.atomLit a)
  | .pair a b => do return .pair (← quote a) (← quote b)
  | .inl v => .inl <$> quote v
  | .inr v => .inr <$> quote v
  | .set vs => setOf <$> quoteAll vs
  | _ => none
def quoteAll : List TypedTLA.Val → Option (List TExpr)
  | [] => some []
  | v :: vs => do return (← quote v) :: (← quoteAll vs)
end

/-- Whether a variant value `v` of `n` constructors is constructor `i`. -/
def isCtor (tmp : String) (n i : Nat) (v : TExpr) : TExpr :=
  matchChain tmp v ((List.range n).map fun k => ("_", .boolLit (k = i)))

/-- An expression of every type that errs when evaluated: `CHOOSE x ∈ {} : TRUE`. -/
def unreachable : TExpr := .choose "_" .setEmpty (.boolLit true)

/-- The payload of `v` if it is constructor `i` of `n`. Every use is guarded by `isCtor`, so
the other constructors' branch is never evaluated; it is `unreachable`, which has the
payload's type, so that the term is well typed (`Model.Typed`). -/
def payloadAt (tmp pv : String) (n i : Nat) (v : TExpr) : TExpr :=
  matchChain tmp v ((List.range n).map fun k =>
    if k = i then (pv, .var pv) else ("_", unreachable))

mutual
/-- Whether an action has a step, as a predicate: spock's `enabled(a)`. The parts are read in
the action's order and the reading stops at the first step found, as the IR's `enabled`
does: `any` is a disjunction and a choice an `exists`. The step's value is evaluated, so an
error in it is an error of the predicate. -/
def enabledOf : TAction → TExpr
  | .ret e => .letIn "_" e (.boolLit true)
  | .letAct x e a => .letIn x e (enabledOf a)
  | .req c a => .and c (enabledOf a)
  | .any bs => enabledAny bs
  | .oneOf x d a => .existsIn x d (enabledOf a)
def enabledAny : List TAction → TExpr
  | [] => .boolLit false
  | [a] => enabledOf a
  | a :: as => .or (enabledOf a) (enabledAny as)
end

end Pipeline.Surface
