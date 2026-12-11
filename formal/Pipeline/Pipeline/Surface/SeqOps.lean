import Pipeline.Layout

/-!
# Sequences

A spock `Seq<T>` is a Typed TLA sequence. `lit` builds a literal from `seqSingle` and
`seqAppend`; the other operations are Typed TLA's own (`head`, `tail`, `seqLen`, `seqIdx`,
`seqSlice`), so each errs where spock's does: an index outside the sequence, `head` and `tail`
of the empty sequence, and a slice outside the sequence. `elems` takes the names of the
variables it binds; its operand is evaluated once.
-/

namespace Pipeline.Surface.Seq

open TypedTLA

/-- An expression that always errs. -/
def undef : Expr := .mapIdx .mapEmpty (.boolLit false)

def lit (es : List Expr) : Expr := es.foldr (fun e s => .seqAppend (.seqSingle e) s) .seqEmpty

def len (s : Expr) : Expr := .seqLen s

def idx (s i : Expr) : Expr := .seqIdx s i

def head (s : Expr) : Expr := .head s

def isEmpty (s : Expr) : Expr := .eq (len s) (.intLit 0)

def tail (s : Expr) : Expr := .tail s

def push (s x : Expr) : Expr := .seqAppend s (.seqSingle x)

def concat (a b : Expr) : Expr := .seqAppend a b

/-- `s.slice(lo, hi)`: the elements `lo, .., hi - 1`; an error unless `0 ≤ lo ≤ hi ≤ len`. -/
def slice (s lo hi : Expr) : Expr := .seqSlice s lo hi

/-- The set of the sequence's elements: `t[i - 1]` for `i` in `1..=len(t)`. Neither `len(t)`
nor `i - 1 ≥ 0` overflows, whatever the sequence's length (`len(t) - 1` would past `2^63`). -/
def elems (t i : Var) (s : Expr) : Expr :=
  .letIn t s (.comp i (.rangeSet (.intLit 1) (len (.var t))) (.boolLit true)
    (idx (.var t) (.sub (.var i) (.intLit 1))))

/-- `lit`, on values. -/
def val (vs : List Val) : Val := .seq vs

end Pipeline.Surface.Seq
