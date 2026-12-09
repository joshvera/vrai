import Pipeline.Layout

/-!
# The layout of a sequence in Typed TLA

Typed TLA has sequence values and `seqEmpty`, `head`, `tail`, `seqAppend`, `seqLen` and
`seqIdx`, but no expression that makes a sequence of one element, so no non-empty sequence can
be written. `elab` therefore lays a spock `Seq<T>` out with what Typed TLA can build, as it
does records and variants: a sequence of `n` elements is the pair of `n` and the map from
`0, .., n - 1` to its elements. Maps are kept sorted by key, so equal sequences are equal
values.

Every operation errs where spock's does: an index outside the sequence, `head` and `tail` of
the empty sequence, and a slice outside the sequence. The builders take the names of the
variables they bind; an operand is evaluated once.
-/

namespace Pipeline.Surface.Seq

open TypedTLA

/-- An expression that always errs. -/
def undef : Expr := .mapIdx .mapEmpty (.boolLit false)

def lit (es : List Expr) : Expr :=
  .pair (.intLit es.length)
    (es.zipIdx.foldl (fun m (e, i) => .mapUpdate m (.intLit i) e) .mapEmpty)

def len (s : Expr) : Expr := .fst s

def idx (s i : Expr) : Expr := .mapIdx (.snd s) i

def head (s : Expr) : Expr := idx s (.intLit 0)

def isEmpty (s : Expr) : Expr := .eq (len s) (.intLit 0)

/-- The elements `lo, .., lo + n - 1` of the sequence `s`, as a sequence of length `n`. -/
def shifted (i : Var) (s lo n : Expr) : Expr :=
  .pair n (.mapOf i (.rangeSet (.intLit 0) (.sub n (.intLit 1))) (idx s (.add lo (.var i))))

def tail (t i : Var) (s : Expr) : Expr :=
  .letIn t s (.ite (.lt (.intLit 0) (len (.var t)))
    (shifted i (.var t) (.intLit 1) (.sub (len (.var t)) (.intLit 1)))
    (head (.var t)))

def push (t : Var) (s x : Expr) : Expr :=
  .letIn t s (.pair (.add (len (.var t)) (.intLit 1)) (.mapUpdate (.snd (.var t)) (len (.var t)) x))

def concat (ta tb i : Var) (a b : Expr) : Expr :=
  .letIn ta a (.letIn tb b
    (.pair (.add (len (.var ta)) (len (.var tb)))
      (.mapOf i (.rangeSet (.intLit 0) (.sub (.add (len (.var ta)) (len (.var tb))) (.intLit 1)))
        (.ite (.lt (.var i) (len (.var ta))) (idx (.var ta) (.var i))
          (idx (.var tb) (.sub (.var i) (len (.var ta))))))))

/-- `s.slice(lo, hi)`: the elements `lo, .., hi - 1`; an error unless `0 ≤ lo ≤ hi ≤ len`. -/
def slice (t l h i : Var) (s lo hi : Expr) : Expr :=
  .letIn t s (.letIn l lo (.letIn h hi
    (.ite (.and (.le (.intLit 0) (.var l)) (.and (.le (.var l) (.var h)) (.le (.var h) (len (.var t)))))
      (shifted i (.var t) (.var l) (.sub (.var h) (.var l)))
      undef)))

/-- The set of the sequence's elements. -/
def elems (t i : Var) (s : Expr) : Expr :=
  .letIn t s (.comp i (.rangeSet (.intLit 0) (.sub (len (.var t)) (.intLit 1))) (.boolLit true)
    (idx (.var t) (.var i)))

/-- `lit`, on values. -/
def val (vs : List Val) : Val :=
  .pair (.int vs.length) (.map (sortEntries (vs.zipIdx.map fun (v, i) => (.int i, v))))

end Pipeline.Surface.Seq
