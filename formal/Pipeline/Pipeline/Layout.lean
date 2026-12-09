import Pipeline.Model

/-!
# The layout of records, literal sets and conjunctions in Typed TLA

Typed TLA has no records: a record of `n` fields is a right-nested pair, the last field the
last pair's second component, and a record of one field is the field. The hand translations
and `Surface.elab` share these.
-/

namespace Pipeline

open TypedTLA

def setOf : List Expr → Expr
  | [] => .setEmpty
  | e :: es => .setInsert e (setOf es)

def ands : List Expr → Expr
  | [] => .boolLit true
  | [e] => e
  | e :: es => .and e (ands es)

/-- A right-nested tuple. -/
def tup : List Expr → Expr
  | [] => .boolLit true
  | [e] => e
  | e :: es => .pair e (tup es)

/-- Field `i` of an `n`-tuple. -/
def fld : Nat → Nat → Expr → Expr
  | 0, 1, e => e
  | 0, _, e => .fst e
  | i + 1, n + 1, e => fld i n (.snd e)
  | _, 0, e => e

end Pipeline
