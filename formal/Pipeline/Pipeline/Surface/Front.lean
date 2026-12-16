import Surface.Check.Model
import TypedTLA

/-!
# `check`'s types in `elab`'s layout (F0019 S4e)

`elab` reads the types `check` gives every expression (Josh, Dec 11: "elab reads check's typed
tree"), so that `elab` needs no inference of its own and its output is well typed by
construction. `Front.run` checks a model with `record`, which keeps one type per expression,
keyed by the expression's unit and span (`Surface.Check.St.tyAt`). `lay` is that type as the
Typed TLA type of `elab`'s layout (`Pipeline/Surface/Elab.lean`, its module doc):

* `Bool` is `bool`; `Int`, `Nat` and every range `int`; the atoms of a type `atom`.
* A tuple, and a struct's fields in declared order, are right-nested pairs (`Layout.tup`): the
  empty tuple is `bool` (`true`), a tuple of one its component.
* Constructor `i` of `n` is `inr^i (inl payload)`, the last `inr^(n-1) payload`; a payload is
  the tuple of the constructor's fields, `bool` (`false`) when it has none. `Option<T>` is the
  variant `None | Some(T)`.
* `Set`, `Map` and `Seq` are Typed TLA's.

`lay` is `none` on what `elab` does not model: bit vectors and abstract types.
-/

namespace Pipeline.Surface.Front

open Surface.Check (St)

abbrev CTy := Surface.Check.Ty
abbrev TTy := TypedTLA.Ty

/-- `Layout.tup` on types. -/
def tupTy : List TTy → TTy
  | [] => .bool
  | [t] => t
  | t :: ts => .pair t (tupTy ts)

/-- The type of `inject i n` of each constructor's payload. -/
def sumTy : List TTy → TTy
  | [] => .bool
  | [t] => t
  | t :: ts => .sum t (sumTy ts)

/-- `tupTy`, with `bool` for no fields (`payloadOf`). -/
def payloadTy : List TTy → TTy
  | [] => .bool
  | ts => tupTy ts

mutual
/-- `check`'s type in `elab`'s layout. Fuel bounds the unfolding of named types. -/
def lay (st : St) : Nat → CTy → Option TTy
  | 0, _ => none
  | _ + 1, .bool => some .bool
  | _ + 1, .int | _ + 1, .nat | _ + 1, .range .. => some .int
  | _ + 1, .rational | _ + 1, .float _ | _ + 1, .char | _ + 1, .str => none
  | _ + 1, .bv s b => do
    let w ← match b with
      | 8 => some .w8 | 16 => some .w16 | 32 => some .w32 | 64 => some .w64 | _ => none
    return .bv (if s then .signed else .unsigned) w
  | n + 1, .option t => do return .sum .bool (← lay st n t)
  | n + 1, .set t => do return .set (← lay st n t)
  | n + 1, .seq t => do return .seq (← lay st n t)
  | n + 1, .map k v => do return .map (← lay st n k) (← lay st n v)
  | n + 1, .tuple ts => do return tupTy (← layAll st n ts)
  | n + 1, .def_ id => do
    if st.opaqueTys.contains id then return .bool
    let d ← st.types[id]?
    match d.kind with
    | .atoms _ => return .atom
    | .abstract => none
    | .struct fs => return tupTy (← layAll st n (fs.map (·.ty)))
    | .variant cs => return sumTy (← layCtors st n cs)

def layAll (st : St) : Nat → List CTy → Option (List TTy)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, t :: ts => do return (← lay st n t) :: (← layAll st n ts)

def layCtors (st : St) : Nat → List Surface.Check.Ctor → Option (List TTy)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, c :: cs => do return payloadTy (← layAll st n (c.fields.map (·.ty))) :: (← layCtors st n cs)
end

/-- Depth for `lay`: a type nests far less deep than this in any model. -/
def layDepth : Nat := 1000

/-- `check` on a model, keeping every expression's type. -/
def run (g : Surface.Graph) (model : String) : Except String St :=
  (Surface.Check.checkModel g model (record := true)).mapError (·.msg)

/-- The type `check` gives the expression of unit `u` at `sp`, in `elab`'s layout. -/
def tyAt (st : St) (u : Nat) (sp : Surface.Span) : Option TTy := do
  lay st layDepth (← st.tyAt.get? (u, sp.lo, sp.hi))

end Pipeline.Surface.Front
