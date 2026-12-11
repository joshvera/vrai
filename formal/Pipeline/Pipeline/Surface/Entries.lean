import Pipeline.Fx
import Pipeline.Surface.Ast
import Pipeline.Surface.Meaning

/-!
# A model's entries in the parser's tree

What every front end reads off the tree before it translates anything: the models a file
declares, a model's entries (after its base's, with a `spec` entry replaced by the spec's), and
operations' names.
-/

namespace Pipeline.Surface

/-- An operation's name. -/
def opName (iface op : String) : OpName := iface ++ "." ++ op

def fuelErr {α : Type} : E α := throw "elaboration ran out of fuel (a recursive definition?)"

def defaultFuel : Nat := 400

/-- The models a file declares. -/
def modelNames (file : File) : List String :=
  file.items.filterMap fun
    | .model n _ _ => some n
    | _ => none

/-- The model's entries, after its base's and with a `spec` entry replaced by the spec's. -/
def entriesOf (items : List Item) : Nat → String → E (List ModelEntry)
  | 0, _ => fuelErr
  | fuel + 1, name => do
    let some (base, entries) := items.findSome? fun
        | .model n b es => if n = name then some (b, es) else none
        | _ => none
      | throw s!"no model {name}"
    let inherited ← match base with
      | some b => entriesOf items fuel b
      | none => pure []
    let own ← entries.mapM fun
      | .spec [s] => match items.findSome? fun
          | .spec n es => if n = s then some es else none
          | _ => none with
        | some es => pure es
        | none => throw s!"no spec {s}"
      | .spec p => throw s!"the spec {"::".intercalate p} of another file"
      | e => pure [e]
    return inherited ++ own.flatten

end Pipeline.Surface
