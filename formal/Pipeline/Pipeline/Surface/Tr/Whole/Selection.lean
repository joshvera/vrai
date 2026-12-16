import Pipeline.Surface.Tr.Fragment
import Surface.Check.Model

/-! Experimental #248. Resolve the requested model and the spec it names
in the entry file. Other files and differently named siblings are immaterial.
The recording checker supplies the second, independent identity check. -/
namespace Pipeline.Surface.Tr.Fragment.Whole
open _root_.Surface

def modelsNamed (f : SourceFile) (m : String) :=
  (Effects.models f.ast).filter (·.name.text == m)

def specsNamed (f : SourceFile) (name : String) :=
  f.ast.items.filterMap fun
    | .spec s => if s.name.text == name then some s else none
    | _ => none

def references (mo : ModelItem) : List _root_.Surface.Path :=
  mo.entries.filterMap fun | .spec p _ => some p | _ => none

/-- The entry comes first in both checkModelInfo and accept. Never
search a dependency for a missing entry declaration. -/
def select? (g : Graph) (m : String) : Option (SourceFile × ModelItem × SpecItem) := do
  let f ← g.files.head?
  guard (f.path == g.entry && g.models.contains m)
  let [mo] := modelsNamed f m | none
  let [p] := references mo | none
  let name ← one p
  let [sp] := specsNamed f name | none
  return (f,mo,sp)

structure Selection (g : Graph) (m : String) (f : SourceFile) (mo : ModelItem)
    (sp : SpecItem) : Prop where
  entry : g.files.head? = some f
  path : f.path = g.entry
  listed : m ∈ g.models
  model : modelsNamed f m = [mo]
  spec : specsNamed f sp.name.text = [sp]

/-- The unit recorded for the entry and the checker's resolved model
must identify the same source sites, even for two equal entry lists. -/
structure Identity (st : Check.St) (f : SourceFile) (mo : ModelItem) : Prop where
  entry : st.units[0]?.map (·.path) = some f.path
  name : st.model.name = mo.name
  span : st.model.span = mo.span

/- State each mismatch independently of the predicate so weakening a
field to a reflexive equality breaks the corresponding rejection proof. -/
namespace Identity
variable {st : Check.St} {f : SourceFile} {mo : ModelItem}

theorem rejectsEntry (mismatch : st.units[0]?.map (·.path) ≠ some f.path) :
    ¬ Identity st f mo :=
  fun h => mismatch h.entry

theorem rejectsName (mismatch : st.model.name ≠ mo.name) : ¬ Identity st f mo :=
  fun h => mismatch h.name

theorem rejectsSpan (mismatch : st.model.span ≠ mo.span) : ¬ Identity st f mo :=
  fun h => mismatch h.span

end Identity

theorem Selection.resolve {g m f mo sp} (h : Selection g m f mo sp)
    {p} (useSpec : references mo = [p]) (ref : one p = some sp.name.text) :
    select? g m = some (f,mo,sp) := by
  have listed : g.models.contains m = true := by simpa using h.listed
  simp only [select?,h.entry,h.path,beq_self_eq_true,listed,h.model,useSpec,ref,h.spec,
    bind,Option.bind,Bool.and_self,guard,↓reduceIte,pure]

end Pipeline.Surface.Tr.Fragment.Whole
