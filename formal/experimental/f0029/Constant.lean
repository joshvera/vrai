import Provider

namespace F0029.Raw.Provider
open Surface

structure Constant extends Location where
  name : String

/-- A declaration with its own initializer. No callable owner or formals
are available when checking this assignment. -/
def assignment (g : Graph) : Select Constant := fun q => do
  let .const d ← q.toLocation.read g | none
  guard (d.name.text = q.name)
  let some v := d.value | none
  return ⟨[], d.ty, v⟩

theorem assignment_origin (h : Origin (assignment g) q c) :
    ∃ file d, g.files[q.unit]? = some file ∧ file.path = q.file ∧
      file.ast.items[q.item]? = some (.const d) ∧ d.name.text = q.name ∧
      d.ty = c.body.result ∧ d.value = some c.body.value ∧ c.env = empty := by
  obtain ⟨item, found, steps⟩ := Option.bind_eq_some_iff.mp h.selected
  obtain ⟨file, loc, hit⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, pathEq, ix⟩ := Option.bind_eq_some_iff.mp hit
  cases item <;> try contradiction
  rename_i d
  obtain ⟨_, nameEq, result⟩ := Option.bind_eq_some_iff.mp steps
  simp only [guard, failure, pure] at pathEq nameEq
  split at pathEq <;> try contradiction
  split at nameEq <;> try contradiction
  rename_i pathHit nameHit
  split at result <;> try contradiction
  rename_i v value
  have eq := Option.some.inj result
  have env := scope_iff.mpr h.parameters
  rw [← eq] at env
  exact ⟨file, d, loc, pathHit, ix, nameHit, congrArg Body.result eq,
    by rw [← eq]; exact value, (Option.some.inj env).symm⟩

/-- A closed value at the declared layout. Specialize the shared result
to the empty runtime scope as well as the empty lexical scope. -/
theorem assigned (ok : provide (assignment g) q = some (t, code)) :
    ∃ file d v k, g.files[q.unit]? = some file ∧ file.path = q.file ∧
      file.ast.items[q.item]? = some (.const d) ∧ d.name.text = q.name ∧
      d.value = some v ∧ scalar d.ty = some k ∧
      TypedTLA.HasType (fun _ => none) code (layout k.kind) ∧
      ∀ result, TypedTLA.evalM cfg TypedTLA.FnEnv.empty (fun _ => none) code = result ↔
        ∃ r, Observes empty (some (.scalar k)) v t empty r ∧ Slice.outcome t.shape r = result := by
  obtain ⟨c, h, _, typed, meaning⟩ := provided ok
  obtain ⟨file, d, loc, pathHit, ix, nameHit, ty, value, fresh⟩ := assignment_origin h
  rw [fresh] at typed meaning
  exact ⟨file, d, c.body.value, c.dst, loc, pathHit, ix, nameHit, value,
    ty ▸ h.result, typed, meaning empty⟩

end F0029.Raw.Provider
