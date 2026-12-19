import Provider

namespace F0029.Raw.Provider
open Surface

/-- A concrete associated function. Identify the enclosing impl and the
member independently, including when different owners reuse a name. -/
structure Callable extends Location where
  owner : String
  member : Nat
  name : String

def callable (g : Graph) : Select Callable := fun q => do
  let .impl decl ← q.toLocation.read g | none
  guard (decl.ty.text = q.owner ∧ decl.traitPath.isNone ∧ decl.traitArgs.isEmpty ∧
    decl.typeParams.isEmpty ∧ decl.tyArgs.isEmpty ∧ decl.bounds.isEmpty)
  let f ← decl.items[q.member]?
  guard (f.name.text = q.name ∧ f.kind == .fn ∧ f.selfParam.isNone ∧ f.typeParams.isEmpty)
  let .mk [] value _ := f.body | none
  return ⟨f.params, f.ret, value⟩

theorem callable_origin (h : Origin (callable g) q c) :
    ∃ file decl f p, g.files[q.unit]? = some file ∧ file.path = q.file ∧
      file.ast.items[q.item]? = some (.impl decl) ∧ decl.ty.text = q.owner ∧
      decl.items[q.member]? = some f ∧ f.name.text = q.name ∧
      f.params = c.body.params ∧ f.ret = c.body.result ∧
      f.body = .mk [] c.body.value p := by
  obtain ⟨item, found, steps⟩ := Option.bind_eq_some_iff.mp h.selected
  obtain ⟨file, loc, hit⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, pathEq, ix⟩ := Option.bind_eq_some_iff.mp hit
  cases item <;> try contradiction
  rename_i decl
  obtain ⟨_, implOk, steps⟩ := Option.bind_eq_some_iff.mp steps
  obtain ⟨f, member, steps⟩ := Option.bind_eq_some_iff.mp steps
  obtain ⟨_, fnOk, result⟩ := Option.bind_eq_some_iff.mp steps
  simp only [guard, failure, pure] at pathEq implOk fnOk
  split at pathEq <;> try contradiction
  split at implOk <;> try contradiction
  split at fnOk <;> try contradiction
  rename_i pathHit ownerHit nameHit
  split at result <;> try contradiction
  rename_i value p body
  have eq := Option.some.inj result
  exact ⟨file, decl, f, p, loc, pathHit, ix, ownerHit.1, member, nameHit.1,
    congrArg Body.params eq, congrArg Body.result eq, by rw [← eq]; exact body⟩

end F0029.Raw.Provider
