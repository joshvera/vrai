import Callable

namespace F0029.Raw.Provider
open Surface

/-- One requested type argument for an inherent impl. The owner, binder
and occurrence of the binder in the signature come from the source. -/
structure Instance extends Callable where
  argument : TypeExpr

def bareName : TypeExpr → Option String
  | .mk (.path ⟨[x], _⟩ []) _ => some x.text
  | _ => none

def instantiate (x : Ident) (arg : TypeExpr) : Param → Param
  | .mk id t sp => .mk id (if bareName t = some x.text then arg else t) sp

/-- impl<T> Box<T> with a function returning T. Formals may be T or
concrete scalars. Reject a binder shadowing a scalar type name. -/
def specialize (g : Graph) : Select Instance := fun q => do
  let .impl d ← q.toLocation.read g | none
  let [x] := d.typeParams | none
  guard (d.ty.text = q.owner ∧ d.tyArgs.map bareName = [some x.text] ∧
    d.traitPath.isNone ∧ d.traitArgs.isEmpty ∧ d.bounds.isEmpty)
  let f ← d.items[q.member]?
  guard (f.name.text = q.name ∧ bareName f.ret = some x.text ∧ scalar f.ret = none ∧
    f.kind == .fn ∧ f.selfParam.isNone ∧ f.typeParams.isEmpty)
  let .mk [] value _ := f.body | none
  return ⟨f.params.map (instantiate x q.argument), q.argument, value⟩

theorem specialization_origin (h : Origin (specialize g) q c) :
    ∃ file d x f p, g.files[q.unit]? = some file ∧ file.path = q.file ∧
      file.ast.items[q.item]? = some (.impl d) ∧ d.ty.text = q.owner ∧
      d.typeParams = [x] ∧ d.tyArgs.map bareName = [some x.text] ∧
      d.items[q.member]? = some f ∧ f.name.text = q.name ∧
      Formals (f.params.map (instantiate x q.argument)) c.env ∧ bareName f.ret = some x.text ∧
      scalar q.argument = some c.dst ∧ f.body = .mk [] c.body.value p := by
  obtain ⟨item, found, steps⟩ := Option.bind_eq_some_iff.mp h.selected
  obtain ⟨file, loc, hit⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, pathEq, ix⟩ := Option.bind_eq_some_iff.mp hit
  cases item <;> try contradiction
  rename_i d
  dsimp only at steps
  split at steps <;> try contradiction
  rename_i x binder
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
  have dst := h.result
  have ps := h.parameters
  rw [← eq] at dst ps
  exact ⟨file, d, x, f, p, loc, pathHit, ix, ownerHit.1, binder, ownerHit.2.1, member,
    nameHit.1, ps, nameHit.2.1, dst, by rw [← eq]; exact body⟩

end F0029.Raw.Provider
