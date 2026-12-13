import Pipeline.Surface.Tr.FragmentPositionLower

/-! # Experimental F0019 / #248, installation and layout without fixed item positions -/

namespace Pipeline.Surface.Tr.Fragment.Positions
open _root_.Surface _root_.Surface.Check

variable {f : SourceFile} {src : Source} {id : Nat} {st : St} {b : Binding} {x : String}
  {kind : _root_.Surface.FnKind}

theorem Method.installed (m : Method f src b x kind) (ms : Methods f src)
    (entry : BodyStart src.layout f.ast.items id st) :
    st.callables.get? ("S::" ++ x) = some
      (match kind with
      | .fn => .fn (if ["S", x] == ["S", "start"] then [] else [.def_ id]) .bool
      | .action => .action (if ["S", x] == ["S", "start"] then [] else [.def_ id]) (.def_ id)) ∧
    st.fnDefs.get? ("S::" ++ x) = some (b.decl, 0) := by
  obtain ⟨_, _, init⟩ := ms.init.source
  obtain ⟨i, here, role⟩ := m.source
  have mem : (some i.ty, b.decl) ∈ f.ast.items.flatMap headers :=
    List.mem_flatMap.mpr ⟨.impl i, here, List.mem_map_of_mem role.mem⟩
  have hit := (entry.inputs _ mem).2.2
  simp only [headerKey, callable, role.owner, role.fn, m.arity, role.label, init.path] at hit
  cases kind <;> exact hit

private theorem init_fields {s : Schema} {h : Header} (c : CoveredBody h)
    (placed : Syntax.Placed h.2) (input : BodyInput s h) (sig : Signature s h)
    (act : h.2.kind = .action) (empty : parameterTypes id h.2 = []) (st : St) :
    ∃ label, s.fields = [(label,.int)] := by
  simp [parameterTypes] at empty
  obtain ⟨noSelf, noParams⟩ := empty
  have impossible {k t} (leaf : StateLeaf (enterBody id h st) id (headerKey h) k t) : False := by
    cases leaf with
    | self has _ => simp [enterBody, bodyContext, noSelf] at has
    | param _ _ hit => simp [enterBody, bodyContext, formalNames, noSelf, noParams] at hit
  cases c with
  | literal r _ shape => exact ⟨_, (r.inputs input shape).2⟩
  | binding r _ shape => exact ⟨_, (r.inputs input shape).2⟩
  | comparison _ shape => cases shape.fn.symm.trans act
  | copy r ref _ shape => exact (impossible ((r.inputs ref placed sig input shape).2.2 id st)).elim
  | visit v =>
    cases v with
    | predicate fn _ _ => cases fn.symm.trans act
    | receiver _ has _ => simp [noSelf] at has
    | parameter _ shape => exact (impossible (param_leaf input act shape id st)).elim

/-- An action without parameters cannot be a receiver, local path or field
copy. Both remaining initializer forms force the entire record layout. -/
theorem Methods.fields (m : Methods f src) (xs : Covered)
    (order : f.ast.items.flatMap headers = xs.map Sigma.fst)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  obtain ⟨i, here, role⟩ := m.init.source
  have mem : (some i.ty, src.init.decl) ∈ f.ast.items.flatMap headers :=
    List.mem_flatMap.mpr ⟨.impl i, here, List.mem_map_of_mem role.mem⟩
  obtain ⟨placed, input, sig, _⟩ := ready.inputs _ mem
  rw [order] at mem
  obtain ⟨⟨k,c⟩, _, eq⟩ := List.mem_map.mp mem
  change k = (some i.ty, src.init.decl) at eq
  subst k
  have empty := m.init.arity id
  rw [role.path, ite_eq_left (by decide)] at empty
  exact init_fields c placed input sig role.fn empty st

end Pipeline.Surface.Tr.Fragment.Positions
