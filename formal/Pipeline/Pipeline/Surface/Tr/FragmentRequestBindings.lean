import Pipeline.Surface.Tr.FragmentReorderedWitness

/-! # Experimental F0019 / #248, declarations selected by arbitrary valid requests -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check

variable {g : Graph} {m : String} {src : Source} {f : SourceFile} {sp : SpecItem}
  {mo : ModelItem} {b : Binding} {id : Nat} {st : St}

structure Chosen (f : SourceFile) (src : Source) (b : Binding) : Prop where
  header : ∃ o, (o,b.decl) ∈ f.ast.items.flatMap headers ∧ headerPath (o,b.decl) = b.path
  arity : ∀ id, parameterTypes id b.decl = if b.path == src.init.path then [] else [.def_ id]
  shape : b.path = [b.decl.name.text] ∨ b.path = [src.layout.state,b.decl.name.text]

theorem Chosen.hit (h : Chosen f src b) (start : BodyStart src.layout f.ast.items id st) :
    st.fnDefs.get? ("::".intercalate b.path) = some (b.decl, 0) := by
  obtain ⟨o, mem, path⟩ := h.header
  rw [← path]
  have hit := (start.inputs _ mem).2.2.2
  cases o <;> exact hit

def uses (p : _root_.Surface.Path) (es : List _root_.Surface.ModelEntry) :=
  (es.filterMap fun | .spec q _ => some q | _ => none) = [p]

structure Kinds (q : Requests) : Prop where
  init : q.init.decl.kind = .action
  next : q.next.decl.kind = .action
  allow : q.constraint.decl.kind = .fn
  safe : q.invariant.decl.kind = .fn
  distinct : q.next.path ≠ q.init.path

structure Targets (f : SourceFile) (src : Source) (sp : SpecItem) (mo : ModelItem) : Prop where
  spec : ∃ p, uses p mo.entries ∧ one p = some sp.name.text
  kinds : Kinds src.toRequests
  init : Chosen f src src.init
  next : Chosen f src src.next
  allow : Chosen f src src.constraint
  safe : Chosen f src src.invariant

private theorem pick {fs es key pred pair} (ok : reference fs es key pred = some pair) :
    pair.1 ∈ fs := by
  unfold reference at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  · simp only [pure, Option.bind_eq_bind, Option.bind_some] at ok
    split at ok <;> try contradiction
    rename_i _ hit
    cases ok
    exact List.mem_of_find?_eq_some hit
  · cases pred <;> simp [guard, failure] at ok
    split at ok <;> try contradiction
    rename_i _ hit
    cases ok
    exact List.mem_of_find?_eq_some hit

private theorem choose {fs q} (ok : requests fs sp mo = some q) :
    (∃ p, uses p mo.entries ∧ one p = some sp.name.text) ∧
    Kinds q.1 ∧ q.1.init ∈ fs ∧ q.1.next ∈ fs ∧ q.1.constraint ∈ fs ∧ q.1.invariant ∈ fs := by
  unfold requests at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at ok
  obtain ⟨_, _, more⟩ := ok
  split at more <;> try contradiction
  rename_i p hp
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at more
  obtain ⟨_, same, ⟨a,_⟩, ha, ⟨b,_⟩, hb, ⟨c,_⟩, hc, ⟨d,_⟩, hd, _, _, _, kinds, _, _, rfl⟩ := more
  have yes {b : Bool} {u : Unit} (h : (guard (b = true) : Option Unit) = some u) : b = true := by
    unfold guard at h
    split at h <;> first | assumption | contradiction
  have eq := yes kinds
  simp only [Bool.and_eq_true, bne_iff_ne] at eq
  have kind {x y : _root_.Surface.FnKind} (h : (x == y) = true) : x = y := by
    cases x <;> cases y <;> first | rfl | contradiction
  refine ⟨⟨p,hp,?_⟩, ⟨kind eq.1.1.1.1, kind eq.1.1.1.2, kind eq.1.1.2, kind eq.1.2,
    Ne.symm eq.2⟩, pick ha, pick hb, pick hc, pick hd⟩
  unfold guard at same
  split at same <;> try contradiction
  exact beq_iff_eq.mp (by assumption)

private theorem free_arity {s q f n} (ok : functionSize s q false f = some n) (id : Nat) :
    parameterTypes id f = if [f.name.text] == q.init.path then [] else [.def_ id] := by
  unfold functionSize at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, _, _, ps⟩ := ok
  split at ps <;> try contradiction
  all_goals
    rename_i self args
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at ps
    first | obtain ⟨_, rfl, ps⟩ := ps | obtain ⟨_, _, _, rfl, ps⟩ := ps
    obtain ⟨_, env, _⟩ := ps
    have guard_ok {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) :
        p := by
      unfold guard at h
      split at h <;> first | assumption | contradiction
    simpa [parameterTypes, self, args] using guard_ok env

theorem targets (v : Valid g m src) (hf : g.files = [f])
    (models : Effects.models f.ast = [mo])
    (specs : (f.ast.items.filterMap fun | .spec s => some s | _ => none) = [sp]) :
    Targets f src sp mo := by
  have sig := signature_inputs v hf
  have h := v.1
  unfold Effects.models at models
  unfold read at h
  rw [hf] at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i sp' spEq
  split at h <;> try contradiction
  rename_i mo' moEq
  obtain rfl := List.singleton_inj.mp (spEq.symm.trans specs)
  obtain rfl := List.singleton_inj.mp (moEq.symm.trans models)
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, _, s, _, _, _, q, req, sizes, parts, rfl⟩ := h
  have chosen : ∀ b ∈ f.ast.items.flatMap Positions.bindings, Chosen f ⟨q.1,s,node sizes⟩ b := by
    intro b mem
    obtain ⟨item, here, inside⟩ := List.mem_flatMap.mp mem
    cases item <;> simp only [Positions.bindings, List.mem_nil_iff, List.mem_singleton] at inside <;>
      try contradiction
    · rename_i i
      obtain ⟨a, belongs, rfl⟩ := List.mem_map.mp inside
      obtain ⟨_, implOk⟩ := each_success parts _ here
      simp only [Option.bind_eq_some_iff] at implOk
      obtain ⟨_, _, _, methods, _⟩ := implOk
      obtain ⟨_, ok⟩ := each_success methods a belongs
      refine ⟨⟨some i.ty, List.mem_flatMap.mpr ⟨_, here, List.mem_map_of_mem belongs⟩, rfl⟩,
        ?_, .inr (by simp only [(sig.simple _ here).1])⟩
      intro id
      have ar := request_arity ok id
      have owner : i.ty.text = s.state := (sig.simple _ here).1
      rw [← owner] at ar
      exact ar
    · subst b
      obtain ⟨_, ok⟩ := each_success parts _ here
      exact ⟨⟨none, List.mem_flatMap.mpr ⟨_, here, .head _⟩, rfl⟩,
        free_arity (s := s) (q := q.1) ok, .inl rfl⟩
  obtain ⟨use, kinds, i, n, c, a⟩ := choose (fs := f.ast.items.flatMap Positions.bindings) req
  exact ⟨use, kinds, chosen _ i, chosen _ n, chosen _ c, chosen _ a⟩

end Pipeline.Surface.Tr.Fragment.Inventory
