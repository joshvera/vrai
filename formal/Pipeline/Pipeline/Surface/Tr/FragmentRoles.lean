import Pipeline.Surface.Tr.FragmentRetained

/-! # Experimental F0019 / #248, the four selected methods

Keep the witness declarations, spec and model. Recover the methods from
the independent request reader, allowing the implementation to vary.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

private theorem guard_ok {p : Prop} [Decidable p] {u : Unit} (ok : (guard p : Option Unit) = some u) :
    p := by
  unfold guard at ok
  split at ok <;> first | assumption | contradiction

/-- The empty parameter list belongs exactly to init. -/
theorem request_arity {s q f n} (checked : functionSize s q true f = some n) (id : Nat) :
    parameterTypes id f =
      if [s.state, f.name.text] == q.init.path then [] else [.def_ id] := by
  unfold functionSize at checked
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
  obtain ⟨_, _, _, _, ps⟩ := checked
  split at ps <;> try contradiction
  all_goals
    rename_i self args
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at ps
    first | obtain ⟨_, rfl, ps⟩ := ps | obtain ⟨_, _, _, rfl, ps⟩ := ps
    obtain ⟨_, env, _⟩ := ps
    have eq := guard_ok env
    simpa [parameterTypes, self, args] using eq

namespace Witness
variable {i : ImplItem} {src : Source}

def bindings (i : ImplItem) : List Binding :=
  i.items.map fun f => ⟨[i.ty.text, f.name.text], f⟩

structure Role (i : ImplItem) (b : Binding) (name : String) (kind : _root_.Surface.FnKind) : Prop where
  mem : b.decl ∈ i.items
  path : b.path = ["S", name]
  owner : i.ty.text = "S"
  label : b.decl.name.text = name
  fn : b.decl.kind = kind

private theorem role {b : Binding} {name kind}
    (hit : (bindings i).find? (·.path == ["S", name]) = some b)
    (fn : (b.decl.kind == kind) = true) : Role i b name kind := by
  have path := List.find?_some hit
  rw [beq_iff_eq] at path
  obtain ⟨f, mem, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
  simp only [List.cons.injEq, and_true] at path
  refine ⟨mem, by simp [path], path.1, path.2, ?_⟩
  change (f.kind == kind) = true at fn
  change f.kind = kind
  generalize f.kind = k at fn ⊢
  cases k <;> cases kind <;> first | rfl | contradiction

structure Roles (i : ImplItem) (q : Requests) : Prop where
  init : Role i q.init "start" .action
  next : Role i q.next "step" .action
  allow : Role i q.constraint "allowed" .fn
  safe : Role i q.invariant "safe" .fn

private theorem found {fs : List Binding} {b n sz key}
    (run : (do
      let some f := fs.find? (·.path == ["S", key]) | none
      return (f, node [sz]) : Option _) = some (b,n)) :
    fs.find? (·.path == ["S", key]) = some b := by
  split at run <;> try contradiction
  cases run
  assumption

theorem roles {q} (readOk : requests (bindings i) spec model = some q) : Roles i q.1 := by
  unfold requests at readOk
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at readOk
  obtain ⟨_, _, more⟩ := readOk
  split at more <;> try contradiction
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at more
  obtain ⟨_, _, ⟨a, _⟩, ha, ⟨b, _⟩, hb, ⟨c, _⟩, hc, ⟨d, _⟩, hd, _, _, _, kinds, _, _, rfl⟩ := more
  have ok := guard_ok kinds
  simp only [Bool.and_eq_true] at ok
  exact ⟨role (found (fs := bindings i) (sz := leaf) ha) ok.1.1.1.1,
    role (found (fs := bindings i) (sz := leaf) hb) ok.1.1.1.2,
    role (found (fs := bindings i) (sz := node [leaf]) hc) ok.1.1.2,
    role (found (fs := bindings i) (sz := node [leaf]) hd) ok.1.2⟩

def fileOf (i : ImplItem) : SourceFile :=
  (withMethods i).files[0]'(by change 0 < 1; decide)

structure Selection (i : ImplItem) (src : Source) : Prop where
  roles : Roles i src.toRequests
  state : src.layout.state = "S"
  fields : src.layout.fields = [("n", .int)]
  arity : ∀ f ∈ i.items, ∀ id, parameterTypes id f =
    if [src.layout.state, f.name.text] == src.init.path then [] else [.def_ id]
  early : ∀ f ∈ i.items, f.span.hi ≤ 338

theorem select_methods (v : Valid (withMethods i) "demo" src) : Selection i src := by
  have order : (fileOf i).ast.items =
      (fileOf i).ast.items.take 2 ++ .impl i :: .spec spec :: [.model model] := rfl
  have early := Syntax.impl_before_spec v.2.1 (f := fileOf i) rfl order
  have h := v.1
  unfold read at h
  dsimp only [withMethods] at h
  simp only [List.filterMap_cons, List.filterMap_nil] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, _, s, schemaOk, _, _, _, q, _, parts, rfl⟩ := h
  have fields := congrArg (Option.map (fun a => (a.state, a.fields))) schemaOk
  have eq : ("S", [("n", SortTy.int)]) = (s.state, s.fields) := Option.some.inj fields
  simp only [List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil] at q
  refine ⟨roles (i := i) q, (Prod.mk.inj eq).1.symm, (Prod.mk.inj eq).2.symm, ?_,
    fun fn mem => Nat.le_trans (early fn mem) (by decide)⟩
  obtain ⟨_, implOk⟩ := each_success parts (.impl i) (.tail _ (.tail _ (.head _)))
  simp only [Option.bind_eq_some_iff] at implOk
  obtain ⟨_, _, _, methods, _⟩ := implOk
  intro f mem
  obtain ⟨_, ok⟩ := each_success methods f mem
  exact request_arity ok

theorem Selection.installed {id st} (sel : Selection i src)
    (entry : BodyStart src.layout (fileOf i).ast.items id st) {b name kind}
    (role : Role i b name kind) :
    st.callables.get? ("S::" ++ name) = some
      (match kind with
      | .fn => .fn (if ["S", name] == ["S", "start"] then [] else [.def_ id]) .bool
      | .action => .action (if ["S", name] == ["S", "start"] then [] else [.def_ id]) (.def_ id)) := by
  have mem : (some i.ty, b.decl) ∈ (fileOf i).ast.items.flatMap headers :=
    List.mem_flatMap.mpr ⟨.impl i, .tail _ (.tail _ (.head _)), List.mem_map_of_mem role.mem⟩
  have hit := (entry.inputs _ mem).2.2.1
  simp only [headerKey, callable, role.owner, role.fn, sel.arity b.decl role.mem, sel.state,
    role.label, sel.roles.init.path] at hit
  cases kind <;> exact hit

end Witness
end Pipeline.Surface.Tr.Fragment
