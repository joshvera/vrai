import Pipeline.Surface.Tr.FragmentReferenceWrites

/-! # Experimental F0019 / #248, variable spec and model placement

The request shapes and labels here are those of the capture family.
Every span varies independently, even the two identifiers in a path,
the path itself, and its enclosing expression. No offsets are computed
from token widths. The spec and model can occur anywhere in the file.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

structure MethodSpans where
  owner : Span
  method : Span
  path : Span
  expr : Span

def MethodSpans.name (s : MethodSpans) (x : String) : _root_.Surface.Path :=
  ⟨[⟨"S",s.owner⟩, ⟨x,s.method⟩], s.path⟩

def MethodSpans.ref (s : MethodSpans) (x : String) : SExpr :=
  .mk (.path (s.name x)) s.expr

structure Positions where
  specName : Span
  initKey : Span
  init : MethodSpans
  initEntry : Span
  nextKey : Span
  next : MethodSpans
  nextEntry : Span
  specSpan : Span
  modelName : Span
  useName : Span
  usePath : Span
  useEntry : Span
  allowKey : Span
  allow : MethodSpans
  allowSeq : Span
  allowEntry : Span
  safeKey : Span
  safe : MethodSpans
  safeSeq : Span
  safeEntry : Span
  deadlockKey : Span
  deadlock : Span
  deadlockEntry : Span
  modelSpan : Span

namespace Positions
variable {p : Positions} {f : SourceFile} {src : Source} {g : Graph}

def spec (p : Positions) : SpecItem :=
  ⟨⟨"behavior",p.specName⟩, [
    .set ⟨"init",p.initKey⟩ (p.init.ref "start") p.initEntry,
    .set ⟨"next",p.nextKey⟩ (p.next.ref "step") p.nextEntry], p.specSpan⟩

def useSpec (p : Positions) : _root_.Surface.Path := ⟨[⟨"behavior",p.useName⟩], p.usePath⟩

def model (p : Positions) : ModelItem :=
  ⟨⟨"demo",p.modelName⟩, none, [
    .spec p.useSpec p.useEntry,
    .set ⟨"constraints",p.allowKey⟩ (.mk (.seq [p.allow.ref "allowed"]) p.allowSeq) p.allowEntry,
    .set ⟨"invariants",p.safeKey⟩ (.mk (.seq [p.safe.ref "safe"]) p.safeSeq) p.safeEntry,
    .set ⟨"deadlock",p.deadlockKey⟩ (.mk (.bool true) p.deadlock) p.deadlockEntry], p.modelSpan⟩

def paths (p : Positions) : Paths :=
  ⟨p.init.name "start", p.next.name "step", p.allow.name "allowed", p.safe.name "safe"⟩

structure Form (p : Positions) (f : SourceFile) : Prop where
  specs : (f.ast.items.filterMap fun | .spec s => some s | _ => none) = [p.spec]
  models : Effects.models f.ast = [p.model]

theorem Form.ranges (form : p.Form f) (v : Valid g "demo" src) (hf : g.files = [f]) :
    Syntax.RequestRanges f.ast.items p.spec p.model := by
  obtain ⟨sp, mo, _, models, specs, ranges, _⟩ := request_sites v hf
  obtain rfl := List.singleton_inj.mp (models.symm.trans form.models)
  obtain rfl := List.singleton_inj.mp (specs.symm.trans form.specs)
  exact ranges

def bindings : _root_.Surface.Item → List Binding
  | .impl i => Witness.bindings i
  | .fn f => [⟨[f.name.text], f⟩]
  | _ => []

structure Method (f : SourceFile) (src : Source) (b : Binding) (x : String)
    (kind : _root_.Surface.FnKind) : Prop where
  source : ∃ i, _root_.Surface.Item.impl i ∈ f.ast.items ∧ Witness.Role i b x kind
  state : src.layout.state = "S"
  arity : ∀ id, parameterTypes id b.decl =
    if ["S",x] == src.init.path then [] else [.def_ id]

structure Methods (f : SourceFile) (src : Source) : Prop where
  init : Method f src src.init "start" .action
  next : Method f src src.next "step" .action
  allow : Method f src src.constraint "allowed" .fn
  safe : Method f src src.invariant "safe" .fn

private theorem kind_eq {x y : _root_.Surface.FnKind} (h : (x == y) = true) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

private theorem found {fs : List Binding} {b n sz key}
    (run : (do
      let some f := fs.find? (·.path == ["S", key]) | none
      return (f, node [sz]) : Option _) = some (b,n)) :
    b ∈ fs ∧ b.path = ["S",key] := by
  split at run <;> try contradiction
  rename_i _ hit
  cases run
  have eq := List.find?_some hit
  exact ⟨List.mem_of_find?_eq_some hit, beq_iff_eq.mp eq⟩

private theorem selected {fs q} (ok : requests fs p.spec p.model = some q) :
    let has := fun (b : Binding) x kind => b ∈ fs ∧ b.path = ["S",x] ∧ b.decl.kind = kind
    has q.1.init "start" .action ∧ has q.1.next "step" .action ∧
      has q.1.constraint "allowed" .fn ∧ has q.1.invariant "safe" .fn := by
  unfold requests at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at ok
  obtain ⟨_, _, more⟩ := ok
  split at more <;> try contradiction
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at more
  obtain ⟨_, _, ⟨a, _⟩, ha, ⟨b, _⟩, hb, ⟨c, _⟩, hc, ⟨d, _⟩, hd, _, _, u, kinds, _, _, rfl⟩ := more
  have yes {b : Bool} (h : (guard (b = true) : Option Unit) = some u) : b = true := by
    unfold guard at h
    split at h <;> first | assumption | contradiction
  have eq := yes kinds
  simp only [Bool.and_eq_true] at eq
  obtain ⟨i, ip⟩ := found (fs := fs) (sz := leaf) (key := "start") ha
  obtain ⟨n, np⟩ := found (fs := fs) (sz := leaf) (key := "step") hb
  obtain ⟨l, lp⟩ := found (fs := fs) (sz := node [leaf]) (key := "allowed") hc
  obtain ⟨s, sp⟩ := found (fs := fs) (sz := node [leaf]) (key := "safe") hd
  exact ⟨⟨i, ip, kind_eq eq.1.1.1.1⟩, ⟨n, np, kind_eq eq.1.1.1.2⟩,
    ⟨l, lp, kind_eq eq.1.1.2⟩, ⟨s, sp, kind_eq eq.1.2⟩⟩

theorem Form.methods (form : p.Form f) (v : Valid g "demo" src) (hf : g.files = [f]) :
    Methods f src := by
  have sig := signature_inputs v hf
  have h := v.1
  have models := form.models
  unfold Effects.models at models
  unfold read at h
  rw [hf] at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i sp spEq
  split at h <;> try contradiction
  rename_i mo moEq
  obtain rfl := List.singleton_inj.mp (spEq.symm.trans form.specs)
  obtain rfl := List.singleton_inj.mp (moEq.symm.trans models)
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, _, s, _, _, _, q, req, sizes, parts, rfl⟩ := h
  have hits := selected (p := p) (fs := f.ast.items.flatMap bindings) req
  have method : ∀ {b : Binding} {x kind},
      b ∈ f.ast.items.flatMap bindings ∧ b.path = ["S",x] ∧ b.decl.kind = kind →
      Method f ⟨q.1,s,node sizes⟩ b x kind := by
    rintro b x kind ⟨mem, path, fn⟩
    obtain ⟨item, here, inside⟩ := List.mem_flatMap.mp mem
    cases item <;> simp only [bindings, List.mem_nil_iff, List.mem_singleton] at inside <;>
      try contradiction
    · rename_i i
      obtain ⟨a, belongs, rfl⟩ := List.mem_map.mp inside
      have sides := path
      simp only [List.cons.injEq, and_true] at sides
      have state : s.state = "S" := ((sig.simple _ here).1).symm.trans sides.1
      refine ⟨⟨i, here, belongs, path, sides.1, sides.2, fn⟩, state, ?_⟩
      obtain ⟨_, implOk⟩ := each_success parts _ here
      simp only [Option.bind_eq_some_iff] at implOk
      obtain ⟨_, _, _, methods, _⟩ := implOk
      obtain ⟨_, ok⟩ := each_success methods a belongs
      intro id
      have ar := request_arity ok id
      rw [state, sides.2] at ar
      exact ar
    · subst b
      simp at path
  exact ⟨method hits.1, method hits.2.1, method hits.2.2.1, method hits.2.2.2⟩

theorem Methods.selected (m : Methods f src) (p : Positions) :
    p.paths.Selected p.spec p.model src := by
  obtain ⟨_, _, i⟩ := m.init.source
  obtain ⟨_, _, n⟩ := m.next.source
  obtain ⟨_, _, c⟩ := m.allow.source
  obtain ⟨_, _, v⟩ := m.safe.source
  exact ⟨⟨_, _, _, .head _, rfl, .direct _⟩, ⟨_, _, _, .tail _ (.head _), rfl, .direct _⟩,
    ⟨_, _, _, .tail _ (.head _), rfl, .singleton _ _⟩,
    ⟨_, _, _, .tail _ (.tail _ (.head _)), rfl, .singleton _ _⟩,
    i.path.symm, n.path.symm, c.path.symm, v.path.symm⟩

end Positions
end Pipeline.Surface.Tr.Fragment
