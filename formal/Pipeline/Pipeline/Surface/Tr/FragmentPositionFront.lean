import Pipeline.Surface.Tr.FragmentPositionRefs

/-! # Experimental F0019 / #248, a common front state regardless of item order -/

namespace Pipeline.Surface.Tr.Fragment.Positions
open _root_.Surface _root_.Surface.Check CoveredBody
open Capture (initial info run_to_recursion)

variable {g : Graph} {f : SourceFile} {src : Source} {p : Positions} {id : Nat} {st : St}

def BodyReads (f : SourceFile) (before last : St) : Prop :=
  ∀ fn ∈ f.ast.items.flatMap Syntax.functions, ∀ pos, Syntax.Inside fn.span pos → ∀ cx : Cx,
    let new := {cx with st := last}
    let old := {cx with st := before}
    new.resAtRec 0 pos = old.resAtRec 0 pos ∧ new.tyAtRec 0 pos = old.tyAtRec 0 pos ∧
      new.wantAtRec 0 pos = old.wantAtRec 0 pos

/-- No cutoff relative to the spec or model. The request writes leave
every read within every function unchanged, in both recording modes. -/
theorem Form.frame (form : p.Form f) (v : Valid g "demo" src) (hf : g.files = [f])
    (id : Nat) (st : St) :
    p.paths.Resolved (p.paths.lowered id st) ∧ BodyReads f st (p.paths.lowered id st) := by
  have selected := (form.methods v hf).selected p
  have ranges := form.ranges v hf
  exact ⟨(selected.separate ranges).resolved id st, fun _ mem _ pos =>
    (selected.avoids ranges mem pos).reads id st⟩

theorem Ready.lowered (r : Ready p id st) : Ready p id (p.paths.lowered id st) := by
  unfold Paths.lowered Paths.withState Paths.actions Paths.write Capture.resolve
  exact ⟨⟨r.cur, r.root, r.uses, r.record, r.mono, r.synthetic, r.dispatch⟩,
    r.entries, r.selected, r.init, r.next, r.invariant, r.constraint⟩

/-- The suffix of subsequent bodies preserves each site's earlier trace.
Only the next step, lowering, needs the more local BodyReads property. -/
theorem covered_sites {s : Schema} (xs : Covered)
    (ready : LoopReady s id (xs.map Sigma.fst) st)
    (scalar : Scalar s id st) (ordinary : st.synthetic = false)
    (h : Header) (mem : h ∈ xs.map Sigma.fst) :
    ∃ c, Witness.Site s id h c (afterCovered id st xs) := by
  obtain ⟨⟨k, c⟩, visit, eq⟩ := List.mem_map.mp mem
  change k = h at eq
  subst k
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem visit
  simp only [List.map_append, List.map_cons] at ready
  obtain ⟨_, atH, before, _⟩ := covered_prefix pre (h :: post.map Sigma.fst)
    ready scalar ordinary (cut := 0) (fun _ _ => Nat.zero_le _) []
  have slot := scalar.transfer before.toStable
  let t := afterCovered id st pre
  have here := c.keeps id t (atH.inputs h (.head _)).1 (Nat.zero_le _)
  have rest := covered_prefix post [] (cut := h.2.span.hi) (st := c.finish id t)
    (by rw [List.append_nil]; exact (c.advance atH slot []).2) (slot.transfer here.toStable)
    (c.restored id t) (List.pairwise_cons.mp atH.ordered).1 []
  refine ⟨c, ⟨t, _, atH, ?_⟩⟩
  simp only [afterCovered, List.foldl_append, List.foldl_cons]
  exact rest.2.2.1

structure Result (p : Positions) (g : Graph) (f : SourceFile) (src : Source)
    (id : Nat) (st checked last : St) : Prop where
  declarations : declarationRun g f p.model = .ok ([], st)
  bodies : Check.defineCallables.run st = .ok ([], checked)
  lower : (Check.lowerModel false).run checked = .ok (info, last)
  run : (Check.run false).run (initial g f p.model) = .ok (info, last)
  front : Front.run g "demo" = .ok last
  effects : last.effects = []
  state : last.stateTy = some (.def_ id)
  layout : Scalar src.layout id last
  ready : Ready p id last
  resolved : p.paths.Resolved last
  stable : Stable checked last
  sites : ∀ h ∈ f.ast.items.flatMap headers, ∃ c, Witness.Site src.layout id h c checked
  reads : BodyReads f checked last
  entries : entriesIn last = .ok (p.expanded, 0)
  references : References p src last
  behavior : behaviorOf last = .ok (Capture.requested src)
  acceptEq : accept g "demo" = trFull last

/-- Read directly from the finish of the relevant visit. Both the
suffix and request lowering are accounted for, even for an initializer
that occurs after the spec. -/
theorem Result.site {checked last} (r : p.Result g f src id st checked last)
    (h : Header) (mem : h ∈ f.ast.items.flatMap headers) :
    ∃ (c : CoveredBody h) (t : St) (hs : List Header), LoopReady src.layout id (h :: hs) t ∧
      Stable (c.finish id t) last ∧
      ∀ pos, Syntax.Inside h.2.span pos → ∀ cx : Cx,
        let new := {cx with st := last}
        let old := {cx with st := c.finish id t}
        new.resAtRec 0 pos = old.resAtRec 0 pos ∧ new.tyAtRec 0 pos = old.tyAtRec 0 pos ∧
          new.wantAtRec 0 pos = old.wantAtRec 0 pos := by
  have fn : h.2 ∈ f.ast.items.flatMap Syntax.functions := by
    obtain ⟨item, present, found⟩ := List.mem_flatMap.mp mem
    refine List.mem_flatMap.mpr ⟨item, present, ?_⟩
    cases item <;> simp only [headers, Syntax.functions] at * <;> try contradiction
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp found
      exact ha
    · rw [List.mem_singleton.mp found]; exact .head _
  obtain ⟨c, ⟨t, hs, ready, keep⟩⟩ := r.sites h mem
  refine ⟨c, t, hs, ready, keep.toStable.trans r.stable, ?_⟩
  intro pos inside cx
  have lt := Nat.lt_of_lt_of_le inside.2.1 inside.2.2
  obtain ⟨res, ty, want⟩ := r.reads _ fn _ inside cx
  refine ⟨res.trans ?_, ty.trans ?_, want.trans ?_⟩ <;>
    simp only [Cx.resAtRec, Cx.tyAtRec, Cx.wantAtRec, keep.monoRes pos lt,
      keep.monoTy pos lt, keep.ty pos lt, keep.res pos lt, keep.wants, keep.mono]

/-- Only source form and the syntactic classification of the bodies are
specialized. Declaration order, spans, method grouping and layout come
from the actual file and its independent validity. -/
theorem front_with_layout (v : Valid g "demo" src) (hf : g.files = [f]) (form : p.Form f)
    (xs : Covered) (order : f.ast.items.flatMap headers = xs.map Sigma.fst) :
    ∃ id st, let checked := afterCovered id st xs
             let last := p.paths.lowered id checked
             p.Result g f src id st checked last ∧ NamedLt.Plain last ∧
               last.typeUnits[id]? = some 0 := by
  have methods := form.methods v hf
  obtain ⟨file, mo, files, hm, _, defined, calls, st, id, sp, decl, tables,
    declared, specs, _, _, start⟩ := define_consts v
  obtain rfl := List.singleton_inj.mp (files.symm.trans hf)
  obtain rfl := List.singleton_inj.mp (hm.symm.trans form.models)
  obtain rfl := List.singleton_inj.mp (specs.single.symm.trans form.specs)
  have ready := recording_start v hf start
  obtain ⟨label, fields⟩ := methods.fields xs order ready
  have hit := declared.owner.hit
  rw [declared.names] at hit
  have slot := IntRecord.int_layout v hf tables hit fields
  have scalar : Scalar src.layout id st :=
    ⟨⟨label, fields, by rw [specs.types, declared.types, slot]⟩, start.fresh.fields⟩
  rw [order] at ready
  have pass := covered_prefix (s := src.layout) (id := id) (st := st) xs [] (cut := 0)
    (by rw [List.append_nil]; exact ready) scalar start.fresh.synthetic (fun _ _ => Nat.zero_le _) []
  simp only [List.append_nil] at pass
  obtain ⟨loop, done, keep, ordinary⟩ := pass
  let checked := afterCovered id st xs
  let last := p.paths.lowered id checked
  have bodies : Check.defineCallables.run st = .ok ([], checked) := by
    rw [start.traversal, order, loop, bodyLoop_nil _ _ done.pending]
  have saved : Stable st checked := keep.toStable
  have r : Ready p id checked := by
    refine ⟨⟨done.scope.plain.cur, done.scope.plain.root, ?_, done.record, done.mono,
      ordinary, saved.dispatch.trans start.fresh.dispatch⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have units : checked.units = (initial g file p.model).units := by
        rw [saved.units, specs.written, declared.unchanged,
          tables.unchanged]
        exact (definition_inputs v hf _).1
      rw [units]; rfl
    · rw [saved.model, specs.model]
    · rw [saved.specs]; exact specs.hit
    · rw [saved.calls]; exact (methods.init.installed methods start).1
    · rw [saved.calls]; exact (methods.next.installed methods start).1
    · rw [saved.calls]; exact (methods.safe.installed methods start).1
    · rw [saved.calls]; exact (methods.allow.installed methods start).1
  have step : Stable checked last :=
    (Paths.After.earlier (ps := p.paths) (cut := 0)
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ id checked).toStable
  have stable := saved.trans step
  have lower := lower_model r
  have root := run_root _ _ _ _ r.cur r.lowered.cur lower
  have doneRun := run_to_recursion (g := g) (f := file) (mo := p.model) decl bodies root
    (stable.pending.trans start.pending)
  have refs := stable.refs.trans (declaration_refs v hf form.models decl)
  have run : (Check.run false).run (initial g file p.model) = .ok (info, last) := by
    rw [doneRun, StateT.run_bind, mark_recursion_empty _ refs]
    rfl
  have effects := stable.effects.trans (declaration_effects v hf form.models decl)
  obtain ⟨frontOk, acceptEq⟩ := front_from_run v hf form.models run effects
  obtain ⟨resolved, reads⟩ := form.frame v hf id checked
  have sites := covered_sites xs ready scalar start.fresh.synthetic
  rw [← order] at sites
  have plain := stable.plain ⟨declaration_effects v hf form.models decl,
    declaration_transparent v hf form.models decl, start.fresh.expected, start.fresh.monoExpected⟩
  have units : last.typeUnits = st.typeUnits := by
    simp only [last, Paths.lowered, Paths.withState, Paths.actions, Paths.write, Capture.resolve,
      checked, covered_units]
  obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp (scalar.slot fields)
  refine ⟨id, st, ⟨decl, bodies, lower, run, frontOk, effects, rfl, scalar.transfer stable,
    r.lowered, resolved, step, sites, reads, entries_in r.lowered, methods.references start stable resolved,
    methods.behavior start stable r.lowered resolved effects, acceptEq⟩, plain, ?_⟩
  rw [units, declaration_units v hf form.models decl, Array.getElem?_replicate, ite_eq_left lt]

theorem front (v : Valid g "demo" src) (hf : g.files = [f]) (form : p.Form f)
    (xs : Covered) (order : f.ast.items.flatMap headers = xs.map Sigma.fst) :
    ∃ id st, let checked := afterCovered id st xs
             p.Result g f src id st checked (p.paths.lowered id checked) := by
  obtain ⟨id, st, result, _⟩ := front_with_layout v hf form xs order
  exact ⟨id, st, result⟩

end Pipeline.Surface.Tr.Fragment.Positions
