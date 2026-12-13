import Pipeline.Surface.Tr.FragmentScanLower

/-! # Experimental F0019 / #248, lowering from the actual declaration tables -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check
open CoveredBody
open Capture (Root initial)

variable {g : Graph} {m : String} {f : SourceFile} {src : Source} {mo : ModelItem}
  {sp : SpecItem} {xs ys : Entries} {ps : Paths} {id : Nat} {st checked last : St}

structure Prepared (g : Graph) (f : SourceFile) (src : Source) (mo : ModelItem) (sp : SpecItem)
    (xs ys : Entries) (ps : Paths) (id : Nat) (st : St) : Prop where
  file : g.files = [f]
  models : Effects.models f.ast = [mo]
  specs : (f.ast.items.filterMap fun | .spec s => some s | _ => none) = [sp]
  plan : Plan f src mo sp xs ys ps
  decl : declarationRun g f mo = .ok ([], st)
  start : BodyStart src.layout f.ast.items id st
  root : Root st
  entries : st.model.entries = mo.entries
  spec : st.specs.get? sp.name.text = some (sp,0)
  effects : st.effects = []
  scalar : ∀ label, src.layout.fields = [(label,.int)] → Scalar src.layout id st

theorem prepare (v : Valid g m src) : ∃ f mo sp xs ys ps id st, Prepared g f src mo sp xs ys ps id st := by
  obtain ⟨f, mo, hf, hm, _, _, _, st, id, sp, decl, tables, declared, specs, _, _, start⟩ := define_consts v
  obtain ⟨xs, ys, ps, h⟩ := plan v hf hm specs.single
  have units : st.units = (initial g f mo).units := by
    rw [specs.written, declared.unchanged, tables.unchanged]
    exact (definition_inputs v hf _).1
  have root : Root st := ⟨start.owner.plain.cur, start.owner.plain.root, by rw [units]; rfl,
    start.fresh.record, start.fresh.inMono, start.fresh.synthetic, start.fresh.dispatch⟩
  refine ⟨f, mo, sp, xs, ys, ps, id, st, hf, hm, specs.single, h, decl, start, root,
    by rw [specs.model], specs.hit, declaration_effects v hf hm decl, ?_⟩
  intro label fields
  have hit := declared.owner.hit
  rw [declared.names] at hit
  have slot := IntRecord.int_layout v hf tables hit fields
  exact ⟨⟨label, fields, by rw [specs.types, declared.types, slot]⟩, start.fresh.fields⟩

structure Lowering (f : SourceFile) (src : Source) (sp : SpecItem) (xs ys : Entries)
    (ps : Paths) (id : Nat) (checked last : St) : Prop where
  spec : (Check.specSettings sp 0).run checked = .ok (settings sp.entries, checked)
  writes : Writes ps id checked
  actions : (Check.behavior (settings sp.entries) "spec" sp.name).run checked =
    .ok ((Paths.key ps.init, Paths.key ps.next, .def_ id), ps.actions checked)
  lower : (Check.lowerModel false).run checked = .ok (checkedInfo ps, last)
  inRoot : (inUnit 0 (Check.lowerModel false)).run checked = .ok (checkedInfo ps, last)
  stable : Stable checked last
  reads : Positions.BodyReads f checked last
  result : Result src ps id (xs ++ sp.entries ++ ys) last

theorem Prepared.lower (p : Prepared g f src mo sp xs ys ps id st)
    (keep : Stable st checked) (cur : checked.cur = 0) (ordinary : checked.synthetic = false) :
    Lowering f src sp xs ys ps id checked (ps.lowered id checked) := by
  have root : Root checked := ⟨cur, by rw [keep.units, p.root.root], by rw [keep.units, p.root.uses],
    keep.record.trans p.root.record, keep.inMono.trans p.root.mono, ordinary,
    keep.dispatch.trans p.root.dispatch⟩
  have writes := (p.plan.calls p.start keep).writes root
  have run := p.plan.lower_model root (by rw [keep.model, p.entries])
    (by rw [keep.specs, p.spec]) writes
  have current : (ps.lowered id checked).cur = 0 := by
    unfold Paths.lowered Paths.withState Paths.actions Paths.write Capture.resolve
    exact cur
  obtain ⟨reads, result⟩ := p.plan.result p.start p.entries p.spec p.effects keep
  exact ⟨p.plan.expansion.spec_settings _ _, writes, p.plan.actions writes, run,
    run_root _ _ _ _ cur current run,
    (Paths.After.earlier (ps := ps) (cut := 0)
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ id checked).toStable,
    reads, result⟩

/-- No body classifier is needed to run the lowerer at the declaration
state. The same proof applies after any traversal preserving the tables
and restoring the root unit and recording mode. -/
theorem lowering (v : Valid g m src) :
    ∃ f mo sp xs ys ps id st, Prepared g f src mo sp xs ys ps id st ∧
      Lowering f src sp xs ys ps id st (ps.lowered id st) ∧
      ∀ checked, Stable st checked → checked.cur = 0 → checked.synthetic = false →
        Lowering f src sp xs ys ps id checked (ps.lowered id checked) := by
  obtain ⟨f,mo,sp,xs,ys,ps,id,st,p⟩ := prepare v
  exact ⟨f,mo,sp,xs,ys,ps,id,st,p,
    p.lower (Earlier.refl 0 st).toStable p.root.cur p.root.synthetic, fun _ => p.lower⟩

end Pipeline.Surface.Tr.Fragment.Inventory
