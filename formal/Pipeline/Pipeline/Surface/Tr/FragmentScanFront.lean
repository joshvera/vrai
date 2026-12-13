import Pipeline.Surface.Tr.FragmentScanState

/-! # Experimental F0019 / #248, from the checked bodies to the front state -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check CoveredBody
open Capture (initial run_to_recursion_of_info)

variable {g : Graph} {m : String} {f : SourceFile} {src : Source} {mo : ModelItem}
  {sp : SpecItem} {xs ys : Entries} {ps : Paths} {id : Nat} {st checked last : St}

structure Checked (g : Graph) (m : String) (f : SourceFile) (src : Source)
    (mo : ModelItem) (sp : SpecItem) (xs ys : Entries) (ps : Paths) (id : Nat)
    (st checked last : St) : Prop where
  prepared : Prepared g f src mo sp xs ys ps id st
  bodies : Check.defineCallables.run st = .ok ([], checked)
  lower : Lowering f src sp xs ys ps id checked last
  stable : Stable st last
  pending : last.pending = []
  refs : last.refs = {}
  run : (Check.run false).run (initial g f mo) = .ok (checkedInfo ps, last)
  front : Front.run g m = .ok last
  plain : NamedLt.Plain last
  acceptEq : accept g m = trFull last

/-- The production run consumes the body diagnostics, lowers the model
at unit zero, drains the empty queue, and traverses the empty call graph. -/
theorem Prepared.finish (p : Prepared g f src mo sp xs ys ps id st) (v : Valid g m src)
    (bodies : Check.defineCallables.run st = .ok ([], checked))
    (keep : Stable st checked) (cur : checked.cur = 0) (ordinary : checked.synthetic = false) :
    Checked g m f src mo sp xs ys ps id st checked (ps.lowered id checked) := by
  have lower := p.lower keep cur ordinary
  have stable := keep.trans lower.stable
  have pending := stable.pending.trans p.start.pending
  have refs := stable.refs.trans (declaration_refs v p.file p.models p.decl)
  have run : (Check.run false).run (initial g f mo) =
      .ok (checkedInfo ps, ps.lowered id checked) := by
    rw [run_to_recursion_of_info p.decl bodies lower.inRoot pending, StateT.run_bind,
      mark_recursion_empty _ refs]
    rfl
  obtain ⟨front, acceptEq⟩ := front_from_run v p.file p.models run lower.result.effects
  have plain := stable.plain ⟨p.effects, declaration_transparent v p.file p.models p.decl,
    p.start.fresh.expected, p.start.fresh.monoExpected⟩
  exact ⟨p, bodies, lower, stable, pending, refs, run, front, plain, acceptEq⟩

/-- Source syntax and the closed init signature force a single integer
field. Neither the state name nor the init's owner is fixed. -/
theorem Targets.fields (t : Targets f src sp mo) (cs : Covered)
    (order : f.ast.items.flatMap headers = cs.map Sigma.fst)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  obtain ⟨o, mem, _⟩ := t.init.header
  obtain ⟨placed, input, sig, _⟩ := ready.inputs _ mem
  rw [order] at mem
  obtain ⟨⟨k,c⟩, _, eq⟩ := List.mem_map.mp mem
  change k = (o, src.init.decl) at eq
  subst k
  have empty := t.init.arity id
  rw [ite_eq_left (beq_self_eq_true _)] at empty
  exact Positions.init_fields c placed input sig t.kinds.init empty st

/-- All valid request forms and orders, including free and shared
references. The only classification supplied is on callable bodies. -/
theorem front (v : Valid g m src) (hf : g.files = [f]) (cs : Covered)
    (order : f.ast.items.flatMap headers = cs.map Sigma.fst) :
    ∃ mo sp xs ys ps id st,
      let checked := afterCovered id st cs
      let last := ps.lowered id checked
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Scalar src.layout id last ∧ last.typeUnits[id]? = some 0 ∧
      ∀ h ∈ f.ast.items.flatMap headers, ∃ c, Witness.Site src.layout id h c checked := by
  obtain ⟨file,mo,sp,xs,ys,ps,id,st,p⟩ := prepare v
  obtain rfl := List.singleton_inj.mp (p.file.symm.trans hf)
  have ready := recording_start v hf p.start
  obtain ⟨label, fields⟩ := p.plan.targets.fields cs order ready
  have scalar := p.scalar label fields
  rw [order] at ready
  have pass := covered_prefix (s := src.layout) (id := id) (st := st) cs [] (cut := 0)
    (by rw [List.append_nil]; exact ready) scalar p.start.fresh.synthetic (fun _ _ => Nat.zero_le _) []
  simp only [List.append_nil] at pass
  obtain ⟨loop, done, keep, ordinary⟩ := pass
  let checked := afterCovered id st cs
  let last := ps.lowered id checked
  have bodies : Check.defineCallables.run st = .ok ([], checked) := by
    rw [p.start.traversal, order, loop, bodyLoop_nil _ _ done.pending]
  have result := p.finish v bodies keep.toStable done.scope.plain.cur ordinary
  have sites := Positions.covered_sites cs ready scalar p.start.fresh.synthetic
  rw [← order] at sites
  have units : last.typeUnits = st.typeUnits := by
    simp only [last, Paths.lowered, Paths.withState, Paths.actions, Paths.write, Capture.resolve,
      checked, covered_units]
  obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp (scalar.slot fields)
  refine ⟨mo, sp, xs, ys, ps, id, st, result, scalar.transfer result.stable, ?_, sites⟩
  rw [units, declaration_units v hf p.models p.decl, Array.getElem?_replicate, ite_eq_left lt]

end Pipeline.Surface.Tr.Fragment.Inventory
