import Pipeline.Surface.Tr.FragmentRequestRefs

/-! # Experimental F0019 / #248, the request interface after the four writes -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check
open Capture (requested refsFor)

variable {g : Graph} {m : String} {f : SourceFile} {src : Source} {mo : ModelItem}
  {sp : SpecItem} {xs ys : Entries} {ps : Paths} {st checked last : St} {id : Nat}

structure Result (src : Source) (ps : Paths) (id : Nat) (es : Entries) (last : St) : Prop where
  entries : entriesIn last = .ok (es,0)
  refs : ps.Resolved last
  effects : last.effects = []
  state : last.stateTy = some (.def_ id)
  stateful : stateless last = false
  behavior : behaviorOf last = .ok (requested src)
  first : ∀ loc, refFn last (.mk (.path ps.init) loc) = .ok (requested src).init
  step : ∀ loc, refFn last (.mk (.path ps.next) loc) = .ok (requested src).next
  allow : Predicate last "constraints" src.constraint
  safe : Predicate last "invariants" src.invariant
  deadlock : deadlockOf last = .ok true
  absent : ∀ key, ¬ supported key → setting last key = none
  ignored : ignoredOf last true [] = []

theorem Plan.result (h : Plan f src mo sp xs ys ps) (start : BodyStart src.layout f.ast.items id st)
    (model : st.model.entries = mo.entries) (spec : st.specs.get? sp.name.text = some (sp, 0))
    (empty : st.effects = []) (keep : Stable st checked) :
    let last := ps.lowered id checked
    Positions.BodyReads f checked last ∧ Result src ps id (xs ++ sp.entries ++ ys) last := by
  let last := ps.lowered id checked
  obtain ⟨refs, reads⟩ := h.frame id checked
  have step : Stable checked last :=
    (Paths.After.earlier (ps := ps) (cut := 0)
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ id checked).toStable
  have saved := keep.trans step
  have root : last.units[0]!.pre = "" := by rw [saved.units, start.owner.plain.root]
  have source : last.model.entries = mo.entries := by rw [saved.model, model]
  have entries := h.expansion.entries source root (by rw [saved.specs, spec])
  have effects := saved.effects.trans empty
  refine ⟨reads, entries, refs, effects, rfl, h.stateful source,
    h.behavior start saved entries refs effects rfl,
    h.targets.init.reference start saved h.selected.initName refs.init,
    h.targets.next.reference start saved h.selected.nextName refs.next,
    h.predicate start saved entries h.targets.allow h.selected.allowName refs.allow (by decide) h.allow,
    h.predicate start saved entries h.targets.safe h.selected.safeName refs.safe (by decide) h.safe,
    h.deadlock_on entries, ?_, h.expansion.ignored entries⟩
  intro key other
  rw [setting, entriesOf, entries]
  exact h.expansion.no_other other

/-- The declaration state is reached by the real eight passes. Every
subsequent body traversal preserving these tables admits the same
request reads after the four writes. This does not yet identify the
writes with lowerModel for arbitrary source order. -/
theorem requests_of_valid (v : Valid g m src) :
    ∃ f mo sp xs ys ps id st, g.files = [f] ∧ Effects.models f.ast = [mo] ∧
      (f.ast.items.filterMap fun | .spec s => some s | _ => none) = [sp] ∧
      declarationRun g f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
      Capture.Root st ∧ Plan f src mo sp xs ys ps ∧
      ∀ checked, Stable st checked →
        let last := ps.lowered id checked
        Positions.BodyReads f checked last ∧ Result src ps id (xs ++ sp.entries ++ ys) last := by
  obtain ⟨f, mo, hf, hm, _, _, _, st, id, sp, decl, tables, declared, specs, _, _, start⟩ := define_consts v
  obtain ⟨xs, ys, ps, h⟩ := plan v hf hm specs.single
  have root : Capture.Root st := by
    refine ⟨start.owner.plain.cur, start.owner.plain.root, ?_, start.fresh.record,
      start.fresh.inMono, start.fresh.synthetic, start.fresh.dispatch⟩
    have units : st.units = (Capture.initial g f mo).units := by
      rw [specs.written, declared.unchanged, tables.unchanged]
      exact (definition_inputs v hf _).1
    rw [units]; rfl
  exact ⟨f, mo, sp, xs, ys, ps, id, st, hf, hm, specs.single, decl, start, root, h, fun _ =>
    h.result start (by rw [specs.model]) specs.hit (declaration_effects v hf hm decl)⟩

end Pipeline.Surface.Tr.Fragment.Inventory
