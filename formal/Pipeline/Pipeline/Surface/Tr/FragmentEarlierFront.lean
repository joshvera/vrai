import Pipeline.Surface.Tr.FragmentRoles

/-! # Experimental F0019 / #248, from retained recordings to the front end -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

namespace Earlier
variable {cut : Nat} {st t : St}

theorem resolve (keep : Earlier cut st t) {lo : Nat} (late : cut ≤ lo) (hi : Nat) (fn : String) :
    Earlier cut st (Capture.resolve t lo hi fn) := by
  apply keep.trans
  refine ⟨by constructor <;> rfl, fun _ _ => rfl, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  intro p lt
  simp only [Capture.resolve, Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq,
    Nat.ne_of_gt (Nat.lt_of_lt_of_le lt late), false_and, and_false, ↓reduceIte]

/-- All four references are recorded at or after the first spec path. -/
theorem lowered (st : St) (id : Nat) (early : cut ≤ 338) :
    Earlier cut st (Capture.lowered id st) := by
  have init := (Earlier.refl cut st).resolve early 346 "S::start"
  have step := init.resolve (lo := 355) (by omega) 362 "S::step"
  have set : Earlier cut st (Capture.stateSet id st) :=
    step.trans ⟨by constructor <;> rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have safe := set.resolve (lo := 450) (by omega) 457 "S::safe"
  exact safe.resolve (lo := 419) (by omega) 429 "S::allowed"

end Earlier

namespace Witness
open Capture

variable {i : ImplItem} {src : Source} {id : Nat} {mo : ModelItem} {st t : St}

theorem ready_after_bodies (v : Valid (withMethods i) "demo" src)
    (hm : Effects.models (fileOf i).ast = [mo])
    (run : declarationRun (withMethods i) (fileOf i) mo = .ok ([], st))
    (entry : BodyStart src.layout (fileOf i).ast.items id st)
    (keep : Stable st t) (cur : t.cur = 0) (ordinary : t.synthetic = false) :
    Ready id t := by
  have sel := select_methods v
  obtain ⟨file, m, files, models, _, defined, calls, u, _, sp, passes, tables,
    declared, specs, _⟩ := define_consts v
  have fileEq : file = fileOf i := List.singleton_inj.mp files.symm
  subst file
  obtain rfl := List.singleton_inj.mp (models.symm.trans hm)
  have eq : u = st := (Prod.mk.inj (Except.ok.inj (passes.symm.trans run))).2
  subst u
  have modelEq : m = model := List.singleton_inj.mp models.symm
  have specEq : sp = spec := List.singleton_inj.mp specs.single.symm
  subst sp
  refine ⟨⟨cur, ?_, ?_, keep.record.trans entry.fresh.record, keep.inMono.trans entry.fresh.inMono,
    ordinary, keep.dispatch.trans entry.fresh.dispatch⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [keep.units]; exact entry.owner.plain.root
  · rw [keep.units, specs.written, declared.unchanged, tables.unchanged]; rfl
  · rw [keep.model, specs.model, modelEq]
  · rw [keep.specs]; exact specs.hit
  · rw [keep.calls]; exact sel.installed entry sel.roles.init
  · rw [keep.calls]; exact sel.installed entry sel.roles.next
  · rw [keep.calls]; exact sel.installed entry sel.roles.safe
  · rw [keep.calls]; exact sel.installed entry sel.roles.allow

/-- The production lowerer, both diagnostic checks, pending drain and recursion
pass all run on the exact result of the body traversal. -/
theorem front_after_bodies (v : Valid (withMethods i) "demo" src)
    (hm : Effects.models (fileOf i).ast = [mo])
    (decl : declarationRun (withMethods i) (fileOf i) mo = .ok ([], st))
    (entry : BodyStart src.layout (fileOf i).ast.items id st)
    (bodies : Check.defineCallables.run st = .ok ([], t))
    (keep : Stable st t) (cur : t.cur = 0) (ordinary : t.synthetic = false) :
    let last := lowered id t
    (Check.run false).run (initial (withMethods i) (fileOf i) mo) = .ok (info, last) ∧
    Front.run (withMethods i) "demo" = .ok last ∧ last.effects = [] ∧
    Ready id last ∧ last.stateTy = some (.def_ id) ∧ ResolvedRefs last ∧
    entriesIn last = .ok (expanded, 0) ∧ accept (withMethods i) "demo" = trFull last := by
  have ready := ready_after_bodies v hm decl entry keep cur ordinary
  have lower := lower_root ready
  have stable := keep.trans (Earlier.lowered t id (Nat.le_refl _)).toStable
  have done := run_to_recursion decl bodies lower (stable.pending.trans entry.pending)
  have refs := stable.refs.trans (declaration_refs v rfl hm decl)
  have run : (Check.run false).run (initial (withMethods i) (fileOf i) mo) =
      .ok (info, lowered id t) := by
    rw [done, StateT.run_bind, mark_recursion_empty _ refs]
    rfl
  have effects := stable.effects.trans (declaration_effects v rfl hm decl)
  obtain ⟨front, acceptEq⟩ := front_from_run v rfl hm run effects
  have lastReady := lowered_ready ready
  exact ⟨run, front, effects, lastReady, (lower_frame id t).1, resolved_refs id t,
    entries_in lastReady, acceptEq⟩

end Witness
end Pipeline.Surface.Tr.Fragment
