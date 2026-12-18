import Pipeline.Surface.Tr.Whole.Records.CheckerTables

/-! F0019, #440. Constants are installed once before type definitions.
A path can use the same row after header checking, both pending queues,
and the model pass. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Pass

namespace ConstantRows

variable {g : Graph} {m : String} {st : St}

def headers : Check.M Unit := do
  Check.declareTypes
  Check.declareConsts false
  Check.checkGivens
  Check.defineTypes
  Check.declareCallables
  Check.declareDerived
  Check.declareSpecs

/-- The declaration loop installs each constant together with its key.
Specializations during header resolution may extend the callable table,
but cannot remove a constant or drop a key from the assignment loop. -/
theorem scheduledRows {j} (run : headers.run (BodyEntry.recordingStart st) = .ok ((),j)) :
    Assigned j ∧ Scheduled j ∧ ∀ k d, j.consts.get? k = some d →
      Sourced st k d ∧ DeclaredIn (BodyLimits.Cache.source st) k d := by
  unfold headers at run
  obtain ⟨_,a,types,h⟩ := bindRun run
  obtain ⟨⟨⟩,b,consts,h⟩ := bindRun h
  obtain ⟨_,c,givens,h⟩ := bindRun h
  obtain ⟨_,z,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,e,calls,h⟩ := bindRun h
  obtain ⟨_,f,derived,specs⟩ := bindRun h
  have init := Safe.declareTypes _ (.refl _) types
  have before : Assigned a ∧ Scheduled a := by
    unfold Assigned Scheduled
    rw [init.constants]
    simp [BodyEntry.recordingStart]
  have pre := (Safe.checkGivens.progress givens).trans (Safe.defineTypes _ (.refl _) defs)
  have post : Progress true e j :=
    (Safe.declareDerived.progress derived).trans (Safe.declareSpecs.progress specs)
  have same := ((declare calls).after post).plan.trans pre.plan
  obtain ⟨_,assigned,listed,rows⟩ := scheduleWithRows consts
  unfold Assigned Scheduled
  rw [show j.consts = b.consts from congrArg Prod.fst same,
    show j.constOrder = b.constOrder from congrArg Prod.snd same]
  refine ⟨assigned before.1,listed before.2,?_⟩
  intro k d hit
  rcases rows k d hit with old | source
  · rw [init.constants] at old
    simp [BodyEntry.recordingStart] at old
  unfold Sourced at source
  rw [show BodyLimits.Cache.source a = BodyLimits.Cache.source st from init.input] at source
  exact source

theorem scheduledSources {j} (run : headers.run (BodyEntry.recordingStart st) = .ok ((),j)) :
    Assigned j ∧ Scheduled j ∧ Sources st j := by
  obtain ⟨assigned,listed,rows⟩ := scheduledRows run
  exact ⟨assigned,listed,fun k d hit => (rows k d hit).1⟩

theorem scheduled {j} (run : headers.run (BodyEntry.recordingStart st) = .ok ((),j)) :
    Assigned j ∧ Scheduled j := by
  obtain ⟨filled,listed,_⟩ := scheduledSources run
  exact ⟨filled,listed⟩

/-- Expose the actual input to both constant loops, including the
successful prefix needed to recover the index and recording invariants. -/
theorem definition {w : History g m st} (p : Phases w) :
    ∃ j, headers.run (BodyEntry.recordingStart st) = .ok ((),j) ∧
      Check.defineConsts.run j = .ok ([],p.declared) ∧ During j st := by
  have setup := p.setup
  have split : declarations = (headers >>= fun _ => Check.defineConsts) := by
    simp only [declarations,headers,bind_assoc]
  rw [recordingStartOfStable (w := w) (resolvedInputStability w),split] at setup
  obtain ⟨⟨⟩,j,start,finish⟩ := bindRun setup
  exact ⟨j,start,finish,(Safe.defineConsts.progress finish).during.trans (intervals p).total⟩

/-- The constant's type expression comes from the declared item,
including for a value supplied in a different source unit. -/
theorem declarationItem {w : History g m st} (p : Phases w) {k row}
    (found : st.consts.get? k = some row) :
    row.unit < st.units.size ∧ Item.const row.item ∈ st.units[row.unit]!.file.items ∧
      k = st.units[row.unit]!.pre ++ row.item.name.text := by
  obtain ⟨j,start,_,later⟩ := definition p
  rw [later.constants] at found
  obtain ⟨valid,decl,name⟩ := ((scheduledRows start).2.2 k row found).2
  obtain ⟨i,mem,eq⟩ := List.mem_filterMap.mp decl
  cases i <;> cases eq
  exact ⟨valid,mem,name⟩

/-- The final lookup still denotes the source value in its assignment
unit, even after both queue drains and model lowering. -/
theorem origin {w : History g m st} (p : Phases w) {k row x}
    (found : st.consts.get? k = some row) (value : row.value = some x) :
    Origin (BodyLimits.Cache.source st) row.valueUnit x k := by
  obtain ⟨j,start,_,later⟩ := definition p
  rw [later.constants] at found
  obtain ⟨y,hit,src⟩ := (scheduledSources start).2.2 k row found
  cases Option.some.inj (hit.symm.trans value)
  exact src

/-- A final lookup selects the very same row in the list-driven
definition pass, even when the assignment came from the model. -/
theorem assignment {w : History g m st} (p : Phases w) {k row}
    (found : st.consts.get? k = some row) :
    ∃ j x, headers.run (BodyEntry.recordingStart st) = .ok ((),j) ∧
      Check.defineConsts.run j = .ok ([],p.declared) ∧
      k ∈ j.constOrder ∧ j.consts.get? k = some row ∧ row.value = some x := by
  obtain ⟨j,start,finish,later⟩ := definition p
  rw [later.constants] at found
  obtain ⟨filled,listed⟩ := scheduled start
  obtain ⟨x,val⟩ := Option.isSome_iff_exists.mp (filled k row found)
  exact ⟨j,x,start,finish,listed k row found,found,val⟩

theorem checked (hc : Check.checkModel g m true = .ok st) : Assigned st := by
  obtain ⟨w⟩ := checkedHistory hc
  obtain ⟨p⟩ := phases w
  intro k row found
  obtain ⟨_,_,_,_,_,_,val⟩ := assignment p found
  simp [val]

theorem value {k} (hc : Check.checkModel g m true = .ok st)
    (found : st.consts.contains k = true) :
    ∃ row x, st.consts.get? k = some row ∧ row.value = some x := by
  rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?] at found
  obtain ⟨row,hit⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨x,read⟩ := Option.isSome_iff_exists.mp (checked hc k row hit)
  exact ⟨_,_,hit,read⟩

end ConstantRows

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
