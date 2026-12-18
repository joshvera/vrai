import Pipeline.Surface.Tr.Whole.Records.BodyBoundSettings

/-! F0019, #440. Retain the source of each setting read by lowering. A spec
selected from another file uses that file for every setting it contributes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open BodyExpr.Lexical (Keeps)
open BodyExpr.Registry (Indexed Listed)

namespace Lower

variable {st s t : St} {k : FocusAt true} {key : String} {j u n : Nat}
  {e : Expr} {α : Type}

def Supplied (entries : List ModelEntry) (settings : Slots.Entries) : Prop :=
  ∀ pair ∈ settings, ∃ id span, ModelEntry.set id pair.2 span ∈ entries ∧ id.text = pair.1

theorem Supplied.empty {entries} : Supplied entries [] := by simp [Supplied]

theorem Supplied.more {entries settings id span} (src : Supplied entries settings)
    (mem : ModelEntry.set id e span ∈ entries) :
    Supplied entries (settings ++ [(id.text,e)]) := by
  intro pair seen
  rcases List.mem_append.mp seen with old | new
  · exact src pair old
  · cases List.mem_singleton.mp new
    exact ⟨id,span,mem,rfl⟩

theorem Supplied.interior {entries settings} (src : Supplied entries settings)
    (ok : ∀ id x span, ModelEntry.set id x span ∈ entries → Interior k x) : Settings k settings := by
  intro pair seen
  obtain ⟨id,span,mem,_⟩ := src pair seen
  exact ok _ _ _ mem

theorem modelEntries {resolver out}
    (run : (BodyRecords.modelEntryLoop resolver s.model.entries).run s = .ok (out,t)) :
    t = s ∧ Supplied s.model.entries out.2.1 := by
  unfold BodyRecords.modelEntryLoop at run
  refine BodyRecords.readSettings run (fun acc => Supplied s.model.entries acc.2.1) .empty ?_
  intro entry mem acc y z good one
  cases entry <;> dsimp only at one
  all_goals repeat' first | split at one | contradiction
  all_goals cases one
  all_goals first | exact ⟨rfl,good⟩ | exact ⟨rfl,good.more mem⟩

theorem specSettings {item : SpecItem} {settings}
    (run : (Check.specSettings item u).run s = .ok (settings,t)) :
    t = s ∧ Supplied item.entries settings := by
  rw [Check.specSettings,StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨_,_,loop,last⟩ := bindRun run
  cases last
  refine BodyRecords.readSettings loop (Supplied item.entries) .empty ?_
  intro entry mem acc y z good one
  cases entry <;> dsimp only at one <;> try (cases one; exact ⟨rfl,good⟩)
  repeat' first | split at one | contradiction
  cases one
  exact ⟨rfl,good.more mem⟩

theorem findSpec {p item}
    (run : (Check.findSpec p).run s = .ok ((item,u),t)) :
    t = s ∧ ∃ name, s.specs.get? name = some (item,u) := by
  rw [Check.findSpec,StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨name,_,read,rest⟩ := bindRun run
  cases BodyRecords.qualifyRead read
  split at rest
  · rename_i row found
    cases rest
    exact ⟨rfl,name,found⟩
  contradiction

open NamedDispatch.HeaderName.Lookup

theorem installed {g m} {hist : History g m st} {rs : BodyLimits.RequestRoots st}
    (p : Phases hist) (selected : BodyLimits.roots st = .ok rs) :
    Specs.Listed st p.defined := by
  obtain ⟨_,x,y,units,empty,run,same⟩ := declarationHistory p selected
  have listed := Specs.install (st := st) ⟨units,by simp [empty]⟩ run
  refine ⟨(modelStart p).units,?_⟩
  rw [(beforeModel p selected).specs,same]
  exact listed.2

def Selected (st : St) : BodyRecords.SpecChoice → Prop
  | none => True
  | some (ss,i,item) => Item.spec item ∈ st.units[i]!.file.items ∧ Supplied item.entries ss

theorem selectSpec {settings : Slots.Entries} {spec : Option _root_.Surface.Path}
    {next : BodyRecords.SpecChoice → M α} {x : α} (listed : Specs.Listed st s)
    (run : (match spec with
      | some p => do
        for key in ["init", "next", "fairness"] do
          if let some e := settings.lookup key then
            Check.err e.sp s!"the model's spec, {Check.pathText p}, gives its {key}"
        let (item, unit) ← Check.findSpec p
        let choice ← pure (some (← Check.specSettings item unit, unit, item))
        next choice
      | none => do
        let choice ← pure none
        next choice : M α).run s = .ok (x,t)) :
    ∃ choice, Selected st choice ∧ (next choice).run s = .ok (x,t) := by
  split at run
  · obtain ⟨⟨⟩,_,loop,tail⟩ := bindRun run
    obtain ⟨rfl,_⟩ := BodyRecords.readSettings loop (fun _ => True) trivial (by
      intro key _ _ _ _ _ one
      split at one
      · contradiction
      cases one
      exact ⟨rfl,trivial⟩)
    obtain ⟨⟨item,unit⟩,_,find,rest⟩ := bindRun tail
    obtain ⟨rfl,name,hit⟩ := findSpec find
    obtain ⟨ss,_,read,last⟩ := bindRun rest
    obtain ⟨rfl,values⟩ := specSettings read
    rw [pure_bind] at last
    exact ⟨some (ss,unit,item),⟨listed.2 name item unit hit,values⟩,last⟩
  · rw [pure_bind] at run
    exact ⟨none,trivial,run⟩

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
