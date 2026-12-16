import Pipeline.Surface.Tr.FragmentScanSpec

/-! # Experimental F0019 / #248, model scan with an arbitrary spec position -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check

variable {mo : ModelItem} {sp : SpecItem} {xs ys : Entries} {ps : Paths}
  {f : SourceFile} {src : Source} {st : St} {p : _root_.Surface.Path} {loc : Span}

abbrev Acc := ModelInfo × Settings × Option _root_.Surface.Path × List _root_.Surface.Refinement
abbrev ScanStep := _root_.Surface.ModelEntry → Acc → Check.M (ForInStep Acc)

def pack (use : Option _root_.Surface.Path) (out : Settings) : Acc := ({}, out, use, [])

structure Visits (step : ScanStep) (st : St) : Prop where
  setting : ∀ use k v loc acc, k.text ∈ locals → acc.lookup k.text = none →
    (step (.set k v loc) (pack use acc)).run st =
      .ok (.yield (pack use (acc ++ [(k.text,v)])), st)
  includeSpec : ∀ p loc acc, (step (.spec p loc) (pack none acc)).run st =
    .ok (.yield (pack (some p) acc), st)

/-- The accumulator records the spec separately. The settings before
the spec remain visible during duplicate checks after it. -/
theorem Expansion.model_scan (h : Expansion mo sp xs ys)
    (splitAt : mo.entries = xs ++ .spec p loc :: ys)
    {step : ScanStep} (visit : Visits step st) :
    (forIn mo.entries (pack none []) step).run st =
      .ok (pack (some p) (settings (xs ++ ys)), st) := by
  have unique := h.unique
  rw [List.map_append, List.nodup_append] at unique
  obtain ⟨left, right, disjoint⟩ := unique
  have before : AllSets locals xs := fun _ m => h.model_sets _ (List.mem_append_left _ m)
  have after : AllSets locals ys := fun _ m => h.model_sets _ (List.mem_append_right _ m)
  have fresh : ∀ x, "set " ++ x ∈ ys.map modelKey → (settings xs).lookup x = none := by
    intro x member
    rw [settings_lookup left]
    exact absent (fun a => disjoint _ a _ member rfl)
  have pre := scan_sets st step (pack none) (visit.setting none) before left []
    (fun _ _ => rfl) (.spec p loc :: ys)
  have post := scan_sets st step (pack (some p)) (visit.setting (some p)) after right
    (settings xs) fresh []
  rw [List.append_nil, List.forIn_nil, StateT.run_pure] at post
  rw [splitAt, pre, List.nil_append, List.forIn_cons, StateT.run_bind, visit.includeSpec]
  unfold settings
  rw [List.filterMap_append]
  exact post

theorem Expansion.model_lookup (h : Expansion mo sp xs ys) (key : String) :
    (settings (xs ++ ys)).lookup key = settingIn mo.entries key := by
  obtain ⟨p,loc,eq,_⟩ := h.splitAt
  rw [settings_lookup h.unique, eq, lookup_append, lookup_append,
    show _root_.Surface.ModelEntry.spec p loc :: ys = [.spec p loc] ++ ys from rfl, lookup_append]
  cases settingIn ys key <;> rfl

theorem Expansion.missing (h : Expansion mo sp xs ys) (key : String) (other : key ∉ locals) :
    (settings (xs ++ ys)).lookup key = none := by
  rw [settings_lookup h.unique]
  apply absent
  intro mem
  obtain ⟨e, here, eq⟩ := List.mem_map.mp mem
  obtain ⟨k,v,l,rfl,allowed⟩ := h.model_sets e here
  exact other (((String.append_right_inj "set ").mp eq : k.text = key) ▸ allowed)

theorem Plan.predicates (h : Plan f src mo sp xs ys ps) :
    let out := settings (xs ++ ys)
    (∃ e loc, out.lookup "invariants" = some e ∧ Check.listOf e = [.mk (.path ps.safe) loc]) ∧
    (∃ e loc, out.lookup "constraints" = some e ∧ Check.listOf e = [.mk (.path ps.allow) loc]) ∧
    (out.lookup "deadlock" = none ∨
      ∃ loc, out.lookup "deadlock" = some (.mk (.bool true) loc)) := by
  obtain ⟨a,la,hitA,formA⟩ := h.safe
  obtain ⟨b,lb,hitB,formB⟩ := h.allow
  refine ⟨⟨a,la,(h.expansion.model_lookup _).trans hitA, (predicate_form a).trans formA⟩,
    ⟨b,lb,(h.expansion.model_lookup _).trans hitB, (predicate_form b).trans formB⟩, ?_⟩
  simp only [h.expansion.model_lookup]
  cases hit : settingIn mo.entries "deadlock" with
  | none => exact .inl rfl
  | some e =>
    obtain ⟨loc, rfl⟩ := h.deadlock _ hit
    exact .inr ⟨loc,rfl⟩

end Pipeline.Surface.Tr.Fragment.Inventory
