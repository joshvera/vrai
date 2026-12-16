import Pipeline.Surface.Tr.FragmentScanSettings

/-! # Experimental F0019 / #248, real spec traversal in either order -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check

variable {mo : ModelItem} {sp : SpecItem} {xs ys : Entries} {ps : Paths}
  {f : SourceFile} {src : Source} {st : St} {id : Nat}

theorem Expansion.spec_settings (h : Expansion mo sp xs ys) (u : Nat) (st : St) :
    (Check.specSettings sp u).run st = .ok (settings sp.entries, st) := by
  unfold Check.specSettings
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind]
  generalize eq : (fun (e : _root_.Surface.ModelEntry) (_ : Settings) => _) = step
  have visit (k : Ident) (v : SExpr) (loc : Span) (acc : Settings)
      (key : k.text ∈ ["init","next"]) (free : acc.lookup k.text = none) :
      (step (.set k v loc) acc).run st = .ok (.yield (acc ++ [(k.text,v)]), st) := by
    have mem : ["init","next","fairness"].contains k.text = true := by
      simp at key
      rcases key with a|a <;> rw [a] <;> decide
    rw [← eq]
    dsimp only
    rw [mem, free]
    rfl
  have scan := scan_sets st step (fun a => a) visit h.spec_sets
    (h.actions.nodup_iff.mpr (by decide)) [] (fun _ _ => rfl) []
  rw [List.append_nil, List.nil_append, List.forIn_nil, StateT.run_pure] at scan
  rw [scan]
  rfl

theorem Expansion.spec_lookup (h : Expansion mo sp xs ys) (key : String) :
    (settings sp.entries).lookup key = settingIn sp.entries key :=
  settings_lookup (h.actions.nodup_iff.mpr (by decide)) key

theorem Expansion.no_fairness (h : Expansion mo sp xs ys) :
    (settings sp.entries).lookup "fairness" = none := by
  rw [h.spec_lookup]
  apply absent
  rw [h.actions.mem_iff]
  decide

theorem Plan.actions (h : Plan f src mo sp xs ys ps) (w : Writes ps id st) :
    (Check.behavior (settings sp.entries) "spec" sp.name).run st =
      .ok ((Paths.key ps.init, Paths.key ps.next, .def_ id), ps.actions st) := by
  obtain ⟨a, init⟩ := h.first
  obtain ⟨b, next⟩ := h.step
  exact w.behavior ((h.expansion.spec_lookup _).trans init)
    ((h.expansion.spec_lookup _).trans next) sp.name

end Pipeline.Surface.Tr.Fragment.Inventory
