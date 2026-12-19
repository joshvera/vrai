import Pipeline.Surface.Tr.Whole.Records.BodySlotInputs
import Pipeline.Surface.Tr.Whole.Records.BodySlotPaid

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St SrcUnit Diag)
variable {α β : Type} {ρ : Bool} {k : FocusAt ρ}

def outcome (invariant : β → Prop) : ForInStep β → Prop
  | .yield b | .done b => invariant b

theorem collectLoop {xs : List α} {b z : β} {f : α → β → Except Diag (ForInStep β)}
    (run : forIn xs b f = .ok z) (inv : β → Prop) (start : inv b)
    (step : ∀ x ∈ xs, ∀ c r, inv c → f x c = .ok r → outcome inv r) : inv z := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil] at run; cases run; exact start
  | cons a xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,head,rest⟩ := bindResult run
    have h := step a (.head _) b r start head
    cases r with
    | done c => cases rest; exact h
    | yield c => exact ih rest h (fun x mem => step x (.tail _ mem))

theorem collectRange {xs : Std.Legacy.Range} {b z : β}
    {f : Nat → β → Except Diag (ForInStep β)}
    (run : forIn xs b f = .ok z) (inv : β → Prop) (start : inv b)
    (step : ∀ i c r, inv c → f i c = .ok r → outcome inv r) : inv z := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at run
  exact collectLoop run inv start (fun x _ => step x)

private def FromFile (f : File) (e : ModelEntry) :=
  ∃ item, Item.model item ∈ f.items ∧ e ∈ item.entries

private def Entries (f : File) (xs : Array ModelEntry) := ∀ e ∈ xs.toList, FromFile f e

private theorem removedMem {xs : Array ModelEntry} {i} {e}
    (mem : e ∈ (xs.eraseIdx! i).toList) : e ∈ xs.toList := by
  unfold Array.eraseIdx! at mem
  split at mem
  · exact List.mem_of_mem_eraseIdx (i := i) (by simpa using mem)
  · contradiction

theorem Good.removed {xs : Array ModelEntry} {i} (h : Good k xs) :
    Good k (xs.eraseIdx! i) := fun _ mem => h _ (removedMem mem)

private theorem Entries.removed {f} {xs : Array ModelEntry} {i} (h : Entries f xs) :
    Entries f (xs.eraseIdx! i) := fun _ mem => h _ (removedMem mem)

private theorem Entries.mergeEntries {f} {z : Array ModelEntry × List (String × Nat)} {item : ModelItem}
    {r : Array ModelEntry × List (String × Nat)}
    (source : Item.model item ∈ f.items) (start : Entries f z.1)
    (run : (forIn item.entries z fun e xs => do
      match xs.2.lookup (Check.modelKey e) with
      | .some pos => pure (.yield (xs.1.set! pos e,xs.2))
      | .none => pure (.yield (xs.1.push e,xs.2 ++ [(Check.modelKey e,xs.1.size)]))) =
        (Except.ok r : Except Diag _)) : Entries f r.1 := by
  refine collectLoop run (fun x => Entries f x.1) start ?_
  intro e mem c v prior step
  split at step <;> cases step
  · intro y hy
    rw [Array.toList_set!] at hy
    rcases List.mem_or_eq_of_mem_set hy with old | rfl
    · exact prior y old
    · exact ⟨item,source,mem⟩
  · intro y hy
    rw [Array.toList_push] at hy
    rcases List.mem_append.mp hy with old | last
    · exact prior y old
    · cases List.mem_singleton.mp last
      exact ⟨item,source,mem⟩

set_option maxHeartbeats 850000 in
/-- Overriding may remove or replace a setting. Every surviving
entry comes from a model in the resolved file. -/
theorem modelEntry {f m rm} (ok : Check.resolveModel f m = .ok rm) :
    ∀ e ∈ rm.entries, ∃ item, Item.model item ∈ f.items ∧ e ∈ item.entries := by
  unfold Check.resolveModel at ok
  let ms : List ModelItem := f.items.filterMap fun | .model m => .some m | _ => .none
  have safe : ∀ item ∈ ms, Item.model item ∈ f.items := by
    intro m h
    obtain ⟨i,mem,eq⟩ := List.mem_filterMap.mp h
    cases i <;> cases eq
    exact mem
  obtain ⟨_,_,run⟩ := bindResult ok
  clear ok
  split at run <;> try contradiction
  rename_i first getFirst
  have chosen := safe _ (List.mem_of_find?_eq_some getFirst)
  obtain ⟨⟨chain,cur,done⟩,chainRun,last⟩ := bindResult run
  have all : ∀ item ∈ chain, Item.model item ∈ f.items := by
    refine collectRange chainRun (fun v => ∀ item ∈ v.1, Item.model item ∈ f.items)
      (by simpa using chosen) ?_
    rintro _ ⟨xs,x,d⟩ r prior step
    dsimp only at step
    split at step
    · cases step; exact prior
    · split at step <;> try contradiction
      rename_i found
      split at step <;> try contradiction
      cases step
      intro i hi
      rcases List.mem_append.mp hi with old | added
      · exact prior i old
      · cases List.mem_singleton.mp added
        exact safe _ (List.mem_of_find?_eq_some found)
  clear run chainRun
  dsimp only at last
  split at last <;> try contradiction
  obtain ⟨⟨es,ss⟩,loop,last⟩ := bindResult last
  cases last
  change Entries f es
  refine collectLoop loop (fun x => Entries f x.1) (by simp [Entries]) ?_
  rintro item mem ⟨xs,slots⟩ r prior step
  have itemOK := all _ (List.mem_reverse.mp mem)
  obtain ⟨own,_,part⟩ := bindResult step
  clear step
  dsimp only at part
  split at part
  · obtain ⟨ys,erase,after⟩ := bindResult part
    have kept : Entries f ys.1 := by
      refine collectLoop erase (fun x => Entries f x.1) prior ?_
      intro _ _ x y input edit
      repeat' first | split at edit | cases edit
      all_goals first | exact input | exact Entries.removed input
    obtain ⟨z,update,rest⟩ := bindResult after
    cases rest
    exact Entries.mergeEntries itemOK kept update
  · obtain ⟨z,update,rest⟩ := bindResult part
    cases rest
    exact Entries.mergeEntries itemOK prior update

theorem Good.resolveModel {f m rm} (file : Good (k.home 0) f)
    (ok : Check.resolveModel f m = .ok rm) : Good k rm := by
  intro e mem
  obtain ⟨item,source,entry⟩ := modelEntry ok e mem
  exact (show Good (k.home 0) item from file _ source) e entry

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
