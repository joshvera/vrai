import Pipeline.Surface.Tr.Whole.Records.BodySlotInputs
import Pipeline.Surface.Tr.Whole.Records.BodySlotPaid

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St SrcUnit Diag)
variable {α β : Type} {k : Focus}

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

theorem Good.removed {xs : Array ModelEntry} {i} (h : Good k xs) :
    Good k (xs.eraseIdx! i) := by
  unfold Array.eraseIdx!
  split
  · intro a mem
    have m := List.mem_of_mem_eraseIdx (l := xs.toList) (i := i) (a := a) (by simpa using mem)
    exact h _ m
  · exact Good.emptyArray


private theorem Good.mergeEntries {z : Array ModelEntry × List (String × Nat)} {item : ModelItem}
    {r : Array ModelEntry × List (String × Nat)}
    (source : Good k item) (start : Good k z.1)
    (run : (forIn item.entries z fun e xs => do
      match xs.2.lookup (Check.modelKey e) with
      | .some pos => pure (.yield (xs.1.set! pos e,xs.2))
      | .none => pure (.yield (xs.1.push e,xs.2 ++ [(Check.modelKey e,xs.1.size)]))) =
        (Except.ok r : Except Diag _)) : Good k r.1 := by
  refine collectLoop run (fun x => Good k x.1) start ?_
  intro e mem c v prior step
  split at step <;> cases step
  · exact Good.setArray prior (source e mem)
  · exact Good.arrayPush prior (source e mem)

set_option maxHeartbeats 850000 in
theorem Good.resolveModel {f m rm} (file : Good (k.home 0) f)
    (ok : Check.resolveModel f m = .ok rm) : Good k rm := by
  unfold Check.resolveModel at ok
  let ms : List ModelItem := f.items.filterMap fun | .model m => .some m | _ => .none
  have safe : Good (k.home 0) ms := by
    intro m h
    obtain ⟨i,mem,eq⟩ := List.mem_filterMap.mp h
    cases i <;> cases eq
    exact file _ mem
  obtain ⟨_,_,run⟩ := bindResult ok
  clear ok
  split at run <;> try contradiction
  rename_i first getFirst
  have chosen := safe _ (List.mem_of_find?_eq_some getFirst)
  obtain ⟨⟨chain,cur,done⟩,chainRun,last⟩ := bindResult run
  have all : Good (k.home 0) chain := by
    refine collectRange chainRun (fun v => Good (k.home 0) v.1) (cons chosen nil) ?_
    rintro _ ⟨xs,x,d⟩ r prior step
    dsimp only at step
    split at step
    · cases step; exact prior
    · split at step <;> try contradiction
      rename_i found
      split at step <;> try contradiction
      cases step
      exact Good.append prior (cons (safe _ (List.mem_of_find?_eq_some found)) nil)
  clear run chainRun
  dsimp only at last
  split at last <;> try contradiction
  obtain ⟨⟨es,ss⟩,loop,last⟩ := bindResult last
  cases last
  change Good (k.home 0) es
  refine collectLoop loop (fun x => Good (k.home 0) x.1) emptyArray ?_
  rintro item mem ⟨xs,slots⟩ r prior step
  have itemOK := all _ (List.mem_reverse.mp mem)
  obtain ⟨own,_,part⟩ := bindResult step
  clear step
  dsimp only at part
  split at part
  · obtain ⟨ys,erase,after⟩ := bindResult part
    have kept : Good (k.home 0) ys.1 := by
      refine collectLoop erase (fun x => Good (k.home 0) x.1) prior ?_
      intro _ _ x y input edit
      repeat' first | split at edit | cases edit
      all_goals first | exact input | exact Good.removed input
    obtain ⟨z,update,rest⟩ := bindResult after
    cases rest
    exact Good.mergeEntries itemOK kept update
  · obtain ⟨z,update,rest⟩ := bindResult part
    cases rest
    exact Good.mergeEntries itemOK prior update

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
