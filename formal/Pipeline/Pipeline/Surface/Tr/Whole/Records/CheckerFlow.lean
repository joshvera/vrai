import Pipeline.Surface.Tr.Whole.Records.CheckerIndices

/-! The index is a lower bound for the allocation and recording extent at entry. A successful call
extends this bound. Its result and its state are valid at the new extent. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
variable {α β κ : Type} [Bound α] [Bound β] {n m : Extent}

def Safe (n : Extent) (f : M α) : Prop :=
  ∀ ⦃s : St⦄, n ≤ (extent s) → State (extent s) s →
    ∀ ⦃a t⦄, f.run s = .ok (a,t) →
      n ≤ (extent t) ∧ State (extent t) t ∧ Good (extent t) a

variable {f : M α} {k : α → M β}

theorem seq (x : Safe n f) (y : ∀ a m, n ≤ m → Good m a → Safe m (k a)) :
    Safe n (f >>= k) := by
  intro s h hs v t run
  obtain ⟨a,u,e,r⟩ := bindRun run
  obtain ⟨le,hu,b⟩ := x h hs e
  obtain ⟨large,post⟩ := y a _ le b (Extent.refl _) hu r
  exact ⟨Extent.trans le large,post⟩

theorem read {k : St → M α}
    (y : ∀ s : St, n ≤ (extent s) → State (extent s) s → Safe (extent s) (k s)) :
    Safe n (get >>= k) := by
  intro s h hs v t run
  obtain ⟨le,post⟩ := y s h hs (Extent.refl _) hs run
  exact ⟨Extent.trans h le,post⟩

theorem ret {a : α} (ok : Good n a) : Safe n (pure a) := by
  intro s h hs a t e; cases e; exact ⟨h,hs,Bound.more h ok⟩

theorem query : Safe n (get : M St) := by
  intro s h hs a t e; cases e; exact ⟨h,hs,hs⟩

theorem failure {d : Check.Diag} : Safe n (throw d : M α) := by
  intro s h hs a t e; contradiction

theorem modifyState {g : St → St}
    (post : ∀ s : St, n ≤ (extent s) → State (extent s) s →
      (extent (g s)) = (extent s) ∧ State (extent s) (g s)) :
    Safe n (modify g) := by
  intro s h hs a t e; cases e
  obtain ⟨eq,wf⟩ := post s h hs
  rw [eq]; exact ⟨h,wf,trivial⟩

theorem assign {s : St} (le : n ≤ extent s) (ok : State n s) :
    Safe n (set s) := by
  intro _ _ _ a t e; cases e; exact ⟨le,Bound.more (α := St) (a := s) le ok,trivial⟩

theorem either {c : Prop} [Decidable c] {g : M α} (x : Safe n f) (y : Safe n g) :
    Safe n (if c then f else g) := by split <;> assumption

theorem dependent {c : Prop} [Decidable c] {f : c → M α} {g : ¬c → M α}
    (x : ∀ h, Safe n (f h)) (y : ∀ h, Safe n (g h)) :
    Safe n (if h : c then f h else g h) := by split <;> solve_by_elim

theorem attempt {g : Check.Diag → M α} (x : Safe n f) (y : ∀ d, Safe n (g d)) :
    Safe n (tryCatch f g) := by
  intro s h hs a t e
  change tryCatch (f.run s) (fun d => (g d).run s) = _ at e
  cases run : f.run s with
  | error d => rw [run] at e; exact y d h hs e
  | ok _ => rw [run] at e; exact x h hs (run.trans e)

theorem listMap {xs : List α} {step : α → M β}
    (items : Good n xs) (body : ∀ a m, n ≤ m → Good m a → Safe m (step a)) :
    Safe n (xs.mapM step) := by
  induction xs generalizing n with
  | nil => rw [List.mapM_nil]; apply ret; intro x i; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply seq (body x _ (Extent.refl _) (items _ (.head _)))
    intro a m le va
    have rest : Good n xs := fun _ i => items _ (.tail _ i)
    apply seq (ih (Bound.more le rest) (fun a l hl => body a l (Extent.trans le hl)))
    intro bs j h vb
    apply ret
    intro v i
    rcases List.mem_cons.mp i with rfl|h'
    · exact Bound.more h va
    · exact vb _ h'

theorem optMap {x : Option α} {step : α → M β}
    (items : Good n x) (body : ∀ a, Good n a → Safe n (step a)) :
    Safe n (x.mapM step) := by
  cases x with
  | none => apply ret; intro _ h; contradiction
  | some a =>
    rw [Option.mapM_some,← bind_pure_comp]
    apply seq (body a (items a rfl))
    intro b j _ hb; apply ret; intro v eq; cases eq; exact hb

theorem loop {xs : List α} {init : β} {step : α → β → M (ForInStep β)}
    (items : Good n xs) (acc : Good n init)
    (body : ∀ a c m, n ≤ m → Good m a → Good m c → Safe m (step a c)) :
    Safe n (forIn xs init step) := by
  induction xs generalizing n init with
  | nil => rw [List.forIn_nil]; exact ret acc
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (body x init n (Extent.refl _) (items _ (.head _)) acc)
    intro out j le good
    cases out with
    | done v => exact ret good
    | yield v =>
      have rest : Good n xs := fun _ i => items _ (.tail _ i)
      exact ih (Bound.more le rest) good (fun a c l hl => body a c l (Extent.trans le hl))

theorem rangeLoop {xs : Std.Legacy.Range} {init : β} {step : Nat → β → M (ForInStep β)}
    (acc : Good n init) (body : ∀ a c m, n ≤ m → Good m c → Safe m (step a c)) :
    Safe n (forIn xs init step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop (fun _ _ => trivial) acc fun a c m h _ => body a c m h

theorem arrayLoop {xs : Array α} {init : β} {step : α → β → M (ForInStep β)}
    (items : Good n xs) (acc : Good n init)
    (body : ∀ a c m, n ≤ m → Good m a → Good m c → Safe m (step a c)) :
    Safe n (forIn xs init step) := by
  rw [← Array.forIn_toList]; exact loop items acc body

theorem arrayMap {xs : Array α} {step : α → M β}
    (items : Good n xs) (body : ∀ a m, n ≤ m → Good m a → Safe m (step a)) :
    Safe n (xs.mapM step) := by
  rw [Array.mapM_eq_mapM_toList,← bind_pure_comp]
  exact seq (listMap items body) fun bs m _ h => ret (by
    change Good m bs.toArray.toList; simpa using h)

theorem findM {xs : List α} {step : α → M Bool}
    (items : Good n xs) (body : ∀ a m, n ≤ m → Good m a → Safe m (step a)) :
    Safe n (xs.findM? step) := by
  induction xs generalizing n with
  | nil => apply ret; intro _ e; contradiction
  | cons a xs ih =>
    rw [List.findM?]
    apply seq (body a _ (Extent.refl _) (items _ (.head _)))
    intro b m h _
    have rest : Good n xs := fun _ i => items _ (.tail _ i)
    cases b
    · exact ih (Bound.more h rest) (fun a l hl => body a l (Extent.trans h hl))
    · apply ret; intro _ eq; cases eq; exact Bound.more h (items _ (.head _))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
