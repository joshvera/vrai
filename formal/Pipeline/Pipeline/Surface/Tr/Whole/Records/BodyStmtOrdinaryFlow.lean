import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryFrame

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open BodyHistory (bindRun bindResult okBind)
open BodyHistory.Slots (Mode)
open BodyLimits.Occurrence
open _root_.Surface.Check (St M)

variable {α β : Type} [Support α] [Support β] {n : Focus}

def Safe (n : Focus) (f : M α) : Prop :=
  ∀ ⦃s : St⦄, State n s → ∀ ⦃a t⦄, f.run s = .ok (a,t) → State n t ∧ Good n a

variable {f : M α} {k : α → M β}

theorem seq (x : Safe n f) (y : ∀ a, Good n a → Safe n (k a)) :
    Safe n (f >>= k) := by
  intro s hs v t run
  obtain ⟨a,u,e,r⟩ := bindRun run
  obtain ⟨hu,b⟩ := x hs e
  exact y a b hu r

theorem seqUnit {f : M Unit} {k : Unit → M β} (x : Safe n f) (y : Safe n (k ())) :
    Safe n (f >>= k) := seq x (fun _ _ => y)

theorem read {k : St → M α} (y : ∀ s, State n s → Safe n (k s)) :
    Safe n (get >>= k) := fun {s} h => y s h h

theorem ret {a : α} (ok : Good n a) : Safe n (pure a) := by
  intro s hs a t e; cases e; exact ⟨hs,ok⟩

theorem query : Safe n (get : M St) := by
  intro s hs a t e; cases e; exact ⟨hs,hs⟩

theorem failure {d : Check.Diag} : Safe n (throw d : M α) := by
  intro s hs a t e; contradiction

theorem modifyState {g : St → St} (post : ∀ s, State n s → State n (g s)) :
    Safe n (modify g) := by
  intro s hs a t e; cases e; exact ⟨post s hs,trivial⟩

theorem assign {s : St} (ok : State n s) : Safe n (set s) := by
  intro _ _ a t e; cases e; exact ⟨ok,trivial⟩

theorem either {c : Prop} [Decidable c] {g : M α}
    (x : c → Safe n f) (y : ¬c → Safe n g) :
    Safe n (if c then f else g) := by split <;> solve_by_elim

theorem dependent {c : Prop} [Decidable c] {f : c → M α} {g : ¬c → M α}
    (x : ∀ h, Safe n (f h)) (y : ∀ h, Safe n (g h)) :
    Safe n (if h : c then f h else g h) := by split <;> solve_by_elim

theorem attempt {g : Check.Diag → M α} (x : Safe n f) (y : ∀ d, Safe n (g d)) :
    Safe n (tryCatch f g) := by
  intro s hs a t e
  change tryCatch (f.run s) (fun d => (g d).run s) = _ at e
  cases run : f.run s with
  | error d => rw [run] at e; exact y d hs e
  | ok _ => rw [run] at e; exact x hs (run.trans e)

theorem listMap {xs : List α} {step : α → M β}
    (items : Good n xs) (body : ∀ a, Good n a → Safe n (step a)) : Safe n (xs.mapM step) := by
  induction xs with
  | nil => rw [List.mapM_nil]; apply ret; intro x i; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply seq (body x (items _ (.head _)))
    intro a va
    apply seq (ih (fun _ i => items _ (.tail _ i)))
    intro bs vb
    apply ret
    intro v i
    rcases List.mem_cons.mp i with rfl|h'
    · exact va
    · exact vb _ h'

theorem optMap {x : Option α} {step : α → M β}
    (items : Good n x) (body : ∀ a, Good n a → Safe n (step a)) :
    Safe n (x.mapM step) := by
  cases x with
  | none => apply ret; intro _ h; contradiction
  | some a =>
    rw [Option.mapM_some,← bind_pure_comp]
    apply seq (body a (items a rfl))
    intro b hb; apply ret; intro v eq; cases eq; exact hb

theorem eachStep {xs : List α} {init : β} {step : α → β → M (ForInStep β)}
    (items : Good n xs) (acc : Good n init)
    (body : ∀ a c, Good n a → Good n c → Safe n (step a c)) :
    Safe n (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact ret acc
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (body x init (items _ (.head _)) acc)
    intro out good
    cases out with
    | done v => exact ret good
    | yield v => exact ih (fun _ i => items _ (.tail _ i)) good

theorem rangeLoop {xs : Std.Legacy.Range} {init : β} {step : Nat → β → M (ForInStep β)}
    (acc : Good n init) (body : ∀ a c, Good n c → Safe n (step a c)) :
    Safe n (forIn xs init step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact eachStep (fun _ _ => trivial) acc fun a c _ => body a c

theorem arrayLoop {xs : Array α} {init : β} {step : α → β → M (ForInStep β)}
    (items : Good n xs) (acc : Good n init)
    (body : ∀ a c, Good n a → Good n c → Safe n (step a c)) :
    Safe n (forIn xs init step) := by
  rw [← Array.forIn_toList]; exact eachStep items acc body

theorem arrayMap {xs : Array α} {step : α → M β}
    (items : Good n xs) (body : ∀ a, Good n a → Safe n (step a)) :
    Safe n (xs.mapM step) := by
  rw [Array.mapM_eq_mapM_toList,← bind_pure_comp]
  exact seq (listMap items body) fun bs h => ret (by
    change Good n bs.toArray.toList; simpa using h)

theorem findM {xs : List α} {step : α → M Bool}
    (items : Good n xs) (body : ∀ a, Good n a → Safe n (step a)) :
    Safe n (xs.findM? step) := by
  induction xs with
  | nil => apply ret; intro _ e; contradiction
  | cons a xs ih =>
    rw [List.findM?]
    apply seq (body a (items _ (.head _)))
    intro b _
    cases b
    · exact ih (fun _ i => items _ (.tail _ i))
    · apply ret; intro _ eq; cases eq; exact items _ (.head _)

omit [Support α] in
theorem allFor {xs : List α} {step : α → M Bool}
    (body : ∀ a, Safe n (step a)) : Safe n (xs.allM step) := by
  induction xs with
  | nil => apply ret; trivial
  | cons a xs ih =>
    rw [List.allM_cons]
    exact seq (body a) fun _ _ => either (fun _ => ih) (fun _ => ret trivial)

omit [Support α] in
theorem mapMembers {xs : List α} {step : α → M β}
    (body : ∀ a ∈ xs, Safe n (step a)) : Safe n (xs.mapM step) := by
  induction xs with
  | nil => rw [List.mapM_nil]; apply ret; intro x i; contradiction
  | cons a xs ih =>
    rw [List.mapM_cons]
    apply seq (body a (.head _))
    intro _ x
    apply seq (ih fun i h => body i (.tail _ h))
    intro _ l
    apply ret
    intro v i
    rcases List.mem_cons.mp i with rfl|h'
    · exact x
    · exact l _ h'

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
