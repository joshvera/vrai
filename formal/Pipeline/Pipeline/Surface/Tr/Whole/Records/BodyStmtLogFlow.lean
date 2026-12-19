import Pipeline.Surface.Tr.Whole.Records.BodyStmtLog

/-! F0019, #440. Closure of resolution history under the checker
combinators. As in CheckerEffects, a get may precede several binds
before its snapshot is used by a set. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
open _root_.Surface
open _root_.Surface.Check (St M Diag)
open BodyHistory

variable {α β : Type} {s t : St}

def From (locked : Bool) (r : St) (f : M α) : Prop :=
  ∀ ⦃s⦄, Progress locked r s → ∀ ⦃a t⦄, f.run s = .ok (a,t) → Progress locked r t

def Safe (f : M α) := ∀ locked r, From locked r f

theorem Safe.run {f : M α} (h : Safe f) {a} (eq : f.run s = .ok (a,t)) :
    Progress true s t := h true s (.refl _) eq

variable {locked : Bool} {r : St} {f : M α} {k : α → M β}

theorem seq (x : From locked r f) (y : ∀ a, From locked r (k a)) : From locked r (f >>= k) := by
  intro s pre a t ok
  obtain ⟨v,z,hx,hy⟩ := bindRun ok
  exact y v (x pre hx) hy

theorem read {k : St → M α} (y : ∀ s, Progress locked r s → From locked r (k s)) :
    From locked r (get >>= k) := by
  intro s pre v t ok
  exact y s pre pre ok

theorem ret {a : α} : From locked r (pure a) := by
  intro s pre a t h; cases h; exact pre

theorem query : From locked r (get : M St) := by
  intro s pre a t h; cases h; exact pre

theorem failure {d : Diag} : From locked r (throw d : M α) := by
  intro s pre a t h; contradiction

theorem changeState {m : St → St} (h : ∀ s, Progress locked s (m s)) :
    From locked r (modify m : M Unit) := by
  intro s pre a t eq; cases eq; exact pre.trans (h s)

theorem replaceState {u : St} (h : Progress locked r u) : From locked r (set u : M Unit) := by
  intro s pre a t eq; cases eq; exact h

theorem either {c : Prop} [Decidable c] {g : M α} (x : From locked r f) (y : From locked r g) :
    From locked r (if c then f else g) := by split <;> assumption

theorem dependent {c : Prop} [Decidable c] {f : c → M α} {g : ¬c → M α}
    (x : ∀ h, From locked r (f h)) (y : ∀ h, From locked r (g h)) :
    From locked r (if h : c then f h else g h) := by split <;> solve_by_elim

theorem attempt {g : Diag → M α} (x : From locked r f) (y : ∀ d, From locked r (g d)) :
    From locked r (tryCatch f g) := by
  intro s pre a t ok
  change tryCatch (f.run s) (fun d => (g d).run s) = _ at ok
  cases eq : f.run s with
  | error d => rw [eq] at ok; exact y d pre ok
  | ok p => cases p; rw [eq] at ok; cases ok; exact x pre eq

theorem loop {xs : List α} {init : β} {step : α → β → M (ForInStep β)}
    (h : ∀ a c, From locked r (step a c)) : From locked r (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; apply ret
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply seq (h _ _)
    intro n; cases n
    · apply ret
    · apply ih

theorem rangeLoop {xs : Std.Legacy.Range} {init : β} {step : Nat → β → M (ForInStep β)}
    (h : ∀ a c, From locked r (step a c)) : From locked r (forIn xs init step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop h

theorem listMap {xs : List α} {step : α → M β}
    (h : ∀ a ∈ xs, From locked r (step a)) : From locked r (xs.mapM step) := by
  induction xs with
  | nil => rw [List.mapM_nil]; apply ret
  | cons a xs ih =>
    rw [List.mapM_cons]
    obtain ⟨ha,hs⟩ := List.forall_mem_cons.mp h
    exact seq ha fun _ => seq (ih hs) fun _ => ret

theorem optMap {x : Option α} {step : α → M β}
    (h : ∀ a, From locked r (step a)) : From locked r (x.mapM step) := by
  cases x with
  | none => apply ret
  | some a => exact seq (h a) fun _ => ret

theorem allM {xs : List α} {step : α → M Bool}
    (h : ∀ a, From locked r (step a)) : From locked r (xs.allM step) := by
  induction xs with
  | nil => apply ret
  | cons a xs ih =>
    rw [List.allM_cons]
    exact seq (h a) fun _ => either ih ret

theorem findM {xs : List α} {step : α → M Bool}
    (h : ∀ a, From locked r (step a)) : From locked r (xs.findM? step) := by
  induction xs with
  | nil => apply ret
  | cons a xs ih =>
    rw [List.findM?]
    apply seq (h a)
    intro c; cases c
    · exact ih
    · apply ret

theorem arrayMap {r} {α β : Type} {xs : Array α} {step : α → M β}
    (h : ∀ a, From locked r (step a)) : From locked r (xs.mapM step) := by
  rw [Array.mapM_eq_mapM_toList,← bind_pure_comp]
  exact seq (listMap fun a _ => h a) fun _ => ret

theorem arrayLoop {r} {α β : Type} {xs : Array α} {init : β} {step : α → β → M (ForInStep β)}
    (h : ∀ a c, From locked r (step a c)) : From locked r (forIn xs init step) := by
  rw [← Array.forIn_toList]
  exact loop h


theorem Safe.noteRes (sp v) : Safe (Check.noteRes sp v) := by
  intro locked r s pre a t run
  cases a
  exact pre.trans (write run)

theorem frame {a b : St} (h : Registry.Keep a b)
    (l : Registry.Keep s a) (r : Registry.Keep b t) : Registry.Keep s t :=
  l.trans (h.trans r)

theorem Safe.inUnit {i} (h : ∀ r, From locked r f) : From locked r (Check.inUnit i f) := by
  intro s pre a t run
  obtain ⟨z,inner,rfl⟩ := Pass.inUnitEffect run
  have p := h _ (.refl _) inner
  exact pre.trans ⟨⟨p.tables,p.ops,p.clean,p.mono,p.instances,p.constants,p.ordinary⟩,p.mode,p.subst,p.self,p.other,
    fun h => frame (p.origins h) (.same rfl rfl rfl) (.same rfl rfl rfl)⟩

theorem Safe.withSelfTy {x} (h : ∀ r, From locked r f) : From locked r (Check.withSelfTy x f) := by
  intro s pre a t run
  simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,z⟩,good,last⟩ := bindResult run
  cases last
  have p := h _ (.refl _) (Pass.uncatch good (fun _ => ⟨_,rfl⟩))
  exact pre.trans ⟨⟨p.tables,p.ops,p.clean,p.mono,p.instances,p.constants,p.ordinary⟩,p.mode,p.subst,rfl,p.other,
    fun h => frame (p.origins h) (.same rfl rfl rfl) (.same rfl rfl rfl)⟩

theorem Safe.withSubst {x} (h : ∀ r, From locked r f) : From locked r (Check.withSubst x f) := by
  intro s pre a t run
  simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,z⟩,good,last⟩ := bindResult run
  cases last
  have p := h _ (.refl _) (Pass.uncatch good (fun _ => ⟨_,rfl⟩))
  exact pre.trans ⟨⟨p.tables,p.ops,p.clean,p.mono,p.instances,p.constants,p.ordinary⟩,p.mode,rfl,p.self,p.other,
    fun h => frame (p.origins h) (.same rfl rfl rfl) (.same rfl rfl rfl)⟩

theorem Safe.withBody {x} (h : From locked r f) : From locked r (Check.withBody x f) := by
  intro s pre a t run
  simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,z⟩,good,last⟩ := bindResult run
  cases last
  have p := h (s := {s with body := x}) (pre.trans (by apply sameFields <;> rfl))
    (Pass.uncatch good (fun _ => ⟨_,rfl⟩))
  exact p.trans (by apply sameFields <;> rfl)

theorem Safe.inDeclaration {i sub} (h : ∀ r, From locked r f) : From locked r (Check.inDeclaration i sub f) := by
  intro s pre a t run
  simp only [Check.inDeclaration,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,z⟩,good,last⟩ := bindResult run
  cases last
  have inside : ∀ r, From locked r (Check.inUnit i (Check.withSubst sub (Check.withSelfTy none
      (Check.withBody (Check.freshBody .fn) f)))) :=
    fun _ => Safe.inUnit fun _ => Safe.withSubst fun _ => Safe.withSelfTy fun _ => Safe.withBody (h _)
  have p := inside _ (.refl _) (Pass.uncatch good (fun _ => ⟨_,rfl⟩))
  exact pre.trans ⟨⟨p.tables,p.ops,p.clean,p.mono,p.instances,p.constants,p.ordinary⟩,rfl,p.subst,p.self,(fun k _ => p.other k (by simp [owner])),
    fun h => frame (p.origins h) (.same rfl rfl rfl) (.same rfl rfl rfl)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
