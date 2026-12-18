import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogModel

/-! F0019, #440. Type and constant registration write to the
indexes protected by the later history. They leave the two method
registries and the pending queue alone. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Registry
open _root_.Surface
open _root_.Surface.Check (M St Diag)
open BodyHistory

variable {α β : Type} {f : M α} {k : α → M β}

private def Preserves (f : M α) := ∀ ⦃s v t⦄, f.run s = .ok (v,t) → Keep s t

private theorem logged (h : Log.Safe f) : Preserves f :=
  fun _ _ _ eq => (h.run eq).origins rfl

private theorem bind (h : Preserves f) (g : ∀ x, Preserves (k x)) : Preserves (f >>= k) := by
  intro s v t run
  obtain ⟨x,_,first,last⟩ := bindRun run
  exact (h first).trans (g x last)

private theorem unchanged {a : α} : Preserves (pure a) := logged (fun _ _ => Log.ret)
private theorem read : Preserves (get : M St) := by apply logged; check_log
private theorem fail {d : Diag} : Preserves (throw d : M α) := logged (fun _ _ => Log.failure)
private theorem update {m : St → St} (h : ∀ s, Keep s (m s)) :
    Preserves (modify m : M Unit) := by intro s v t eq; cases eq; exact h s
private theorem either {p : Prop} [Decidable p] {g : M α}
    (x : Preserves f) (y : Preserves g) : Preserves (if p then f else g) := by split <;> assumption

private theorem localUnit {u} (h : Preserves f) : Preserves (Check.inUnit u f) := by
  intro s v t run
  obtain ⟨z,inside,rfl⟩ := Pass.inUnitEffect run
  exact Log.frame (h inside) (.same rfl rfl rfl) (.same rfl rfl rfl)

private theorem loop {xs : List α} {init : β} {step : α → β → M (ForInStep β)}
    (h : ∀ x b, Preserves (step x b)) : Preserves (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact unchanged
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply bind (h _ _)
    intro n; cases n
    · exact unchanged
    · exact ih

private theorem arrayLoop {xs : Array α} {init : β} {step : α → β → M (ForInStep β)}
    (h : ∀ x b, Preserves (step x b)) : Preserves (forIn xs init step) := by
  rw [← Array.forIn_toList]
  exact loop h

set_option maxHeartbeats 4000000

local macro "keep_registry" : tactic => `(tactic|
  repeat' first
    | with_reducible exact unchanged
    | with_reducible exact read
    | with_reducible exact fail
    | with_reducible apply either
    | with_reducible apply bind
    | with_reducible apply localUnit
    | with_reducible apply loop
    | with_reducible apply arrayLoop
    | with_reducible apply update; intro; exact Keep.same rfl rfl rfl
    | (apply logged; check_log)
    | split | intro x)

theorem types {s t : St} {v} (run : Check.declareTypes.run s = .ok (v,t)) : Keep s t := by
  suffices Preserves Check.declareTypes from this run
  unfold Check.declareTypes Check.declareTypeName
  keep_registry

theorem consts {s t : St} {v} (run : (Check.declareConsts false).run s = .ok (v,t)) : Keep s t := by
  suffices Preserves (Check.declareConsts false) from this run
  unfold Check.declareConsts
  keep_registry

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Registry
