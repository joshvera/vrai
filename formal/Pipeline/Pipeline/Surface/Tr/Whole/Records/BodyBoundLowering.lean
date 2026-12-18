import Pipeline.Surface.Tr.Whole.Records.BodyBoundModelSuffix

/-! F0019, #440. Apply the endpoint frame to the successful lowerModel pass.
Use the exact setting equations, including the effects of earlier calls
before a later property or refinement reads the registry. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open BodyExpr.Lexical (Keeps)
open BodyExpr.Registry (Indexed Listed)

namespace Lower

variable {st s t : St} {k : FocusAt true} {key : String} {j u n : Nat}
  {e : Expr} {α : Type} {work : M α}

local notation "Both" => Keeps (fun s => Context st key k j s ∧ Imports st s)

local notation "AtEntry" => Keeps (fun z => Context st key k 0 z ∧ Imports st z)

private theorem call (src : Interior (k.home j) e) (name) :
    Both (Check.callable e name) :=
  both (Rule.callable _ _ src) (Imports.callable _ _)

private theorem actionsOf (src : Interior (k.home j) e) (name init next ty) :
    Both (Check.actionsOf e name init next ty) :=
  both (Rule.actionsOf _ _ _ _ _ src) (Imports.actionsOf _ _ _ _ _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem lowering {info} (model : ∀ id x sp, ModelEntry.set id x sp ∈ s.model.entries →
      Interior (k.home 0) x) (specs : SpecSources st k)
    (units : s.units = st.units) (h : Context st key k 0 s ∧ Imports st s)
    (run : (Check.lowerModel false).run s = .ok (info,t)) :
    Context st key k 0 t ∧ Imports st t := by
  unfold Check.lowerModel at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨result,_,loop,rest⟩ := bindRun run
  clear run
  obtain ⟨rfl,source⟩ := modelEntries loop
  have values := source.interior model
  obtain ⟨choice,selected,after⟩ := selectSpec (st := st) ⟨units,h.2.2⟩ rest
  clear rest loop
  refine (show AtEntry _ from ?_) h after
  clear after
  apply behavior values specs selected
  rintro ⟨init,next,ty⟩
  apply BodyExpr.Lexical.seq (stateType ty)
  intro _
  extract_lets hidden inputs preds fairTail terminal checkTail assumptions shape log enabled actions
  have properties : ∀ i, AtEntry (terminal () i) := by
    intro i
    unfold terminal
    extract_lets props
    have saved : ∀ x, AtEntry (props x) := by
      intro x
      unfold props fairTail
      exact checks values specs selected _ ty _ _
    split
    · rename_i v hit
      dsimp only
      apply BodyExpr.Lexical.either
      · exact BodyExpr.Lexical.failure
      apply BodyExpr.Lexical.seq (call (values.lookup hit) "terminal")
      rintro ⟨_,_⟩
      repeat' first | exact saved () | exact BodyExpr.Lexical.failure | split
    exact saved ()
  have collect : ∀ i, AtEntry (checkTail () i) := by
    intro i
    unfold checkTail
    iterate 5
      apply BodyExpr.Lexical.seq (both (predicates values ty _ _) (Imports.predicateSettings _ _ _ _))
      intro _
    extract_lets deadlock symmetry
    have flag : AtEntry (deadlock ()) := by
      unfold deadlock
      repeat' first | exact properties _ | exact BodyExpr.Lexical.failure | split
    have atoms : AtEntry (symmetry ()) := by
      unfold symmetry
      split
      · apply BodyExpr.Lexical.seq
        · apply both
          · formula_frame
          · import_effect
        exact fun _ => flag
      exact flag
    split
    · rename_i v hit
      apply BodyExpr.Lexical.seq (call (values.lookup hit) "view")
      rintro ⟨_,_⟩
      repeat' first | exact atoms | exact BodyExpr.Lexical.failure | split
    exact atoms
  have assume : AtEntry (assumptions ()) := by
    unfold assumptions
    split
    · rename_i v hit
      apply BodyExpr.Lexical.seq _ collect
      apply BodyExpr.Registry.members
      intro a mem _
      apply BodyExpr.Lexical.seq (call ((values.lookup hit).listOf mem) _)
      rintro ⟨_,_⟩
      repeat' first | exact BodyExpr.Lexical.ret | exact BodyExpr.Lexical.failure | split
    exact collect _
  have logs : AtEntry (log ()) := by
    unfold log
    split
    · rename_i v hit
      split
      · apply BodyExpr.Lexical.seq (call (values.lookup hit) "log")
        rintro ⟨_,_⟩
        repeat' first | exact assume | exact BodyExpr.Lexical.failure | split
      exact BodyExpr.Lexical.failure
    exact assume
  have io : ∀ xs, AtEntry (actions () xs) := by
    intro xs
    unfold actions
    extract_lets env
    have environment : ∀ flag, AtEntry (env () flag) := by
      intro flag
      unfold env
      split
      · rename_i v hit
        apply BodyExpr.Lexical.either
        · exact BodyExpr.Lexical.failure
        apply BodyExpr.Lexical.seq (actionsOf (values.lookup hit) _ _ _ _)
        intro _
        split
        · exact BodyExpr.Lexical.failure
        exact logs
      exact logs
    split
    · rename_i v hit
      apply BodyExpr.Lexical.seq (actionsOf (values.lookup hit) _ _ _ _)
      intro _
      split
      · exact BodyExpr.Lexical.failure
      exact environment enabled
    exact environment inputs
  split
  · rename_i v hit
    exact BodyExpr.Lexical.seq (actionsOf (values.lookup hit) _ _ _ _) io
  exact io hidden

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
