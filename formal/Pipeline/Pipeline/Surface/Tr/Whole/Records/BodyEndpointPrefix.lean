import Pipeline.Surface.Tr.Whole.Records.BodyEndpointCut

/-! F0019, #440. Isolate the declaration passes capable of recording
an endpoint or resolving a name. A signature containing the watched
occurrence need not be disjoint from its own source file. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory

namespace Prefix
open BodyExpr.Lexical (Keeps)

def entries (s : St) :=
  (s.resAt, s.monoRes, s.resClash, s.boundExprs, s.boundNames)

open Lean Elab Tactic in
elab "prefix_effect" : tactic => do
  let g ← getMainGoal
  BodyExpr.Lexical.preserveProof ((``entries).getPrefix ++ `Safe) (fun goal => goal.assumption) g
  replaceMainGoal []

variable {r : St}
local notation "Tracks" => Keeps (fun s => entries s = entries r)

theorem Safe.inUnit {α : Type} {work : M α} {u} (h : Tracks work) :
    Tracks (Check.inUnit u work) := by
  unfold Check.inUnit
  prefix_effect

theorem Safe.unit : Tracks (Check.unit) := by
  unfold Check.unit; prefix_effect

theorem Safe.q a : Tracks (Check.q a) := by
  unfold Check.q; prefix_effect

theorem Safe.scopedPath a : Tracks (Check.scopedPath a) := by
  unfold Check.scopedPath; prefix_effect

theorem Safe.qualify a : Tracks (Check.qualify a) := by
  unfold Check.qualify; prefix_effect

theorem Safe.pushType a : Tracks (Check.pushType a) := by
  unfold Check.pushType; prefix_effect

theorem Safe.callableKey a b c : Tracks (Check.callableKey a b c) := by
  unfold Check.callableKey; prefix_effect

theorem Safe.modelHasInductive : Tracks (Check.modelHasInductive) := by
  unfold Check.modelHasInductive; prefix_effect

theorem Safe.declareTypeName a b : Tracks (Check.declareTypeName a b) := by
  unfold Check.declareTypeName; prefix_effect

theorem Safe.givenType a : Tracks (Check.givenType a) := by
  unfold Check.givenType; prefix_effect

theorem Safe.givenConst a : Tracks (Check.givenConst a) := by
  unfold Check.givenConst; prefix_effect

theorem Safe.declareGeneric a b : Tracks (Check.declareGeneric a b) := by
  unfold Check.declareGeneric; prefix_effect

theorem Safe.declareTypes : Tracks (Check.declareTypes) := by
  unfold Check.declareTypes; prefix_effect

theorem Safe.checkGivens : Tracks (Check.checkGivens) := by
  unfold Check.checkGivens; prefix_effect

theorem Safe.declareSpecs : Tracks (Check.declareSpecs) := by
  unfold Check.declareSpecs; prefix_effect

theorem Safe.declareConsts a : Tracks (Check.declareConsts a) := by
  unfold Check.declareConsts; prefix_effect

theorem Safe.declareDerived : Tracks (Check.declareDerived) := by
  unfold Check.declareDerived; prefix_effect


variable {st a b c s t : St}

/-- The checker has not yet visited any endpoint, even if a type
alias or imported constant has already entered the declaration map. -/
def Clear (s : St) : Prop :=
  (∀ owner site, Pass.resolution s owner site = none) ∧
  (∀ key, s.boundExprs.get? key = none) ∧
  (∀ key, s.boundNames.get? key = none)

theorem initial (st : St) : Clear (BodyEntry.recordingStart st) := by
  refine ⟨?_,?_,?_⟩
  · intro owner site
    cases owner <;> simp [Pass.resolution,BodyEntry.recordingStart]
  · simp [BodyEntry.recordingStart]
  · simp [BodyEntry.recordingStart]

theorem Clear.transfer (empty : Clear s) (same : entries t = entries s) : Clear t := by
  simp only [entries,Prod.mk.injEq] at same
  obtain ⟨ordinary,special,_,payload,info⟩ := same
  refine ⟨?_,payload.symm ▸ empty.2.1,info.symm ▸ empty.2.2⟩
  intro owner site
  have prior := empty.1 owner site
  cases owner <;> simpa only [Pass.resolution,ordinary,special] using prior

theorem early
    (types : Check.declareTypes.run (BodyEntry.recordingStart st) = .ok ((),a))
    (consts : (Check.declareConsts false).run a = .ok ((),b))
    (givens : Check.checkGivens.run b = .ok ((),c)) :
    Clear a ∧ Clear b ∧ Clear c := by
  have one := (initial st).transfer (Safe.declareTypes rfl types)
  have two := one.transfer (Safe.declareConsts _ rfl consts)
  exact ⟨one,two,two.transfer (Safe.checkGivens rfl givens)⟩

/-- A name or bound already present at header registration had to
enter during type definition. Keep the exact input for that traversal. -/
theorem before (run : Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),s)) :
    ∃ a b c, Check.declareTypes.run (BodyEntry.recordingStart st) = .ok ((),a) ∧
      (Check.declareConsts false).run a = .ok ((),b) ∧
      Check.checkGivens.run b = .ok ((),c) ∧
      Clear a ∧ Clear b ∧ Clear c ∧ Check.defineTypes.run c = .ok ((),s) := by
  unfold Index.beforeHeaders at run
  obtain ⟨⟨⟩,a,types,rest⟩ := bindRun run
  obtain ⟨⟨⟩,b,consts,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,c,givens,defs⟩ := bindRun rest
  obtain ⟨one,two,three⟩ := early types consts givens
  exact ⟨a,b,c,types,consts,givens,one,two,three,defs⟩

/-- The two metadata passes after registration cannot supply an
inherited resolution or replace the first writer of a shared bound. -/
theorem after {x y : St}
    (derived : Check.declareDerived.run t = .ok ((),x))
    (specs : Check.declareSpecs.run x = .ok ((),y)) :
    entries x = entries t ∧ entries y = entries t := by
  have mid := Safe.declareDerived (r := t) rfl derived
  exact ⟨mid,Safe.declareSpecs mid specs⟩

theorem sameResolution (eq : entries t = entries s) (owner site) :
    Pass.resolution t owner site = Pass.resolution s owner site := by
  simp only [entries,Prod.mk.injEq] at eq
  cases owner <;> simp only [Pass.resolution,eq.1,eq.2.1]

/-- Pin the two frames to the very states exposed by registrationCases.
Replaying the prefix is deterministic, including through the imported
unit loops. The only remaining declaration visits are type definitions,
registration itself and constant definitions. -/
theorem intervals {g m} {hist : History g m st} (phase : Phases hist)
    (front : Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),s))
    (calls : Check.declareCallables.run s = .ok ((),t)) :
    ∃ c x y ds, Clear c ∧ Check.defineTypes.run c = .ok ((),s) ∧
      Check.declareDerived.run t = .ok ((),x) ∧ Check.declareSpecs.run x = .ok ((),y) ∧
      entries x = entries t ∧ entries y = entries t ∧
      Check.defineConsts.run y = .ok (ds,phase.declared) := by
  obtain ⟨a,b,c,types,consts,givens,_,_,clear,defs⟩ := before front
  have setup := phase.setup
  rw [recordingStartOfStable (w := hist) (resolvedInputStability hist)] at setup
  unfold BodyHistory.declarations at setup
  rw [StateT.run_bind,types,okBind,StateT.run_bind,consts,okBind,StateT.run_bind,givens,okBind,
    StateT.run_bind,defs,okBind,StateT.run_bind,calls,okBind] at setup
  obtain ⟨⟨⟩,x,derived,rest⟩ := bindRun setup
  obtain ⟨⟨⟩,y,specs,last⟩ := bindRun rest
  obtain ⟨mid,post⟩ := after derived specs
  exact ⟨c,x,y,_,clear,defs,derived,specs,mid,post,last⟩

end Prefix

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName
