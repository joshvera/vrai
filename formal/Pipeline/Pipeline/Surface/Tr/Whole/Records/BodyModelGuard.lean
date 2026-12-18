import Pipeline.Surface.Tr.Whole.Records.BodyEndpointSigned
import Pipeline.Surface.Tr.Whole.Records.BodyResolutionHeaders

/-! F0019, #440. Preserve callable signatures at a watched ordinary
resolution through individual steps of model lowering. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName.Lookup
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory BodyHistory.Slots
open BodyExpr.Lexical (Keeps seq ret)

variable {r s t : St} {u j : Nat} {sp : Span}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

local notation "Tracks" => Keeps (Frame r)

theorem Safe.ty a : Tracks (Check.ty a) := by
  exact (step checkDepth).tyAt a

theorem Safe.expr a b : Tracks (Check.expr a b) := by
  exact (step checkDepth).exprAt a b

theorem Safe.pushType a : Tracks (Check.pushType a) := by
  unfold Check.pushType; signature_effect

theorem Safe.stepBranch a b : Tracks (Check.stepBranch a b) := by
  exact (step checkDepth).stepBranchAt a b

theorem Safe.names a b : Tracks (Check.names a b) := by
  exact (step checkDepth).namesAt a b

theorem Safe.stateFormulaAt a b c : Tracks (Check.stateFormulaAt a b c) := by
  induction a generalizing b c <;> rw [Check.stateFormulaAt.eq_def] <;> dsimp only <;> signature_effect

theorem Safe.stateFormula a b : Tracks (Check.stateFormula a b) := by unfold Check.stateFormula; signature_effect

theorem Safe.historyPredicateAt a b c : Tracks (Check.historyPredicateAt a b c) := by
  induction a generalizing b c <;> rw [Check.historyPredicateAt.eq_def] <;> dsimp only <;> signature_effect

theorem Safe.historyPredicate a b : Tracks (Check.historyPredicate a b) := by unfold Check.historyPredicate; signature_effect

theorem Safe.branchingOp a b c : Tracks (Check.branchingOp a b c) := by unfold Check.branchingOp; signature_effect

theorem Safe.captures a : Tracks (Check.captures a) := by unfold Check.captures; signature_effect

theorem Safe.liftFn a b c d e : Tracks (Check.liftFn a b c d e) := by unfold Check.liftFn; signature_effect

theorem Safe.liftAction a b c : Tracks (Check.liftAction a b c) := by unfold Check.liftAction; signature_effect

theorem Safe.expectSetting a b c : Tracks (Check.expectSetting a b c) := by unfold Check.expectSetting; signature_effect

theorem Safe.noStates a b : Tracks (Check.noStates a b) := by unfold Check.noStates; signature_effect

/-- At a header site an expression check may install a new name
while evaluating a type. A direct model reference may not supply a
formula name there. -/
def Guard (u : Nat) (sp : Span) (j : Nat) (s : St) : Prop :=
  s.cur = j ∧ Good (ordinaryName u sp) s.model ∧ Good (ordinaryName u sp) s.specs ∧
  SignedGetters s ∧ ∀ key, s.resAt.get? (u,sp.lo,sp.hi) = some (.fn key) → Signed s key

namespace Guard

variable {α : Type} {work : M α}

theorem progress (pre : Guard u sp j s) (eff : Pass.Progress true s t) (walk : Frame s t) :
    Guard u sp j t := by
  have model : t.model = s.model := congrArg BodyLimits.Cache.Source.model eff.toEffect.input
  refine ⟨eff.toEffect.cur.trans pre.1,model.symm ▸ pre.2.1,walk.specs.symm ▸ pre.2.2.1,
    walk.1.2,?_⟩
  intro key hit
  exact (walk.1.1 _ key hit).elim id fun old => walk.2.1 key (pre.2.2.2.2 key old)

theorem ordinary (eff : Pass.Safe work) (walk : ∀ r, Keeps (Frame r) work) :
    Keeps (Guard u sp j) work := by
  intro s pre _ t run
  exact pre.progress (eff.progress run) (walk _ (.start pre.2.2.2.1) run)

theorem noteRes a b (free : ((ordinaryName u sp).home j).named a) :
    Keeps (Guard u sp j) (Check.noteRes a b) := by
  intro s pre _ t run
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run; exact pre
  split at run
  · split at run <;> cases run <;> exact pre
  cases run
  refine ⟨pre.1,pre.2.1,pre.2.2.1,pre.2.2.2.1,?_⟩
  intro key hit
  apply pre.2.2.2.2 key
  change (s.resAt.insert _ b).get? _ = _ at hit
  rw [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert] at hit
  split at hit
  · rename_i same
    obtain ⟨unit,lo,hi⟩ := (Prod.mk.inj (eq_of_beq same)).imp_right Prod.mk.inj
    exact (free ⟨pre.1.symm.trans unit,rfl⟩ (congr (congrArg Span.mk lo) hi)).elim
  exact hit

theorem switch (pre : Guard u sp j s) (i : Nat) : Guard u sp i {s with cur := i} :=
  ⟨rfl,pre.2.1,pre.2.2.1,pre.2.2.2⟩

theorem qualify a : Keeps (Guard u sp j) (Check.qualify a) :=
  ordinary (Pass.Safe.qualify _) (fun _ => Safe.qualify _)

theorem defOf a : Keeps (Guard u sp j) (Check.defOf a) :=
  ordinary (Pass.Safe.defOf _) (fun _ => Safe.defOf _)

theorem instGeneric a b c : Keeps (Guard u sp j) (Check.instGeneric a b c) :=
  ordinary (Pass.Safe.instGeneric _ _ _) (fun _ => (step checkDepth).instGenericAt _ _ _)

theorem ensureMono a : Keeps (Guard u sp j) (Check.ensureMono a) :=
  ordinary (Pass.Safe.ensureMono _) (fun _ => (step checkDepth).ensureMonoAt _)

open Lean Elab Tactic in
elab "guard_effect" : tactic => do
  let g ← getMainGoal
  BodyExpr.Lexical.preserveProof ((``ordinary).getPrefix) (fun goal => goal.assumption) g
  replaceMainGoal []

/-- Both ordinary references and path-qualified generic methods
write at the path span. Nested instantiation can register methods
before that write, so carry signatures through it first. -/
theorem callable {e : SExpr} (src : Good ((ordinaryName u sp).home j) e) (what) :
    Keeps (Guard u sp j) (Check.callable e what) := by
  have good := src.ofExpr
  unfold Check.callable
  cases eq : e.k <;> rw [eq] at good
  case path =>
    have free := good.takeExprKind_path
    dsimp only
    guard_effect
  case genericPath =>
    have free := good.takeExprKind_genericPath.1
    rename_i p ts m
    cases m <;> dsimp only <;> guard_effect
  all_goals dsimp only; guard_effect

theorem behavior {settings} (src : Good ((ordinaryName u sp).home j) settings) (owner name) :
    Keeps (Guard u sp j) (Check.behavior settings owner name) := by
  unfold Check.behavior
  split
  · rename_i init first
    have good := Good.lookup src init first
    apply seq (callable good _)
    intro row
    split
    · split
      · rename_i next hit
        have last := Good.lookup src next hit
        guard_effect
      · guard_effect
    · guard_effect
  · guard_effect

theorem reached a : Keeps (Guard u sp j) (Check.reached a) := by
  unfold Check.reached
  guard_effect

theorem actionsOf {e : SExpr} (src : Good ((ordinaryName u sp).home j) e) (key init next ty) :
    Keeps (Guard u sp j) (Check.actionsOf e key init next ty) := by
  unfold Check.actionsOf
  apply seq (reached _)
  intro _
  refine seq ?_ (fun _ => ret)
  apply BodyExpr.Registry.members
  intro x mem _
  split
  · apply seq (callable (Good.listOf src x mem) _)
    intro _
    guard_effect
  · guard_effect

/-- Keep the exact output of the temporary body, including any
registrations made inside it, when restoring the enclosing scope. -/
theorem restoreBody {b x} (run : (Check.withBody b work).run s = .ok (x,t)) :
    ∃ z, work.run {s with body := b} = .ok (x,z) ∧ t = {z with body := s.body} := by
  unfold Check.withBody at run
  simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,StateT.run_pure] at run
  obtain ⟨⟨a,z⟩,good,last⟩ := bindResult run
  cases last
  exact ⟨_,Pass.uncatch good (fun _ => ⟨_,rfl⟩),rfl⟩

theorem withBody {b} (inner : Keeps (Guard u sp j) work) :
    Keeps (Guard u sp j) (Check.withBody b work) := by
  intro s pre x t run
  obtain ⟨z,body,rfl⟩ := restoreBody run
  exact inner (s := {s with body := b}) (t := z) pre body

theorem names a b : Keeps (Guard u sp j) (Check.names a b) :=
  ordinary (Pass.Safe.names _ _) (fun _ => Safe.names _ _)

theorem enter : Keeps (Guard u sp j) (Check.enter) :=
  ordinary (Pass.Safe.enter) (fun _ => Safe.enter)

theorem leave : Keeps (Guard u sp j) (Check.leave) :=
  ordinary (Pass.Safe.leave) (fun _ => Safe.leave)

theorem liftAction a b c : Keeps (Guard u sp j) (Check.liftAction a b c) :=
  ordinary (Pass.Safe.liftAction _ _ _) (fun _ => Safe.liftAction _ _ _)

theorem liftFn a b c d e : Keeps (Guard u sp j) (Check.liftFn a b c d e) :=
  ordinary (Pass.Safe.liftFn _ _ _ _ _) (fun _ => Safe.liftFn _ _ _ _ _)

theorem captures a : Keeps (Guard u sp j) (Check.captures a) :=
  ordinary (Pass.Safe.captures _) (fun _ => Safe.captures _)

theorem stateFormula a b : Keeps (Guard u sp j) (Check.stateFormula a b) :=
  ordinary (Pass.Safe.stateFormula _ _) (fun _ => Safe.stateFormula _ _)

theorem historyPredicate a b : Keeps (Guard u sp j) (Check.historyPredicate a b) :=
  ordinary (Pass.Safe.historyPredicate _ _) (fun _ => Safe.historyPredicate _ _)

theorem branchingOp a b c : Keeps (Guard u sp j) (Check.branchingOp a b c) :=
  ordinary (Pass.Safe.branchingOp _ _ _) (fun _ => Safe.branchingOp _ _ _)

theorem positional a : Keeps (Guard u sp j) (Check.positional a) :=
  ordinary (Pass.Safe.positional _) (fun _ => Safe.positional _)

theorem expectSetting a b c : Keeps (Guard u sp j) (Check.expectSetting a b c) :=
  ordinary (Pass.Safe.expectSetting _ _ _) (fun _ => Safe.expectSetting _ _ _)

theorem noStates a b : Keeps (Guard u sp j) (Check.noStates a b) :=
  ordinary (Pass.Safe.noStates _ _) (fun _ => Safe.noStates _ _)

end Guard

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName.Lookup
