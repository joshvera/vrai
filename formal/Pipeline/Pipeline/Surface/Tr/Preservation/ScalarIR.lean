import Pipeline.Surface.Tr.Preservation.ScalarModel
import SpockIR.Constraint

/-! # Experimental #249, the scalar program produced by Lean lowering

The retained request is constrained. Only its equivalent literal-true
companion lowers as a whole. The next action lowers directly from the
retained model. The resulting program uses integer states and the
conjunction of the singleton invariant at function 1.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
open Pipeline.IR (lowerModel lowerA ctxOf mk selfScope tableOf)
open SpockIR (stepD sem semAt evalF budget)

def irStep (q : Int) : SpockIR.Step :=
  .let_ 1 (mk (.binary .add (mk (.binary .add (mk (.local_ 0)) (mk (.int 1)))) (mk (.int 1))))
    (.let_ 2 (mk (.int q)) (.yield (mk (.local_ 2))))

def program (q : Int) : SpockIR.Program :=
  Pipeline.IR.program 3 (Pipeline.IR.conj []) (.yield (mk (.int 0))) (irStep q)
    (Pipeline.IR.conj [mk (.binary .lt (mk (.local_ 0)) (mk (.int 2)))]) true

abbrev ctx (q : Int) := ctxOf (program q)

def Lowered (q : Int) (m : Pipeline.Model) : Prop :=
  lowerA 3 (tableOf m) selfScope m.next = some (irStep q) ∧
  lowerA 2 (tableOf m) selfScope m.next = none ∧ lowerModel m 3 = none ∧
  Order.Equivalent m (Order.plainTarget (step q)) ∧
  lowerModel (Order.plainTarget (step q)) 3 = some (program q) ∧
  Pipeline.IR.Lowers (Order.plainTarget (step q)) (ctx q) ∧
  SpockIR.Ctx.load (program q) = .ok (ctx q) ∧
  (program q).model.invariants = [1] ∧ (program q).model.deadlock = true ∧
  (program q).model.terminal = none ∧ Pipeline.IR.closedPred (ctx q) 0 = .ok true

theorem lowering (q : Int) : Lowered q (Capture.target (step q)) := by
  have build : lowerModel (Order.plainTarget (step q)) 3 = some (program q) := rfl
  refine ⟨rfl,rfl,rfl,Order.equivalent _,build,Pipeline.IR.lowerModel_lowers build,rfl,rfl,rfl,rfl,?_⟩
  unfold ctx ctxOf program
  rw [Pipeline.IR.closedPred_program,show budget = (budget-1)+1 from rfl,Pipeline.IR.conj,mk,evalF]
  rfl

theorem ir_init (q : Int) : (ctx q).initStates = .ok [.int 0] := by
  unfold ctx ctxOf program
  rw [Pipeline.IR.initStates_program]
  simp only [stepD,sem,show budget - 1 = (budget - 2) + 1 from rfl,semAt,mk,evalF]
  rfl

theorem ir_safe (q n : Int) : (ctx q).predicate 1 (.int n) = .ok (decide (n < 2)) := by
  unfold ctx ctxOf program
  rw [Pipeline.IR.predicate_program,show budget = (budget-3)+3 from rfl]
  simp only [Pipeline.IR.conj,mk,evalF]
  change ((if decide (n < 2) then Except.ok (.bool true) else Except.ok (.bool false)) >>=
    SpockIR.Val.asBool) = _
  cases decide (n < 2) <;> rfl

def outcome (q n : Int) :=
  if !i64 (n+1) then n+1 else if !i64 (n+1+1) then n+1+1 else q

/-- The overwritten sum still runs, with the first failing value
observable in the event stream. -/
theorem ir_events (q n : Int) :
    Order.events (ctx q) ((SpockIR.Env.new 3).put 0 (.int n)) (irStep q) =
      [Order.event (outcome q n)] := by
  simp only [Order.events,irStep,stepD,sem,show budget - 1 = (budget - 4) + 3 from rfl,semAt,mk,evalF]
  change SpockIR.outs (SpockIR.Prog.lift
    (do SpockIR.binaryVals .add (← SpockIR.chk (n+1)) (.int 1))
    (fun _ => SpockIR.Prog.lift (SpockIR.chk q) (fun v => Composed.Act.set v))) = _
  rw [Ordered.checked_ir (n+1),Ordered.checked_ir q]
  cases a : i64 (n+1)
  · simp only [outcome,a,Bool.not_false,↓reduceIte,Order.event]
    rfl
  · change SpockIR.outs (SpockIR.Prog.lift (SpockIR.chk (n+1+1)) _) = _
    rw [Ordered.checked_ir]
    cases b : i64 (n+1+1) <;> cases c : i64 q <;>
      simp only [outcome,a,b,c,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,Order.event] <;> rfl

theorem ir_stream (q n : Int) :
    SpockIR.outs (SpockIR.actionProg (ctx q) SpockIR.maxDepth (program q).model.next [.int n]) =
      [Order.event (outcome q n)] := by
  simp [SpockIR.actionProg,SpockIR.actionD,ctx,ctxOf,program,Pipeline.IR.program,Pipeline.IR.frameLocals]
  exact ir_events q n

theorem ir_next (q n : Int) :
    (ctx q).successors (.int n) = SpockIR.collect [Order.event (outcome q n)] :=
  congrArg SpockIR.collect (ir_stream q n)

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
