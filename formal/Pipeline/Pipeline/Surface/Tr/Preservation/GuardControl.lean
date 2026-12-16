import Pipeline.Surface.Tr.Preservation.GuardProgram
import Pipeline.Surface.Tr.Preservation.ReplayControl

/-! # Experimental #249, the same siblings around three guard outcomes -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.Order
open _root_.Surface _root_.Surface.Check ChoiceList
open SpockIR (outs actionProg maxDepth i64max)

def condition (x y : Int) : SExpr :=
  let sum := Expr.mk (.binary .add (.mk (.int x) ⟨141,160⟩) (.mk (.int 1) ⟨163,164⟩)) ⟨141,164⟩
  .mk (.binary .lt sum (.mk (.int y) ⟨167,168⟩)) ⟨141,168⟩

def guardedArms (x y : Int) :=
  [result 119 2,branch (condition x y),result 185 1,result 205 2]

def guardedWrites := returned 205 ++ returned 185 ++ (returned 171 ++ sumTest) ++ returned 119

theorem guard_trace (x y : Int) : Trace [] (choice (guardedArms x y)) guardedWrites := by
  have tree : LocalTail.Test "" (condition x y) ⟨sumTest,[]⟩ 3 :=
    .compare _ (.inl rfl) (.pair _ (.inl rfl) rfl (.lit x _) (.lit 1 _)) (.lit y _)
  have arm : ScopedArm [] 99968 15 998 (branch (condition x y)) ⟨returned 171 ++ sumTest,[]⟩ := by
    constructor
    · constructor <;> constructor <;>
        simp [branch,Expr.sp,returned,sumTest,Syntax.Inside,Mixed.Distinct,
          List.pairwise_cons,Span.mk.injEq]
    · intro s h id st slots _
      rw [stepBranchAt]
      refine Recording.require_result (99968+6) 171 2 ⟨133,169⟩ ⟨131,183⟩ (condition x y) slots ?_
      intro t a
      exact tree.run (d := 99968+24) ⟨a.ready,by simp [LocalTail.Present]⟩ (by decide)
    · intro id cx Δ _ _ hits dispatch _
      refine .block _ _ (.require _
        (.lt _ (.op _ true (.lit x ?_) (.lit 1 ?_) ?_ ?_) (.lit y ?_) ?_ ?_)
        (.ret _ _ rfl (hits _ (.head _)) (.lit 2 ?_)))
      all_goals apply dispatch; unfold Syntax.Inside; dsimp [Expr.sp] <;> decide
  exact Origin.between_trace arm (by unfold Syntax.Inside; dsimp [branch,Expr.sp]; decide)

def GuardControl (req : InputFile) (x y : Int) (o : Option Int) : Prop :=
  let es := guardedArms x y
  let os := [some 2,o,some 1,some 2]
  ∃ src t a p, Valid (graphAt req [] (choice es)) req.key src ∧
    Corresponds (name := req.key) (graphAt req [] (choice es)) src guardedWrites t ∧
    t.model.M = Capture.target a ∧ GuardedNext src es os t.model.M 1 ∧
    Equivalent t.model.M (plainTarget a) ∧ Pipeline.IR.lowerModel (plainTarget a) 1 = some p ∧
    ∀ s, outs (actionProg (Pipeline.IR.ctxOf p) maxDepth p.model.next [s]) = (live os).map event

private theorem guard_control (req : InputFile) {x y o}
    (bound : (bounded (graphAt req [] (choice (guardedArms x y))) req.key).isSome)
    (shape : (guardedArms x y).mapM (scan 15 []) = some [some 2,o,some 1,some 2]) :
    GuardControl req x y o := by
  obtain ⟨src,h⟩ := Option.isSome_iff_exists.mp bound
  have v := bounded_iff.mp h
  obtain ⟨t,a,p,c,_,model,step,eq,lower,_,run⟩ :=
    (guard_trace x y).guarded_program v shape (N := 1) (by decide)
  exact ⟨src,t,a,p,v,c,model,step,eq,lower,run⟩

/-- Equality at the strict boundary disables only the second arm.
Overflow there preserves the same successes and emits a failure between them. -/
theorem guard_controls (req : InputFile) :
    GuardControl req 0 1 none ∧ GuardControl req 0 2 (some 2) ∧ GuardControl req i64max 1 (some (i64max+1)) := by
  refine ⟨guard_control req (by rw [bounded_at]; decide +kernel) ?_,guard_control req (by rw [bounded_at]; decide +kernel) ?_,
    guard_control req (by rw [bounded_at]; decide +kernel) ?_⟩
  all_goals simp only [guardedArms,branch,result,Witness.ret,List.mapM_cons,List.mapM_nil,
    scan,label,Ordered.test,condition,Ordered.arithmetic] <;> rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.Order
