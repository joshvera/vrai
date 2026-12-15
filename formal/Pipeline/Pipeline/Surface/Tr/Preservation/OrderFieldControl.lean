import Pipeline.Surface.Tr.Preservation.GuardProgram
import Pipeline.Surface.Tr.Preservation.ReplayControl

/-! # Experimental #249, a receiver comparison before a strict shadow

The first arm requires self.n + 1 + 1 < 0. Its two x bindings use
distinct slots. The three siblings survive both a false guard and overflow.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.Order
open _root_.Surface _root_.Surface.Check ChoiceList LocalTail
open IntLet (inScope)
open SpockIR (outs actionProg maxDepth i64max)

def fieldTail : List SStmt :=
  [.let_ (.mk (.path (Witness.path "x" 151)) ⟨151,152⟩) none
    (.mk (.int 3) ⟨153,154⟩) ⟨151,155⟩, Levels.shadow 160 1]

def fieldStmts : List SStmt := .require chainGuard ⟨119,150⟩ :: fieldTail

def fieldArms := [Expr.mk (.block (.mk fieldStmts useX ⟨116,181⟩)) ⟨116,181⟩,
  result 185 1, result 200 2, result 215 1]

def tailWrites : Writes :=
  (Writes.mk [(⟨153,154⟩,.number)] []).thenWrite ((Levels.shiftWrites 160).thenWrite (localResult 168))

def fieldWrites := siblings ++ (tailWrites.types ++ guardWrites)

theorem tail_frame : Recording.FramedAt 168 99968 [] fieldTail tailWrites.types tailWrites.names := by
  obtain ⟨_,tree⟩ := Levels.shift_tree 160 1
  intro s h id st f a live
  exact Recording.FramedAt.cons (sc := []) (Witness.ident "x" 151)
    ⟨151,152⟩ ⟨151,152⟩ ⟨151,155⟩ (.lit 3 ⟨153,154⟩) (by decide) (by simp)
    (Recording.FramedAt.cons (Witness.ident "x" 160) ⟨160,161⟩ ⟨160,161⟩ ⟨160,163⟩ tree (by decide)
      (by simp [Levels.shiftWrites,Witness.ident]) (Recording.FramedAt.finish 168 99968 rfl)) a live

private theorem field_frame {s h id st}
    (a : Recording.Slots s h id st (tailWrites.types ++ guardWrites))
    (self : h.2.selfParam.isSome = true) :
    (stepBlockAt (99968+29) (.mk fieldStmts useX ⟨116,181⟩) (.def_ id)).run st =
      .ok ((),Mixed.write id (headerKey h) st (tailWrites.types ++ guardWrites) tailWrites.names) := by
  obtain ⟨before,after⟩ := a.split
  have req : (stepStmtAt (99968+28) (.require chainGuard ⟨119,150⟩)).run (inScope [] st) =
      .ok ((),inScope [] (Mixed.save id (headerKey h) st guardWrites)) := by
    rw [stepStmtAt]
    have test := Recording.chain_test 99962 before.pushScope self
    simp only [StateT.run_bind,test,Recording.save_scope]
    rfl
  obtain ⟨out,last⟩ := tail_frame (frame := []) after (by simp [Nested.Available])
  rw [← List.append_nil tailWrites.names,Mixed.write_append,stepBlockAt,arm_scope]
  unfold Recording.visitEnding at last
  unfold inScope at req last
  simp only [fieldStmts,List.forIn_cons,StateT.run_bind,req,Recording.ok_bind] at last ⊢
  erw [last]
  rfl

theorem tail_form {id st k} (fuel : 12 ≤ k)
    (hits : Mixed.Reads id (Capture.stepCx st) tailWrites.types)
    (dispatch : Dispatch st) (names : Mixed.Names (Capture.stepCx st) tailWrites.names) :
    Preservation.Body id "n" (Capture.stepCx st) Γ 14 k fieldTail useX := by
  obtain ⟨k,rfl⟩ : ∃ j, k = j+12 := ⟨k-12,by omega⟩
  let cx := Capture.stepCx st
  have dst : cx.name "x" ≠ "self" := by simp [cx,Cx.name,Capture.stepCx]
  refine .bind (Witness.ident "x" 151) _ _ _ rfl (by decide) dst (.lit 3 ?_)
      (.bind (Witness.ident "x" 160) _ _ _ rfl (by decide) dst
        (.op _ true (.read (cx := cx.bind "x") (Witness.ident "x" 161)
          (names _ (.tail _ (.head _))) rfl rfl) (.lit 1 ?_) ?_ ?_)
        (.ret _ (Witness.ident "n" 172) rfl (hits (⟨168,178⟩,.state) (by
          simp [tailWrites,Writes.thenWrite,localResult,returned]))
          (.read (cx := (cx.bind "x").bind "x") (Witness.ident "x" 175)
            (names _ (.head _)) rfl rfl)))
  all_goals
    apply dispatch
    unfold Syntax.Inside
    dsimp [Expr.sp,Witness.ref,Witness.ident,Ident.span] <;> decide

theorem field_trace : Trace [] (choice fieldArms) fieldWrites tailWrites.names := by
  constructor
  · constructor <;> simp [fieldWrites,siblings,tailWrites,Writes.thenWrite,Levels.shiftWrites,
      localResult,returned,guardWrites,sumWrites,flatWrites,Mixed.Distinct,List.pairwise_cons,
      Syntax.Inside,Span.mk.injEq]
  · constructor <;> simp [tailWrites,Writes.thenWrite,Levels.shiftWrites,localResult,xNames,Syntax.Inside]
  · intro s id st a
    exact Recording.sibling_block (ss := fieldStmts) (ps := tailWrites.types ++ guardWrites)
      99968 a (fun b => field_frame b rfl)
  · intro id st hits dispatch names
    apply sibling_form (ss := fieldStmts) (ps := tailWrites.types ++ guardWrites) hits dispatch
    have base := hits (⟨128,132⟩,.state) (by
      simp [fieldWrites,guardWrites,sumWrites,flatWrites])
    obtain ⟨_,sum⟩ := sum_form 9 982 (id := id) base dispatch
    obtain ⟨_,rest⟩ := List.forall_mem_append.mp hits
    refine .require _ (.lt _ sum (.lit 0 ?_) ?_ ?_)
      (tail_form (by decide) (List.forall_mem_append.mp rest).1 dispatch names)
    all_goals apply dispatch; unfold Syntax.Inside; decide

def fieldLabels (n : Int) : List (Option Int) :=
  [gate (Ordered.compareInt (Ordered.combineInt true (Ordered.combineInt true n 1) 1) 0) (some 4),
    some 1, some 2, some 1]

theorem field_shape (n : Int) :
    fieldArms.mapM (walkAt (some n) 15 2 [] []) = some (fieldLabels n) := by
  simp only [fieldArms,fieldStmts,fieldTail,chainGuard,outerSum,firstSum,Witness.field,
    Levels.shadow,Levels.shift,result,useX,Witness.ret,Witness.ref,Witness.path,List.mapM_cons,
    List.mapM_nil,walkAt,Ordered.testAt,Ordered.computeAt]
  rfl

def FieldControl (req : InputFile) (n : Int) (os : List (Option Int)) : Prop :=
  ∃ src t a p, Valid (graphAt req [] (choice fieldArms)) req.key src ∧
    Corresponds (name := req.key) (graphAt req [] (choice fieldArms)) src fieldWrites t ∧
    t.model.M = Capture.target a ∧ NextAt (some n) src fieldArms os t.model.M 3 2 ∧
    successors src (row "n" n) =
      (((live os).filter i64).map (row "n"), (live os).any (fun i => !i64 i)) ∧
    Equivalent t.model.M (plainTarget a) ∧ Pipeline.IR.lowerModel (plainTarget a) 3 = some p ∧
    outs (actionProg (Pipeline.IR.ctxOf p) maxDepth p.model.next [.int n]) = (live os).map event

theorem field_control (req : InputFile) (n : Int) (fits : i64 n = true) : FieldControl req n (fieldLabels n) := by
  have bound : (bounded (graphAt req [] (choice fieldArms)) req.key).isSome := by rw [bounded_at]; decide +kernel
  obtain ⟨src,h⟩ := Option.isSome_iff_exists.mp bound
  have v := bounded_iff.mp h
  obtain ⟨t,a,p,c,_,model,step,eq,lower,_,run⟩ :=
    field_trace.receiver_program v fits (field_shape n) (N := 3) (by decide)
  exact ⟨src,t,a,p,v,c,model,step,step.1 n (by simp [Selected,fits]),eq,lower,run⟩

theorem field_controls (req : InputFile) :
    FieldControl req (-3) [some 4,some 1,some 2,some 1] ∧
    FieldControl req (-2) [none,some 1,some 2,some 1] ∧
    FieldControl req (i64max-1) [some (i64max+1),some 1,some 2,some 1] ∧
    FieldControl req i64max [some (i64max+1),some 1,some 2,some 1] :=
  ⟨field_control req (-3) (by decide),field_control req (-2) (by decide),
    field_control req (i64max-1) (by decide),field_control req i64max (by decide)⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.Order
