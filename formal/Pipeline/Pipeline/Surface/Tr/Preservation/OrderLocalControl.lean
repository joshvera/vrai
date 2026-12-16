import Pipeline.Surface.Tr.Preservation.GuardProgram
import Pipeline.Surface.Tr.Preservation.ReplayControl

/-! # Experimental #249, a strict shadow in a guarded choice

The guard and the new initializer both read the first x. The return
reads the second. Its slot is needed even when the guard disables it.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.Order
open _root_.Surface ChoiceList LocalTail
open SpockIR (outs actionProg maxDepth i64max)

def positive : SExpr :=
  .mk (.binary .lt (.mk (.int 0) ⟨154,155⟩) (Witness.ref "x" 156)) ⟨154,157⟩

def reassign (q : Int) : List SStmt :=
  [.let_ (.mk (.path (Witness.path "x" 130)) ⟨130,131⟩) none
    (.mk (.int q) ⟨132,151⟩) ⟨130,152⟩,
   .require positive ⟨153,158⟩, Levels.shadow 160 1]

def localArm (q : Int) := blockAt ⟨129,181⟩ (reassign q,useX)
def localArms (q : Int) := [result 119 2,localArm q,result 185 1,result 205 2]

def positiveWrites : Writes :=
  ⟨[(⟨154,157⟩,.flag),(⟨154,155⟩,.number),(⟨156,157⟩,.number)],[(⟨156,157⟩,"x")]⟩

def frameWrites : Writes :=
  (Writes.mk [(⟨132,151⟩,.number)] []).thenWrite (positiveWrites.thenWrite
    ((Levels.shiftWrites 160).thenWrite (localResult 168)))

def localWrites := returned 205 ++ returned 185 ++ frameWrites.types ++ returned 119

private theorem frame (q : Int) :
    Recording.FramedAt 168 99968 [] (reassign q) frameWrites.types frameWrites.names := by
  let use : LocalRef := ⟨Witness.ident "x" 156,⟨156,157⟩,⟨156,157⟩⟩
  have test : Test "x" positive positiveWrites 2 :=
    .compare _ (.inl rfl) (.lit 0 _) (.use use)
  obtain ⟨_,tree⟩ := Levels.shift_tree 160 1
  intro s h id st f a live
  exact Recording.FramedAt.cons (sc := []) (Witness.ident "x" 130)
    ⟨130,131⟩ ⟨130,131⟩ ⟨130,152⟩ (.lit q ⟨132,151⟩) (by decide)
    (by simp) (require_framed_at ⟨153,158⟩ test (by decide) (by simp [positiveWrites,Witness.ident])
      (Recording.FramedAt.cons (Witness.ident "x" 160) ⟨160,161⟩ ⟨160,161⟩ ⟨160,163⟩ tree (by decide)
        (by simp [Levels.shiftWrites,Witness.ident]) (Recording.FramedAt.finish 168 99968 rfl))) a live

theorem local_trace (q : Int) :
    Trace [] (choice (localArms q)) localWrites frameWrites.names := by
  have arm : ScopedArm [] 99968 15 998 (localArm q) frameWrites := by
    constructor
    · constructor <;> constructor <;>
        simp [localArm,blockAt,Expr.sp,frameWrites,Writes.thenWrite,positiveWrites,
          Levels.shiftWrites,localResult,returned,xNames,Syntax.Inside,Mixed.Distinct,
          List.pairwise_cons,Span.mk.injEq]
    · intro s h id st slots live
      rw [Check.stepBranchAt]
      exact Recording.FramedAt.block (pos := 168) (ss := reassign q) (sc := []) (d := 99968)
        (frame q) ⟨129,181⟩ slots live
    · intro id cx Δ visible fn hits disp names
      have dst : cx.name "x" ≠ "self" := by simp [Cx.name,fn]
      have oneX := visible.push "x"
      obtain ⟨a,b⟩ := oneX "x" rfl
      obtain ⟨c,d⟩ := oneX.push "x" "x" rfl
      refine .block _ _ (.bind (Witness.ident "x" 130) _ _ _ rfl (by decide) dst (.lit q ?_)
        (.require _ (.lt _ (.lit 0 ?_) (.read (cx := cx.bind "x") (Witness.ident "x" 156)
          (names _ (.tail _ (.tail _ (.head _)))) a b) ?_ ?_)
          (.bind (Witness.ident "x" 160) _ _ _ rfl (by decide) dst
            (.op _ true (.read (cx := cx.bind "x") (Witness.ident "x" 161) (names _ (.tail _ (.head _))) a b)
              (.lit 1 ?_) ?_ ?_)
            (.ret _ _ rfl (hits _ (.head _))
              (.read (cx := (cx.bind "x").bind "x") (Witness.ident "x" 175) (names _ (.head _)) c d)))))
      all_goals apply disp; unfold Syntax.Inside; dsimp [Expr.sp,Witness.ref,Witness.ident,Ident.span] <;> decide
  exact Origin.between_locals arm (by unfold Syntax.Inside; dsimp [localArm,blockAt,Expr.sp]; decide)

def LocalControl (req : InputFile) (q : Int) (o : Option Int) : Prop :=
  let es := localArms q
  let os := [some 2,o,some 1,some 2]
  ∃ src t a p, Valid (graphAt req [] (choice es)) req.key src ∧
    Corresponds (name := req.key) (graphAt req [] (choice es)) src localWrites t ∧
    t.model.M = Capture.target a ∧ LexicalNext src es os t.model.M 3 2 ∧
    Equivalent t.model.M (plainTarget a) ∧ Pipeline.IR.lowerModel (plainTarget a) 3 = some p ∧
    ∀ s, outs (actionProg (Pipeline.IR.ctxOf p) maxDepth p.model.next [s]) = (live os).map event

private theorem local_control (req : InputFile) {q o}
    (bound : (bounded (graphAt req [] (choice (localArms q))) req.key).isSome)
    (shape : (localArms q).mapM (walk 15 2 [] []) = some [some 2,o,some 1,some 2]) :
    LocalControl req q o := by
  obtain ⟨src,h⟩ := Option.isSome_iff_exists.mp bound
  have v := bounded_iff.mp h
  obtain ⟨t,a,p,c,_,model,step,eq,lower,_,run⟩ :=
    (local_trace q).lexical_program v shape (N := 3) (by decide)
  exact ⟨src,t,a,p,v,c,model,step,eq,lower,run⟩

theorem local_controls (req : InputFile) :
    LocalControl req 0 none ∧ LocalControl req 3 (some 4) ∧ LocalControl req i64max (some (i64max+1)) := by
  refine ⟨local_control req (by rw [bounded_at]; decide +kernel) ?_,local_control req (by rw [bounded_at]; decide +kernel) ?_,
    local_control req (by rw [bounded_at]; decide +kernel) ?_⟩
  all_goals simp only [localArms,localArm,blockAt,reassign,positive,Levels.shadow,Levels.shift,
    result,useX,Witness.ret,Witness.ref,Witness.path,List.mapM_cons,List.mapM_nil,
    walk,Ordered.testIn,Ordered.compute] <;> rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.Order
