import Pipeline.Surface.Tr.Preservation.LexicalEvents
import Pipeline.Surface.Tr.FragmentManyCheck

/-! # Experimental #249, checker traversal for a let inside a comparison

Use the #248 sequential operand rules inside the action frame. Both
the return immediately after the guard and the next sibling need the
incoming x after the nested block has finished writing its own sites.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
open _root_.Surface ChoiceList LocalTail
open IntLet (inScope)
open Mixed (write)

variable {s : Schema} {h : Header} {id : Nat} {st : Check.St} {q b : Int}

def testWrites : Writes :=
  ⟨[(⟨154,183⟩,.flag),(⟨182,183⟩,.number),(⟨154,181⟩,.number),(⟨179,180⟩,.number),
    (⟨156,177⟩,.number),(⟨158,177⟩,.number),(⟨156,157⟩,.number)],
   [(⟨179,180⟩,"x"),(⟨156,157⟩,"x")]⟩

def pureWrites : Writes :=
  (⟨returned 143,[]⟩ : Writes).thenWrite
    ((testWrites.thenWrite (localResult 185)).thenWrite (localResult 198))

theorem block_test (q b : Int) :
    Many.Test ["x"] (Scope.resolved s h) (blockGuard q b) testWrites 5 := by
  let bind : Sequential.Binding :=
    ⟨Witness.ident "x" 155,⟨155,156⟩,⟨155,156⟩,sum q,⟨155,177⟩⟩
  let x : LocalRef := ⟨Witness.ident "x" 156,⟨156,157⟩,⟨156,157⟩⟩
  let y : LocalRef := ⟨Witness.ident "x" 179,⟨179,180⟩,⟨179,180⟩⟩
  refine Many.Test.compare (op := .lt) (rule := Scope.resolved s h) (ns := ["x"]) ⟨154,183⟩ (.inl rfl)
    (.block ⟨154,181⟩ ⟨154,181⟩ (.step bind (by trivial)
      (.pair ⟨156,177⟩ (.inl rfl) rfl (.base (.base (.use x (List.Mem.head _))))
        (.base (.base (.lit q ⟨158,177⟩))))
      (.last (e := y.name) (List.Mem.head _) (.base (.base (.use y (List.Mem.head _)))))))
    (.base (.base (.lit b ⟨182,183⟩)))

open _root_.Surface.Check in
/-- Lifting a checked #248 comparison into a require leaves the old
frame live for the local return. The checker keeps both kinds of writes. -/
theorem checked_return {w : Writes} {n d pos : Nat} {e : SExpr} {outer stmt : Span}
    (shape : Many.Test ["x"] (Scope.resolved s h) e w n) (loc : Syntax.Located stmt e)
    (bound : ∀ p ∈ w.names, p.2 = "x") (fuel : 6*n ≤ d+24)
    (slots : Recording.Slots s h id st (returned pos ++ w.types))
    (live : Nested.Available ["x"] [] st) :
    (stepBlockAt (d+29) (.mk [.require e stmt] (readX pos) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (returned pos ++ w.types) (xNames pos ++ w.names)) := by
  obtain ⟨first,next,seen⟩ := slots.advance w live
  have ready : Lookup.Slots (Scope.access h ["x"]) s h id (inScope [] st) w := by
    refine ⟨first.pushScope.ready,fun p mem => ?_⟩
    rw [bound p mem]
    exact ⟨fun _ => live "x" (.head _),fun no => (no (.head _)).elim⟩
  have run := shape.run loc ready fuel
  have req : (stepStmtAt (d+28) (.require e stmt)).run (inScope [] st) =
      .ok ((),inScope [] (write id (headerKey h) st w.types w.names)) := by
    rw [stepStmtAt]
    simp only [StateT.run_bind,run,Recording.write_scope]
    rfl
  have tail := Recording.return_local (d+19) pos (by exact seen "x" (.head _)) next.pushScope
  rw [Recording.write_scope] at tail
  rw [Mixed.write_append,stepBlockAt,arm_scope]
  unfold inScope at req tail
  simp only [readX,List.forIn_cons,List.forIn_nil,StateT.run_bind,StateT.run_pure,
    req,Recording.ok_bind,pure_bind,tail]
  rfl

theorem guard_site (q b : Int) : Syntax.Located ⟨154,184⟩ (blockGuard q b) :=
  ⟨6,⟨154,183⟩,rfl,by unfold Syntax.Inside; decide⟩

open _root_.Surface.Check

/-- The tail sees the original frame after each branch, with both
types and local resolutions accumulated in visit order. -/
structure Visits (es : List SExpr) (w : Writes) : Prop where
  run : ∀ {s h id st}, Recording.Slots s h id st w.types → Nested.Available ["x"] [] st →
    (ChoiceList.visitAt 99968 id es).run st = .ok ((),write id (headerKey h) st w.types w.names)

private theorem cons {es w} {u : Writes} (e : SExpr)
    (run : ∀ {s h id st}, Recording.Slots s h id st u.types → Nested.Available ["x"] [] st →
      (stepBranchAt (99968+30) e (.def_ id)).run st =
        .ok ((),write id (headerKey h) st u.types u.names))
    (rest : Visits es w) : Visits (e::es) (u.thenWrite w) := by
  constructor
  intro s h id st a live
  obtain ⟨before,next,seen⟩ := Recording.Slots.advance (ps := w.types) u a live
  have head := run before live
  have tail := rest.run next seen
  simp only [Writes.thenWrite]
  rw [Mixed.write_append]
  unfold ChoiceList.visitAt at tail ⊢
  simp only [List.forIn_cons,StateT.run_bind,head,Recording.ok_bind]
  exact tail

theorem branches (q b : Int) : Visits (pureArms q b) pureWrites := by
  let z := localResult 198
  have last : Visits [readX 198] z := by
    have read := ScopedArm.read (m := 99968) (d := 15) (k := 996) 198 Aligned.start
      (by decide) (by decide)
    constructor
    exact (ScopedList.cons (lo := 198) (hi := 230) read (by unfold Syntax.Inside; decide)
      (by decide) .nil).run
  refine cons (u := ⟨returned 143,[]⟩) (result 143 1) ?_
    (cons (u := testWrites.thenWrite (localResult 185)) _ ?_ last)
  · intro s h id st slots _
    rw [stepBranchAt]
    exact Recording.result_step (99968+21) 143 1 slots
  · intro s h id st slots live
    rw [stepBranchAt]
    exact checked_return (d := 99968) (pos := 185) (block_test q b) (guard_site q b)
      (by simp [testWrites]) (by decide) slots live

private theorem Visits.choice {es w} (all : Visits es w)
    (a : Recording.Slots s h id st w.types) (live : Nested.Available ["x"] [] st) :
    (stepAt (99968+31) (choiceOf es) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) := by
  have run := all.run a.pushScope live.enter
  rw [Recording.write_scope] at run
  have empty : (bindersAt (99968+30) [] false).run (inScope [] st) =
      .ok (([],[]),inScope [] st) := by
    rw [bindersAt]
    simp only [List.forIn_nil,StateT.run_pure,pure_bind]
    rfl
  rw [stepAt]
  simp only [choiceOf,Expr.k]
  rw [arm_scope]
  unfold ChoiceList.visitAt at run
  unfold inScope at run empty
  simp only [StateT.run_bind] at run
  simp only [StateT.run_bind,empty,Recording.ok_bind]
  rw [run]
  rfl

theorem traversal (q b : Int) :
    BlockAt.MethodSites.Traversal .standard ⟨112,233⟩ [lexicalLet] (choiceOf (pureArms q b))
      (pureWrites.types ++ sumWrites) pureWrites.names := by
  constructor
  · constructor <;>
      simp [BlockAt.MethodSites.standard,pureWrites,testWrites,localResult,Writes.thenWrite,returned,sumWrites,
        flatWrites,Mixed.Distinct,List.pairwise_cons,Syntax.Inside,Span.mk.injEq]
  · constructor <;>
      simp [BlockAt.MethodSites.standard,pureWrites,testWrites,localResult,xNames,Writes.thenWrite,List.pairwise_cons,
        Syntax.Inside,Span.mk.injEq]
  · intro s id st a
    exact Recording.outer_run (d := 99968) (ps := pureWrites.types)
      (fun slots live => (branches q b).choice slots live) a rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
