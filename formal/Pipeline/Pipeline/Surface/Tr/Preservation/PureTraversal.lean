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
    Many.Test ["x"] (Scope.resolved s h) (blockGuard q b) testWrites 5 :=
  GuardSites.standard.block_test q b

open _root_.Surface.Check in
/-- Lifting a checked #248 comparison into a require leaves the old
frame live for the local return. The checker keeps both kinds of writes. -/
theorem checked_return_in {w : Writes} {n d pos : Nat} {e : SExpr} {outer stmt region : Span}
    (shape : Many.Test ["x"] (Scope.resolved s h) e w n) (loc : Syntax.Located region e)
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

open _root_.Surface.Check in
theorem checked_return {w : Writes} {n d pos : Nat} {e : SExpr} {outer stmt : Span}
    (shape : Many.Test ["x"] (Scope.resolved s h) e w n) (loc : Syntax.Located stmt e)
    (bound : ∀ p ∈ w.names, p.2 = "x") (fuel : 6*n ≤ d+24)
    (slots : Recording.Slots s h id st (returned pos ++ w.types))
    (live : Nested.Available ["x"] [] st) :
    (stepBlockAt (d+29) (.mk [.require e stmt] (readX pos) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (returned pos ++ w.types) (xNames pos ++ w.names)) :=
  checked_return_in shape loc bound fuel slots live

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

theorem GuardSites.branches (p : GuardSites) (q b : Int)
    (loc : Syntax.Located ⟨153,185⟩ (p.condition q b)) : Visits (p.arms q b) p.writes := by
  let z := localResult 198
  have last : Visits [readX 198] z := by
    have read := ScopedArm.read (m := 99968) (d := 15) (k := 996) 198 Aligned.start
      (by decide) (by decide)
    constructor
    exact (ScopedList.cons (lo := 198) (hi := 230) read (by unfold Syntax.Inside; decide)
      (by decide) .nil).run
  refine cons (u := ⟨returned 143,[]⟩) (result 143 1) ?_
    (cons (u := p.marks.thenWrite (localResult 185)) _ ?_ last)
  · intro s h id st slots _
    rw [stepBranchAt]
    exact Recording.result_step (99968+21) 143 1 slots
  · intro s h id st slots live
    rw [stepBranchAt]
    exact checked_return_in (d := 99968) (pos := 185) (p.block_test q b) loc
      (by simp [GuardSites.marks]) (by decide) slots live

theorem branches (q b : Int) : Visits (pureArms q b) pureWrites :=
  GuardSites.standard.branches q b (GuardSites.standard_loc q b)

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

def adjusted (c : Int) : SExpr :=
  .mk (.binary .add firstSum (.mk (.int c) ⟨141,142⟩)) ⟨128,142⟩

def adjustedModel (c q b : Int) :=
  graph [bindAt (adjusted c)] (choiceOf (pureArms q b))

/-- The checker flattens the two additions. The second literal changes
the result but leaves the visit order and the sites unchanged. -/
private theorem adjusted_run (c : Int) (self : h.2.selfParam.isSome = true)
    (fields : s.fields = [("n",.int)]) :
    Mixed.IntegerRun s h (adjusted c) sumWrites [] 4 := by
  have first : Mixed.ArithFlat s h firstSum flatWrites.tail [] 3 :=
    Recording.field_add_flat ⟨128,132⟩ ⟨128,134⟩ ⟨128,138⟩ (Witness.ident "n" 133)
      self fields (by decide) (Mixed.number 1 ⟨137,138⟩)
  intro t i d want slots fuel context
  exact Mixed.longer ⟨128,142⟩ (.inl rfl) rfl
    (Mixed.more_flat (op := .add) ⟨128,142⟩ (.inl rfl) rfl first (Mixed.number c ⟨141,142⟩)) slots fuel context

private theorem adjusted_choice {es w} (c : Int) (seen : Visits es w)
    (a : Recording.Slots s h id st (w.types ++ sumWrites))
    (self : h.2.selfParam.isSome = true) :
    (stepBlockAt (99968+32) (.mk [bindAt (adjusted c)] (choiceOf es)
      ⟨112,233⟩) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (w.types ++ sumWrites) w.names) := by
  obtain ⟨before,after⟩ := a.split
  have first : (stepStmtAt (99968+31) (bindAt (adjusted c))).run (inScope [] st) =
      .ok ((),inScope [("x",.int,.none)] (Mixed.save id (headerKey h) st sumWrites)) :=
    Recording.bind_int (Witness.ident "x" 122) ⟨122,123⟩ ⟨122,123⟩ ⟨118,142⟩ [] (99968+27)
      (.more _ (.inl rfl) rfl (.pair _ (.inl rfl) rfl (.field .receiver _ _ _) (.lit 1 _))
        (.lit c _)) (adjusted_run c self a.fields) before (by decide)
  have last := seen.choice (after.withFrame [("x",.int,.none)]) (by
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    rfl)
  rw [Recording.write_scope] at last
  rw [show w.names = w.names ++ [] by simp,Mixed.write_append]
  rw [stepBlockAt,arm_scope]
  unfold inScope at first last
  simp only [List.forIn_cons,List.forIn_nil,StateT.run_bind,StateT.run_pure,first,
    Recording.ok_bind,pure_bind,last]
  rfl

namespace GuardSites

def model (p : GuardSites) (c q b : Int) :=
  graph [bindAt (adjusted c)] (choiceOf (p.arms q b))

/-- Statement order places the entire test before the restored return. -/
theorem location {p : GuardSites} {src c} (v : Valid (p.model c q b) "demo" src) :
    Syntax.Located ⟨153,185⟩ (p.condition q b) := by
  let ss := [bindAt (adjusted c)]
  let es := p.arms q b
  have placed := (header_ranges v.2.1 (f := Witness.fileOf (implementation ss (choiceOf es))) rfl).1
    (stepHeader ss (choiceOf es)) (.tail _ (.head _))
  have ranges := choice_ranges (p := ⟨142,230⟩) (es := es)
    (placed.tail (stmts := ss) (b := ⟨112,233⟩) rfl)
  have middle := (ranges.1 _ (.tail _ (.head _))).1
  exact (prefix_sites (p := ⟨153,197⟩) (ss := [.require (p.condition q b) p.req])
    (e := readX 185) middle).check.1

variable (p : GuardSites)

/-- Only the containing intervals are fixed. The operand's internal
disjointness comes from the syntax walk, including touching endpoints. -/
theorem ranges (loc : Syntax.Located ⟨153,185⟩ (p.condition q b)) :
    Fits ⟨89,233⟩ ⟨p.writes.types ++ sumWrites,p.writes.names⟩ := by
  have init : Fits ⟨89,143⟩ ⟨sumWrites,[]⟩ := by
    constructor
    · constructor <;> simp [sumWrites,flatWrites,Mixed.Distinct,List.pairwise_cons,Syntax.Inside]
    · simp [Mixed.LocalRange]
  have first : Fits ⟨143,153⟩ ⟨returned 143,[]⟩ := by
    constructor
    · constructor <;> simp [returned,Mixed.Distinct,List.pairwise_cons,Syntax.Inside]
    · simp [Mixed.LocalRange]
  have mid : Fits ⟨185,198⟩ (localResult 185) := by
    constructor
    · constructor <;> simp [localResult,returned,Mixed.Distinct,List.pairwise_cons,Syntax.Inside]
    · simp [Mixed.LocalRange,localResult,xNames,Syntax.Inside]
  have last : Fits ⟨198,233⟩ (localResult 198) := by
    constructor
    · constructor <;> simp [localResult,returned,Mixed.Distinct,List.pairwise_cons,Syntax.Inside]
    · simp [Mixed.LocalRange,localResult,xNames,Syntax.Inside]
  have combine := (p.fits loc).concat mid (outer := ⟨153,198⟩)
    (by unfold Syntax.Inside; decide) (by unfold Syntax.Inside; decide) (by decide)
  have both := combine.concat last (outer := ⟨153,233⟩)
    (by unfold Syntax.Inside; decide) (by unfold Syntax.Inside; decide) (by decide)
  have all := first.concat both (outer := ⟨143,233⟩)
    (by unfold Syntax.Inside; decide) (by unfold Syntax.Inside; decide) (by decide)
  exact init.concat all (outer := ⟨89,233⟩)
    (by unfold Syntax.Inside; decide) (by unfold Syntax.Inside; decide) (by decide)

theorem traversal (c q b : Int) (loc : Syntax.Located ⟨153,185⟩ (p.condition q b)) :
    BlockAt.MethodSites.Traversal .standard ⟨112,233⟩ [bindAt (adjusted c)] (choiceOf (p.arms q b))
      (p.writes.types ++ sumWrites) p.writes.names := by
  obtain ⟨positions,paths⟩ := p.ranges loc
  refine ⟨positions,paths,?_⟩
  intro s id st a
  exact adjusted_choice c (p.branches q b loc) a rfl

end GuardSites

theorem adjusted_traversal (c q b : Int) :
    BlockAt.MethodSites.Traversal .standard ⟨112,233⟩ [bindAt (adjusted c)] (choiceOf (pureArms q b))
      (pureWrites.types ++ sumWrites) pureWrites.names :=
  GuardSites.standard.traversal c q b (GuardSites.standard_loc q b)

theorem traversal (q b : Int) :
    BlockAt.MethodSites.Traversal .standard ⟨112,233⟩ [lexicalLet] (choiceOf (pureArms q b))
      (pureWrites.types ++ sumWrites) pureWrites.names :=
  adjusted_traversal 1 q b

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
