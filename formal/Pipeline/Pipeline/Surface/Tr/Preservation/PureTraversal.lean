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
theorem checked_record {r : RecordSite} {w : Writes} {n d pos key : Nat}
    (room : r.Room pos ⟨key,key+1⟩) {e : SExpr} {outer stmt region : Span}
    (shape : Many.Test ["x"] (Scope.resolved s h) e w n) (loc : Syntax.Located region e)
    (bound : ∀ p ∈ w.names, p.2 = "x") (fuel : 6*n ≤ d+24)
    (slots : Recording.Slots s h id st (r.types pos ⟨key,key+1⟩ ++ w.types))
    (live : Nested.Available ["x"] [] st) :
    (stepBlockAt (d+29) (.mk [.require e stmt] (r.read pos key) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (r.types pos ⟨key,key+1⟩ ++ w.types) ([(⟨key,key+1⟩,"x")] ++ w.names)) := by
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
  have tail := room.read_step (d+19) (by exact seen "x" (.head _)) next.pushScope
  rw [Recording.write_scope] at tail
  rw [Mixed.write_append,stepBlockAt,arm_scope]
  unfold inScope at req tail
  simp only [List.forIn_cons,List.forIn_nil,StateT.run_bind,StateT.run_pure,
    req,Recording.ok_bind,pure_bind,tail]
  rfl

open _root_.Surface.Check in
theorem checked_return_in {w : Writes} {n d pos : Nat} {e : SExpr} {outer stmt region : Span}
    (shape : Many.Test ["x"] (Scope.resolved s h) e w n) (loc : Syntax.Located region e)
    (bound : ∀ p ∈ w.names, p.2 = "x") (fuel : 6*n ≤ d+24)
    (slots : Recording.Slots s h id st (returned pos ++ w.types))
    (live : Nested.Available ["x"] [] st) :
    (stepBlockAt (d+29) (.mk [.require e stmt] (readX pos) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (returned pos ++ w.types) (xNames pos ++ w.names)) :=
  checked_record (RecordSite.standard_room pos) shape loc bound fuel slots live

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

def adjusted (c : Int) : SExpr :=
  .mk (.binary .add firstSum (.mk (.int c) ⟨141,142⟩)) ⟨128,142⟩

theorem GuardSites.original_placed (g : GuardSites) (c : Int)
    (loc : Syntax.Located ⟨153,185⟩ (g.condition q b)) :
    (ActionSites.original g).Placed c q b :=
  ⟨(show Syntax.Located ⟨89,142⟩ (adjusted c) from
    ⟨5,⟨128,142⟩,by rfl,by unfold Syntax.Inside; decide⟩),Nat.le_refl _,Nat.le_refl _,loc,
    by change 195 < 197; decide,by change 197 ≤ 198; decide,by change 208 < 230; decide⟩

theorem Returns.Within.branches {region z : Span} {r : Returns} {p : ActionSites} {c : Int}
    (a : r.Within p region z c q b) : Visits (r.arms p q b) (r.writes p) := by
  have last : Visits [r.last.read p.last r.sibling] (r.last.localWrites p.last r.sibling) := by
    refine cons (u := r.last.localWrites p.last r.sibling) _ ?_ (w := ⟨[],[]⟩) ?_
    · intro s h id st slots live
      rw [stepBranchAt]
      exact a.last.read_step (99968+20) (live "x" (.head _)) slots
    · constructor
      intro s h id st _ _
      rfl
  refine cons (u := ⟨r.first.types p.first r.literal,[]⟩) _ ?_
    (cons (u := p.test.marks.thenWrite (r.middle.localWrites p.restored r.restored)) _ ?_ last)
  · intro s h id st slots _
    rw [stepBranchAt]
    exact a.first.literal_step (99968+21) slots
  · intro s h id st slots live
    rw [stepBranchAt]
    exact checked_record (d := 99968) a.middle (p.test.block_test q b) a.condition
      (by simp [GuardSites.marks]) (by decide) slots live

theorem Returns.Enclosed.branches {z : Span} {r : Returns} {p : ActionSites} {c : Int}
    (a : r.Enclosed p z c q b) : Visits (r.arms p q b) (r.writes p) :=
  a.in_standard.branches

theorem Returns.Placed.branches {r : Returns} {p : ActionSites} {c : Int}
    (a : r.Placed p c q b) : Visits (r.arms p q b) (r.writes p) :=
  a.enclosed.branches

theorem ActionSites.Placed.branches {p : ActionSites} {c : Int} (a : p.Placed c q b) :
    Visits (p.arms q b) p.writes :=
  (Returns.fixed a).branches

theorem GuardSites.branches (p : GuardSites) (q b : Int)
    (loc : Syntax.Located ⟨153,185⟩ (p.condition q b)) : Visits (p.arms q b) p.writes :=
  (p.original_placed 1 loc).branches

theorem branches (q b : Int) : Visits (pureArms q b) pureWrites :=
  GuardSites.standard.branches q b (GuardSites.standard_loc q b)

private theorem Visits.choice (z : Span) {es w} (all : Visits es w)
    (a : Recording.Slots s h id st w.types) (live : Nested.Available ["x"] [] st) :
    (stepAt (99968+31) (anyAt z es) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) := by
  have run := all.run a.pushScope live.enter
  rw [Recording.write_scope] at run
  have empty : (bindersAt (99968+30) [] false).run (inScope [] st) =
      .ok (([],[]),inScope [] st) := by
    rw [bindersAt]
    simp only [List.forIn_nil,StateT.run_pure,pure_bind]
    rfl
  rw [stepAt]
  simp only [anyAt,Expr.k]
  rw [arm_scope]
  unfold ChoiceList.visitAt at run
  unfold inScope at run empty
  simp only [StateT.run_bind] at run
  simp only [StateT.run_bind,empty,Recording.ok_bind]
  rw [run]
  rfl

def adjustedModel (c q b : Int) (req : InputFile := .demo) :=
  graphAt req [bindAt (adjusted c)] (choiceOf (pureArms q b))

namespace Returns
variable {region z : Span} {r : Returns} {p : ActionSites} {c : Int}

/-- The flattened chain records the total and both operands. The
intermediate sum still needs dispatch during translation. -/
private theorem Within.init_run (a : r.Within p region z c q b) (self : h.2.selfParam.isSome = true)
    (fields : s.fields = [("n",.int)]) : Mixed.IntegerRun s h (p.init c) p.totals [] 4 := by
  have first : Mixed.ArithFlat s h p.part p.flat.tail [] 3 :=
    Recording.field_add_flat p.base p.projection p.inner (Witness.ident "n" p.field)
      self fields a.start.binary.1.binary.1.projection.2 (Mixed.number 1 p.one)
  intro t i d want slots fuel context
  exact Mixed.longer p.total (.inl rfl) rfl
    (Mixed.more_flat (op := .add) p.total (.inl rfl) rfl first (Mixed.number c p.offset))
    slots fuel context

/-- Compose a checked initializer and the same lexical choice even when
the initializer visits additional sites, as for a unary negative. -/
theorem bind_choice (u : Span) {es w e ps lf} (seen : Visits es w)
    (shape : ArithOperand e ps lf [] 4) (run : Mixed.IntegerRun s h e ps [] 4)
    (a : Recording.Slots s h id st (w.types ++ ps)) :
    (stepBlockAt (99968+32) (.mk [bindSite p.binder p.stmt e] (anyAt z es) u) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (w.types ++ ps) w.names) := by
  obtain ⟨before,after⟩ := a.split
  have first : (stepStmtAt (99968+31) (bindSite p.binder p.stmt e)).run (inScope [] st) =
      .ok ((),inScope [("x",.int,.none)] (Mixed.save id (headerKey h) st ps)) :=
    Recording.bind_int (Witness.ident "x" p.binder) ⟨p.binder,p.binder+1⟩
      ⟨p.binder,p.binder+1⟩ p.stmt [] (99968+27) shape run before (by decide)
  have last := seen.choice z (after.withFrame [("x",.int,.none)]) (by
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

/-- stepBlock reads the same statements and choice at every supplied
extent. The traversal still uses the header of that exact block. -/
theorem Within.traverse_decl {m : BlockAt.MethodSites} (u : Span) (order : r.Within p m.extent z c q b) :
    BlockAt.MethodSites.Traversal m u [p.binding c] (anyAt z (r.arms p q b))
      ((r.writes p).types ++ p.totals) (r.writes p).names := by
  obtain ⟨positions,paths⟩ := order.ranges
  refine ⟨positions,paths,?_⟩
  intro s id st a
  exact bind_choice (p := p) u order.branches (p.shape c) (order.init_run rfl a.fields) a

theorem Enclosed.traverse_body (u : Span) (order : r.Enclosed p z c q b) :
    BlockAt.MethodSites.Traversal .standard u [p.binding c] (anyAt z (r.arms p q b))
      ((r.writes p).types ++ p.totals) (r.writes p).names :=
  order.in_standard.traverse_decl (m := .standard) u

theorem Enclosed.traversal (order : r.Enclosed p z c q b) :
    BlockAt.MethodSites.Traversal .standard ⟨112,233⟩ [p.binding c] (anyAt z (r.arms p q b))
      ((r.writes p).types ++ p.totals) (r.writes p).names :=
  order.traverse_body ⟨112,233⟩

theorem Placed.traversal (order : r.Placed p c q b) :
    BlockAt.MethodSites.Traversal .standard ⟨112,233⟩ [p.binding c] (choiceOf (r.arms p q b))
      ((r.writes p).types ++ p.totals) (r.writes p).names :=
  order.enclosed.traversal

end Returns

namespace ActionSites
variable {p : ActionSites} {c : Int}

theorem Placed.traversal (order : p.Placed c q b) :
    BlockAt.MethodSites.Traversal .standard ⟨112,233⟩ [p.binding c] (choiceOf (p.arms q b))
      (p.writes.types ++ p.totals) p.writes.names :=
  (Returns.fixed order).traversal

end ActionSites

namespace GuardSites

def model (p : GuardSites) (c q b : Int) (req : InputFile := .demo) :=
  graphAt req [bindAt (adjusted c)] (choiceOf (p.arms q b))

/-- Statement order places the entire test before the restored return. -/
theorem location {req : InputFile} {p : GuardSites} {src c} (v : Valid (p.model c q b req) req.key src) :
    Syntax.Located ⟨153,185⟩ (p.condition q b) :=
  (ActionSites.placed (req := req) (p := .original p) (c := c) (q := q) (b := b) v).condition

variable (p : GuardSites)

theorem ranges (loc : Syntax.Located ⟨153,185⟩ (p.condition q b)) :
    Fits ⟨89,233⟩ ⟨p.writes.types ++ sumWrites,p.writes.names⟩ :=
  (p.original_placed 1 loc).ranges

theorem traversal (c q b : Int) (loc : Syntax.Located ⟨153,185⟩ (p.condition q b)) :
    BlockAt.MethodSites.Traversal .standard ⟨112,233⟩ [bindAt (adjusted c)] (choiceOf (p.arms q b))
      (p.writes.types ++ sumWrites) p.writes.names :=
  (p.original_placed c loc).traversal

end GuardSites

theorem adjusted_traversal (c q b : Int) :
    BlockAt.MethodSites.Traversal .standard ⟨112,233⟩ [bindAt (adjusted c)] (choiceOf (pureArms q b))
      (pureWrites.types ++ sumWrites) pureWrites.names :=
  GuardSites.standard.traversal c q b (GuardSites.standard_loc q b)

theorem traversal (q b : Int) :
    BlockAt.MethodSites.Traversal .standard ⟨112,233⟩ [lexicalLet] (choiceOf (pureArms q b))
      (pureWrites.types ++ sumWrites) pureWrites.names :=
  adjusted_traversal 1 q b

/-- The scoped operand now supplies the missing form of the actual
checker traversal, including reads on both sides of the shadow. -/
theorem pure_trace (q b : Int) :
    Trace [lexicalLet] (choiceOf (pureArms q b)) (pureWrites.types ++ sumWrites) pureWrites.names := by
  have walk := traversal q b
  refine ⟨walk.positions,walk.paths,walk.run,?_⟩
  intro id st hits dispatch names
  obtain ⟨arms,first⟩ := List.forall_mem_append.mp hits
  obtain ⟨_,init⟩ := sum_form 12 988 (id := id) (first (⟨128,132⟩,.state)
    (by simp [sumWrites,flatWrites])) dispatch
  refine .bind (Witness.ident "x" 122) _ _ _ rfl (by decide)
    (by change "step.x" ≠ "self"; decide) init (.any _ _ ?_)
  have localHits : Mixed.Names (localCx st) pureWrites.names := names
  have shadow : Mixed.Names ((localCx st).bind "x") pureWrites.names := names
  have records : Mixed.Reads id (localCx st) pureWrites.types := arms
  intro e mem
  simp only [pureArms,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · refine .ret _ _ rfl (records (⟨143,153⟩,.state)
      (by simp [pureWrites,Writes.thenWrite,returned])) (.lit 1 ?_)
    exact dispatch _ (by unfold Syntax.Inside; decide)
  · refine .block _ _ (.require _ (.lt _
      (.bindInt rfl (by decide) rfl rfl
        (.op _ true (.read (Witness.ident "x" 156)
          (localHits _ (.tail _ (.tail _ (.tail _ (.head _))))) rfl rfl)
          (.lit q ?_) ?_ ?_)
        (.group _ _ (.read (Witness.ident "x" 179)
          (shadow _ (.tail _ (.tail _ (.head _)))) rfl rfl)))
      (.lit b ?_) ?_ ?_)
      (.ret _ _ rfl (records _ (.tail _ (.tail _ (.head _))))
        (.read (Witness.ident "x" 192) (localHits _ (.tail _ (.head _))) rfl rfl)))
    all_goals
      exact dispatch _ (by simp only [Syntax.Inside,ChoiceList.blockAt,_root_.Surface.Expr.sp]; decide)
  · exact .ret _ _ rfl (records _ (.head _))
      (.read (Witness.ident "x" 205) (localHits _ (.head _)) rfl rfl)

/-- The comparison reads the inner 1. Its return reads the outer 2.
The older syntax scanner still rejects this independently valid graph. -/
theorem block_boundary :
    let es := pureArms (-1) 2
    ∃ src, Valid (model es) "demo" src ∧
      successors src (row "n" 0) = ([row "n" 1,row "n" 2,row "n" 2],false) ∧
      Trace [lexicalLet] (choiceOf es) (pureWrites.types ++ sumWrites) pureWrites.names ∧
      ∀ legacy, choiceTrace legacy [("x",.int),("self",.state)] 15 es = none := by
  intro es
  have start : observed (model es) 0 ([row "n" 1,row "n" 2,row "n" 2],false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,out⟩ := start
  exact ⟨src,v,out,pure_trace _ _,outside_trace _ _⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
