import Pipeline.Surface.Tr.Preservation.GuardProgram

/-! # Experimental #249, receiver arithmetic in action conditions

Mixed.Input expects a function. For an action with a self parameter,
derive the projection directly from the actual state slot. Reuse the
integer checker rules for both inference orders and flattened chains.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.Receiver
open _root_.Surface _root_.Surface.Check Ordered
open Mixed (IntegerRun ArithFlat Reads)

variable {s : Schema} {h : Header} {l r e : SExpr} {ls rs ps lf rf : TypeWrites}
  {a b n : Nat} {op : _root_.Surface.BinaryOp}

theorem read_field (base sp : Span) (x : Ident) (key : x.text = "n")
    (self : h.2.selfParam.isSome = true) (fields : s.fields = [("n",.int)]) :
    IntegerRun s h (.mk (.field (.mk .selfValue base) x) sp)
      [(sp,.number),(base,.state)] [] 2 := by
  intro st id d want slots fuel context
  obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
  have sub := state_value_ok d (slots.1.self self) (slots.1.fresh _ (.tail _ (.head _)))
  let t := saveType st (headerKey h) base (.def_ id)
  have slot : t.types[id]? = some ⟨s.state,.struct [⟨x.text,.int⟩]⟩ := by
    rw [key]
    unfold t saveType
    split <;> exact slots.1.scalar.slot fields
  have concrete : t.plainFields = {} := by
    unfold t saveType
    split <;> exact slots.1.scalar.concrete
  obtain ⟨lt,hit⟩ := Array.getElem?_eq_some_iff.mp slot
  unfold t at lt hit concrete
  refine ⟨none,none,fresh_int_step (d := d+4) (e := .mk (.field (.mk .selfValue base) x) sp)
    slots.cons.1 (by simp [Expr.k]) context ?_⟩
  rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
  simp only [Expr.k,StateT.run_bind,sub,Recording.ok_bind,structFields,defOf,StateT.run_get,
    StateT.run_pure,pure_bind,
    getElem!_pos (saveType st (headerKey h) base (.def_ id)).types id lt,hit,List.find?_cons,
    beq_self_eq_true,concrete,Std.HashMap.getD_empty]
  rfl

/-- Translation needs the receiver hits even in a flattened left
operand whose own root was never written. -/
def Render (e : SExpr) (ps : TypeWrites) (n : Nat) : Prop :=
  ∀ {id st d k}, n ≤ d → 3*d ≤ k → Syntax.Located ⟨89,233⟩ e →
    Reads id (Capture.stepCx st) ps → Dispatch st →
    ∃ t, Number id (Capture.stepCx st) "n" Γ d k e t

structure Operand (e : SExpr) (ps flat : TypeWrites) (n : Nat) : Prop where
  tree : ArithOperand e ps flat [] n
  run : ∀ {s h}, h.2.selfParam.isSome = true → s.fields = [("n",.int)] → n ≤ 16 →
    IntegerRun s h e ps [] n ∧ ArithFlat s h e flat [] n
  direct : Render e ps n
  chain : ∀ op, leftChain op e = true → Render e flat n

private theorem pair_names (l r : SExpr) : orderedPair l r ([] : LocalWrites) [] = [] := by
  simp [orderedPair]

private theorem pair_reads {id cx} (hits : Reads id cx (orderedPair l r ls rs)) :
    Reads id cx ls ∧ Reads id cx rs := by
  unfold orderedPair at hits
  split at hits
  · exact List.forall_mem_append.mp hits
  · exact (List.forall_mem_append.mp hits).symm

private theorem render_sum {marks : TypeWrites} (sp : Span) (arith : op = .add ∨ op = .sub)
    (left : Render l ls a) (right : Render r rs b)
    (split : ∀ {id cx}, Reads id cx marks → Reads id cx ls ∧ Reads id cx rs) :
    Render (.mk (.binary op l r) sp) marks (max a b + 1) := by
  intro id st d k small fuel loc hits dispatch
  obtain ⟨d,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  cases l; cases r
  obtain ⟨ll,lr,_⟩ := loc.binary
  obtain ⟨hl,hr⟩ := split hits
  obtain ⟨_,u⟩ := left (d := d) (k := k) (by omega) (by omega) ll hl dispatch
  obtain ⟨_,v⟩ := right (d := d) (k := k) (by omega) (by omega) lr hr dispatch
  rcases arith with rfl | rfl
  · exact ⟨_,.op sp true u v (dispatch _ ll.span) (dispatch _ lr.span)⟩
  · exact ⟨_,.op sp false u v (dispatch _ ll.span) (dispatch _ lr.span)⟩

theorem Operand.binary (sp : Span) (arith : op = .add ∨ op = .sub)
    (left : Operand l ls lf a) (right : Operand r rs rf b) :
    ∃ ps flat n, Operand (.mk (.binary op l r) sp) ps flat n := by
  cases same : leftChain op l with
  | false =>
    have tree := ArithOperand.pair sp arith same left.tree right.tree
    rw [pair_names] at tree
    refine ⟨_,_,_,tree,?_,render_sum sp arith left.direct right.direct ?_,?_⟩
    · intro s h self fields small
      have il : IntegerRun s h _ _ _ _ := (left.run self fields (by omega)).1
      have ir : IntegerRun s h _ _ _ _ := (right.run self fields (by omega)).1
      have full : IntegerRun s h _ _ _ _ := Mixed.arithmetic sp arith same
        (Mixed.group_info (.plain left.tree) (by omega)) (Mixed.group_info (.plain right.tree) (by omega)) il ir
      have flat : ArithFlat s h _ _ _ _ := Mixed.first_flat sp arith same left.tree right.tree il ir
      rw [pair_names] at full flat
      exact ⟨full,flat⟩
    · exact fun hits => pair_reads (List.forall_mem_cons.mp hits).2
    · intro _ _
      apply render_sum sp arith left.direct right.direct
      intro id cx hits
      unfold firstMarks at hits
      split at hits
      · exact (List.forall_mem_append.mp hits).symm
      · exact pair_reads hits
  | true =>
    have flat : Render _ _ _ := render_sum (l := l) (r := r) (marks := rs ++ lf) sp arith
      (left.chain op same) right.direct (fun hits => (List.forall_mem_append.mp hits).symm)
    refine ⟨_,_,_,.more sp arith same left.tree right.tree,?_,?_,fun _ _ => flat⟩
    · intro s h self fields small
      have run : ArithFlat s h _ _ _ _ := Mixed.more_flat sp arith same (left.run self fields (by omega)).2
        (right.run self fields (by omega)).1
      exact ⟨Mixed.longer sp arith same run,run⟩
    · exact fun depth fuel loc hits => flat depth fuel loc (List.forall_mem_cons.mp hits).2

/-- The existing syntax scan suffices before the first binding. Its
integer label may be an overflow, and is never used for type inference. -/
theorem operand {input i} (scan : computeAt "n" input [] e = some i) :
    ∃ ps flat n, Operand e ps flat n := by
  induction e using computeAt.induct "n" input [] generalizing i with
  | case1 v sp =>
    refine ⟨_,_,_,.lit v sp,fun _ _ _ => ⟨Mixed.number v sp,fun _ same => by contradiction⟩,
      ?_,fun _ same => by contradiction⟩
    intro id st d k depth fuel loc _ disp
    cases d <;> cases k <;> try omega
    exact ⟨_,.lit v (disp _ loc.span)⟩
  | case2 l r sp il ir | case3 l r sp il ir =>
    simp [computeAt,Option.bind_eq_some_iff] at scan
    obtain ⟨_,left,_,right,_⟩ := scan
    obtain ⟨_,_,_,u⟩ := il left
    obtain ⟨_,_,_,v⟩ := ir right
    exact Operand.binary sp (by simp) u v
  | case4 op l r sp ha hs _ _ =>
    cases op <;> first | contradiction | simp [computeAt] at scan
  | case6 base x sp key =>
    refine ⟨_,_,_,.field .receiver base x sp,
      fun self fields _ => ⟨read_field base sp x key self fields,fun _ same => by contradiction⟩,
      ?_,fun _ same => by contradiction⟩
    intro id st d k depth fuel _ hits _
    obtain ⟨d,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
    exact ⟨_,.field x key rfl (hits _ (.tail _ (.head _)))⟩
  | case5 | case7 | case8 => simp_all [computeAt]

/-- The action header is supplied by the enclosing checker traversal.
The source depth and translation budget are supplied independently. -/
structure Condition (e : SExpr) (ps : TypeWrites) (n : Nat) : Prop where
  tree : ArithFormula e ps ps [] n
  run : ∀ {s h id st d}, Recording.Slots s h id st ps → h.2.selfParam.isSome = true →
    n ≤ 16 → 6*n ≤ d →
    (exprAt (d+9) e (some .bool)).run st =
      .ok ({ty := .bool},Mixed.save id (headerKey h) st ps)
  form : ∀ {id st d k}, n ≤ d → 3*d ≤ k → Syntax.Located ⟨89,233⟩ e →
    Reads id (Capture.stepCx st) ps → Dispatch st →
    ∃ t, Guard id (Capture.stepCx st) "n" Γ d k e t

theorem condition {input g} (scan : testAt "n" input [] e = some g) :
    ∃ ps n, Condition e ps n := by
  unfold testAt at scan
  split at scan
  · rename_i b sp
    refine ⟨_,_,.lit b sp,?_,?_⟩
    · intro s h id st d slots _ _ _
      refine (fresh_bool_step (d := d+6) (e := .mk (.bool b) sp) slots.ready.cons.1
        (by simp [Expr.k]) (.inr rfl) ?_).1
      rw [exprBodyAt] <;> first | rfl | simp
    · intro id st d k depth fuel _ _ _
      cases d <;> cases k <;> try omega
      exact ⟨_,.lit sp b⟩
  · rename_i l r sp
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at scan
    obtain ⟨_,hl,_,hr,_⟩ := scan
    obtain ⟨ls,_,a,left⟩ := operand hl
    obtain ⟨rs,_,b,right⟩ := operand hr
    have tree := ArithFormula.test sp (.inl rfl) left.tree right.tree
    rw [pair_names] at tree
    refine ⟨_,_,tree,?_,?_⟩
    · intro s h id st d slots self small fuel
      have il : IntegerRun s h _ _ _ _ := (left.run self slots.fields (by omega)).1
      have ir : IntegerRun s h _ _ _ _ := (right.run self slots.fields (by omega)).1
      have traversal : Mixed.Scoped s h id st (orderedPair l r ls rs) (orderedPair l r [] []) := by
        rw [pair_names]; exact ⟨slots.ready.cons.2,by simp⟩
      have run := Mixed.arith_test_body (d := d) (want := some .bool) sp (.inl rfl) left.tree right.tree
        il ir traversal (by omega)
      rw [pair_names] at run
      exact (fresh_bool_step (d := d+6) (e := .mk (.binary .lt l r) sp) slots.ready.cons.1
        (by simp [Expr.k]) (.inr rfl) run).1
    · intro id st d k depth fuel loc hits disp
      obtain ⟨d,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
      obtain ⟨k,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
      cases l; cases r
      obtain ⟨ll,lr,_⟩ := loc.binary
      obtain ⟨lhs,rhs⟩ := pair_reads (List.forall_mem_cons.mp hits).2
      obtain ⟨_,u⟩ := left.direct (d := d) (k := k) (by omega) (by omega) ll lhs disp
      obtain ⟨_,v⟩ := right.direct (d := d) (k := k) (by omega) (by omega) lr rhs disp
      exact ⟨_,.lt sp u v (disp _ ll.span) (disp _ lr.span)⟩
  · contradiction

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.Receiver
