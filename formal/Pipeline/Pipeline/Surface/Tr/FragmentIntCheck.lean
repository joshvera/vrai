import Pipeline.Surface.Tr.FragmentArithScan

/-! # Experimental F0019 / #248, integer pairs in either inference order -/

namespace Pipeline.Surface.Tr.Fragment.Mixed
open _root_.Surface _root_.Surface.Check

variable {s : Schema} {h : Header} {id : Nat} {st : St}
  {e l r : _root_.Surface.Expr} {ps ls rs lf rf : TypeWrites} {xs ys : LocalWrites}
  {a b n d : Nat}

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

/-- The same metadata and whole state at both checker entry points. -/
def IntegerRun (s : Schema) (h : Header) (e : _root_.Surface.Expr)
    (ps : TypeWrites) (xs : LocalWrites) (n : Nat) : Prop :=
  ∀ {st id d want}, Scoped s h id st ps xs → 6 * n ≤ d →
    (want = none ∨ want = some Check.Ty.int) → ∃ lit negLit,
      (exprAt (d+3) e want).run st =
        .ok ({ty := .int, lit, negLit},write id (headerKey h) st ps xs) ∧
      (exprInnerAt (d+2) e want).run st =
        .ok ({ty := .int, lit, negLit},write id (headerKey h) st ps xs)

theorem checked {a b c d : Option Int} {sp : Span} :
    (pairCheckedV {ty := .int,lit := a,negLit := b} {ty := .int,lit := c,negLit := d} sp).run st =
      .ok (({ty := .int,lit := a,negLit := b},{ty := .int,lit := c,negLit := d}),st) := by
  have sib : siblingTy .int = .int := by rw [siblingTy.eq_def]
  have no : needsCoerce .int .int = false := by rw [needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]
  simp only [pairCheckedV, sib, expectTy, compatible_self, no, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The context probe descends through empty blocks. Literal deferral
only examines the outermost syntax, even for a block returning a literal. -/
theorem grouped_context_free (tree : GroupedOperand e ps lf xs n) {fuel : Nat}
    (depth : n ≤ fuel) (st : St) :
    (needsContextAt fuel e).run st = .ok (false,st) := by
  induction tree generalizing fuel with
  | plain a => cases a <;> cases fuel <;> first | contradiction | rfl
  | group _ _ _ ih =>
    cases fuel with
    | zero => contradiction
    | succ d => exact ih (Nat.le_of_succ_le_succ depth)
  | _ => cases fuel <;> first | contradiction | rfl

structure OperandInfo (e : _root_.Surface.Expr) (xs : LocalWrites) : Prop where
  free : ∀ st, (needsContextAt checkDepth e).run st = .ok (false,st)
  literal : untypedLiteral e = literalForm e
  paths : literalForm e = true → xs = []

private theorem plain_info (tree : ArithOperand e ps lf xs n) : OperandInfo e xs := by
  cases tree <;> exact ⟨fun _ => rfl,rfl,fun h => by first | contradiction | rfl⟩

theorem group_info (tree : GroupedOperand e ps lf xs n) (small : n ≤ 16) :
    OperandInfo e xs := by
  cases tree with
  | plain a => exact plain_info a
  | group _ _ child =>
    exact ⟨grouped_context_free (.group _ _ child) (by unfold checkDepth; omega), rfl, fun h => by contradiction⟩
  | _ => exact ⟨fun _ => rfl,rfl,fun h => by contradiction⟩

/-- In the deferred-literal case both visits infer. Otherwise pairRhsAt
checks the second operand with the first operand’s sibling type. The
result pair is always in source order. -/
private theorem pair_of_info (left : OperandInfo l xs) (right : OperandInfo r ys)
    (il : IntegerRun s h l ls xs a) (ir : IntegerRun s h r rs ys b)
    (slots : Scoped s h id st (orderedPair l r ls rs) (orderedPair l r xs ys))
    (fuel : 6 * max a b ≤ d) :
    ∃ u v w z, (pairAt (d+4) l r).run st =
      .ok (({ty := .int,lit := u,negLit := v},{ty := .int,lit := w,negLit := z}),
        write id (headerKey h) st (orderedPair l r ls rs) (orderedPair l r xs ys)) := by
  rw [pairAt]
  simp only [Check.needsContext,right.free,StateT.run_bind,ok_bind,left.literal,
    right.literal,Bool.not_false,Bool.and_true]
  unfold orderedPair at slots ⊢
  by_cases flip : (literalForm l && !literalForm r) = true
  · simp only [flip,↓reduceIte] at slots ⊢
    obtain ⟨sr,sl⟩ := slots.append
    obtain ⟨w,z,first,_⟩ := ir (d := d) sr (by omega) (.inl rfl)
    obtain ⟨u,v,second,_⟩ := il (d := d) sl (by omega) (.inl rfl)
    refine ⟨u,v,w,z,?_⟩
    simp only [StateT.run_bind,first,ok_bind,isBv,Bool.false_eq_true,↓reduceIte,
      second,checked,write_append]
  · simp only [flip,Bool.false_eq_true,↓reduceIte,StateT.run_bind,
      left.free,right.free,ok_bind,Bool.false_and] at slots ⊢
    obtain ⟨sl,sr⟩ := slots.append
    obtain ⟨u,v,first,_⟩ := il (d := d) sl (by omega) (.inl rfl)
    obtain ⟨w,z,_,second⟩ := ir (d := d) sr (by omega) (.inr rfl)
    refine ⟨u,v,w,z,?_⟩
    rw [first,ok_bind,pairRhsAt]
    have sib : siblingTy .int = .int := by rw [siblingTy.eq_def]
    simp only [sib,StateT.run_bind,second,ok_bind,checked,write_append]

theorem operand_pair (left : ArithOperand l ls lf xs a) (right : ArithOperand r rs rf ys b)
    (il : IntegerRun s h l ls xs a) (ir : IntegerRun s h r rs ys b)
    (slots : Scoped s h id st (orderedPair l r ls rs) (orderedPair l r xs ys))
    (fuel : 6 * max a b ≤ d) :
    ∃ u v w z, (pairAt (d+4) l r).run st =
      .ok (({ty := .int,lit := u,negLit := v},{ty := .int,lit := w,negLit := z}),
        write id (headerKey h) st (orderedPair l r ls rs) (orderedPair l r xs ys)) := by
  exact pair_of_info (plain_info left) (plain_info right) il ir slots fuel

theorem int_pair (left : IntOperand l ls xs a) (right : IntOperand r rs ys b)
    (il : IntegerRun s h l ls xs a) (ir : IntegerRun s h r rs ys b)
    (slots : Scoped s h id st (orderedPair l r ls rs) (orderedPair l r xs ys))
    (fuel : 6 * max a b ≤ d) :
    ∃ u v w z, (pairAt (d+4) l r).run st =
      .ok (({ty := .int,lit := u,negLit := v},{ty := .int,lit := w,negLit := z}),
        write id (headerKey h) st (orderedPair l r ls rs) (orderedPair l r xs ys)) := by
  obtain ⟨_,u⟩ := left.arith
  obtain ⟨_,v⟩ := right.arith
  exact operand_pair u v il ir slots fuel

private theorem int_step {k sp want lit negLit}
    (fr : FreshType (write id (headerKey h) st ps xs) (headerKey h) sp)
    (plain : ∀ x, k ≠ .set [x]) (context : want = none ∨ want = some Check.Ty.int)
    (body : (exprBodyAt (d+1) (.mk k sp) want).run st =
      .ok ({ty := .int,lit,negLit},write id (headerKey h) st ps xs)) :
    (exprAt (d+3) (.mk k sp) want).run st =
      .ok ({ty := .int,lit,negLit},write id (headerKey h) st ((sp,.number)::ps) xs) ∧
    (exprInnerAt (d+2) (.mk k sp) want).run st =
      .ok ({ty := .int,lit,negLit},write id (headerKey h) st ((sp,.number)::ps) xs) :=
  fresh_int_step fr plain context body

theorem number (v : Int) (sp : Span) :
    IntegerRun s h (.mk (.int v) sp) [(sp,.number)] [] 1 := by
  intro st id d want slots fuel context
  refine ⟨some v,none,int_step slots.cons.1 (by simp) context ?_⟩
  rcases context with rfl | rfl <;> rw [exprBodyAt] <;> try simp
  all_goals rfl

theorem negative (v : Int) (p sp : Span) :
    IntegerRun s h (.mk (.unary .neg (.mk (.int v) p)) sp) [(sp,.number),(p,.number)] [] 1 := by
  intro st id d want slots fuel context
  obtain ⟨d,rfl⟩ : ∃ j, d = j+3 := ⟨d-3,by omega⟩
  refine ⟨none,if v > 0 then some (-v) else none,int_step slots.cons.1 (by simp) context ?_⟩
  have sub : (exprAt (d+3) (.mk (.int v) p) none).run st =
      .ok ({ty := .int,lit := some v},saveType st (headerKey h) p .int) := by
    refine (fresh_int_step slots.cons.2.cons.1 (by simp [Expr.k]) (.inl rfl) ?_).1
    rw [exprBodyAt] <;> try simp
    rfl
  rcases context with rfl | rfl <;> rw [exprBodyAt] <;> try solve | simp
  all_goals
    simp only [Expr.k,show (_root_.Surface.UnaryOp.neg == .neg) = true from rfl,
      ↓reduceIte,bvWant,StateT.run_bind,
      pure_bind,sub,ok_bind,isBv,Bool.false_eq_true,expectTy,compatible_self]
    rfl

theorem field {outer base field sp} {ref : FieldCopy.Base}
    (input : Input s h (.mk (.field (.mk ref.kind base) field) sp))
    (loc : Syntax.Located outer (.mk (.field (.mk ref.kind base) field) sp)) :
    IntegerRun s h (.mk (.field (.mk ref.kind base) field) sp)
      [(sp,.number),(base,.state)] ref.paths 2 := by
  intro st id d want slots fuel context
  obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
  obtain ⟨valid,table⟩ := input.field loc slots.1.scalar
  let t := locals (headerKey h) st ref.paths
  have leaf : StateLeaf st id (headerKey h) ref.kind t := by
    cases ref with
    | receiver => exact slots.1.self valid
    | named use path =>
      obtain ⟨absent,x,ty,pos,one,same⟩ := valid
      exact .param use path (slots.2 _ (.head _) absent x ty pos one same)
  have sub := state_value_ok d leaf (slots.1.fresh _ (.tail _ (.head _)))
  have data : t.types = st.types := by
    cases ref with
    | receiver => rfl
    | named =>
      change (saveLocal st _ _ _).types = _
      unfold saveLocal
      split <;> rfl
  have slot : (saveType t (headerKey h) base (.def_ id)).types[id]? =
      some ⟨s.state,.struct [⟨field.text,.int⟩]⟩ := by
    unfold saveType
    split <;> exact data.symm ▸ table
  have concrete : (saveType t (headerKey h) base (.def_ id)).plainFields = {} := by
    have before : t.plainFields = {} := by
      cases ref with
      | receiver => exact slots.1.scalar.concrete
      | named =>
        change (saveLocal st _ _ _).plainFields = _
        unfold saveLocal
        split <;> exact slots.1.scalar.concrete
    unfold saveType
    split <;> exact before
  obtain ⟨lt,atId⟩ := Array.getElem?_eq_some_iff.mp slot
  refine ⟨none,none,int_step slots.cons.1 (by simp) context ?_⟩
  rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
  simp only [Expr.k,StateT.run_bind,sub,ok_bind,structFields,defOf,StateT.run_get,
    StateT.run_pure,pure_bind,getElem!_pos (saveType t (headerKey h) base (.def_ id)).types id lt,
    atId,List.find?_cons,beq_self_eq_true,concrete,Std.HashMap.getD_empty]
  rfl

theorem arithmetic {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
    (left : OperandInfo l xs) (right : OperandInfo r ys)
    (il : IntegerRun s h l ls xs a) (ir : IntegerRun s h r rs ys b) :
    IntegerRun s h (.mk (.binary op l r) sp) ((sp,.number) :: orderedPair l r ls rs)
      (orderedPair l r xs ys) (max a b + 1) := by
  intro st id d want slots fuel context
  obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
  obtain ⟨_,_,_,_,pair⟩ := pair_of_info (d := d) left right il ir slots.cons.2 (by omega)
  refine ⟨none,none,int_step slots.cons.1 (by simp) context ?_⟩
  rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
  simp only [Expr.k]
  have different : (match l.k with | .binary k _ _ => k == op | _ => false) = false := by
    cases l with | mk k _ => cases k <;> exact single
  rcases arith with rfl | rfl <;> rw [binaryAt.eq_def] <;> dsimp only
  all_goals
    rw [ite_eq_right]
    case hnc => exact fun eq => Bool.noConfusion (different.symm.trans eq)
    rw [defaultBinaryAt.eq_def]
    rcases context with rfl | rfl <;>
      simp only [Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,isSetOrSeq,
        Bool.and_false,Bool.false_eq_true,↓reduceIte,StateT.run_bind,pair,ok_bind] <;>
      rw [binaryValuesAt] <;> rfl

/-- A prefix consumes just its own leaves and returns the Int accumulator
to the same continuation. No intermediate binary span is recorded. -/
def ArithFlat (s : Schema) (h : Header) (e : _root_.Surface.Expr)
    (ps : TypeWrites) (xs : LocalWrites) (n : Nat) : Prop :=
  ∀ {op : _root_.Surface.BinaryOp}, (op = .add ∨ op = .sub) → leftChain op e = true →
    ∀ {st id d}, Scoped s h id st ps xs → 6 * n ≤ d+6 → ∀ tail,
      (arithScan op d (chain.go op e tail)).run st =
        (arithRest op d tail).run (write id (headerKey h) st ps xs)

private theorem locals_order (left : OperandInfo l xs) (r : _root_.Surface.Expr)
    (ys : LocalWrites) : orderedPair l r xs ys = ys ++ xs := by
  unfold orderedPair
  split
  · rename_i flip
    have lit := (Bool.and_eq_true_iff.mp flip).1
    simp [left.paths lit]
  · rfl

theorem same_op {op k : _root_.Surface.BinaryOp}
    (one : op = .add ∨ op = .sub) (two : k = .add ∨ k = .sub) (same : (k == op) = true) :
    op = k := by
  rcases one with rfl | rfl <;> rcases two with rfl | rfl <;> first | rfl | contradiction

theorem push_operand {op : _root_.Surface.BinaryOp} (arith : op = .add ∨ op = .sub)
    (sp : Span) (tail : BoolFormula.Operands) :
    chain.go op (.mk (.binary op l r) sp) tail = chain.go op l ((r,sp)::tail) := by
  rcases arith with rfl | rfl <;> rw [chain.go.eq_def] <;> rfl

theorem flat_of_info {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
    (left : OperandInfo l xs) (right : OperandInfo r ys)
    (il : IntegerRun s h l ls xs a) (ir : IntegerRun s h r rs ys b) :
    ArithFlat s h (.mk (.binary op l r) sp) (firstMarks op l r ls rs)
      (orderedPair l r xs ys) (max a b + 1) := by
  intro k choice matchOp st id d slots depth tail
  obtain rfl := same_op choice arith matchOp
  rw [push_operand arith,chain_start single]
  rcases arith with rfl | rfl
  · rw [locals_order left] at slots ⊢
    change Scoped s h id st (rs ++ ls) (ys ++ xs) at slots
    obtain ⟨sl,sr⟩ := slots.append
    obtain ⟨_,_,lhs,_⟩ := il (d := d+2) sl (by omega) (.inl rfl)
    obtain ⟨_,_,rhs,_⟩ := ir (d := d+2) sr (by omega) (.inr rfl)
    change _ = (arithRest .add d tail).run (write id (headerKey h) st (rs ++ ls) (ys ++ xs))
    rw [write_append]
    exact sum_start tail lhs rhs
  · obtain ⟨_,_,_,_,pair⟩ := pair_of_info (d := d) left right il ir slots (by omega)
    exact diff_start tail pair

theorem first_flat {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
    (left : ArithOperand l ls lf xs a) (right : ArithOperand r rs rf ys b)
    (il : IntegerRun s h l ls xs a) (ir : IntegerRun s h r rs ys b) :
    ArithFlat s h (.mk (.binary op l r) sp) (firstMarks op l r ls rs)
      (orderedPair l r xs ys) (max a b + 1) := by
  exact flat_of_info sp arith single (plain_info left) (plain_info right) il ir

theorem more_flat {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
    (il : ArithFlat s h l lf xs a) (ir : IntegerRun s h r rs ys b) :
    ArithFlat s h (.mk (.binary op l r) sp) (rs ++ lf) (ys ++ xs) (max a b + 1) := by
  intro k choice matchOp st id d slots depth tail
  obtain rfl := same_op choice arith matchOp
  obtain ⟨sl,sr⟩ := slots.append
  rw [push_operand arith,il arith same sl (by omega),write_append]
  rcases arith with rfl | rfl
  · obtain ⟨_,_,rhs,_⟩ := ir (d := d+2) sr (by omega) (.inr rfl)
    exact sum_next tail rhs
  · obtain ⟨c,f,_,rhs⟩ := ir (d := d+1) sr (by omega) (.inr rfl)
    apply diff_next (c := c) (f := f)
    rw [pairRhsAt]
    have sib : siblingTy .int = .int := by rw [siblingTy.eq_def]
    simp only [sib,StateT.run_bind,rhs,ok_bind,checked]

theorem longer {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
    (flat : ArithFlat s h (.mk (.binary op l r) sp) ps xs (n+1)) :
    IntegerRun s h (.mk (.binary op l r) sp) ((sp,.number)::ps) xs (n+1) := by
  intro st id d want slots fuel context
  obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
  have hit : (op == op) = true := by rcases arith with rfl | rfl <;> rfl
  have run := flat (d := d) arith hit slots.cons.2 fuel []
  rw [push_operand arith] at run
  exact ⟨none,none,int_step slots.cons.1 (by simp) context (arith_body arith same context run)⟩

theorem arith_runs_both (tree : ArithOperand e ps lf xs n) :
    ∀ {outer}, Syntax.Located outer e → Input s h e →
      IntegerRun s h e ps xs n ∧ ArithFlat s h e lf xs n := by
  induction tree with
  | lit v sp => exact fun _ _ => ⟨number v sp,fun _ same => by contradiction⟩
  | negative v p sp => exact fun _ _ => ⟨negative v p sp,fun _ same => by contradiction⟩
  | field => exact fun loc input => ⟨field input loc,fun _ same => by contradiction⟩
  | @pair l r _ _ _ _ _ _ _ _ _ sp op single left right il ir =>
    intro outer loc input
    cases l; cases r
    obtain ⟨u,v⟩ := input.split_pair (operand_closed left)
    have a : IntegerRun s h _ _ _ _ := (il loc.binary.1 u).1
    have b : IntegerRun s h _ _ _ _ := (ir loc.binary.2.1 v).1
    exact ⟨arithmetic sp op single (plain_info left) (plain_info right) a b,first_flat sp op single left right a b⟩
  | @more l r _ _ _ _ _ _ _ _ _ sp op same left right il ir =>
    intro outer loc input
    cases l; cases r
    obtain ⟨u,v⟩ := input.split_pair (operand_closed left)
    have flat : ArithFlat s h _ _ _ _ := more_flat sp op same (il loc.binary.1 u).2 (ir loc.binary.2.1 v).1
    exact ⟨longer sp op same flat,flat⟩

/-- Empty blocks pass the expected type into the tail and retain its
literal metadata. Only the outer type mark is added on return. -/
theorem integer_group {outer sp} (child : IntegerRun s h e ps xs n) :
    IntegerRun s h (.mk (.block (.mk [] e outer)) sp) ((sp,.number)::ps) xs (n+1) := by
  intro st id d want slots depth context
  obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
  obtain ⟨here,rest⟩ := slots.cons
  obtain ⟨u,ready,exit⟩ := rest.block_tail (d := d+3) (e := e) (want := want) outer
  obtain ⟨lit,negLit,run,_⟩ := child (d := d) ready (by omega) context
  refine ⟨lit,negLit,int_step here (by simp) context ?_⟩
  rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
  simp only [Expr.k]
  exact exit _ run

theorem grouped_runs_both (tree : GroupedOperand e ps lf xs n) (small : n ≤ 16) :
    ∀ {outer}, Syntax.Located outer e → Input s h e →
      IntegerRun s h e ps xs n ∧ ArithFlat s h e lf xs n := by
  induction tree with
  | plain a => exact arith_runs_both a
  | group _ _ _ ih =>
    intro outer loc input
    exact ⟨integer_group (ih (by omega) loc.group input.group).1,fun _ same => by contradiction⟩
  | @pair l r _ _ _ _ _ _ _ _ _ sp op single left right il ir =>
    intro outer loc input
    cases l; cases r
    obtain ⟨u,v⟩ := input.split_pair (grouped_closed left)
    have a : IntegerRun s h _ _ _ _ := (il (by omega) loc.binary.1 u).1
    have b : IntegerRun s h _ _ _ _ := (ir (by omega) loc.binary.2.1 v).1
    have x := group_info left (by omega)
    have y := group_info right (by omega)
    exact ⟨arithmetic sp op single x y a b,flat_of_info sp op single x y a b⟩
  | @more l r _ _ _ _ _ _ _ _ _ sp op same left right il ir =>
    intro outer loc input
    cases l; cases r
    obtain ⟨u,v⟩ := input.split_pair (grouped_closed left)
    have flat : ArithFlat s h _ _ _ _ := more_flat sp op same
      (il (by omega) loc.binary.1 u).2 (ir (by omega) loc.binary.2.1 v).1
    exact ⟨longer sp op same flat,flat⟩

theorem grouped_runs (tree : GroupedOperand e ps lf xs n) (small : n ≤ 16) :
    ∀ {outer}, Syntax.Located outer e → Input s h e → IntegerRun s h e ps xs n :=
  fun loc input => (grouped_runs_both tree small loc input).1

theorem operand_runs (tree : ArithOperand e ps lf xs n) :
    ∀ {outer}, Syntax.Located outer e → Input s h e → IntegerRun s h e ps xs n :=
  fun loc input => (arith_runs_both tree loc input).1

theorem int_runs (tree : IntOperand e ps xs n) :
    ∀ {outer}, Syntax.Located outer e → Input s h e → IntegerRun s h e ps xs n := by
  obtain ⟨_,a⟩ := tree.arith
  exact operand_runs a

theorem test_of_info {op : _root_.Surface.BinaryOp} {want : Option Check.Ty}
    (sp : Span) (cmp : op = .lt ∨ op = .eq)
    (left : OperandInfo l xs) (right : OperandInfo r ys)
    (il : IntegerRun s h l ls xs a) (ir : IntegerRun s h r rs ys b)
    (slots : Scoped s h id st (orderedPair l r ls rs) (orderedPair l r xs ys))
    (fuel : 6 * max a b ≤ d) :
    (exprBodyAt (d+7) (.mk (.binary op l r) sp) want).run st =
      .ok ({ty := .bool},write id (headerKey h) st (orderedPair l r ls rs) (orderedPair l r xs ys)) := by
  obtain ⟨_,_,_,_,pair⟩ := pair_of_info left right il ir slots fuel
  rw [exprBodyAt.eq_def]
  simp only [Expr.k]
  rcases cmp with rfl | rfl <;> simp only [binaryAt.eq_def, defaultBinaryAt.eq_def]
  all_goals
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte,StateT.run_bind,pair,ok_bind]
    rw [binaryValuesAt]
    rfl

theorem arith_test_body {op : _root_.Surface.BinaryOp} {want : Option Check.Ty}
    (sp : Span) (cmp : op = .lt ∨ op = .eq)
    (left : ArithOperand l ls lf xs a) (right : ArithOperand r rs rf ys b)
    (il : IntegerRun s h l ls xs a) (ir : IntegerRun s h r rs ys b)
    (slots : Scoped s h id st (orderedPair l r ls rs) (orderedPair l r xs ys))
    (fuel : 6 * max a b ≤ d) :
    (exprBodyAt (d+7) (.mk (.binary op l r) sp) want).run st =
      .ok ({ty := .bool},write id (headerKey h) st (orderedPair l r ls rs) (orderedPair l r xs ys)) := by
  exact test_of_info sp cmp (plain_info left) (plain_info right) il ir slots fuel

theorem group_test_body {op : _root_.Surface.BinaryOp} {want : Option Check.Ty}
    (sp : Span) (cmp : op = .lt ∨ op = .eq)
    (left : GroupedOperand l ls lf xs a) (right : GroupedOperand r rs rf ys b) (small : max a b ≤ 16)
    (il : IntegerRun s h l ls xs a) (ir : IntegerRun s h r rs ys b)
    (slots : Scoped s h id st (orderedPair l r ls rs) (orderedPair l r xs ys))
    (fuel : 6 * max a b ≤ d) :
    (exprBodyAt (d+7) (.mk (.binary op l r) sp) want).run st =
      .ok ({ty := .bool},write id (headerKey h) st (orderedPair l r ls rs) (orderedPair l r xs ys)) := by
  exact test_of_info sp cmp (group_info left (by omega)) (group_info right (by omega)) il ir slots fuel

theorem test_body {op : _root_.Surface.BinaryOp} {want : Option Check.Ty}
    (sp : Span) (cmp : op = .lt ∨ op = .eq)
    (left : IntOperand l ls xs a) (right : IntOperand r rs ys b)
    (il : IntegerRun s h l ls xs a) (ir : IntegerRun s h r rs ys b)
    (slots : Scoped s h id st (orderedPair l r ls rs) (orderedPair l r xs ys))
    (fuel : 6 * max a b ≤ d) :
    (exprBodyAt (d+7) (.mk (.binary op l r) sp) want).run st =
      .ok ({ty := .bool},write id (headerKey h) st (orderedPair l r ls rs) (orderedPair l r xs ys)) := by
  obtain ⟨_,u⟩ := left.arith
  obtain ⟨_,v⟩ := right.arith
  exact arith_test_body sp cmp u v il ir slots fuel

end Pipeline.Surface.Tr.Fragment.Mixed
