import Pipeline.Surface.Tr.FragmentFirstTr

/-! # Experimental F0019 / #248, nonempty blocks inside arithmetic chains -/

namespace Pipeline.Surface.Tr.Fragment.BlockMath
open _root_.Surface Mixed LocalTail Sequential

/-- Direct and flattened traversals differ in the intermediate spans they
record. A nonempty block ends the current chain and starts a direct visit.
The cost uses the maximum branch height. The 17 units at a scope boundary
pay for the continuation's fixed 96 checker and 50 translation steps. -/
inductive Tree : SExpr → TypeWrites → TypeWrites → LocalWrites → Nat → Prop where
  | base {e ps qs xs n} (tree : GroupedOperand e ps qs xs n) :
      Tree e ps qs xs n
  | block (b : Sequential.Binding) {ss e ps qs xs i v c} (body sp : Span)
      (init : Tree b.value ps qs xs i)
      (rest : Nested.Tree false [b.binder.text] ss e v c) :
      Tree (.mk (.block (.mk (b.stmt :: ss) e body)) sp)
        ((sp,.number) :: (v.types ++ ps)) [] (v.names ++ xs) (max i (17+c) + 1)
  | pair {l r ls rs lf rf xs ys a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
      (left : Tree l ls lf xs a) (right : Tree r rs rf ys b) :
      Tree (.mk (.binary op l r) sp) ((sp,.number) :: orderedPair l r ls rs)
        (firstMarks op l r ls rs) (orderedPair l r xs ys) (max a b + 1)
  | more {l r ls rs lf rf xs ys a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
      (left : Tree l ls lf xs a) (right : Tree r rs rf ys b) :
      Tree (.mk (.binary op l r) sp) ((sp,.number) :: (rs ++ lf))
        (rs ++ lf) (ys ++ xs) (max a b + 1)

/-- Independent typing of each grouped leaf and each scoped continuation. -/
inductive Typed (s : Schema) (h : Header) : SExpr → TypeWrites → TypeWrites → LocalWrites → Nat → Prop where
  | base {e ps qs xs n} (tree : GroupedOperand e ps qs xs n) (small : n ≤ 16)
      (input : Input s h e) :
      Typed s h e ps qs xs n
  | block (b : Sequential.Binding) {ss e ps qs xs i v c} (body sp : Span)
      (init : Typed s h b.value ps qs xs i)
      (rest : Nested.Checked false [b.binder.text] ss e v c) :
      Typed s h (.mk (.block (.mk (b.stmt :: ss) e body)) sp)
        ((sp,.number) :: (v.types ++ ps)) [] (v.names ++ xs) (max i (17+c) + 1)
  | pair {l r ls rs lf rf xs ys a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
      (left : Typed s h l ls lf xs a) (right : Typed s h r rs rf ys b) :
      Typed s h (.mk (.binary op l r) sp) ((sp,.number) :: orderedPair l r ls rs)
        (firstMarks op l r ls rs) (orderedPair l r xs ys) (max a b + 1)
  | more {l r ls rs lf rf xs ys a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
      (left : Typed s h l ls lf xs a) (right : Typed s h r rs rf ys b) :
      Typed s h (.mk (.binary op l r) sp) ((sp,.number) :: (rs ++ lf))
        (rs ++ lf) (ys ++ xs) (max a b + 1)

variable {s : Schema} {h : Header} {e : SExpr} {u v : Writes} {i c : Nat} {p : Span}
  {ps qs : TypeWrites} {xs : LocalWrites}

theorem of_first (tree : First.Tree e u i) : ∃ flat n, Tree e u.types flat u.names n := by
  induction tree with
  | base t => exact ⟨_,_,.base t⟩
  | block b body sp _ rest ih =>
    obtain ⟨_,_,t⟩ := ih
    exact ⟨_,_,.block b body sp t rest⟩

theorem Tree.derive (tree : Tree e ps qs xs i) {d t label want}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)]) (depth : d ≤ 16)
    (run : infer s h d false want e = some t) :
    Typed s h e ps qs xs i ∧ t.ty = .int ∧ i ≤ t.size.nodes + 17 := by
  induction tree generalizing d t want with
  | base tree =>
    have small := Nat.le_trans (grouped_bound tree run) depth
    exact ⟨.base tree small ⟨placed,sig,kind,d,false,want,t,run⟩,init_int tree fields run,by omega⟩
  | block b body sp _ rest ih =>
    obtain ⟨j,_,rfl,scan,ty,sz⟩ := Nested.inner_input_at run
    obtain ⟨_,first,tail⟩ := scanAt_step b scan
    obtain ⟨init,num,cost⟩ := ih (by omega) first
    rw [num] at tail
    obtain ⟨ok,out,bound⟩ := rest.derive (h := h) tail (by omega) (by simp) (by simp)
    refine ⟨.block b body sp init ok,ty.trans (out rfl),?_⟩
    simp only [node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at bound
    have unit : leaf.nodes = 1 := rfl
    omega
  | @pair _ _ _ _ _ _ _ _ _ _ op sp arith single _ _ il ir
  | @more _ _ _ _ _ _ _ _ _ _ op sp arith single _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      unfold infer at run
      rw [expr] at run
      dsimp only at run
      have ne : (op == _root_.Surface.BinaryOp.eq) = false := by
        rcases arith with rfl | rfl <;> rfl
      simp only [ne,Bool.false_and,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,
        Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨i,hl,j,hr,_,rfl,_,ok,rfl⟩ := run
      obtain ⟨a,_,cl⟩ := il (by omega) hl
      obtain ⟨b,_,cr⟩ := ir (by omega) hr
      refine ⟨?_,(ints arith ok).2.2,?_⟩
      · first | exact .pair sp arith single a b | exact .more sp arith single a b
      · simp only [node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega

theorem Tree.ranges (tree : Tree e ps qs xs i) (loc : Syntax.Located p e) :
    Range e.sp ps ∧ Range e.sp qs ∧ LocalRange e.sp xs := by
  induction tree generalizing p with
  | base tree =>
    obtain ⟨a,b⟩ := grouped_positions tree loc
    refine ⟨a,b,?_⟩
    rename_i e _ _ _ _
    cases e
    exact grouped_locals tree loc.tight
  | @block b ss e ps qs xs i v c body sp _ rest ih =>
    obtain ⟨_,_,sub,lt,inside⟩ := loc.suffix
    obtain ⟨l,_,r,sep,tail⟩ := binding_at (b := b) inside
    have fit : Fits b.value.sp ⟨ps,xs⟩ := ⟨(ih l).1,(ih l).2.2⟩
    have result := Nested.enclose (fit.concat (rest.ranges tail) (within l) r sep) sub lt
    exact ⟨result.1,⟨by simp,by simp [Distinct]⟩,result.2⟩
  | @pair l r _ _ _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    obtain ⟨u,_,x⟩ := il loc.binary.1
    obtain ⟨v,_,y⟩ := ir loc.binary.2.1
    have result := paired .number u v a.span b.span sep
    refine ⟨result,?_,?_⟩
    · unfold firstMarks
      split
      · exact (join .number u v a.span b.span sep).2
      · exact ⟨(List.forall_mem_cons.mp result.inside).2,(List.pairwise_cons.mp result.unique).2⟩
    · have both := local_join a.span b.span sep x y
      unfold orderedPair
      split <;> first | exact both.2 | exact both.1
  | @more l r _ _ _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    obtain ⟨_,u,x⟩ := il loc.binary.1
    obtain ⟨v,_,y⟩ := ir loc.binary.2.1
    have both := join .number u v a.span b.span sep
    exact ⟨both.1,both.2,(local_join a.span b.span sep x y).1⟩

variable (f : Sequential.Form)

theorem inputs (tree : Tree f.first.value ps qs xs i)
    (more : Nested.Tree true [f.first.binder.text] f.rest f.test v c)
    (shape : h.2.body = f.body) (input : BodyInput s h)
    (placed : Syntax.Placed h.2) (sig : Signature s h) :
    h.2.kind = .fn ∧ ∀ label, s.fields = [(label,.int)] →
      Typed s h f.first.value ps qs xs i ∧ Nested.Checked true [f.first.binder.text] f.rest f.test v c ∧
      (Budget s h → i + c ≤ 273) := by
  obtain ⟨t,run,ty⟩ := input
  have lim := fun lim : Budget s h => lim t run
  rw [shape] at run
  obtain ⟨_,first,rest⟩ := scanAt_step (d := 16) (s := s) (m := h.1.isSome)
    (env := Sequential.locals h []) (action := h.2.kind == .action)
    (want := some (resultSort h.2)) (sizes := []) (ss := f.rest) (e := f.test) (t := t) f.first run
  have kind : h.2.kind = .fn := by
    simp only [Nested.result more rest rfl,resultSort] at ty
    cases k : h.2.kind <;> simp [k] at ty ⊢ <;> contradiction
  refine ⟨kind,fun _ fields => ?_⟩
  obtain ⟨init,num,cost⟩ := tree.derive placed sig kind fields (d := 16) (by decide) first
  rw [num] at rest
  obtain ⟨ok,_,bound⟩ := more.derive (h := h) rest (by decide) (by simp) (by simp)
  refine ⟨init,ok,fun b => ?_⟩
  have := lim b
  simp only [node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at bound
  omega

theorem ranges (tree : Tree f.first.value ps qs xs i)
    (more : Nested.Tree true [f.first.binder.text] f.rest f.test v c)
    (shape : h.2.body = f.body) (placed : Syntax.Placed h.2) :
    Range h.2.span (v.types ++ ps) ∧ LocalRange h.2.span (v.names ++ xs) := by
  obtain ⟨loc,_,sub,sep,tail⟩ := f.locations shape placed
  have fit : Fits f.first.value.sp ⟨ps,xs⟩ := ⟨(tree.ranges loc).1,(tree.ranges loc).2.2⟩
  exact fit.concat (more.ranges tail) (within loc) sub sep

end Pipeline.Surface.Tr.Fragment.BlockMath
