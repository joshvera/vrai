import Pipeline.Surface.Tr.FragmentMathTr

/-! # Experimental F0019 / #248, direct comparisons of scoped operands -/

namespace Pipeline.Surface.Tr.Fragment.Direct
open _root_.Surface Mixed

/-- The same Boolean induction indexes the source and the independently
typed operands. The two span lists distinguish a direct visit from use as
a flattened left prefix. Neither is an input table. -/
inductive Formula (operand : SExpr → TypeWrites → TypeWrites → LocalWrites → Nat → Prop) :
    _root_.Surface.Expr → TypeWrites → TypeWrites → LocalWrites → Nat → Prop where
  | lit (b : Bool) (sp : Span) : Formula operand (.mk (.bool b) sp) [(sp,.flag)] [(sp,.flag)] [] 1
  | test {l r ls rs lf rf xs ys a b} {op : _root_.Surface.BinaryOp} (sp : Span) (cmp : op = .lt ∨ op = .eq)
      (left : operand l ls lf xs a) (right : operand r rs rf ys b) :
      Formula operand (.mk (.binary op l r) sp)
        ((sp,.flag) :: orderedPair l r ls rs) ((sp,.flag) :: orderedPair l r ls rs)
        (orderedPair l r xs ys) (max a b + 1)
  | neg {e ps qs xs n} (sp : Span) (child : Formula operand e ps qs xs n) :
      Formula operand (.mk (.unary .not e) sp) ((sp,.flag) :: ps) ((sp,.flag) :: ps) xs (n+1)
  | group {e ps qs xs n} (sp outer : Span) (child : Formula operand e ps qs xs n) :
      Formula operand (.mk (.block (.mk [] e outer)) sp) ((sp,.flag) :: ps) ((sp,.flag) :: ps) xs (n+1)
  | equal {l r ls rs lf rf xs ys a b} (sp : Span)
      (left : Formula operand l ls lf xs a) (right : Formula operand r rs rf ys b) :
      Formula operand (.mk (.binary .eq l r) sp) ((sp,.flag) :: (rs ++ ls))
        ((sp,.flag) :: (rs ++ ls)) (ys ++ xs) (max a b + 1)
  | conj {l r ls rs lf rf xs ys a b} (sp : Span)
      (left : Formula operand l ls lf xs a) (right : Formula operand r rs rf ys b) :
      Formula operand (.mk (.binary .and l r) sp) ((sp,.flag) :: (rs ++ lf)) (rs ++ lf) (ys ++ xs) (max a b + 1)

abbrev Tree := Formula BlockMath.Tree
abbrev Checked (s : Schema) (h : Header) := Formula (BlockMath.Typed s h)

variable {e l r : SExpr} {ps qs : TypeWrites} {xs : LocalWrites} {n : Nat}
  {s : Schema} {h : Header} {outer : Span}

/-- Syntax combinators infer both traces, all costs and the left-chain
decision. No operand has to respect a caller-selected recording order. -/
def Number (e : SExpr) := ∃ ps qs xs n, BlockMath.Tree e ps qs xs n
def Predicate (e : SExpr) := ∃ ps qs xs n, Tree e ps qs xs n

theorem Number.arith {op : _root_.Surface.BinaryOp} (sp : Span) (arith : op = .add ∨ op = .sub)
    (left : Number l) (right : Number r) : Number (.mk (.binary op l r) sp) := by
  obtain ⟨_,_,_,_,a⟩ := left
  obtain ⟨_,_,_,_,b⟩ := right
  cases chain : leftChain op l with
  | false => exact ⟨_,_,_,_,.pair sp arith chain a b⟩
  | true => exact ⟨_,_,_,_,.more sp arith chain a b⟩

theorem Number.block (b : Sequential.Binding) {ss e} (body sp : Span)
    (init : Number b.value) (rest : ∃ w c, Nested.Tree false [b.binder.text] ss e w c) :
    Number (.mk (.block (.mk (b.stmt :: ss) e body)) sp) := by
  obtain ⟨_,_,_,_,a⟩ := init
  obtain ⟨_,_,ok⟩ := rest
  exact ⟨_,_,_,_,.block b body sp a ok⟩

theorem Predicate.compare {op : _root_.Surface.BinaryOp} (sp : Span) (cmp : op = .lt ∨ op = .eq)
    (left : Number l) (right : Number r) : Predicate (.mk (.binary op l r) sp) := by
  obtain ⟨_,_,_,_,a⟩ := left
  obtain ⟨_,_,_,_,b⟩ := right
  exact ⟨_,_,_,_,.test sp cmp a b⟩

theorem Predicate.conj (sp : Span) (left : Predicate l) (right : Predicate r) :
    Predicate (.mk (.binary .and l r) sp) := by
  obtain ⟨_,_,_,_,a⟩ := left
  obtain ⟨_,_,_,_,b⟩ := right
  exact ⟨_,_,_,_,.conj sp a b⟩

theorem of_grouped (tree : GroupedFormula e ps qs xs n) : Tree e ps qs xs n := by
  induction tree with
  | lit => exact .lit _ _
  | test sp op l r => exact .test sp op (.base l) (.base r)
  | neg _ _ ih => exact .neg _ ih
  | group _ _ _ ih => exact .group _ _ ih
  | equal _ _ _ il ir => exact .equal _ il ir
  | conj _ _ _ il ir => exact .conj _ il ir

/-- Extract both child typings and size accounting even if equality
inferred its right side first. -/
theorem branches {d action want op sp t}
    (run : infer s h (d+1) action want (.mk (.binary op l r) sp) = some t) :
    ∃ i j wl wr, infer s h d false wl l = some i ∧ infer s h d false wr r = some j ∧
      binary op i.ty j.ty = some t.ty ∧ t.size.nodes = 1 + (i.size.nodes + j.size.nodes) := by
  unfold infer at run
  rw [expr] at run
  dsimp only at run
  split at run <;>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  · obtain ⟨j,hj,i,hi,_,rfl,_,ok,rfl⟩ := run
    exact ⟨i,j,_,_,hi,hj,ok,by simp [node]⟩
  · obtain ⟨i,hi,j,hj,_,rfl,_,ok,rfl⟩ := run
    exact ⟨i,j,_,_,hi,hj,ok,by simp [node]⟩

/-- First learn the result sort before assuming a scalar layout. This
rules out an action body when discovering the layout from the initializer. -/
theorem derive (tree : Tree e ps qs xs n) {d action want t}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (depth : d ≤ 16)
    (run : infer s h d action want e = some t) :
    t.ty = .bool ∧ (h.2.kind = .fn → ∀ label, s.fields = [(label,.int)] →
      Checked s h e ps qs xs n ∧ n ≤ t.size.nodes + 17) := by
  induction tree generalizing d action want t with
  | lit =>
    cases d with
    | zero => contradiction
    | succ =>
      unfold infer at run
      rw [expr] at run
      cases run
      exact ⟨rfl,fun _ _ _ => ⟨.lit _ _,by omega⟩⟩
  | test sp cmp left right =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨i,j,_,_,hl,hr,ok,size⟩ := branches run
      constructor
      · obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
        rcases cmp with rfl | rfl <;> cases il : i.ty <;> rw [il] at ret <;>
          first | contradiction | exact (Option.some.inj ret).symm
      · intro kind label fields
        obtain ⟨a,_,cl⟩ := left.derive placed sig kind fields (by omega) hl
        obtain ⟨b,_,cr⟩ := right.derive placed sig kind fields (by omega) hr
        exact ⟨.test sp cmp a b,by omega⟩
  | neg _ _ ih =>
    cases d with
    | zero => contradiction
    | succ =>
      unfold infer at run
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,sub,_,_,rfl⟩ := run
      refine ⟨rfl,fun kind label fields => ?_⟩
      obtain ⟨ok,bound⟩ := (ih (by omega) sub).2 kind label fields
      exact ⟨.neg _ ok,by simp [node]; omega⟩
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ =>
      unfold infer at run
      rw [expr] at run
      simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.some.injEq] at run
      obtain ⟨_,⟨_,sub,rfl⟩,rfl⟩ := run
      obtain ⟨ty,more⟩ := ih (by omega) sub
      refine ⟨ty,fun kind label fields => ?_⟩
      obtain ⟨ok,bound⟩ := more kind label fields
      exact ⟨.group _ _ ok,by simp [node]; omega⟩
  | equal _ _ _ il ir | conj _ _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨i,j,_,_,hl,hr,ok,size⟩ := branches run
      obtain ⟨a,left⟩ := il (by omega) hl
      obtain ⟨b,right⟩ := ir (by omega) hr
      rw [a,b] at ok
      refine ⟨(Option.some.inj ok).symm,fun kind label fields => ?_⟩
      obtain ⟨u,cl⟩ := left kind label fields
      obtain ⟨v,cr⟩ := right kind label fields
      refine ⟨?_,by omega⟩
      first | exact .equal _ u v | exact .conj _ u v

theorem inputs (tree : Tree e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (input : BodyInput s h) (placed : Syntax.Placed h.2) (sig : Signature s h) :
    h.2.kind = .fn ∧ ∀ label, s.fields = [(label,.int)] →
      Checked s h e ps qs xs n ∧ (Sequential.Budget s h → n ≤ 273) := by
  obtain ⟨t,run,result⟩ := input
  have limit := fun b : Sequential.Budget s h => b t run
  simp only [shape, block, List.forIn_nil, pure, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨_,sub,rfl⟩ := run
  obtain ⟨ty,more⟩ := derive (s := s) tree placed sig (d := 16) (by decide) sub
  have kind : h.2.kind = .fn := by
    simp only [ty,resultSort] at result
    cases k : h.2.kind <;> simp [k] at result ⊢ <;> contradiction
  refine ⟨kind,fun label fields => ?_⟩
  obtain ⟨ok,bound⟩ := more kind label fields
  refine ⟨ok,fun b => ?_⟩
  specialize limit b
  simp [node] at limit
  omega

theorem positions (tree : Tree e ps qs xs n)
    (loc : Syntax.Located outer e) : Range e.sp ps ∧ Range e.sp qs := by
  induction tree with
  | lit =>
    have a := atom loc.span.2.1 .flag
    exact ⟨a,a⟩
  | @test l r _ _ _ _ _ _ _ _ _ _ _ left right =>
    cases l; cases r
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    have u := paired .flag (left.ranges loc.binary.1).1
      (right.ranges loc.binary.2.1).1 a.span b.span sep
    exact ⟨u,u⟩
  | @neg e _ _ _ _ _ _ ih =>
    cases e
    have a := enclose (mark := .flag) (ih loc.unary).1 loc.tight.unary.span (.inl loc.unary_start)
    exact ⟨a,a⟩
  | @group e _ _ _ _ _ _ _ ih =>
    cases e
    have a := enclose (mark := .flag) (ih loc.group).1 loc.tight.group.span (.inr loc.group_end)
    exact ⟨a,a⟩
  | @equal l r _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    have u := (join .flag (il loc.binary.1).1 (ir loc.binary.2.1).1 a.span b.span sep).1
    exact ⟨u,u⟩
  | @conj l r _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    exact join .flag (il loc.binary.1).2 (ir loc.binary.2.1).1 a.span b.span sep

theorem locals (tree : Tree e ps qs xs n) (loc : Syntax.Located outer e) :
    LocalRange outer xs := by
  induction tree generalizing outer with
  | lit => simp [LocalRange]
  | @test l r _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨left,right,_,sep,_⟩ := loc.binary
    have both := local_join left.span right.span sep (il.ranges left.tight).2.2 (ir.ranges right.tight).2.2
    unfold orderedPair
    split <;> first | exact both.2 | exact both.1
  | @neg e _ _ _ _ _ _ ih => cases e; exact ih loc.unary
  | @group e _ _ _ _ _ _ _ ih => cases e; exact ih loc.group
  | @equal l r _ _ _ _ _ _ _ _ _ _ _ il ir
  | @conj l r _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨left,right,_,sep,_⟩ := loc.binary
    exact (local_join left.span right.span sep (il left.tight) (ir right.tight)).1

theorem ranges (tree : Tree e ps qs xs n) (loc : Syntax.Located outer e) :
    Range outer ps ∧ LocalRange outer xs :=
  ⟨⟨fun w m => (within loc).trans ((positions tree loc).1.inside w m),
    (positions tree loc).1.unique⟩,locals tree loc⟩

end Pipeline.Surface.Tr.Fragment.Direct
