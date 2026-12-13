import Pipeline.Surface.Tr.FragmentTail

/-! # Experimental F0019 / #248, disjoint tails and initializer spans -/

namespace Pipeline.Surface.Tr.Fragment.LocalTail
open _root_.Surface Mixed
variable {l r e : SExpr} {w u v lf rf : Writes} {n a b : Nat} {outer : Span}

def Fits (p : Span) (w : Writes) := Range p w.types ∧ LocalRange p w.names

private theorem joined {x y : Span} (left : Syntax.Inside outer x) (right : Syntax.Inside outer y)
    (sep : x.hi ≤ y.lo) (hu : Fits x u) (hv : Fits y v) (k : TypeMark) :
    Fits outer ((u.thenWrite v).mark outer k) ∧ Fits outer ((v.thenWrite u).mark outer k) := by
  have result := (Mixed.join k hu.1 hv.1 left right sep).1
  obtain ⟨a,b⟩ := local_join left right sep hu.2 hv.2
  refine ⟨⟨result,a⟩,?_,b⟩
  obtain ⟨root,tail⟩ := List.pairwise_cons.mp result.unique
  obtain ⟨dr,dl,ne⟩ := List.pairwise_append.mp tail
  refine ⟨?_,List.pairwise_cons.mpr ⟨?_,List.pairwise_append.mpr
    ⟨dl,dr,fun x i y j => Ne.symm (ne y j x i)⟩⟩⟩
  · simpa only [Writes.mark,Writes.thenWrite,List.forall_mem_cons,List.forall_mem_append,and_comm]
      using result.inside
  · simpa only [Writes.thenWrite,List.forall_mem_append,and_comm] using root

private theorem drop {k p} (fit : Fits p (w.mark p k)) : Fits p w :=
  ⟨⟨(List.forall_mem_cons.mp fit.1.inside).2,(List.pairwise_cons.mp fit.1.unique).2⟩,fit.2⟩

private theorem pair_fit {op sp}
    (loc : Syntax.Located outer (.mk (.binary op l r) sp))
    (left : Fits l.sp u) (right : Fits r.sp v) (k : TypeMark) :
    Fits sp ((visits l r u v).mark sp k) ∧ Fits sp ((u.thenWrite v).mark sp k) := by
  cases l; cases r
  obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
  have both := joined a.span b.span sep left right k
  refine ⟨?_,both.1⟩
  unfold visits
  split <;> first | exact both.2 | exact both.1

theorem Operand.ranges (tree : Operand e w lf n) (loc : Syntax.Located outer e) :
    Fits e.sp w ∧ Fits e.sp lf := by
  have empty : ∀ p, Fits p ⟨[],[]⟩ := fun _ => ⟨⟨by simp,by simp [Distinct]⟩,by simp [LocalRange]⟩
  induction tree with
  | use p =>
    exact ⟨⟨⟨List.forall_mem_singleton.mpr loc.tight.span,List.pairwise_singleton _ _⟩,
      List.forall_mem_singleton.mpr loc.tight.pathSpan,List.pairwise_singleton _ _⟩,empty _⟩
  | lit v sp =>
    exact ⟨⟨(operand_positions (.lit v sp) loc).1,by simp [LocalRange]⟩,empty _⟩
  | negative v p sp =>
    exact ⟨⟨(operand_positions (.negative v p sp) loc).1,by simp [LocalRange]⟩,empty _⟩
  | pair _ _ _ _ _ il ir =>
    obtain ⟨a,b⟩ := operands loc
    have both := pair_fit loc (il a).1 (ir b).1 .number
    refine ⟨both.1,?_⟩
    unfold first
    split <;> first | exact drop both.2 | exact drop both.1
  | more _ _ _ _ _ il ir =>
    obtain ⟨a,b⟩ := operands loc
    have both := pair_fit loc (il a).2 (ir b).1 .number
    exact ⟨both.2,drop both.2⟩

theorem Test.ranges {x} (test : Test x e w n) (loc : Syntax.Located outer e) : Fits e.sp w := by
  cases test with
  | compare _ _ left right =>
    obtain ⟨a,b⟩ := operands loc
    exact (pair_fit loc (left.ranges a).1 (right.ranges b).1 .flag).1

variable {h : Header} (f : Form)

theorem Form.locations (shape : h.2.body = f.body) (placed : Syntax.Placed h.2) :
    Syntax.Located h.2.span f.value ∧ f.value.sp.hi ≤ f.test.sp.lo ∧ Syntax.Located h.2.span f.test := by
  have tail := placed.tail shape
  unfold body binding at shape
  refine ⟨?_,?_,tail⟩
  all_goals
    cases e : f.value; cases t : f.test
    rw [e,t] at shape
    first | exact (placed.let_value shape).1 | exact (placed.let_value shape).2

theorem Form.ranges {ps qs xs} (tree : GroupedOperand f.value ps qs xs a)
    (test : Test f.binder.text f.test w n) (shape : h.2.body = f.body) (placed : Syntax.Placed h.2) :
    Range h.2.span (w.types ++ ps) ∧ LocalRange h.2.span (w.names ++ xs) := by
  obtain ⟨loc,sep,tail⟩ := f.locations shape placed
  have uses : LocalRange f.value.sp xs := by
    cases e : f.value with
    | mk k sp =>
      rw [e] at tree loc
      exact grouped_locals tree loc.tight
  have start : Fits f.value.sp ⟨ps,xs⟩ := ⟨(grouped_positions tree loc).1,uses⟩
  exact drop (joined (within loc) (within tail) sep start (test.ranges tail) .number).1

theorem Fits.concat {x y : Span} (hu : Fits x u) (hv : Fits y v)
    (left : Syntax.Inside outer x) (right : Syntax.Inside outer y) (sep : x.hi ≤ y.lo) :
    Fits outer (u.thenWrite v) :=
  drop (joined left right sep hu hv .number).1

end Pipeline.Surface.Tr.Fragment.LocalTail
