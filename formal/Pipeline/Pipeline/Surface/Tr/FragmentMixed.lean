import Pipeline.Surface.Tr.FragmentReceiverTr
import Pipeline.Surface.Tr.FragmentAndTr

/-! # Experimental F0019 / #248, state comparisons inside Boolean formulas -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

inductive TypeMark where
  | flag | number | state

def TypeMark.ty (id : Nat) : TypeMark → Check.Ty
  | .flag => .bool
  | .number => .int
  | .state => .def_ id

abbrev TypeWrites := List (Span × TypeMark)

def FieldLt.marks (r : FieldLt) : TypeWrites :=
  [(r.root,.flag),(r.rhs,.number),(r.proj,.number),(r.base,.state)]

/-- Reverse execution order for direct checking and the flattened
left operand respectively. The height counts the field and receiver. -/
inductive Mixed : _root_.Surface.Expr → TypeWrites → TypeWrites → Nat → Prop where
  | lit (b : Bool) (sp : Span) : Mixed (.mk (.bool b) sp) [(sp,.flag)] [(sp,.flag)] 1
  | lt (r : FieldLt) : Mixed (r.term .selfValue) r.marks r.marks 3
  | neg {e ps qs n} (sp : Span) (child : Mixed e ps qs n) :
      Mixed (.mk (.unary .not e) sp) ((sp,.flag) :: ps) ((sp,.flag) :: ps) (n+1)
  | group {e ps qs n} (sp outer : Span) (child : Mixed e ps qs n) :
      Mixed (.mk (.block (.mk [] e outer)) sp) ((sp,.flag) :: ps) ((sp,.flag) :: ps) (n+1)
  | equal {l r ls rs lf rf a b} (sp : Span)
      (left : Mixed l ls lf a) (right : Mixed r rs rf b) :
      Mixed (.mk (.binary .eq l r) sp) ((sp,.flag) :: (rs ++ ls))
        ((sp,.flag) :: (rs ++ ls)) (max a b + 1)
  | conj {l r ls rs lf rf a b} (sp : Span)
      (left : Mixed l ls lf a) (right : Mixed r rs rf b) :
      Mixed (.mk (.binary .and l r) sp) ((sp,.flag) :: (rs ++ lf)) (rs ++ lf) (max a b + 1)

abbrev LocalWrites := List (Span × String)

/-- The path of a named state use has its own coordinates. Flattening
can omit intermediate Boolean types but never a path resolution. -/
inductive ParamFormula : _root_.Surface.Expr → TypeWrites → TypeWrites → LocalWrites → Nat → Prop where
  | lit (b : Bool) (sp : Span) : ParamFormula (.mk (.bool b) sp) [(sp,.flag)] [(sp,.flag)] [] 1
  | lt (r : FieldLt) : ParamFormula (r.term .selfValue) r.marks r.marks [] 3
  | named (r : NamedLt) : ParamFormula (r.term r.kind) r.marks r.marks [(r.path,r.use.text)] 3
  | neg {e ps qs xs n} (sp : Span) (child : ParamFormula e ps qs xs n) :
      ParamFormula (.mk (.unary .not e) sp) ((sp,.flag) :: ps) ((sp,.flag) :: ps) xs (n+1)
  | group {e ps qs xs n} (sp outer : Span) (child : ParamFormula e ps qs xs n) :
      ParamFormula (.mk (.block (.mk [] e outer)) sp) ((sp,.flag) :: ps) ((sp,.flag) :: ps) xs (n+1)
  | equal {l r ls rs lf rf xs ys a b} (sp : Span)
      (left : ParamFormula l ls lf xs a) (right : ParamFormula r rs rf ys b) :
      ParamFormula (.mk (.binary .eq l r) sp) ((sp,.flag) :: (rs ++ ls))
        ((sp,.flag) :: (rs ++ ls)) (ys ++ xs) (max a b + 1)
  | conj {l r ls rs lf rf xs ys a b} (sp : Span)
      (left : ParamFormula l ls lf xs a) (right : ParamFormula r rs rf ys b) :
      ParamFormula (.mk (.binary .and l r) sp) ((sp,.flag) :: (rs ++ lf)) (rs ++ lf) (ys ++ xs) (max a b + 1)

theorem Mixed.params {e ps qs n} (tree : Mixed e ps qs n) : ParamFormula e ps qs [] n := by
  induction tree with
  | lit => exact .lit _ _
  | lt r => exact .lt r
  | neg _ _ ih => exact .neg _ ih
  | group _ _ _ ih => exact .group _ _ ih
  | equal _ _ _ il ir => exact .equal _ il ir
  | conj _ _ _ il ir => exact .conj _ il ir

def FieldCopy.Base.paths : FieldCopy.Base → LocalWrites
  | .receiver => []
  | .named x p => [(p,x.text)]

def literalForm : _root_.Surface.Expr → Bool
  | .mk (.int _) _ | .mk (.unary .neg (.mk (.int _) _)) _ => true
  | _ => false

/-- Reverse write order. A literal on the left defers to a nonliteral
on the right. Neither operand requires contextual inference here. -/
def orderedPair {α : Type} (l r : _root_.Surface.Expr) (ls rs : List α) :=
  if literalForm l && !literalForm r then ls ++ rs else rs ++ ls

def leftChain (op : _root_.Surface.BinaryOp) : _root_.Surface.Expr → Bool
  | .mk (.binary k _ _) _ => k == op
  | _ => false

/-- Arithmetic below a comparison. Consecutive left occurrences of the
same arithmetic operator use a separate checker traversal still to prove.
A negated literal consumes one level in the independent expression check. -/
inductive IntOperand : _root_.Surface.Expr → TypeWrites → LocalWrites → Nat → Prop where
  | lit (v : Int) (sp : Span) : IntOperand (.mk (.int v) sp) [(sp,.number)] [] 1
  | negative (v : Int) (p sp : Span) :
      IntOperand (.mk (.unary .neg (.mk (.int v) p)) sp) [(sp,.number),(p,.number)] [] 1
  | field (ref : FieldCopy.Base) (p : Span) (f : Ident) (sp : Span) :
      IntOperand (.mk (.field (.mk ref.kind p) f) sp) [(sp,.number),(p,.state)] ref.paths 2
  | arithPair {l r ls rs xs ys a b} {op : _root_.Surface.BinaryOp} (sp : Span) (arith : op = .add ∨ op = .sub)
      (single : leftChain op l = false)
      (left : IntOperand l ls xs a) (right : IntOperand r rs ys b) :
      IntOperand (.mk (.binary op l r) sp) ((sp,.number) :: orderedPair l r ls rs)
        (orderedPair l r xs ys) (max a b + 1)

inductive NumericFormula : _root_.Surface.Expr → TypeWrites → TypeWrites → LocalWrites → Nat → Prop where
  | lit (b : Bool) (sp : Span) : NumericFormula (.mk (.bool b) sp) [(sp,.flag)] [(sp,.flag)] [] 1
  | test {l r ls rs xs ys a b} {op : _root_.Surface.BinaryOp} (sp : Span) (cmp : op = .lt ∨ op = .eq)
      (left : IntOperand l ls xs a) (right : IntOperand r rs ys b) :
      NumericFormula (.mk (.binary op l r) sp)
        ((sp,.flag) :: orderedPair l r ls rs) ((sp,.flag) :: orderedPair l r ls rs)
        (orderedPair l r xs ys) (max a b + 1)
  | neg {e ps qs xs n} (sp : Span) (child : NumericFormula e ps qs xs n) :
      NumericFormula (.mk (.unary .not e) sp) ((sp,.flag) :: ps) ((sp,.flag) :: ps) xs (n+1)
  | group {e ps qs xs n} (sp outer : Span) (child : NumericFormula e ps qs xs n) :
      NumericFormula (.mk (.block (.mk [] e outer)) sp) ((sp,.flag) :: ps) ((sp,.flag) :: ps) xs (n+1)
  | equal {l r ls rs lf rf xs ys a b} (sp : Span)
      (left : NumericFormula l ls lf xs a) (right : NumericFormula r rs rf ys b) :
      NumericFormula (.mk (.binary .eq l r) sp) ((sp,.flag) :: (rs ++ ls))
        ((sp,.flag) :: (rs ++ ls)) (ys ++ xs) (max a b + 1)
  | conj {l r ls rs lf rf xs ys a b} (sp : Span)
      (left : NumericFormula l ls lf xs a) (right : NumericFormula r rs rf ys b) :
      NumericFormula (.mk (.binary .and l r) sp) ((sp,.flag) :: (rs ++ lf)) (rs ++ lf) (ys ++ xs) (max a b + 1)

theorem ParamFormula.numeric {e ps qs xs n} (tree : ParamFormula e ps qs xs n) :
    NumericFormula e ps qs xs n := by
  induction tree with
  | lit => exact .lit _ _
  | lt r => exact .test r.root (.inl rfl) (.field .receiver r.base r.field r.proj) (.lit r.value r.rhs)
  | named r =>
    exact .test r.root (.inl rfl) (.field (.named r.use r.path) r.base r.field r.proj)
      (.lit r.value r.rhs)
  | neg _ _ ih => exact .neg _ ih
  | group _ _ _ ih => exact .group _ _ ih
  | equal _ _ _ il ir => exact .equal _ il ir
  | conj _ _ _ il ir => exact .conj _ il ir

namespace Mixed
variable {e : _root_.Surface.Expr} {ps qs : TypeWrites} {n : Nat}

def Distinct (ps : TypeWrites) : Prop := ps.Pairwise (fun p q => p.1 ≠ q.1)

structure Range (sp : Span) (ps : TypeWrites) : Prop where
  inside : ∀ w ∈ ps, Syntax.Inside sp w.1
  unique : Distinct ps

private theorem enclose {sp sub ps} {mark : TypeMark} (child : Range sub ps)
    (ok : Syntax.Inside sp sub) (strict : sp.lo < sub.lo ∨ sub.hi < sp.hi) :
    Range sp ((sp,mark) :: ps) := by
  constructor
  · exact List.forall_mem_cons.mpr ⟨⟨Nat.le_refl _, show sp.lo < sp.hi by obtain ⟨_,_,_⟩ := ok; omega, Nat.le_refl _⟩,
      fun w m => ok.trans (child.inside w m)⟩
  · refine List.pairwise_cons.mpr ⟨?_,child.unique⟩
    intro w m
    change sp ≠ w.1
    obtain ⟨a,_,b⟩ := child.inside w m
    rintro rfl
    omega

private theorem join {sp l r ls rs} (mark : TypeMark) (left : Range l ls) (right : Range r rs)
    (a : Syntax.Inside sp l) (b : Syntax.Inside sp r) (sep : l.hi ≤ r.lo) :
    Range sp ((sp,mark) :: (rs ++ ls)) ∧ Range sp (rs ++ ls) := by
  have both : Range sp (rs ++ ls) := by
    refine ⟨List.forall_mem_append.mpr ⟨fun w m => b.trans (right.inside w m),
      fun w m => a.trans (left.inside w m)⟩, List.pairwise_append.mpr
        ⟨right.unique,left.unique,?_⟩⟩
    intro w i v j eq
    obtain ⟨x,y,z⟩ := right.inside w i
    obtain ⟨p,q,t⟩ := left.inside v j
    rw [eq] at x y z
    omega
  obtain ⟨al,am,ah⟩ := a
  obtain ⟨bl,bm,bh⟩ := b
  refine ⟨⟨List.forall_mem_cons.mpr ⟨⟨Nat.le_refl _, show sp.lo < sp.hi by omega, Nat.le_refl _⟩,both.inside⟩,
    List.pairwise_cons.mpr ⟨?_,both.unique⟩⟩,both⟩
  intro w m
  change sp ≠ w.1
  rintro rfl
  rcases List.mem_append.mp m with i | i
  · have := (right.inside w i).1
    omega
  · have := (left.inside w i).2.2
    omega

private theorem atom {sp} (len : sp.lo < sp.hi) (k : TypeMark) : Range sp [(sp,k)] :=
  ⟨List.forall_mem_singleton.mpr ⟨Nat.le_refl _,len,Nat.le_refl _⟩,List.pairwise_singleton _ _⟩

private theorem paired {l r : _root_.Surface.Expr} {ls rs sp} (mark : TypeMark)
    (left : Range l.sp ls) (right : Range r.sp rs)
    (a : Syntax.Inside sp l.sp) (b : Syntax.Inside sp r.sp) (sep : l.sp.hi ≤ r.sp.lo) :
    Range sp ((sp,mark) :: orderedPair l r ls rs) := by
  have result := (join mark left right a b sep).1
  unfold orderedPair
  split
  · obtain ⟨root,tail⟩ := List.pairwise_cons.mp result.unique
    obtain ⟨dr,dl,ne⟩ := List.pairwise_append.mp tail
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,List.pairwise_append.mpr
      ⟨dl,dr,fun x i y j => Ne.symm (ne y j x i)⟩⟩⟩
    · simpa only [List.forall_mem_cons,List.forall_mem_append,and_comm] using result.inside
    · simpa only [List.forall_mem_append,and_comm] using root
  · exact result

theorem int_positions {outer xs} (tree : IntOperand e ps xs n)
    (loc : Syntax.Located outer e) : Range e.sp ps := by
  induction tree with
  | lit => exact atom loc.span.2.1 .number
  | negative =>
    exact enclose (atom loc.unary.span.2.1 .number) loc.tight.unary.span (.inl loc.unary_start)
  | field =>
    exact enclose (atom loc.projection.1.span.2.1 .state) loc.tight.projection.1.span
      (.inr loc.projection.2)
  | @arithPair l r _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    exact paired .number (il loc.binary.1) (ir loc.binary.2.1) a.span b.span sep

theorem numeric_positions {outer xs} (tree : NumericFormula e ps qs xs n)
    (loc : Syntax.Located outer e) : Range e.sp ps ∧ Range e.sp qs := by
  induction tree with
  | lit =>
    have a := atom loc.span.2.1 .flag
    exact ⟨a,a⟩
  | @test l r _ _ _ _ _ _ _ _ _ left right =>
    cases l; cases r
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    have u := paired .flag (int_positions left loc.binary.1)
      (int_positions right loc.binary.2.1) a.span b.span sep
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

theorem param_positions {outer xs} (tree : ParamFormula e ps qs xs n)
    (loc : Syntax.Located outer e) : Range e.sp ps ∧ Range e.sp qs := by
  exact numeric_positions tree.numeric loc

theorem positions {outer} (tree : Mixed e ps qs n) (loc : Syntax.Located outer e) :
    Range e.sp ps ∧ Range e.sp qs := by
  exact param_positions tree.params loc

end Mixed
end Pipeline.Surface.Tr.Fragment
