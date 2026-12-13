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

/-- The earlier pair-only family. ArithOperand below also covers
consecutive left occurrences of the same operator.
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

/-- The first pair of a flattened sum is visited left to right. A difference
starts with the ordinary pair inference order. -/
def firstMarks (op : _root_.Surface.BinaryOp) (l r : _root_.Surface.Expr) (ls rs : TypeWrites) :=
  if op == .add then rs ++ ls else orderedPair l r ls rs

/-- Direct and flattened type traces. A flattened prefix loses its root
write, including every intermediate left occurrence. Literal deferral
cannot swap two local writes, so both modes share the local trace. -/
inductive ArithOperand : _root_.Surface.Expr → TypeWrites → TypeWrites → LocalWrites → Nat → Prop where
  | lit (v : Int) (sp : Span) : ArithOperand (.mk (.int v) sp) [(sp,.number)] [] [] 1
  | negative (v : Int) (p sp : Span) :
      ArithOperand (.mk (.unary .neg (.mk (.int v) p)) sp) [(sp,.number),(p,.number)] [] [] 1
  | field (ref : FieldCopy.Base) (p : Span) (f : Ident) (sp : Span) :
      ArithOperand (.mk (.field (.mk ref.kind p) f) sp) [(sp,.number),(p,.state)] [] ref.paths 2
  | pair {l r ls rs lf rf xs ys a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
      (left : ArithOperand l ls lf xs a) (right : ArithOperand r rs rf ys b) :
      ArithOperand (.mk (.binary op l r) sp) ((sp,.number) :: orderedPair l r ls rs)
        (firstMarks op l r ls rs) (orderedPair l r xs ys) (max a b + 1)
  | more {l r ls rs lf rf xs ys a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
      (left : ArithOperand l ls lf xs a) (right : ArithOperand r rs rf ys b) :
      ArithOperand (.mk (.binary op l r) sp) ((sp,.number) :: (rs ++ lf))
        (rs ++ lf) (ys ++ xs) (max a b + 1)

/-- No side condition on the shape of the left child is needed to build
a larger operand. The syntax selects the traces. -/
theorem ArithOperand.binary {l r ls rs lf rf xs ys a b} {op : _root_.Surface.BinaryOp}
    (sp : Span) (arith : op = .add ∨ op = .sub)
    (left : ArithOperand l ls lf xs a) (right : ArithOperand r rs rf ys b) :
    ∃ ps qs zs, ArithOperand (.mk (.binary op l r) sp) ps qs zs (max a b + 1) := by
  cases same : leftChain op l with
  | false => exact ⟨_,_,_,.pair sp arith same left right⟩
  | true => exact ⟨_,_,_,.more sp arith same left right⟩

theorem IntOperand.arith {e ps xs n} (tree : IntOperand e ps xs n) :
    ∃ qs, ArithOperand e ps qs xs n := by
  induction tree with
  | lit => exact ⟨_,.lit _ _⟩
  | negative => exact ⟨_,.negative _ _ _⟩
  | field => exact ⟨_,.field _ _ _ _⟩
  | arithPair sp op single _ _ il ir =>
    obtain ⟨_,left⟩ := il
    obtain ⟨_,right⟩ := ir
    exact ⟨_,.pair sp op single left right⟩

inductive ArithFormula : _root_.Surface.Expr → TypeWrites → TypeWrites → LocalWrites → Nat → Prop where
  | lit (b : Bool) (sp : Span) : ArithFormula (.mk (.bool b) sp) [(sp,.flag)] [(sp,.flag)] [] 1
  | test {l r ls rs lf rf xs ys a b} {op : _root_.Surface.BinaryOp} (sp : Span) (cmp : op = .lt ∨ op = .eq)
      (left : ArithOperand l ls lf xs a) (right : ArithOperand r rs rf ys b) :
      ArithFormula (.mk (.binary op l r) sp)
        ((sp,.flag) :: orderedPair l r ls rs) ((sp,.flag) :: orderedPair l r ls rs)
        (orderedPair l r xs ys) (max a b + 1)
  | neg {e ps qs xs n} (sp : Span) (child : ArithFormula e ps qs xs n) :
      ArithFormula (.mk (.unary .not e) sp) ((sp,.flag) :: ps) ((sp,.flag) :: ps) xs (n+1)
  | group {e ps qs xs n} (sp outer : Span) (child : ArithFormula e ps qs xs n) :
      ArithFormula (.mk (.block (.mk [] e outer)) sp) ((sp,.flag) :: ps) ((sp,.flag) :: ps) xs (n+1)
  | equal {l r ls rs lf rf xs ys a b} (sp : Span)
      (left : ArithFormula l ls lf xs a) (right : ArithFormula r rs rf ys b) :
      ArithFormula (.mk (.binary .eq l r) sp) ((sp,.flag) :: (rs ++ ls))
        ((sp,.flag) :: (rs ++ ls)) (ys ++ xs) (max a b + 1)
  | conj {l r ls rs lf rf xs ys a b} (sp : Span)
      (left : ArithFormula l ls lf xs a) (right : ArithFormula r rs rf ys b) :
      ArithFormula (.mk (.binary .and l r) sp) ((sp,.flag) :: (rs ++ lf)) (rs ++ lf) (ys ++ xs) (max a b + 1)

/-- A statement-free integer block terminates the surrounding chain.
Its tail starts a new direct traversal and the outer expression has
its own Int recording. Both share the same path resolutions. -/
inductive GroupedOperand : _root_.Surface.Expr → TypeWrites → TypeWrites → LocalWrites → Nat → Prop where
  | plain {e ps qs xs n} (tree : ArithOperand e ps qs xs n) : GroupedOperand e ps qs xs n
  | group {e ps qs xs n} (sp outer : Span) (child : GroupedOperand e ps qs xs n) :
      GroupedOperand (.mk (.block (.mk [] e outer)) sp) ((sp,.number) :: ps) [] xs (n+1)
  | pair {l r ls rs lf rf xs ys a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
      (left : GroupedOperand l ls lf xs a) (right : GroupedOperand r rs rf ys b) :
      GroupedOperand (.mk (.binary op l r) sp) ((sp,.number) :: orderedPair l r ls rs)
        (firstMarks op l r ls rs) (orderedPair l r xs ys) (max a b + 1)
  | more {l r ls rs lf rf xs ys a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
      (left : GroupedOperand l ls lf xs a) (right : GroupedOperand r rs rf ys b) :
      GroupedOperand (.mk (.binary op l r) sp) ((sp,.number) :: (rs ++ lf))
        (rs ++ lf) (ys ++ xs) (max a b + 1)

theorem GroupedOperand.binary {l r ls rs lf rf xs ys a b} {op : _root_.Surface.BinaryOp}
    (sp : Span) (arith : op = .add ∨ op = .sub)
    (left : GroupedOperand l ls lf xs a) (right : GroupedOperand r rs rf ys b) :
    ∃ ps qs zs, GroupedOperand (.mk (.binary op l r) sp) ps qs zs (max a b + 1) := by
  cases same : leftChain op l with
  | false => exact ⟨_,_,_,.pair sp arith same left right⟩
  | true => exact ⟨_,_,_,.more sp arith same left right⟩

inductive GroupedFormula : _root_.Surface.Expr → TypeWrites → TypeWrites → LocalWrites → Nat → Prop where
  | lit (b : Bool) (sp : Span) : GroupedFormula (.mk (.bool b) sp) [(sp,.flag)] [(sp,.flag)] [] 1
  | test {l r ls rs lf rf xs ys a b} {op : _root_.Surface.BinaryOp} (sp : Span) (cmp : op = .lt ∨ op = .eq)
      (left : GroupedOperand l ls lf xs a) (right : GroupedOperand r rs rf ys b) :
      GroupedFormula (.mk (.binary op l r) sp)
        ((sp,.flag) :: orderedPair l r ls rs) ((sp,.flag) :: orderedPair l r ls rs)
        (orderedPair l r xs ys) (max a b + 1)
  | neg {e ps qs xs n} (sp : Span) (child : GroupedFormula e ps qs xs n) :
      GroupedFormula (.mk (.unary .not e) sp) ((sp,.flag) :: ps) ((sp,.flag) :: ps) xs (n+1)
  | group {e ps qs xs n} (sp outer : Span) (child : GroupedFormula e ps qs xs n) :
      GroupedFormula (.mk (.block (.mk [] e outer)) sp) ((sp,.flag) :: ps) ((sp,.flag) :: ps) xs (n+1)
  | equal {l r ls rs lf rf xs ys a b} (sp : Span)
      (left : GroupedFormula l ls lf xs a) (right : GroupedFormula r rs rf ys b) :
      GroupedFormula (.mk (.binary .eq l r) sp) ((sp,.flag) :: (rs ++ ls))
        ((sp,.flag) :: (rs ++ ls)) (ys ++ xs) (max a b + 1)
  | conj {l r ls rs lf rf xs ys a b} (sp : Span)
      (left : GroupedFormula l ls lf xs a) (right : GroupedFormula r rs rf ys b) :
      GroupedFormula (.mk (.binary .and l r) sp) ((sp,.flag) :: (rs ++ lf)) (rs ++ lf) (ys ++ xs) (max a b + 1)

theorem ArithFormula.grouped {e ps qs xs n} (tree : ArithFormula e ps qs xs n) :
    GroupedFormula e ps qs xs n := by
  induction tree with
  | lit => exact .lit _ _
  | test sp op l r => exact .test sp op (.plain l) (.plain r)
  | neg _ _ ih => exact .neg _ ih
  | group _ _ _ ih => exact .group _ _ ih
  | equal _ _ _ il ir => exact .equal _ il ir
  | conj _ _ _ il ir => exact .conj _ il ir

theorem NumericFormula.arith {e ps qs xs n} (tree : NumericFormula e ps qs xs n) :
    ArithFormula e ps qs xs n := by
  induction tree with
  | lit => exact .lit _ _
  | test sp op l r =>
    obtain ⟨_,left⟩ := l.arith
    obtain ⟨_,right⟩ := r.arith
    exact .test sp op left right
  | neg _ _ ih => exact .neg _ ih
  | group _ _ _ ih => exact .group _ _ ih
  | equal _ _ _ il ir => exact .equal _ il ir
  | conj _ _ _ il ir => exact .conj _ il ir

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

theorem operand_positions {outer xs} (tree : ArithOperand e ps qs xs n)
    (loc : Syntax.Located outer e) : Range e.sp ps ∧ Range e.sp qs := by
  have empty : ∀ p, Range p [] := fun _ => ⟨by simp,by simp [Distinct]⟩
  induction tree with
  | lit => exact ⟨atom loc.span.2.1 .number,empty _⟩
  | negative =>
    exact ⟨enclose (atom loc.unary.span.2.1 .number) loc.tight.unary.span (.inl loc.unary_start),empty _⟩
  | field =>
    exact ⟨enclose (atom loc.projection.1.span.2.1 .state) loc.tight.projection.1.span
      (.inr loc.projection.2),empty _⟩
  | @pair l r _ _ _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    have u := (il loc.binary.1).1
    have v := (ir loc.binary.2.1).1
    have result := paired .number u v a.span b.span sep
    refine ⟨result,?_⟩
    unfold firstMarks
    split
    · exact (join .number u v a.span b.span sep).2
    · exact ⟨(List.forall_mem_cons.mp result.inside).2,(List.pairwise_cons.mp result.unique).2⟩
  | @more l r _ _ _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    exact join .number (il loc.binary.1).2 (ir loc.binary.2.1).1 a.span b.span sep

theorem grouped_positions {outer xs} (tree : GroupedOperand e ps qs xs n)
    (loc : Syntax.Located outer e) : Range e.sp ps ∧ Range e.sp qs := by
  induction tree with
  | plain a => exact operand_positions a loc
  | @group e _ _ _ _ _ _ _ ih =>
    cases e
    exact ⟨enclose (ih loc.group).1 loc.tight.group.span (.inr loc.group_end),
      ⟨by simp,by simp [Distinct]⟩⟩
  | @pair l r _ _ _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    have u := (il loc.binary.1).1
    have v := (ir loc.binary.2.1).1
    have result := paired .number u v a.span b.span sep
    refine ⟨result,?_⟩
    unfold firstMarks
    split
    · exact (join .number u v a.span b.span sep).2
    · exact ⟨(List.forall_mem_cons.mp result.inside).2,(List.pairwise_cons.mp result.unique).2⟩
  | @more l r _ _ _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    exact join .number (il loc.binary.1).2 (ir loc.binary.2.1).1 a.span b.span sep

theorem int_positions {outer xs} (tree : IntOperand e ps xs n)
    (loc : Syntax.Located outer e) : Range e.sp ps := by
  obtain ⟨_,a⟩ := tree.arith
  exact (operand_positions a loc).1

theorem group_positions {outer xs} (tree : GroupedFormula e ps qs xs n)
    (loc : Syntax.Located outer e) : Range e.sp ps ∧ Range e.sp qs := by
  induction tree with
  | lit =>
    have a := atom loc.span.2.1 .flag
    exact ⟨a,a⟩
  | @test l r _ _ _ _ _ _ _ _ _ _ _ left right =>
    cases l; cases r
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    have u := paired .flag (grouped_positions left loc.binary.1).1
      (grouped_positions right loc.binary.2.1).1 a.span b.span sep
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

theorem arith_positions {outer xs} (tree : ArithFormula e ps qs xs n)
    (loc : Syntax.Located outer e) : Range e.sp ps ∧ Range e.sp qs := by
  exact group_positions tree.grouped loc

theorem numeric_positions {outer xs} (tree : NumericFormula e ps qs xs n)
    (loc : Syntax.Located outer e) : Range e.sp ps ∧ Range e.sp qs := by
  exact arith_positions tree.arith loc

theorem param_positions {outer xs} (tree : ParamFormula e ps qs xs n)
    (loc : Syntax.Located outer e) : Range e.sp ps ∧ Range e.sp qs := by
  exact numeric_positions tree.numeric loc

theorem positions {outer} (tree : Mixed e ps qs n) (loc : Syntax.Located outer e) :
    Range e.sp ps ∧ Range e.sp qs := by
  exact param_positions tree.params loc

end Mixed
end Pipeline.Surface.Tr.Fragment
