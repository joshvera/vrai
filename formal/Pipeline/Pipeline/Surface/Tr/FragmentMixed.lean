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

namespace Mixed
variable {e : _root_.Surface.Expr} {ps qs : TypeWrites} {n : Nat}

def Distinct (ps : TypeWrites) : Prop := ps.Pairwise (fun p q => p.1 ≠ q.1)

structure Range (sp : Span) (ps : TypeWrites) : Prop where
  inside : ∀ w ∈ ps, Syntax.Inside sp w.1
  unique : Distinct ps

private theorem enclose {sp sub ps} (child : Range sub ps)
    (ok : Syntax.Inside sp sub) (strict : sp.lo < sub.lo ∨ sub.hi < sp.hi) :
    Range sp ((sp,.flag) :: ps) := by
  constructor
  · exact List.forall_mem_cons.mpr ⟨⟨Nat.le_refl _, show sp.lo < sp.hi by obtain ⟨_,_,_⟩ := ok; omega, Nat.le_refl _⟩,
      fun w m => ok.trans (child.inside w m)⟩
  · refine List.pairwise_cons.mpr ⟨?_,child.unique⟩
    intro w m
    change sp ≠ w.1
    obtain ⟨a,_,b⟩ := child.inside w m
    rintro rfl
    omega

private theorem join {sp l r ls rs} (left : Range l ls) (right : Range r rs)
    (a : Syntax.Inside sp l) (b : Syntax.Inside sp r) (sep : l.hi ≤ r.lo) :
    Range sp ((sp,.flag) :: (rs ++ ls)) ∧ Range sp (rs ++ ls) := by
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

theorem param_positions {outer xs} (tree : ParamFormula e ps qs xs n)
    (loc : Syntax.Located outer e) : Range e.sp ps ∧ Range e.sp qs := by
  induction tree with
  | lit =>
    have a := atom loc.span.2.1 .flag
    exact ⟨a,a⟩
  | lt r | named r =>
    unfold FieldLt.term at loc
    obtain ⟨l,v,_,sep,_⟩ := loc.tight.binary
    obtain ⟨b,ends⟩ := l.tight.projection
    have field : Range r.proj [(r.proj,.number),(r.base,.state)] :=
      ⟨List.forall_mem_cons.mpr ⟨l.tight.span,List.forall_mem_singleton.mpr b.span⟩,
        List.pairwise_cons.mpr ⟨List.forall_mem_singleton.mpr
          (show r.proj ≠ r.base from fun eq => (Nat.ne_of_gt ends) (congrArg Span.hi eq)),
          (atom b.span.2.1 .state).unique⟩⟩
    have a := (join field (atom v.span.2.1 .number) l.span v.span sep).1
    exact ⟨a,a⟩
  | @neg e _ _ _ _ _ _ ih =>
    cases e
    have a := enclose (ih loc.unary).1 loc.tight.unary.span (.inl loc.unary_start)
    exact ⟨a,a⟩
  | @group e _ _ _ _ _ _ _ ih =>
    cases e
    have a := enclose (ih loc.group).1 loc.tight.group.span (.inr loc.group_end)
    exact ⟨a,a⟩
  | @equal l r _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    have u := (join (il loc.binary.1).1 (ir loc.binary.2.1).1 a.span b.span sep).1
    exact ⟨u,u⟩
  | @conj l r _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨a,b,_,sep,_⟩ := loc.tight.binary
    exact join (il loc.binary.1).2 (ir loc.binary.2.1).1 a.span b.span sep

theorem positions {outer} (tree : Mixed e ps qs n) (loc : Syntax.Located outer e) :
    Range e.sp ps ∧ Range e.sp qs := by
  exact param_positions tree.params loc

end Mixed
end Pipeline.Surface.Tr.Fragment
