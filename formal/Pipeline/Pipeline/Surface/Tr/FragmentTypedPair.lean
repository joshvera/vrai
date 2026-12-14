import Pipeline.Surface.Tr.FragmentTypedSide

/-! # Experimental F0019 / #248, lexical probes and exact sibling order -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain
open _root_.Surface _root_.Surface.Check Syntax Variant
open Mixed (within)

def orderPair (l r : SExpr) (ps : List Mark) :=
  let xs := ordered (ps.take (width l))
  let ys := ordered (ps.drop (width l))
  if rhsFirst 15 l r then ys ++ xs else xs ++ ys

def close (base : St) (h : Header) (l r : SExpr) (sp : Span) : Finish := fun ps st =>
  saveType (replay base h (orderPair l r ps) st) (headerKey h) sp .bool

theorem framed_close (base h l r sp) : Framed (close base h l r sp) := by
  constructor
  · intro ps sc st
    rw [close,close,replay_scope]
    unfold saveType IntLet.inScope
    simp only
    split <;> rfl
  · intro ps st
    rw [close]
    unfold saveType
    split <;> exact (framed base h).body _ _

variable {base st : St} {p sp : Span} {s : Schema} {h : Header} {ρ : Env} {ps xs ys : List Mark}
  {o : String} {i j d : Nat} {l r : SExpr}

theorem order_split (x : Operand s ρ o (rhsFirst 15 l r) l xs i) (ys : List Mark) :
    orderPair l r (xs ++ ys) = if rhsFirst 15 l r then ordered ys ++ ordered xs
      else ordered xs ++ ordered ys := by
  simp only [orderPair,← x.length,List.take_left,List.drop_left]

/-- The second sibling sees precisely the incoming scope, with both
hits and misses. Only the first sibling's recordings have changed. -/
theorem two (first : Operand s ρ o false l xs i) (second : Operand s ρ o true r ys j)
    (x : Located sp l) (y : Located sp r) (sep : Variant.Apart l.sp r.sp)
    (lx : ∀ q, Inside l.sp q → q ≠ sp) (ry : ∀ q, Inside r.sp q → q ≠ sp)
    (a : Context base s h ρ sp st) (fuel : 6 * max i j ≤ d) :
    let t := replay base h (ordered xs) st
    let z := replay base h (ordered xs ++ ordered ys) st
    Entries false d (eid base o) l st t ∧ Entries true d (eid base o) r t z ∧ Owner base o ∧
    Frame sp st z ∧ Basis s z ∧ Kept base h l.sp z xs ∧ Kept base h r.sp z ys ∧ SameAt st z sp := by
  obtain ⟨one,own,b⟩ := first.run x (a.restrict (within x)) (d := d) (by omega)
  obtain ⟨other,_,c⟩ := second.run y
    ((a.restrict (within y)).after b (fun _ q p => sep _ p q)) (d := d) (by omega)
  simp only [replay,List.foldl_append]
  exact ⟨one,other,own,(b.frame.widen (within x)).trans (c.frame.widen (within y)),c.basis,
    fun keep => b.kept (keep.before c.frame.types (fun q sub => c.frame.outside q (sep q sub))),c.kept,
    (b.frame.outside sp (fun sub => lx _ sub rfl)).trans (c.frame.outside sp (fun sub => ry _ sub rfl))⟩

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem pair (left : Operand s ρ o (rhsFirst 15 l r) l xs i)
    (right : Operand s ρ o (!rhsFirst 15 l r) r ys j)
    (pos : Located p (.mk (.binary .eq l r) sp))
    (a : Context base s h ρ sp st) (fuel : 6 * max i j ≤ d) :
    let t := replay base h (orderPair l r (xs ++ ys)) st
    (pairAt (d+8) l r).run st =
      .ok (({ty := .def_ (eid base o)},{ty := .def_ (eid base o)}),t) ∧
    Owner base o ∧ Frame sp st t ∧ Basis s t ∧
    Kept base h l.sp t xs ∧ Kept base h r.sp t ys ∧ SameAt st t sp := by
  obtain ⟨x,y,lx,ry⟩ := children pos
  have sep : l.sp.hi ≤ r.sp.lo := by cases l; cases r; exact pos.tight.binary.2.2.2.1
  have lr : Variant.Apart l.sp r.sp := by intro _ u v; unfold Inside at *; omega
  obtain ⟨lc,ll⟩ := left.probe a
  obtain ⟨rc,_⟩ := right.probe a
  rw [order_split left,pairAt]
  simp only [Check.needsContext,StateT.run_bind,rc,ok_bind,ll,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,lc]
  cases dir : rhsFirst 15 l r
  · rw [dir] at left right
    obtain ⟨one,other,keep⟩ := two left right x y lr lx ry a fuel
    have first := one.1
    simp only [expect,Bool.false_eq_true,↓reduceIte] at first
    refine ⟨?_,keep⟩
    unfold rhsFirst at dir
    simp only [dir,Bool.false_eq_true,↓reduceIte,StateT.run_bind,first,ok_bind,pair_def_rhs other.2]
  · rw [dir] at left right
    obtain ⟨one,other,own,f,b,rhs,lhs,same⟩ :=
      two right left y x (fun _ u v => lr _ v u) ry lx a (d := d) (by omega)
    have first := one.1
    have second := other.1
    simp only [expect,Bool.false_eq_true,↓reduceIte] at first second
    refine ⟨?_,own,f,b,lhs,rhs,same⟩
    unfold rhsFirst at dir
    simp only [dir,↓reduceIte,StateT.run_bind,first,ok_bind,second]
    rfl

theorem compared (base s h o l r sp) :
    Terminal base s h o (Equal s l r o) (.mk (.binary .eq l r) sp)
      (some .bool) .bool (close base h l r sp) := by
  rintro ρ ps n p st d ⟨xs,ys,i,j,left,right,rfl,rfl⟩ pos a fuel
  obtain ⟨k,rfl⟩ : ∃ k, d = k+6 := ⟨d-6,by omega⟩
  obtain ⟨run,own,frame,b,lhs,rhs,same⟩ := pair left right pos a (d := k) (by omega)
  have here : Inside sp sp := pos.tight.span
  have slot := a.slot here frame same
  obtain ⟨basis,root⟩ := Deep.saved b slot .bool
  have f := type_frame (replay base h (orderPair l r (xs ++ ys)) st) here (headerKey h) .bool
  refine ⟨bool_of_pair run slot,own,root,frame.trans f,basis,?_⟩
  intro last keep m mem
  obtain ⟨x,y,lx,ry⟩ := children pos
  -- The Boolean write must miss every operand site, even with shared endpoints.
  rcases List.mem_append.mp mem with hit | hit
  · exact lhs ((keep.restrict (within x)).before f.types (fun q i =>
      SameAt.type_other _ (lx q i) _ _)) m hit
  · exact rhs ((keep.restrict (within y)).before f.types (fun q i =>
      SameAt.type_other _ (ry q i) _ _)) m hit

end Pipeline.Surface.Tr.Fragment.TypedChain
