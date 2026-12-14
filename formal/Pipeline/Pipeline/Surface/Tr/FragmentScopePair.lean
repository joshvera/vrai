import Pipeline.Surface.Tr.FragmentScopeRun

/-! # Experimental F0019 / #248, lexical probes and exact sibling order -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Scoped
open _root_.Surface _root_.Surface.Check Syntax Variant
open Mixed (within)

def orderPair (l r : SExpr) (ps : List Mark) :=
  let xs := writes (ps.take (extent 15 l))
  let ys := writes (ps.drop (extent 15 l))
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

theorem order_split (x : Tree s o (rhsFirst 15 l r) 15 l ρ xs i) (ys : List Mark) :
    orderPair l r (xs ++ ys) = if rhsFirst 15 l r then writes ys ++ writes xs
      else writes xs ++ writes ys := by
  simp only [orderPair,← x.length,List.take_left,List.drop_left]

/-- The sibling traversal uses the same probe and run laws for atomic
and block initializers. Each operand supplies its own execution order.
A condition on the lexical body survives exactly via the first frame. -/
structure Equipped (P : Check.Body → Prop) (base : St) (s : Schema) (h : Header) (ρ : Env) (o : String)
    (sel : Bool) (e : SExpr) (ps ws : List Mark) (n : Nat) : Prop where
  probe : ∀ {p st}, Context base s h ρ p st →
    (needsContextAt checkDepth e).run st = .ok (Fragment.needsContext 15 e,st) ∧
      untypedLiteral e = false
  run : ∀ {p st k}, Located p e → Context base s h ρ e.sp st → P st.body → 6*n ≤ k →
    let t := replay base h ws st
    Entries sel k (eid base o) e st t ∧ Owner base o ∧
      Root h e.sp (.def_ (eid base o)) t ∧ Output base s h e.sp st t ps

structure Prepared (base : St) (s : Schema) (h : Header) (ρ : Env) (o : String)
    (sel : Bool) (e : SExpr) (ps ws : List Mark) (n : Nat) : Prop where
  probe : ∀ {p st}, Context base s h ρ p st →
    (needsContextAt checkDepth e).run st = .ok (Fragment.needsContext 15 e,st) ∧
      untypedLiteral e = false
  run : ∀ {p st k}, Located p e → Context base s h ρ e.sp st → 6*n ≤ k →
    let t := replay base h ws st
    Entries sel k (eid base o) e st t ∧ Owner base o ∧
      Root h e.sp (.def_ (eid base o)) t ∧ Output base s h e.sp st t ps

theorem Tree.prepared {sel} (x : Tree s o sel 15 l ρ xs i) :
    Prepared base s h ρ o sel l xs (writes xs) i :=
  ⟨fun a => x.probe a (by decide),fun pos a fuel => x.run pos a fuel⟩

variable {us vs : List Mark}

theorem Prepared.equip {sel} (a : Prepared base s h ρ o sel l xs us i) :
    Equipped (fun _ => True) base s h ρ o sel l xs us i :=
  ⟨a.probe,fun pos ctx _ fuel => a.run pos ctx fuel⟩

/-- The second sibling sees precisely the incoming scope, with both
hits and misses. Only the first sibling's recordings have changed. -/
theorem two_with {P : Check.Body → Prop} (first : Equipped P base s h ρ o false l xs us i)
    (second : Equipped P base s h ρ o true r ys vs j)
    (x : Located sp l) (y : Located sp r) (sep : Variant.Apart l.sp r.sp)
    (lx : ∀ q, Inside l.sp q → q ≠ sp) (ry : ∀ q, Inside r.sp q → q ≠ sp)
    (a : Context base s h ρ sp st) (extra : P st.body) (fuel : 6 * max i j ≤ d) :
    let t := replay base h us st
    let z := replay base h (us ++ vs) st
    Entries false d (eid base o) l st t ∧ Entries true d (eid base o) r t z ∧ Owner base o ∧
    Frame sp st z ∧ Basis s z ∧ Kept base h l.sp z xs ∧ Kept base h r.sp z ys ∧ SameAt st z sp := by
  obtain ⟨one,own,_,b⟩ := first.run x (a.restrict (within x)) extra (k := d) (by omega)
  obtain ⟨other,_,_,c⟩ := second.run y
    ((a.restrict (within y)).after b (fun _ q p => sep _ p q)) (b.frame.body.symm ▸ extra) (k := d) (by omega)
  simp only [replay,List.foldl_append]
  exact ⟨one,other,own,(b.frame.widen (within x)).trans (c.frame.widen (within y)),c.basis,
    fun keep => b.kept (keep.before c.frame.types (fun q sub => c.frame.outside q (sep q sub))),c.kept,
    (b.frame.outside sp (fun sub => lx _ sub rfl)).trans (c.frame.outside sp (fun sub => ry _ sub rfl))⟩

theorem two_ready (first : Prepared base s h ρ o false l xs us i) (second : Prepared base s h ρ o true r ys vs j)
    (x : Located sp l) (y : Located sp r) (sep : Variant.Apart l.sp r.sp)
    (lx : ∀ q, Inside l.sp q → q ≠ sp) (ry : ∀ q, Inside r.sp q → q ≠ sp)
    (a : Context base s h ρ sp st) (fuel : 6 * max i j ≤ d) :
    let t := replay base h us st
    let z := replay base h (us ++ vs) st
    Entries false d (eid base o) l st t ∧ Entries true d (eid base o) r t z ∧ Owner base o ∧
    Frame sp st z ∧ Basis s z ∧ Kept base h l.sp z xs ∧ Kept base h r.sp z ys ∧ SameAt st z sp :=
  two_with first.equip second.equip x y sep lx ry a trivial fuel

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem pair_with {P : Check.Body → Prop} (left : Equipped P base s h ρ o (rhsFirst 15 l r) l xs us i)
    (right : Equipped P base s h ρ o (!rhsFirst 15 l r) r ys vs j)
    (pos : Located p (.mk (.binary .eq l r) sp))
    (a : Context base s h ρ sp st) (extra : P st.body) (fuel : 6 * max i j ≤ d) :
    let t := replay base h (if rhsFirst 15 l r then vs ++ us else us ++ vs) st
    (pairAt (d+8) l r).run st =
      .ok (({ty := .def_ (eid base o)},{ty := .def_ (eid base o)}),t) ∧
    Owner base o ∧ Frame sp st t ∧ Basis s t ∧
    Kept base h l.sp t xs ∧ Kept base h r.sp t ys ∧ SameAt st t sp := by
  obtain ⟨x,y,lx,ry⟩ := children pos
  have sep : l.sp.hi ≤ r.sp.lo := by cases l; cases r; exact pos.tight.binary.2.2.2.1
  have lr : Variant.Apart l.sp r.sp := by intro _ u v; unfold Inside at *; omega
  obtain ⟨lc,ll⟩ := left.probe a
  obtain ⟨rc,_⟩ := right.probe a
  rw [pairAt]
  simp only [Check.needsContext,StateT.run_bind,rc,ok_bind,ll,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,lc]
  cases dir : rhsFirst 15 l r
  · rw [dir] at left right
    obtain ⟨one,other,keep⟩ := two_with left right x y lr lx ry a extra fuel
    have first := one.1
    simp only [expect,Bool.false_eq_true,↓reduceIte] at first
    refine ⟨?_,keep⟩
    unfold rhsFirst at dir
    simp only [dir,Bool.false_eq_true,↓reduceIte,StateT.run_bind,first,ok_bind,pair_def_rhs other.2]
  · rw [dir] at left right
    obtain ⟨one,other,own,f,b,rhs,lhs,same⟩ :=
      two_with right left y x (fun _ u v => lr _ v u) ry lx a extra (d := d) (by omega)
    have first := one.1
    have second := other.1
    simp only [expect,Bool.false_eq_true,↓reduceIte] at first second
    refine ⟨?_,own,f,b,lhs,rhs,same⟩
    unfold rhsFirst at dir
    simp only [dir,↓reduceIte,StateT.run_bind,first,ok_bind,second]
    rfl

theorem pair_ready (left : Prepared base s h ρ o (rhsFirst 15 l r) l xs us i)
    (right : Prepared base s h ρ o (!rhsFirst 15 l r) r ys vs j)
    (pos : Located p (.mk (.binary .eq l r) sp))
    (a : Context base s h ρ sp st) (fuel : 6 * max i j ≤ d) :
    let t := replay base h (if rhsFirst 15 l r then vs ++ us else us ++ vs) st
    (pairAt (d+8) l r).run st =
      .ok (({ty := .def_ (eid base o)},{ty := .def_ (eid base o)}),t) ∧
    Owner base o ∧ Frame sp st t ∧ Basis s t ∧
    Kept base h l.sp t xs ∧ Kept base h r.sp t ys ∧ SameAt st t sp :=
  pair_with left.equip right.equip pos a trivial fuel

theorem two (first : Tree s o false 15 l ρ xs i) (second : Tree s o true 15 r ρ ys j)
    (x : Located sp l) (y : Located sp r) (sep : Variant.Apart l.sp r.sp)
    (lx : ∀ q, Inside l.sp q → q ≠ sp) (ry : ∀ q, Inside r.sp q → q ≠ sp)
    (a : Context base s h ρ sp st) (fuel : 6 * max i j ≤ d) :
    let t := replay base h (writes xs) st
    let z := replay base h (writes xs ++ writes ys) st
    Entries false d (eid base o) l st t ∧ Entries true d (eid base o) r t z ∧ Owner base o ∧
    Frame sp st z ∧ Basis s z ∧ Kept base h l.sp z xs ∧ Kept base h r.sp z ys ∧ SameAt st z sp := by
  exact two_ready first.prepared second.prepared x y sep lx ry a fuel

theorem pair (left : Tree s o (rhsFirst 15 l r) 15 l ρ xs i)
    (right : Tree s o (!rhsFirst 15 l r) 15 r ρ ys j)
    (pos : Located p (.mk (.binary .eq l r) sp))
    (a : Context base s h ρ sp st) (fuel : 6 * max i j ≤ d) :
    let t := replay base h (orderPair l r (xs ++ ys)) st
    (pairAt (d+8) l r).run st =
      .ok (({ty := .def_ (eid base o)},{ty := .def_ (eid base o)}),t) ∧
    Owner base o ∧ Frame sp st t ∧ Basis s t ∧
    Kept base h l.sp t xs ∧ Kept base h r.sp t ys ∧ SameAt st t sp := by
  rw [order_split left]
  exact pair_ready left.prepared right.prepared pos a fuel

theorem compare_with {P : Check.Body → Prop} (left : Equipped P base s h ρ o (rhsFirst 15 l r) l xs us i)
    (right : Equipped P base s h ρ o (!rhsFirst 15 l r) r ys vs j)
    (pos : Located p (.mk (.binary .eq l r) sp))
    (a : Context base s h ρ sp st) (extra : P st.body) (fuel : 6 * (max i j + 1) ≤ d) :
    let t := saveType (replay base h (if rhsFirst 15 l r then vs ++ us else us ++ vs) st)
      (headerKey h) sp .bool
    (exprAt (d+7) (.mk (.binary .eq l r) sp) (some .bool)).run st = .ok ({ty := .bool},t) ∧
    Owner base o ∧ Root h sp .bool t ∧ Output base s h sp st t (xs ++ ys) := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+6 := ⟨d-6,by omega⟩
  obtain ⟨run,own,frame,b,lhs,rhs,same⟩ := pair_with left right pos a extra (d := k) (by omega)
  have here : Inside sp sp := pos.tight.span
  have slot := a.slot here frame same
  obtain ⟨basis,root⟩ := Deep.saved b slot .bool
  have f := type_frame (replay base h (if rhsFirst 15 l r then vs ++ us else us ++ vs) st) here (headerKey h) .bool
  refine ⟨bool_of_pair run slot,own,root,frame.trans f,basis,?_⟩
  intro last keep m mem
  obtain ⟨x,y,lx,ry⟩ := children pos
  -- The Boolean write must miss every operand site, even with shared endpoints.
  rcases List.mem_append.mp mem with hit | hit
  · exact lhs ((keep.restrict (within x)).before f.types (fun q i =>
      SameAt.type_other _ (lx q i) _ _)) m hit
  · exact rhs ((keep.restrict (within y)).before f.types (fun q i =>
      SameAt.type_other _ (ry q i) _ _)) m hit

theorem compare_ready (left : Prepared base s h ρ o (rhsFirst 15 l r) l xs us i)
    (right : Prepared base s h ρ o (!rhsFirst 15 l r) r ys vs j)
    (pos : Located p (.mk (.binary .eq l r) sp))
    (a : Context base s h ρ sp st) (fuel : 6 * (max i j + 1) ≤ d) :
    let t := saveType (replay base h (if rhsFirst 15 l r then vs ++ us else us ++ vs) st)
      (headerKey h) sp .bool
    (exprAt (d+7) (.mk (.binary .eq l r) sp) (some .bool)).run st = .ok ({ty := .bool},t) ∧
    Owner base o ∧ Root h sp .bool t ∧ Output base s h sp st t (xs ++ ys) :=
  compare_with left.equip right.equip pos a trivial fuel

theorem compared (base s h o l r sp) :
    Terminal base s h o (Equal s l r o) (.mk (.binary .eq l r) sp)
      (some .bool) .bool (close base h l r sp) := by
  rintro ρ ps n p st d ⟨xs,ys,i,j,left,right,rfl,rfl⟩ pos a fuel
  unfold close
  rw [order_split left]
  exact compare_ready left.prepared right.prepared pos a fuel

end Pipeline.Surface.Tr.Fragment.TypedChain.Scoped
