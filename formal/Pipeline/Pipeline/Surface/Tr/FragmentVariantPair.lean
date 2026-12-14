import Pipeline.Surface.Tr.FragmentVariantFrame

/-! # Experimental F0019 / #248, actual traversal of variant equalities -/

namespace Pipeline.Surface.Tr.Fragment.Variant
open _root_.Surface _root_.Surface.Check Syntax LocalTail CoveredBody
open Mixed (within)

variable {st t : St} {s : Schema} {owner key : String} {h : Header} {p q sp : Span}
  {e l r : SExpr} {sel : Bool} {w u v : Writes} {n a b d id eid : Nat} {ns : List String}

private theorem has_ctor {x : Ident} {env} (hit : Bare s env x owner sel) (tables : Tables s st) :
    st.ctors.contains x.text = true := by
  have a := tables x.text
  have mem := hit.member
  cases eq : st.ctors.get? x.text with
  | none =>
    rw [eq] at a
    generalize owners s.enums x.text = os at a mem
    cases a
    contradiction
  | some hits =>
    rw [Std.HashMap.get?_eq_getElem?] at eq
    simp [Std.HashMap.contains_eq_isSome_getElem?,eq]

theorem path_probe {path env} (tree : Trace s env owner sel path) (basis : Basis s st)
    (d k : Nat) : (needsContextAt (k+1) (.mk (.path path) sp)).run st =
      .ok (Fragment.needsContext (d+1) (.mk (.path path) sp),st) := by
  cases tree with
  | @bare x p hit =>
    have mem := has_ctor hit basis.tables
    rw [needsContextAt]
    simp [Expr.k,pathText,usedCtorPath,usedCtor,Check.lookup,StateT.run_bind,
      basis.plain.cur,basis.plain.root,mem,Fragment.needsContext]
    rfl
  | @qualified a x p name mem =>
    have diff : a.text ++ "::" ++ x.text ≠ "None" := by
      intro eq
      have colon : ':' ∈ (a.text ++ "::" ++ x.text).toList := by
        simp [String.toList_append,show "::".toList = [':',':'] by rfl]
      rw [eq] at colon
      exact (by decide : ':' ∉ "None".toList) colon
    rw [needsContextAt]
    simp [Expr.k,pathText,usedCtorPath,Fragment.needsContext]
    rw [beq_eq_false_iff_ne.mpr diff]
    rfl

theorem Operand.probe (tree : Operand s h ns owner sel 15 e w n) (basis : Basis s st) :
    (needsContextAt checkDepth e).run st = .ok (Fragment.needsContext 15 e,st) ∧
    untypedLiteral e = false := by
  cases tree with
  | direct leaf => exact ⟨path_probe leaf basis 14 99999,rfl⟩
  | enclosed tail =>
    cases tail with
    | last leaf => exact ⟨path_probe leaf basis 13 99998,rfl⟩
    | step => exact ⟨rfl,rfl⟩

/-- State at a predicate operand. A later sibling needs both positive
lookups and misses. No type or resolution is preinstalled in its span. -/
structure Input (s : Schema) (h : Header) (ns : List String) (id : Nat) (p : Span) (st : St) : Prop where
  basis : Basis s st
  ctx : st.body.ctx = .fn
  live : Scope.Live h id ns [] st
  free : Agrees (Sequential.locals h ns) st
  scalar : Scalar s id st
  self : h.2.selfParam.isSome = true → StateLeaf st id (headerKey h) .selfValue st
  fresh : ∀ q, Inside p q → FreshType st (headerKey h) q
  empty : ∀ q, Inside p q → st.monoRes.get? (headerKey h,0,q.lo,q.hi) = none

def Apart (p q : Span) := ∀ r, Inside p r → ¬ Inside q r

theorem Input.restrict (a : Input s h ns id p st) (sub : Inside p q) : Input s h ns id q st :=
  {a with fresh := fun _ i => a.fresh _ (sub.trans i),empty := fun _ i => a.empty _ (sub.trans i)}

theorem Input.after (a : Input s h ns id p st) (keep : Frame q st t)
    (basis : Basis s t) (sep : Apart p q) : Input s h ns id p t := by
  refine ⟨basis,keep.body ▸ a.ctx,?_,?_,a.scalar.transfer keep.toStable,?_,?_,?_⟩
  · unfold Scope.Live Scope.access IntLet.inScope
    rw [keep.body]
    exact a.live
  · unfold Agrees
    rw [keep.body]
    exact a.free
  · intro has
    cases a.self has with
    | self yes ty => exact .self (keep.body ▸ yes) (keep.body ▸ ty)
  · intro r pos
    have eq := keep.outside r (sep r pos)
    have f := a.fresh r pos
    refine ⟨keep.record.trans f.record,keep.inMono.trans f.mono,keep.withinKey.trans f.within,?_,?_⟩
    · rw [basis.plain.cur,eq.ty,← a.basis.plain.cur,f.span]
    · rw [basis.plain.cur,eq.monoTy,← a.basis.plain.cur,f.instanceKey]
  · intro r pos
    exact ((keep.outside r (sep r pos)).monoRes _).trans (a.empty r pos)

theorem Tail.order {depth path ss k}
    (tree : Tail s h depth owner sel path sp ns ss w n)
    (loc : SuffixAt k p ss (.mk (.path path) sp)) : sp.lo ≤ path.span.lo := by
  induction tree generalizing k p with
  | last => exact loc.nil.tight.pathSpan.1
  | step b _ _ ih =>
    obtain ⟨_,_,_,_,r⟩ := Sequential.binding_at (b := b) loc
    exact ih r

/-- The prefix agrees with the numeric writes alone, including omissions. -/
def History (st t : St) (h : Header) (id : Nat) (owner : String) (eid : Nat)
    (e : SExpr) (w : Writes) :=
  ∃ path sp outer i, terminal e = some (path,sp,outer) ∧ Inside e.sp path.span ∧ Inside e.sp sp ∧
    Reads t (headerKey h) owner path sp eid i ∧
    (∀ cx : Cx, cx.key = headerKey h → {cx with st := t}.tyAtRec 0 e.sp = some (.def_ eid)) ∧
    ∀ q, Inside e.sp q → q.hi ≤ sp.lo → SameAt (finish id h st w) t q

theorem History.transfer {z m : St} (a : History st t h id owner eid e w)
    (cur : st.cur = z.cur) (mode : st.synthetic = z.synthetic)
    (before : ∀ q, Inside e.sp q → SameAt z st q)
    (types : m.types = t.types) (after : ∀ q, Inside e.sp q → SameAt t m q) :
    History z m h id owner eid e w := by
  obtain ⟨path,sp,outer,i,eq,l,r,hit,root,init⟩ := a
  have own : Inside e.sp e.sp := ⟨Nat.le_refl _,Nat.lt_of_le_of_lt l.1
    (Nat.lt_of_lt_of_le l.2.1 l.2.2),Nat.le_refl _⟩
  refine ⟨path,sp,outer,i,eq,l,r,⟨?_,fun cx k => ((after _ l).resolved cx).trans (hit.res cx k),
    fun cx k => ((after _ r).typed cx).trans (hit.ty cx k)⟩,
    fun cx k => ((after _ own).typed cx).trans (root cx k),fun q sub le => ?_⟩
  · rw [types]
    exact hit.layout
  · exact ((before _ sub).replay cur mode _ _ _ _).trans ((init _ sub le).trans (after _ sub))

private theorem origin {path pos outer i}
    (tree : Operand s h ns owner sel 15 e w n) (loc : Located e.sp e)
    (basis : Basis s st) (fresh : FreshType st (headerKey h) e.sp)
    (eq : terminal e = some (path,pos,outer))
    (hit : Reads (emit (finish id h st w) (headerKey h) path.span pos outer eid i)
      (headerKey h) owner path pos eid i) :
    History st (emit (finish id h st w) (headerKey h) path.span pos outer eid i)
      h id owner eid e w := by
  obtain ⟨l,r,_⟩ := tree.frame (i := i) loc eq st id eid
  refine ⟨path,pos,outer,i,eq,l,r,hit,?_,?_⟩
  · cases tree with
    | direct => cases eq; exact hit.ty
    | @enclosed depth path sp ss body q w n tail =>
      cases eq
      obtain ⟨_,_,_,lt,site⟩ := loc.suffix
      have fr := outer_fresh (eid := eid) (i := i) tail site lt fresh id
      have f := write_frame (tail.bounds site).1.1.inside (tail.bounds site).1.2.1 st id (headerKey h)
      let u := written (finish id h st w) (headerKey h) path.span pos eid i
      have zero : u.cur = 0 := by
        unfold u written saveType note
        split <;> exact f.cur.trans basis.plain.cur
      have mono : u.monoTy.get? (headerKey h,0,q.lo,q.hi) = none := by
        rw [← zero]
        exact fr.instanceKey
      intro cx k
      change {cx with st := saveType u (headerKey h) q (.def_ eid)}.tyAtRec 0 q = _
      unfold saveType
      rw [Std.HashMap.get?_eq_getElem?] at mono
      split <;> simp [Cx.tyAtRec,zero,k,mono]
  · intro q sub le
    have ne : q ≠ pos := by rintro rfl; exact Nat.not_le_of_gt r.2.1 le
    have order : pos.lo ≤ path.span.lo := by
      cases tree with
      | direct => cases eq; exact loc.pathSpan.1
      | enclosed tail =>
        cases eq
        obtain ⟨_,_,_,_,site⟩ := loc.suffix
        exact tail.order site
    have diff : q ≠ path.span := by
      intro same
      rw [same] at le
      exact Nat.not_le_of_gt l.2.1 (Nat.le_trans le order)
    have neq : q ≠ e.sp := by
      intro same
      rw [same] at le
      exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le r.2.1 r.2.2) le
    have write : SameAt (finish id h st w) (written (finish id h st w)
        (headerKey h) path.span pos eid i) q :=
      (SameAt.note_other _ diff _ _ _).trans (SameAt.type_other _ ne _ _)
    cases tree with
    | direct => cases eq; exact write
    | enclosed => cases eq; exact write.trans (SameAt.type_other _ neq _ _)

theorem identical (st : St) (p : Span) : SameAt st st p := ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem Operand.one (tree : Operand s h ns owner sel 15 e w n) (loc : Located p e)
    (a : Input s h ns id e.sp st) (fuel : 6 * n ≤ d) :
    ∃ t eid, (exprAt (d+7) e (expect sel (.def_ eid))).run st = .ok ({ty := .def_ eid},t) ∧
      (exprInnerAt (d+6) e (expect sel (.def_ eid))).run st = .ok ({ty := .def_ eid},t) ∧
      st.names.get? owner = some (.def_ eid) ∧ Frame e.sp st t ∧ Basis s t ∧
      History st t h id owner eid e w := by
  have loc' : Located e.sp e := by cases e; exact loc.tight
  obtain ⟨path,pos,outer,eid,i,eq,run,inner,named,hit,kept,_⟩ := tree.runs
    (by decide) loc' a.basis a.ctx a.live a.free a.scalar a.self fuel a.fresh a.empty
  obtain ⟨l,r,f⟩ := tree.frame (i := i) loc' eq st id eid
  exact ⟨_,_,run,inner,named,f,kept,origin tree loc' a.basis (a.fresh _ (within loc')) eq hit⟩

/-- The order and framing argument needs only the runs and a
postcondition transportable across disjoint writes. -/
structure Side (s : Schema) (h : Header) (ns : List String) (owner : String) (id : Nat)
    (sel : Bool) (e : SExpr) (n : Nat) (post : St → St → Nat → Prop) : Prop where
  probe : ∀ {st}, Basis s st →
    (needsContextAt checkDepth e).run st = .ok (Fragment.needsContext 15 e,st) ∧
    untypedLiteral e = false
  one : ∀ {p st d}, Located p e → Input s h ns id e.sp st → 6 * n ≤ d →
    ∃ t eid, (exprAt (d+7) e (expect sel (.def_ eid))).run st = .ok ({ty := .def_ eid},t) ∧
      (exprInnerAt (d+6) e (expect sel (.def_ eid))).run st = .ok ({ty := .def_ eid},t) ∧
      st.names.get? owner = some (.def_ eid) ∧ Frame e.sp st t ∧ Basis s t ∧ post st t eid
  move : ∀ {st t z m eid}, post st t eid → st.cur = z.cur → st.synthetic = z.synthetic →
    (∀ q, Inside e.sp q → SameAt z st q) → m.types = t.types →
    (∀ q, Inside e.sp q → SameAt t m q) → post z m eid

theorem Operand.side (tree : Operand s h ns owner sel 15 e w n) (id) :
    Side s h ns owner id sel e n (fun st t eid => History st t h id owner eid e w) :=
  ⟨tree.probe,fun loc input fuel => tree.one loc input fuel,fun hist => hist.transfer⟩

variable {L R : St → St → Nat → Prop}

private theorem two (left : Side s h ns owner id false l a L)
    (right : Side s h ns owner id true r b R)
    (first : Located p l) (second : Located p r) (lr : Apart l.sp r.sp) (rl : Apart r.sp l.sp)
    (input : Input s h ns id p st) (fuel : 6 * max a b ≤ d) :
    ∃ t z eid, (exprAt (d+7) l none).run st = .ok ({ty := .def_ eid},t) ∧
      (exprAt (d+7) r (some (.def_ eid))).run t = .ok ({ty := .def_ eid},z) ∧
      (exprInnerAt (d+6) r (some (.def_ eid))).run t = .ok ({ty := .def_ eid},z) ∧
      st.names.get? owner = some (.def_ eid) ∧ Frame p st z ∧ Basis s z ∧
      L st z eid ∧ R st z eid ∧ SameAt st z p := by
  obtain ⟨t,eid,run,_,named,f,basis,hit⟩ :=
    left.one first (input.restrict (within first)) (d := d) (by omega)
  obtain ⟨z,j,outer,inner,other,g,last,saved⟩ := right.one second
    ((input.restrict (within second)).after f basis rl) (d := d) (by omega)
  rw [f.names,named] at other
  cases other
  exact ⟨t,z,eid,run,outer,inner,named,(f.widen (within first)).trans (g.widen (within second)),
    last,left.move hit rfl rfl (fun _ _ => identical _ _) g.types (fun q i => g.outside q (lr q i)),
    right.move saved f.cur f.synthetic (fun q i => f.outside q (rl q i)) rfl (fun _ _ => identical _ _),
    (f.outside p (fun i => lr r.sp (i.trans (within second))
      ⟨Nat.le_refl _,(within second).2.1,Nat.le_refl _⟩)).trans
      (g.outside p (fun i => rl l.sp (i.trans (within first)) ⟨Nat.le_refl _,(within first).2.1,Nat.le_refl _⟩))⟩

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem pair_def_rhs (inner : (exprInnerAt (d+6) r (some (.def_ eid))).run st =
    .ok ({ty := .def_ eid},t)) :
    (pairRhsAt (d+7) {ty := .def_ eid} r).run st =
      .ok (({ty := .def_ eid},{ty := .def_ eid}),t) := by
  have sib : siblingTy (.def_ eid) = .def_ eid := by rw [siblingTy.eq_def]
  have no : needsCoerce (.def_ eid) (.def_ eid) = false := by
    rw [needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]
  rw [pairRhsAt]
  simp only [sib,StateT.run_bind,inner,ok_bind,pairCheckedV,expectTy,
    compatible_self,no,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  rfl

/-- The forward branch uses pairRhsAt and the inner entry. The reversed
branch uses two outer entries. Both yield source-order retained reads. -/
theorem pair_of_sides (left : Side s h ns owner id (rhsFirst 15 l r) l a L)
    (right : Side s h ns owner id (!rhsFirst 15 l r) r b R)
    (loc : Located p (.mk (.binary .eq l r) sp)) (input : Input s h ns id sp st)
    (fuel : 6 * max a b ≤ d) :
    ∃ t eid, (pairAt (d+8) l r).run st = .ok (({ty := .def_ eid},{ty := .def_ eid}),t) ∧
      st.names.get? owner = some (.def_ eid) ∧ Frame sp st t ∧ Basis s t ∧
      L st t eid ∧ R st t eid ∧ SameAt st t sp := by
  have place : Located sp l ∧ Located sp r ∧ l.sp.hi ≤ r.sp.lo := by
    cases l; cases r
    obtain ⟨x,y,_,sep,_⟩ := loc.tight.binary
    exact ⟨x,y,sep⟩
  obtain ⟨x,y,sep⟩ := place
  have lr : Apart l.sp r.sp := by intro q i j; unfold Inside at *; omega
  have rl : Apart r.sp l.sp := fun q j i => lr q i j
  obtain ⟨lc,ll⟩ := left.probe input.basis
  obtain ⟨rc,_⟩ := right.probe input.basis
  rw [pairAt]
  simp only [Check.needsContext,StateT.run_bind,rc,ok_bind,ll,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,lc]
  cases dir : rhsFirst 15 l r
  · rw [dir] at left right
    obtain ⟨_,z,eid,run,_,inner,keep⟩ := two left right x y lr rl input fuel
    refine ⟨z,eid,?_,keep⟩
    unfold rhsFirst at dir
    simp only [dir,Bool.false_eq_true,↓reduceIte,StateT.run_bind,run,ok_bind,pair_def_rhs inner]
  · rw [dir] at left right
    obtain ⟨_,z,eid,run,outer,_,named,f,basis,hr,hl,root⟩ :=
      two right left y x rl lr input (d := d) (by omega)
    refine ⟨z,eid,?_,named,f,basis,hl,hr,root⟩
    unfold rhsFirst at dir
    simp only [dir,↓reduceIte,StateT.run_bind,run,ok_bind,outer]
    rfl

theorem pair (left : Operand s h ns owner (rhsFirst 15 l r) 15 l u a)
    (right : Operand s h ns owner (!rhsFirst 15 l r) 15 r v b)
    (loc : Located p (.mk (.binary .eq l r) sp)) (input : Input s h ns id sp st)
    (fuel : 6 * max a b ≤ d) :
    ∃ t eid, (pairAt (d+8) l r).run st = .ok (({ty := .def_ eid},{ty := .def_ eid}),t) ∧
      st.names.get? owner = some (.def_ eid) ∧ Frame sp st t ∧ Basis s t ∧
      History st t h id owner eid l u ∧ History st t h id owner eid r v ∧ SameAt st t sp :=
  pair_of_sides (left.side id) (right.side id) loc input fuel

end Pipeline.Surface.Tr.Fragment.Variant
