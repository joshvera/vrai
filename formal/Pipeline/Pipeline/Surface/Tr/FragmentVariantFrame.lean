import Pipeline.Surface.Tr.FragmentVariantInputs

/-! # Experimental F0019 / #248, framing sibling operands in either order -/

namespace Pipeline.Surface.Tr.Fragment.Variant
open _root_.Surface _root_.Surface.Check Syntax LocalTail

/-- Compare the raw tables, including absence under every synthetic key.
The selected entry alone would be insufficient to justify insertIfNew. -/
structure SameAt (st t : St) (p : Span) : Prop where
  ty : t.tyAt.get? (0,p.lo,p.hi) = st.tyAt.get? (0,p.lo,p.hi)
  res : t.resAt.get? (0,p.lo,p.hi) = st.resAt.get? (0,p.lo,p.hi)
  monoTy : ∀ k, t.monoTy.get? (k,0,p.lo,p.hi) = st.monoTy.get? (k,0,p.lo,p.hi)
  monoRes : ∀ k, t.monoRes.get? (k,0,p.lo,p.hi) = st.monoRes.get? (k,0,p.lo,p.hi)

structure Frame (p : Span) (st t : St) : Prop extends Stable st t where
  names : t.names = st.names
  ctors : t.ctors = st.ctors
  consts : t.consts = st.consts
  typeUnits : t.typeUnits = st.typeUnits
  cur : t.cur = st.cur
  withinKey : t.within = st.within
  synthetic : t.synthetic = st.synthetic
  body : t.body = st.body
  outside : ∀ q, ¬ Inside p q → SameAt st t q

variable {p q r : Span} {st t z : St} {s : Schema} {key owner : String} {id eid : Nat}

theorem SameAt.trans (a : SameAt st t p) (b : SameAt t z p) : SameAt st z p :=
  ⟨b.ty.trans a.ty,b.res.trans a.res,fun k => (b.monoTy k).trans (a.monoTy k),
    fun k => (b.monoRes k).trans (a.monoRes k)⟩

theorem Frame.trans (a : Frame p st t) (b : Frame p t z) : Frame p st z :=
  ⟨a.toStable.trans b.toStable,b.names.trans a.names,b.ctors.trans a.ctors,b.consts.trans a.consts,
    b.typeUnits.trans a.typeUnits,b.cur.trans a.cur,b.withinKey.trans a.withinKey,
    b.synthetic.trans a.synthetic,b.body.trans a.body,
    fun q ne => (a.outside q ne).trans (b.outside q ne)⟩

theorem Frame.widen (a : Frame p st t) (sub : Inside q p) : Frame q st t :=
  {a with outside := fun r ne => a.outside r (fun i => ne (sub.trans i))}

theorem Frame.refl (p : Span) (st : St) : Frame p st st :=
  ⟨by constructor <;> rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    fun _ _ => ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩⟩

theorem Frame.earlier (a : Frame p st t) {cut} (le : cut ≤ p.lo) : Earlier cut st t := by
  have point (r : Span) (lt : r.lo < cut) := a.outside r
    (fun sub => Nat.not_le_of_gt lt (Nat.le_trans le sub.1))
  exact ⟨a.toStable,fun r lt => (point r lt).ty,fun r lt => (point r lt).res,
    fun r lt => (point r lt).monoTy,fun r lt => (point r lt).monoRes⟩

private theorem different (sub : Inside p q) (ne : ¬ Inside p r) :
    ¬ (q.lo = r.lo ∧ q.hi = r.hi) := by
  rintro ⟨lo,hi⟩
  apply ne
  unfold Inside at *
  omega

theorem type_frame (st : St) (sub : Inside p q) (key ty) :
    Frame p st (saveType st key q ty) := by
  unfold saveType
  split <;> refine ⟨by constructor <;> rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun r ne => ?_⟩ <;>
    constructor <;> first | rfl | simp only [Std.HashMap.get?_insert,beq_iff_eq,Prod.mk.injEq,
      different sub ne,and_false,↓reduceIte,implies_true]

private theorem res_frame (st : St) (sub : Inside p q) (key : String) (v : Res) :
    Frame p st (if st.synthetic then
      {st with monoRes := st.monoRes.insertIfNew (key,st.cur,q.lo,q.hi) v,
               resClash := st.afterRes (some key) st.cur q.lo q.hi v}
      else {st with resAt := st.resAt.insert (st.cur,q.lo,q.hi) v,
                    resClash := st.afterRes none st.cur q.lo q.hi v}) := by
  split <;> refine ⟨by constructor <;> rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun r ne => ?_⟩ <;>
    constructor <;> first | rfl | simp only [Std.HashMap.get?_eq_getElem?,
      Std.HashMap.getElem?_insertIfNew,Std.HashMap.getElem?_insert,beq_iff_eq,Prod.mk.injEq,
      different sub ne,and_false,false_and,↓reduceIte,implies_true]

theorem write_frame {ps : TypeWrites} {xs : LocalWrites}
    (types : ∀ a ∈ ps, Inside p a.1) (paths : ∀ x ∈ xs, Inside p x.1) (st id key) :
    Frame p st (Mixed.write id key st ps xs) := by
  induction ps with
  | nil =>
    induction xs with
    | nil => exact .refl _ _
    | cons a xs ih =>
      obtain ⟨sub,rest⟩ := List.forall_mem_cons.mp paths
      exact (ih rest).trans (res_frame _ sub key (.local_ a.2))
  | cons a ps ih =>
    obtain ⟨sub,rest⟩ := List.forall_mem_cons.mp types
    exact (ih rest).trans (type_frame _ sub key (a.2.ty id))

theorem Operand.frame {h ns sel depth e w n path sp outer i}
    (tree : Operand s h ns owner sel depth e w n) (loc : Located p e)
    (endpt : terminal e = some (path,sp,outer)) (st id eid) :
    Inside p path.span ∧ Inside p sp ∧
    Frame p st (emit (finish id h st w) (headerKey h) path.span sp outer eid i) := by
  cases tree with
  | direct =>
    cases endpt
    exact ⟨loc.pathSpan,loc.span,(res_frame st loc.pathSpan _ (.ctor (.def_ eid) i)).trans
      (type_frame _ loc.span _ (.def_ eid))⟩
  | enclosed tail =>
    cases endpt
    obtain ⟨_,_,sub,_,site⟩ := loc.suffix
    obtain ⟨fit,ty,res,_⟩ := tail.bounds site
    have ab := loc.span.trans sub
    have frame := (write_frame fit.1.inside fit.2.1 st id (headerKey h)).widen ab
    exact ⟨ab.trans res,ab.trans ty,((frame.trans
      (res_frame _ (ab.trans res) _ (.ctor (.def_ eid) i))).trans
      (type_frame _ (ab.trans ty) _ (.def_ eid))).trans (type_frame _ loc.span _ (.def_ eid))⟩


/-- A pointwise comparison can be replayed under identical writes even
when earlier siblings have changed other slots in the same maps. -/
theorem SameAt.update (a : SameAt st t p) (cur : t.cur = st.cur)
    (syn : t.synthetic = st.synthetic) (key : String) (q : Span) (v : Res) :
    let put := fun (u : St) => if u.synthetic then
      {u with monoRes := u.monoRes.insertIfNew (key,u.cur,q.lo,q.hi) v,
              resClash := u.afterRes (some key) u.cur q.lo q.hi v}
      else {u with resAt := u.resAt.insert (u.cur,q.lo,q.hi) v,
                   resClash := u.afterRes none u.cur q.lo q.hi v}
    SameAt (put st) (put t) p := by
  dsimp only
  rw [syn,cur]
  split
  · refine ⟨a.ty,a.res,a.monoTy,fun k => ?_⟩
    by_cases eq : (key,st.cur,q.lo,q.hi) = (k,0,p.lo,p.hi)
    · have atKey := a.monoRes k
      rw [Std.HashMap.get?_eq_getElem?] at atKey
      simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew,eq,
        Std.HashMap.mem_iff_isSome_getElem?,atKey]
    · simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew,
        beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,false_and,↓reduceIte]
      exact a.monoRes k
  · exact ⟨a.ty,by simp only [Std.HashMap.get?_insert,a.res],a.monoTy,a.monoRes⟩

theorem SameAt.mark (a : SameAt st t p) (cur : t.cur = st.cur)
    (syn : t.synthetic = st.synthetic) (key q ty) :
    SameAt (saveType st key q ty) (saveType t key q ty) p := by
  unfold saveType
  rw [syn,cur]
  split <;> refine ⟨?_,a.res,fun k => ?_,a.monoRes⟩ <;>
    first | exact a.ty | exact a.monoTy _ | simp only [Std.HashMap.get?_insert,a.ty,a.monoTy]

theorem SameAt.replay (a : SameAt st t p) (cur : t.cur = st.cur) (syn : t.synthetic = st.synthetic)
    (id key ps xs) :
    SameAt (Mixed.write id key st ps xs) (Mixed.write id key t ps xs) p := by
  induction ps with
  | nil =>
    induction xs with
    | nil => exact a
    | cons z xs ih =>
      exact ih.update (((Mixed.local_frame _ _ _).1.trans cur).trans (Mixed.local_frame _ _ _).1.symm)
        (((Mixed.local_frame _ _ _).2.1.trans syn).trans (Mixed.local_frame _ _ _).2.1.symm)
        key z.1 (.local_ z.2)
  | cons z ps ih =>
    have pos (u : St) : (Mixed.write id key u ps xs).cur = u.cur ∧
        (Mixed.write id key u ps xs).synthetic = u.synthetic :=
      ⟨(Mixed.frame _ _ _ _).1.trans (Mixed.local_frame _ _ _).1,
       (Mixed.frame _ _ _ _).2.1.trans (Mixed.local_frame _ _ _).2.1⟩
    exact ih.mark (((pos t).1.trans cur).trans (pos st).1.symm)
      (((pos t).2.trans syn).trans (pos st).2.symm) key z.1 (z.2.ty id)


theorem SameAt.type_other (st : St) (ne : p ≠ q) (key ty) : SameAt st (saveType st key q ty) p := by
  have diff : ¬ (q.lo = p.lo ∧ q.hi = p.hi) := by cases p; cases q; simp_all; omega
  unfold saveType
  split <;> constructor <;> first | rfl | simp only [Std.HashMap.get?_insert,beq_iff_eq,
    Prod.mk.injEq,diff,and_false,↓reduceIte,implies_true]

theorem SameAt.note_other (st : St) (ne : p ≠ q) (key eid i) : SameAt st (note st key q eid i) p := by
  have diff : ¬ (q.lo = p.lo ∧ q.hi = p.hi) := by cases p; cases q; simp_all; omega
  unfold note
  split <;> constructor <;> first | rfl | simp only [Std.HashMap.get?_eq_getElem?,
    Std.HashMap.getElem?_insertIfNew,Std.HashMap.getElem?_insert,beq_iff_eq,Prod.mk.injEq,
    diff,and_false,false_and,↓reduceIte,implies_true]

theorem SameAt.resolved (a : SameAt st t p) (cx : Cx) :
    {cx with st := t}.resAtRec 0 p = {cx with st := st}.resAtRec 0 p := by
  simp only [Cx.resAtRec,a.res,a.monoRes]

theorem SameAt.typed (a : SameAt st t p) (cx : Cx) :
    {cx with st := t}.tyAtRec 0 p = {cx with st := st}.tyAtRec 0 p := by
  simp only [Cx.tyAtRec,a.ty,a.monoTy]

end Pipeline.Surface.Tr.Fragment.Variant
