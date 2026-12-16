import Pipeline.Surface.Tr.FragmentVariant

/-! # Experimental F0019 / #248, typed path writes in the actual scope -/

namespace Pipeline.Surface.Tr.Fragment.Variant
open _root_.Surface _root_.Surface.Check
open IntLet (inScope)

variable {s : Schema} {x : Ident} {owner key : String} {id i d : Nat} {st t : St}
  {env : Env} {selected : Bool} {sp p : Span} {path : _root_.Surface.Path}

def note (st : St) (key : String) (p : Span) (id i : Nat) : St :=
  let r := Res.ctor (.def_ id) i
  if st.synthetic then
    {st with monoRes := st.monoRes.insertIfNew (key,st.cur,p.lo,p.hi) r,
             resClash := st.afterRes (some key) st.cur p.lo p.hi r}
  else
    {st with resAt := st.resAt.insert (st.cur,p.lo,p.hi) r,
             resClash := st.afterRes none st.cur p.lo p.hi r}

def written (st : St) (key : String) (p sp : Span) (id i : Nat) :=
  saveType (note st key p id i) key sp (.def_ id)

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

/-- The inner entry records the type. The outer entry checks the identical
expected type when selected, without inserting a coercion. -/
theorem record {e : SExpr} (fresh : FreshType t key e.sp) (plain : ∀ y, e.k ≠ .set [y])
    (run : (exprBodyAt d e (expect selected (.def_ id))).run st = .ok ({ty := .def_ id},t)) :
    let after := saveType t key e.sp (.def_ id)
    (exprAt (d+2) e (expect selected (.def_ id))).run st = .ok ({ty := .def_ id},after) ∧
    (exprInnerAt (d+1) e (expect selected (.def_ id))).run st = .ok ({ty := .def_ id},after) := by
  dsimp only
  suffices inner : (exprInnerAt (d+1) e (expect selected (.def_ id))).run st =
      .ok ({ty := .def_ id},saveType t key e.sp (.def_ id)) by
    refine ⟨?_,inner⟩
    rw [exprAt,StateT.run_bind,inner,ok_bind]
    cases selected with
    | false => rfl
    | true =>
      have no : needsCoerce (.def_ id) (.def_ id) = false := by
        rw [needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]
      simp only [expect,↓reduceIte]
      unfold expectedV
      dsimp only
      split
      · rename_i y bad
        exact (plain _ bad).elim
      simp only [expectTy,compatible_self,no,coerce,V.negative,Bool.not_false,Bool.false_eq_true,
        ↓reduceIte,StateT.run_bind,StateT.run_get,pure_bind,Option.map_none,Option.getD_none,
        Bool.and_false,ite_self]
      split <;> first | rfl | split <;> first | rfl | split <;> rfl
  rw [exprInnerAt.eq_def]
  dsimp only
  rw [StateT.run_bind,run,ok_bind]
  cases syn : t.synthetic <;>
    simp only [StateT.run_bind,StateT.run_get,StateT.run_pure,StateT.run_set,pure_bind,
      fresh.record,fresh.mono,fresh.within,syn,Bool.false_or,Bool.true_and,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,↓reduceIte,Check.unit,fresh.span,fresh.instanceKey,
      saveType] <;> rfl

private theorem bare_run (d : Nat) (p : Span) (b : Basis s st) (ctx : st.body.ctx = .fn)
    (tree : Bare s env x owner selected) (free : Agrees env st)
    (entry : Entry st x.text owner id i)
    (unique : selected = false → st.ctors.get? x.text = some [(id,i)])
    (fr : FreshType st key sp) :
    (pathExprAt (d+2) ⟨[x],p⟩ (expect selected (.def_ id))).run st =
      .ok ({ty := .def_ id},note st key p id i) := by
  obtain ⟨ds,layout,found,tag⟩ := entry.layout
  obtain ⟨lt,slot⟩ := Array.getElem?_eq_some_iff.mp layout
  obtain ⟨bound,atI⟩ := List.getElem?_eq_some_iff.mp tag
  have miss := free _ tree.absent
  simp only [pathExprAt, resolveCtorAt]
  simp only [Check.lookup,scopedPath,scopedPath.go,StateT.run_bind,StateT.run_get,StateT.run_pure,
    pure_bind,miss,b.plain.cur,b.plain.root,String.empty_append,b.empty,Std.HashMap.contains_empty,
    ctx,ctxIsModelConst,Bool.false_eq_true,↓reduceIte]
  cases selected
  all_goals
    have guardHit := fun h => (tree.unique h).1
    first
    | have other := guardHit rfl
      simp only [expect,Bool.false_eq_true,↓reduceIte,beq_eq_false_iff_ne.mpr other.1,
        beq_eq_false_iff_ne.mpr other.2,Bool.false_or,StateT.run_bind,StateT.run_get,pure_bind,unique rfl]
    | simp only [expect,↓reduceIte,variantCtors,defOf,StateT.run_bind,StateT.run_get,
        StateT.run_pure,pure_bind,getElem!_pos st.types id lt,slot,found]
  all_goals
    cases syn : st.synthetic <;>
      simp only [variantCtors,defOf,StateT.run_pure,StateT.run_bind,StateT.run_get,pure_bind,
        getElem!_pos st.types id lt,slot,Option.getD_some,getElem!_pos (tagLayout ds) i bound,
        atI,List.isEmpty_nil,Bool.not_true,noteRes,fr.record,fr.mono,fr.within,syn,
        Bool.false_or,Bool.false_eq_true,↓reduceIte,note] <;> rfl

private theorem qualified_run (d : Nat) (p : Span) (a : Ident) (b : Basis s st)
    (entry : Entry st x.text a.text id i) (selected : Bool) (fr : FreshType st key sp) :
    (pathExprAt (d+2) ⟨[a,x],p⟩ (expect selected (.def_ id))).run st =
      .ok ({ty := .def_ id},note st key p id i) := by
  obtain ⟨ds,layout,found,tag⟩ := entry.layout
  obtain ⟨lt,slot⟩ := Array.getElem?_eq_some_iff.mp layout
  obtain ⟨bound,atI⟩ := List.getElem?_eq_some_iff.mp tag
  simp only [pathExprAt, resolveCtorAt]
  cases syn : st.synthetic <;>
    simp only [scopedPath,scopedPath.go,StateT.run_bind,StateT.run_get,StateT.run_pure,
      pure_bind,b.plain.cur,b.plain.root,b.uses,List.lookup_nil,String.empty_append,
      b.plain.types,Std.HashMap.contains_empty,entry.named,variantCtors,defOf,
      getElem!_pos st.types id lt,slot,found,Option.getD_some,getElem!_pos (tagLayout ds) i bound,
      atI,List.isEmpty_nil,Bool.not_true,noteRes,fr.record,fr.mono,fr.within,syn,
      Bool.false_or,Bool.false_eq_true,↓reduceIte,note] <;> rfl

/-- Neither branch guesses the owner from its payload type. -/
def spelling (p : _root_.Surface.Path) := (p.segments.getLast?.map (·.text)).getD ""

theorem Trace.runs (tree : Trace s env owner selected path) (basis : Basis s st)
    (free : Agrees env st) (ctx : st.body.ctx = .fn) (fr : FreshType st key sp) :
    ∃ id i, Entry st (spelling path) owner id i ∧ ∀ d : Nat,
      let e : SExpr := .mk (.path path) sp
      let after := written st key path.span sp id i
      (exprAt (d+5) e (expect selected (.def_ id))).run st = .ok ({ty := .def_ id},after) ∧
      (exprInnerAt (d+4) e (expect selected (.def_ id))).run st = .ok ({ty := .def_ id},after) := by
  suffices exec : ∃ id i, Entry st (spelling path) owner id i ∧ ∀ d : Nat,
      (pathExprAt (d+2) path (expect selected (.def_ id))).run st =
        .ok ({ty := .def_ id},note st key path.span id i) by
    obtain ⟨id,i,entry,run⟩ := exec
    refine ⟨id,i,entry,fun d => record (d := d+3) ?_ (by simp [Expr.k]) ?_⟩
    · unfold note
      dsimp only
      split <;> exact ⟨fr.record,fr.mono,fr.within,fr.span,fr.instanceKey⟩
    · rw [exprBodyAt.eq_def]
      simp only [Expr.k]
      exact run d
  cases tree with
  | @bare x p hit =>
    obtain ⟨id,i,entry,unique⟩ := hit.select basis.tables
    exact ⟨id,i,entry,fun d => bare_run d p basis ctx hit free entry unique fr⟩
  | @qualified a x p eq mem =>
    obtain ⟨id,i,entry⟩ := (basis.tables x.text).choose mem
    subst owner
    exact ⟨id,i,entry,fun d => qualified_run d p a basis entry selected fr⟩

structure Reads (st : St) (key owner : String) (path : _root_.Surface.Path)
    (sp : Span) (id i : Nat) : Prop where
  layout : ∃ ds, st.types[id]? = some ⟨owner,.variant (tagLayout ds)⟩ ∧
    (tagLayout ds)[i]? = some ⟨spelling path,[]⟩
  res : ∀ cx : Cx, cx.key = key →
    {cx with st := st}.resAtRec 0 path.span = some (.ctor (.def_ id) i)
  ty : ∀ cx : Cx, cx.key = key → {cx with st := st}.tyAtRec 0 sp = some (.def_ id)

theorem reads (entry : Entry st (spelling path) owner id i) (unit : st.cur = 0)
    (fr : FreshType st key sp)
    (empty : st.monoRes.get? (key,0,path.span.lo,path.span.hi) = none) :
    Reads (written st key path.span sp id i) key owner path sp id i := by
  obtain ⟨ds,slot,_,atI⟩ := entry.layout
  have fresh : (key,0,path.span.lo,path.span.hi) ∉ st.monoRes := by
    rw [Std.HashMap.get?_eq_getElem?] at empty
    simp [Std.HashMap.mem_iff_isSome_getElem?,empty]
  have instanceKey := fr.instanceKey
  rw [unit] at instanceKey
  refine ⟨⟨ds,?_,atI⟩,?_,?_⟩
  · cases syn : st.synthetic <;> simp only [written,saveType,note,syn,Bool.false_eq_true,↓reduceIte,slot]
  · intro cx eq
    rw [Std.HashMap.get?_eq_getElem?] at empty
    cases syn : st.synthetic <;>
      simp only [written,saveType,note,syn,Cx.resAtRec,eq,unit,Std.HashMap.get?_eq_getElem?,
        Std.HashMap.getElem?_insertIfNew,fresh,empty,not_false_eq_true,beq_self_eq_true,and_self,
        ↓reduceIte,Bool.false_eq_true,Option.orElse_none,Option.orElse_some,Std.HashMap.getElem?_insert]
  · intro cx eq
    rw [Std.HashMap.get?_eq_getElem?] at instanceKey
    cases syn : st.synthetic <;>
      simp [written,saveType,note,syn,Cx.tyAtRec,eq,unit,instanceKey]

theorem Reads.transfer {h : Header} (hit : Reads st key owner path sp id i)
    (keep : Positions.BodyAt h st t) (a : Syntax.Inside h.2.span path.span)
    (b : Syntax.Inside h.2.span sp) : Reads t key owner path sp id i := by
  refine ⟨?_,fun cx eq => (keep.res a cx).trans (hit.res cx eq),
    fun cx eq => (keep.ty b cx).trans (hit.ty cx eq)⟩
  rw [keep.keep.types]
  exact hit.layout

end Pipeline.Surface.Tr.Fragment.Variant
