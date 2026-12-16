import Pipeline.Surface.Tr.FragmentVariantPair

/-! # Experimental F0019 / #248, closing a variant equality predicate -/

namespace Pipeline.Surface.Tr.Fragment.Variant
open _root_.Surface _root_.Surface.Check Syntax LocalTail CoveredBody

variable {st t : St} {s : Schema} {owner : String} {h : Header} {hs : List Header}
  {p sp outer : Span} {l r : SExpr} {u v : Writes} {a b d id eid : Nat}

structure Equality (s : Schema) (h : Header) (owner : String) (l r : SExpr)
    (sp outer : Span) (u v : Writes) (a b : Nat) : Prop where
  shape : h.2.body = .mk [] (.mk (.binary .eq l r) sp) outer
  kind : h.2.kind = .fn
  left : Operand s h [] owner (rhsFirst 15 l r) 15 l u a
  right : Operand s h [] owner (!rhsFirst 15 l r) 15 r v b
  lim : max a b + 1 ≤ 272

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem bool_of_pair
    (run : (pairAt (d+8) l r).run st =
      .ok (({ty := .def_ eid},{ty := .def_ eid}),t))
    (slot : FreshType t (headerKey h) sp) :
    (exprAt (d+13) (.mk (.binary .eq l r) sp) (some .bool)).run st =
      .ok ({ty := .bool},saveType t (headerKey h) sp .bool) := by
  have body : (exprBodyAt (d+11) (.mk (.binary .eq l r) sp) (some .bool)).run
      st = .ok ({ty := .bool},t) := by
    rw [exprBodyAt] <;> try solve | simp
    simp only [Expr.k]
    simp only [binaryAt.eq_def, defaultBinaryAt.eq_def]
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte,StateT.run_bind,run,ok_bind]
    rw [binaryValuesAt]
    rfl
  exact (fresh_bool_step (d := d+10) slot (by simp [Expr.k]) (.inr rfl) body).1

private theorem close_pair
    (run : (pairAt (d+8) l r).run (IntLet.inScope [] st) =
      .ok (({ty := .def_ eid},{ty := .def_ eid}),t))
    (slot : FreshType t (headerKey h) sp) (outer : Span) :
    (blockAt (d+14) (.mk [] (.mk (.binary .eq l r) sp) outer) (some .bool)).run st =
      .ok ({ty := .bool},{saveType t (headerKey h) sp .bool with
        body := {(saveType t (headerKey h) sp .bool).body with
          scopes := (saveType t (headerKey h) sp .bool).body.scopes.tail}}) := by
  have expr := bool_of_pair run slot
  have catch_run {act : Check.M V} {k : Check.Diag → Check.M V} {z : St} :
      (tryCatch act k).run z = tryCatch (act.run z) (fun diag => (k diag).run z) := rfl
  unfold IntLet.inScope at expr
  rw [blockAt]
  simp only [scope,Check.enter,leave,StateT.run_bind,StateT.run_modify,pure_bind,catch_run,
    List.forIn_nil,StateT.run_pure,expr]
  rfl

theorem Equality.input (eq : Equality s h owner l r sp outer u v a b)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (basis : Basis s st) :
    Input s h [] id sp (IntLet.inScope [] (enterBody id h st)) := by
  have loc := ((ready.inputs h (.head _)).1.tail eq.shape).span
  have b := basis.plain
  refine ⟨⟨basis.tables.transfer rfl rfl rfl,⟨b.cur,b.root,b.subs,b.structs,b.types⟩,
    basis.uses,basis.empty⟩,?_,Scope.start h id st,enter h id st,
    ⟨scalar.layout,scalar.concrete⟩,fun has => .self has ?_,?_,?_⟩
  · simp [IntLet.inScope,enterBody,bodyContext,eq.kind]
  · simp [IntLet.inScope,enterBody,bodyContext,has]
  · intro q sub
    obtain ⟨i,j,k,x,y⟩ := ready.fresh (.head _) (loc.trans sub)
    exact ⟨i,j,k,x,y⟩
  · exact fun q sub => (ready.clear h (.head _) q (loc.trans sub)).monoRes _

theorem Frame.suffix (f : Frame h.2.span (IntLet.inScope [] (enterBody id h st)) t)
    (ready : LoopReady s id (h :: hs) st) (b : PlainScope t) :
    let mid := {leaveBody st t with cur := 0}
    LoopReady s id hs mid ∧ ∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid := by
  let mid := {leaveBody st t with cur := 0}
  have stable : Stable st mid :=
    ⟨f.units,f.model,f.specs,f.calls,f.defs,f.types,f.effects,f.opaqueTys,f.wants,f.mono,
      f.refs,f.pending,f.record,f.inMono,f.dispatch,f.fields⟩
  obtain ⟨first,rest⟩ := List.pairwise_cons.mp ready.ordered
  refine ⟨⟨⟨⟨rfl,b.root,b.subs,b.structs,b.types⟩,ready.scope.other,?_,?_⟩,
    stable.pending.trans ready.pending,stable.record.trans ready.record,
    stable.inMono.trans ready.mono,rest,?_,?_⟩,?_⟩
  · rw [show mid.names = st.names from f.names,ready.scope.hit]
  · rw [stable.types]
    exact ready.scope.layout
  · intro k mem
    rw [stable.calls,stable.defs]
    exact ready.inputs k (.tail _ mem)
  · intro k mem q pos
    have old := ready.clear k (.tail _ mem) q pos
    have next := first k mem
    have e := f.outside q (fun bad => by unfold Inside at *; omega)
    exact ⟨e.ty.trans old.ty,e.res.trans old.res,fun j => (e.monoTy j).trans (old.monoTy j),
      fun j => (e.monoRes j).trans (old.monoRes j)⟩
  · intro cut le
    have g := f.earlier le
    exact ⟨stable,g.ty,g.res,g.monoTy,g.monoRes⟩

theorem children (loc : Located p (.mk (.binary .eq l r) sp)) :
    Located sp l ∧ Located sp r ∧
    (∀ q, Inside l.sp q → q ≠ sp) ∧ (∀ q, Inside r.sp q → q ≠ sp) := by
  cases l; cases r
  obtain ⟨x,y,_,sep,_⟩ := loc.tight.binary
  have i := x.span
  have j := y.span
  refine ⟨x,y,?_,?_⟩ <;> rintro _ sub rfl <;> simp only [Expr.sp,Inside] at * <;> omega

/-- Keep the raw tables as well as the source-indexed lookup facts. -/
structure Unchanged (st t : St) : Prop where
  names : t.names = st.names
  ctors : t.ctors = st.ctors
  consts : t.consts = st.consts

theorem Unchanged.trans {z} (a : Unchanged st t) (b : Unchanged t z) : Unchanged st z :=
  ⟨b.names.trans a.names,b.ctors.trans a.ctors,b.consts.trans a.consts⟩

theorem Equality.advance (eq : Equality s h owner l r sp outer u v a b)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (basis : Basis s st)
    (ds : List Check.Diag) :
    ∃ mid eid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Unchanged st mid ∧
      st.names.get? owner = some (.def_ eid) ∧
      History (enterBody id h st) mid h id owner eid l u ∧
      History (enterBody id h st) mid h id owner eid r v := by
  obtain ⟨placed,_,sig,hit,_⟩ := ready.inputs h (.head _)
  have loc := placed.tail eq.shape
  obtain ⟨_,_,ln,rn⟩ := children loc
  have input := eq.input ready scalar basis
  obtain ⟨t,eid,run,named,frame,kept,left,right,root⟩ :=
    pair eq.left eq.right loc input (d := 99986) (by have := eq.lim; omega)
  have own : Inside sp sp := ⟨Nat.le_refl _,loc.span.2.1,Nat.le_refl _⟩
  let z := saveType t (headerKey h) sp .bool
  have f := (frame.trans (type_frame t own (headerKey h) .bool)).widen loc.span
  have slot : FreshType t (headerKey h) sp := by
    have fresh := input.fresh _ own
    refine ⟨frame.record.trans fresh.record,frame.inMono.trans fresh.mono,
      frame.withinKey.trans fresh.within,?_,?_⟩
    · rw [kept.plain.cur,root.ty,← input.basis.plain.cur,fresh.span]
    · rw [kept.plain.cur,root.monoTy,← input.basis.plain.cur,fresh.instanceKey]
  have block := close_pair run slot outer
  let mid := {leaveBody st z with cur := 0}
  have b : PlainScope z := by
    have c := kept.plain
    unfold z saveType
    split <;> exact ⟨c.cur,c.root,c.subs,c.structs,c.types⟩
  obtain ⟨tail,prior⟩ := f.suffix ready b
  have after (q) (ne : q ≠ sp) : SameAt t mid q := by
    obtain ⟨i,j,k,m⟩ := SameAt.type_other t ne (headerKey h) .bool
    exact ⟨i,j,k,m⟩
  have types : mid.types = t.types := (type_frame t own (headerKey h) .bool).types
  have pre : ∀ q, SameAt (enterBody id h st) (IntLet.inScope [] (enterBody id h st)) q :=
    fun _ => ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  refine ⟨mid,eid,?_,tail,rfl,f.typeUnits,prior,
    ⟨f.names,f.ctors,f.consts⟩,named,
    left.transfer rfl rfl (fun q _ => pre q) types (fun q i => after q (ln q i)),
    right.transfer rfl rfl (fun q _ => pre q) types (fun q i => after q (rn q i))⟩
  rw [bodyLoop_cons ready.scope sig hit]
  simp only [checkBody,eq.kind,Check.block,eq.shape,StateT.run_bind]
  rw [show checkDepth = 99986+14 from rfl,block]
  rfl

end Pipeline.Surface.Tr.Fragment.Variant
