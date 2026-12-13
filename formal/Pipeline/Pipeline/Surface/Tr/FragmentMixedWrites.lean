import Pipeline.Surface.Tr.FragmentMixedInputs

/-! # Experimental F0019 / #248, ordered heterogeneous recordings -/

namespace Pipeline.Surface.Tr.Fragment.Mixed
open _root_.Surface _root_.Surface.Check CoveredBody

variable {s : Schema} {h : Header} {id : Nat} {st t : St} {ps qs : TypeWrites} {key : String}

def save (id : Nat) (key : String) (st : St) (ps : TypeWrites) : St :=
  ps.foldr (fun w t => saveType t key w.1 (w.2.ty id)) st

theorem frame (id : Nat) (key : String) (st : St) (ps : TypeWrites) :
    let t := save id key st ps
    t.cur = st.cur ∧ t.synthetic = st.synthetic ∧ t.types = st.types ∧
      t.typeUnits = st.typeUnits ∧ t.body = st.body := by
  induction ps with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons w ps ih =>
    change let t := saveType (save id key st ps) key w.1 (w.2.ty id)
           t.cur = _ ∧ t.synthetic = _ ∧ t.types = _ ∧ t.typeUnits = _ ∧ t.body = _
    unfold saveType
    split <;> exact ih

theorem untouched {p} (fr : FreshType st key p) (sep : ∀ w ∈ ps, p ≠ w.1) (id : Nat) :
    FreshType (save id key st ps) key p := by
  induction ps with
  | nil => exact fr
  | cons w ps ih =>
    obtain ⟨ne,more⟩ := List.forall_mem_cons.mp sep
    have f := ih more
    have diff : ¬ (w.1.lo = p.lo ∧ w.1.hi = p.hi) := by
      rintro ⟨a,b⟩
      apply ne
      cases p; cases w with | mk q k => cases q; simp_all
    change FreshType (saveType (save id key st ps) key w.1 _) key p
    unfold saveType
    split <;> refine ⟨f.record,f.mono,f.within,?_,?_⟩ <;>
      simp only [Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq, diff, and_false,
        ↓reduceIte,f.span,f.instanceKey]

structure Ready (s : Schema) (h : Header) (id : Nat) (st : St) (ps : TypeWrites) : Prop where
  scalar : Scalar s id st
  self : h.2.selfParam.isSome = true → StateLeaf st id (headerKey h) .selfValue st
  distinct : Distinct ps
  fresh : ∀ w ∈ ps, FreshType st (headerKey h) w.1

theorem Ready.cons {w} (a : Ready s h id st (w :: ps)) :
    FreshType (save id (headerKey h) st ps) (headerKey h) w.1 ∧ Ready s h id st ps := by
  obtain ⟨ne,more⟩ := List.pairwise_cons.mp a.distinct
  obtain ⟨fr,rest⟩ := List.forall_mem_cons.mp a.fresh
  exact ⟨untouched fr ne id, a.scalar,a.self,more,rest⟩

theorem Ready.append (a : Ready s h id st (qs ++ ps)) :
    Ready s h id st ps ∧ Ready s h id (save id (headerKey h) st ps) qs := by
  obtain ⟨right,left,sep⟩ := List.pairwise_append.mp a.distinct
  obtain ⟨fr,fl⟩ := List.forall_mem_append.mp a.fresh
  obtain ⟨_,_,types,_,body⟩ := frame id (headerKey h) st ps
  refine ⟨⟨a.scalar,a.self,left,fl⟩,⟨?_,?_,right,fun w m => untouched (fr w m) (sep w m) id⟩⟩
  · obtain ⟨label,fields,slot⟩ := a.scalar.layout
    exact ⟨label,fields,by rw [types,slot]⟩
  · intro has
    cases a.self has with
    | self present ty => exact .self (by rw [body,present]) (by rw [body,ty])

private def push (st : St) : St :=
  {st with body := {st.body with scopes := [] :: st.body.scopes}}

private theorem scope (id : Nat) (key : String) (st : St) (ps : TypeWrites) :
    save id key (push st) ps = push (save id key st ps) := by
  induction ps with
  | nil => rfl
  | cons w ps ih =>
    change saveType (save id key (push st) ps) key w.1 _ =
      push (saveType (save id key st ps) key w.1 _)
    rw [ih]
    generalize save id key st ps = t
    cases syn : t.synthetic <;> simp [push,saveType,syn]

theorem Ready.group {d e want} (a : Ready s h id st ps) (outer : Span)
    (run : ∀ u, Ready s h id u ps →
      (exprAt d e want).run u = .ok ({ty := .bool}, save id (headerKey h) u ps)) :
    (blockAt (d+1) (.mk [] e outer) want).run st =
      .ok ({ty := .bool}, save id (headerKey h) st ps) := by
  have ready : Ready s h id (push st) ps := by
    refine ⟨⟨a.scalar.layout⟩,?_,a.distinct,?_⟩
    · intro has
      cases a.self has with | self present ty => exact .self present ty
    · intro w m
      obtain ⟨b,c,d,f,g⟩ := a.fresh w m
      exact ⟨b,c,d,f,g⟩
  have sub := run _ ready
  have catch_run {act : Check.M V} {k : Check.Diag → Check.M V} {t : St} :
      (tryCatch act k).run t = tryCatch (act.run t) (fun diag => (k diag).run t) := rfl
  rw [scope] at sub
  unfold push at sub
  rw [blockAt]
  simp only [Check.scope, enter, leave, StateT.run_bind, StateT.run_modify,
    pure_bind, catch_run, List.forIn_nil, StateT.run_pure, sub]
  rfl

end Pipeline.Surface.Tr.Fragment.Mixed
