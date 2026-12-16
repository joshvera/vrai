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

private theorem save_fields (id : Nat) (key : String) (st : St) (ps : TypeWrites) :
    (save id key st ps).plainFields = st.plainFields := by
  induction ps with
  | nil => rfl
  | cons w ps ih =>
    change (saveType (save id key st ps) key w.1 _).plainFields = _
    unfold saveType
    split <;> exact ih

theorem Ready.append (a : Ready s h id st (qs ++ ps)) :
    Ready s h id st ps ∧ Ready s h id (save id (headerKey h) st ps) qs := by
  obtain ⟨right,left,sep⟩ := List.pairwise_append.mp a.distinct
  obtain ⟨fr,fl⟩ := List.forall_mem_append.mp a.fresh
  obtain ⟨_,_,types,_,body⟩ := frame id (headerKey h) st ps
  refine ⟨⟨a.scalar,a.self,left,fl⟩,⟨?_,?_,right,fun w m => untouched (fr w m) (sep w m) id⟩⟩
  · obtain ⟨label,fields,slot⟩ := a.scalar.layout
    refine ⟨⟨label,fields,by rw [types,slot]⟩,?_⟩
    exact (save_fields id (headerKey h) st ps).trans a.scalar.concrete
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

variable {xs ys : LocalWrites}

def locals (key : String) (st : St) (xs : LocalWrites) : St :=
  xs.foldr (fun w t => saveLocal t key w.1 w.2) st

/-- Resolutions and types touch disjoint tables. Normalize their interleaving
without reordering writes to either table, including insertIfNew. -/
def write (id : Nat) (key : String) (st : St) (ps : TypeWrites) (xs : LocalWrites) : St :=
  save id key (locals key st xs) ps

theorem local_frame (key : String) (st : St) (xs : LocalWrites) :
    let t := locals key st xs
    t.cur = st.cur ∧ t.synthetic = st.synthetic ∧ t.body = st.body ∧
      t.tyAt = st.tyAt ∧ t.monoTy = st.monoTy := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons w xs ih =>
    change let t := saveLocal (locals key st xs) key w.1 w.2
           t.cur = _ ∧ t.synthetic = _ ∧ t.body = _ ∧ t.tyAt = _ ∧ t.monoTy = _
    unfold saveLocal
    split <;> exact ih

private theorem commute_one (key : String) (st : St) (xs : LocalWrites) (p ty) :
    locals key (saveType st key p ty) xs = saveType (locals key st xs) key p ty := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    change saveLocal (locals key (saveType st key p ty) xs) key w.1 w.2 =
      saveType (saveLocal (locals key st xs) key w.1 w.2) key p ty
    rw [ih]
    generalize locals key st xs = t
    cases syn : t.synthetic <;> simp [saveType,saveLocal,syn]

theorem commute (id : Nat) (key : String) (st : St) (ps : TypeWrites) (xs : LocalWrites) :
    locals key (save id key st ps) xs = write id key st ps xs := by
  induction ps with
  | nil => rfl
  | cons w ps ih =>
    change locals key (saveType (save id key st ps) key w.1 _) xs =
      saveType (write id key st ps xs) key w.1 _
    rw [commute_one,ih]

theorem write_append :
    write id key st (qs ++ ps) (ys ++ xs) = write id key (write id key st ps xs) qs ys := by
  unfold write
  rw [commute]
  simp only [write,save,locals,List.foldr_append]

def Scoped (s : Schema) (h : Header) (id : Nat) (st : St) (ps : TypeWrites)
    (xs : LocalWrites) : Prop :=
  Ready s h id st ps ∧ ∀ w ∈ xs, h.2.selfParam = none →
    ∀ x ty pos, h.2.params = [.mk x ty pos] → w.2 = x.text →
      (st.body.scopes.findSome? fun sc => sc.lookup w.2) = some (.def_ id,.none)

theorem Ready.locals (a : Ready s h id st ps) (xs : LocalWrites) :
    Ready s h id (Mixed.locals (headerKey h) st xs) ps := by
  induction xs with
  | nil => exact a
  | cons w xs ih =>
    change Ready s h id (saveLocal (Mixed.locals _ st xs) _ w.1 w.2) ps
    unfold saveLocal
    split <;> refine ⟨⟨ih.scalar.layout,ih.scalar.concrete⟩,?_,ih.distinct,?_⟩
    all_goals first
      | intro has; cases ih.self has with | self present ty => exact .self present ty
      | intro v m; obtain ⟨b,c,d,f,g⟩ := ih.fresh v m; exact ⟨b,c,d,f,g⟩

theorem Scoped.cons {w} (a : Scoped s h id st (w :: ps) xs) :
    FreshType (write id (headerKey h) st ps xs) (headerKey h) w.1 ∧ Scoped s h id st ps xs :=
  ⟨(a.1.locals xs).cons.1,a.1.cons.2,a.2⟩

theorem Scoped.append (a : Scoped s h id st (qs ++ ps) (ys ++ xs)) :
    Scoped s h id st ps xs ∧ Scoped s h id (write id (headerKey h) st ps xs) qs ys := by
  obtain ⟨right,left⟩ := List.forall_mem_append.mp a.2
  refine ⟨⟨a.1.append.1,left⟩,(a.1.locals xs).append.2,?_⟩
  unfold write
  rw [(frame _ _ _ _).2.2.2.2,(local_frame _ _ _).2.2.1]
  exact right

private theorem local_scope (key : String) (st : St) (xs : LocalWrites) :
    locals key (push st) xs = push (locals key st xs) := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    change saveLocal (locals key (push st) xs) key w.1 w.2 =
      push (saveLocal (locals key st xs) key w.1 w.2)
    rw [ih]
    generalize locals key st xs = t
    cases syn : t.synthetic <;> simp [push,saveLocal,syn]

/-- Enter the empty scope once. Every successful tail returns its entire
value (including literal metadata) and the same ordered writes after pop. -/
theorem Scoped.block_tail {d e want} (a : Scoped s h id st ps xs) (outer : Span) :
    ∃ u, Scoped s h id u ps xs ∧ ∀ v : V,
      (exprAt d e want).run u = .ok (v, write id (headerKey h) u ps xs) →
      (blockAt (d+1) (.mk [] e outer) want).run st = .ok (v, write id (headerKey h) st ps xs) := by
  have ready : Scoped s h id (push st) ps xs := by
    refine ⟨⟨⟨a.1.scalar.layout,a.1.scalar.concrete⟩,?_,a.1.distinct,?_⟩,a.2⟩
    · intro has
      cases a.1.self has with | self present ty => exact .self present ty
    · intro w m
      obtain ⟨b,c,d,f,g⟩ := a.1.fresh w m
      exact ⟨b,c,d,f,g⟩
  refine ⟨_,ready,?_⟩
  intro v sub
  have catch_run {act : Check.M V} {k : Check.Diag → Check.M V} {t : St} :
      (tryCatch act k).run t = tryCatch (act.run t) (fun diag => (k diag).run t) := rfl
  rw [write,local_scope,scope] at sub
  unfold push at sub
  rw [blockAt]
  simp only [Check.scope, enter, leave, StateT.run_bind, StateT.run_modify,
    pure_bind, catch_run, List.forIn_nil, StateT.run_pure, sub]
  rfl

theorem Scoped.group {d e want} (a : Scoped s h id st ps xs) (outer : Span)
    (run : ∀ u, Scoped s h id u ps xs →
      (exprAt d e want).run u = .ok ({ty := .bool}, write id (headerKey h) u ps xs)) :
    (blockAt (d+1) (.mk [] e outer) want).run st =
      .ok ({ty := .bool}, write id (headerKey h) st ps xs) := by
  obtain ⟨u,ready,exit⟩ := a.block_tail (d := d) (e := e) (want := want) outer
  exact exit _ (run u ready)

theorem Ready.group {d e want} (a : Ready s h id st ps) (outer : Span)
    (run : ∀ u, Ready s h id u ps →
      (exprAt d e want).run u = .ok ({ty := .bool}, save id (headerKey h) u ps)) :
    (blockAt (d+1) (.mk [] e outer) want).run st =
      .ok ({ty := .bool}, save id (headerKey h) st ps) := by
  exact Scoped.group (xs := []) ⟨a, by simp⟩ outer (fun u r => run u r.1)

end Pipeline.Surface.Tr.Fragment.Mixed
