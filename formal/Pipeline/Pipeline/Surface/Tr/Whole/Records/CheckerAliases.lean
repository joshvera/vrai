import Pipeline.Surface.Tr.Whole.Records.CheckerRegistration

/-! F0019, #440. The alias loop extends its cache on misses only.
Lookups run in the declaration's unit and restore the caller. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Pass
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
open BodyHistory (bindRun bindResult okBind)

variable {s t u : St} {b : Bool} {n : Nat} {k : String} {x : Ident}

theorem Progress.weaken (h : Progress true s t) : Progress b s t :=
  ⟨⟨h.input,h.cur,h.flags,fun _ => h.names rfl,h.order,h.outside,h.growth⟩,h.clear,h.ledger,h.located,
    (fun _ => h.tables rfl),h.bounds,h.resolutions,h.plan,h.clashes,⟨h.getters.keep,h.getters.valid⟩,
    h.patterns.scope (.same rfl rfl rfl) (.same rfl rfl rfl),h.writers⟩

theorem uncatch {α : Type} {f : M α} {g : Diag → M α} {v}
    (run : (tryCatch f g).run s = .ok (v,t))
    (bad : ∀ d, ∃ e, (g d).run s = .error e) : f.run s = .ok (v,t) := by
  change tryCatch (f.run s) (fun d => (g d).run s) = _ at run
  cases h : f.run s with
  | ok a => rw [h] at run; exact run
  | error d =>
    obtain ⟨e,h'⟩ := bad d
    rw [h] at run
    change (g d).run s = _ at run
    rw [h'] at run; contradiction

private theorem restore {α : Type} {i sub} {f : M α} {v}
    (run : (Check.inDeclaration i sub f).run s = .ok (v,t)) :
    t.within = s.within ∧ t.body = s.body := by
  simp only [Check.inDeclaration,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,z⟩,good,last⟩ := bindResult run
  cases last
  obtain ⟨y,inside,rfl⟩ := inUnitEffect (uncatch good (fun _ => ⟨_,rfl⟩))
  simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
    StateT.run_pure] at inside
  obtain ⟨⟨_,w⟩,step,endRun⟩ := bindResult inside
  cases endRun
  have h := uncatch step (fun _ => ⟨_,rfl⟩)
  simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
    StateT.run_pure] at h
  obtain ⟨⟨_,v⟩,bodyRun,endBody⟩ := bindResult h
  cases endBody
  have h := uncatch bodyRun (fun _ => ⟨_,rfl⟩)
  simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
    StateT.run_pure] at h
  obtain ⟨⟨_,_⟩,_,last⟩ := bindResult h
  cases last
  exact ⟨rfl,rfl⟩

abbrev AliasAcc := String × Ident × List String × Option Check.Ty × Bool

/-- One iteration of typeNamedAt, shared by the effect and first-write proofs. -/
def aliasLink (n : Nat) (_ : Nat) (r : AliasAcc) : M (ForInStep AliasAcc) := do
  let finish := fun (t : Check.Ty) => ForInStep.done (r.1,r.2.1,r.2.2.1,some t,true)
  match (← get).names.get? r.1 with
  | some (.def_ id) => return finish (.def_ id)
  | some (.alias target i) =>
    if let some t := (← get).aliasTys.get? r.1 then return finish t
    if (← get).aliasStack.contains r.1 then
      Check.err r.2.1.span s!"type {r.2.1.text} is defined in terms of itself"
    modify fun s => {s with aliasStack := r.1 :: s.aliasStack}
    let visited := r.1 :: r.2.2.1
    match ← Check.inDeclaration i [] (Check.bareAliasStepAt n target) with
    | some (k,x) => return .yield (k,x,visited,r.2.2.2)
    | none =>
      let t ← Check.inDeclaration i [] (Check.tyAt n target)
      return .done (r.1,r.2.1,visited,some t,true)
  | none =>
    if r.1 == (← Check.q r.2.1.text) then
      if let some t ← Check.scalarType? r.2.1.text then return finish t
    Check.err r.2.1.span s!"there's no type {r.2.1.text}"
    return .yield r

private structure Path (s t : St) (old : List String) (r : AliasAcc) : Prop where
  effect : Progress true s t
  owner : t.within = s.within
  body : t.body = s.body
  retained : old ⊆ r.2.2.1
  fresh : ∀ k v, s.aliasTys.get? k = some v → k ∉ old → k ∉ r.2.2.1

private theorem done {old v} : Path s s old (k,x,old,some v,true) :=
  ⟨.refl _,rfl,rfl,fun _ h => h,fun _ _ _ h => h⟩

set_option maxHeartbeats 1800000
private theorem walk (bare : ∀ a, Safe (Check.bareAliasStepAt n a))
    (ty : ∀ te, Safe (Check.tyAt n te)) {ks : List Nat} {old r}
    (run : (forIn ks (k,x,old,none,false) (aliasLink n)).run s = .ok (r,t))
    (finished : r.2.2.2.2 = true) :
    Path s t old r ∧ (∀ target i, s.names.get? k = some (.alias target i) →
      k ∈ r.2.2.1 ∨ s.aliasTys.get? k = some r.2.2.2.1.get!) := by
  induction ks generalizing s k x old with
  | nil => rw [List.forIn_nil] at run; cases run; contradiction
  | cons a ks ih =>
    rw [List.forIn_cons] at run
    obtain ⟨o,m,one,tail⟩ := bindRun run
    clear run
    simp only [aliasLink, StateT.run_bind, StateT.run_get, pure_bind] at one
    split at one
    · rename_i _ h
      cases one; cases tail
      exact ⟨done,by intros; simp_all⟩
    · rw [StateT.run_bind,StateT.run_get,pure_bind] at one
      split at one
      · rename_i v hit
        cases one; cases tail
        exact ⟨done,fun _ _ _ => .inr hit⟩
      rename_i miss
      rw [StateT.run_bind,StateT.run_get,pure_bind] at one
      split at one
      · obtain ⟨_,_,bad,_⟩ := bindRun one; contradiction
      rw [StateT.run_bind,StateT.run_modify,pure_bind] at one
      obtain ⟨next,z,first,rest⟩ := bindRun one
      have pre : Progress true s {s with aliasStack := k :: s.aliasStack} := by
        apply sameFields <;> first | rfl | exact .same rfl rfl rfl
      have p := pre.trans ((show Safe _ from fun _ _ =>
        Safe.inDeclaration fun _ _ => bare _ _ _).progress first)
      have ⟨owner,body⟩ := restore first
      have fresh : ∀ j v, s.aliasTys.get? j = some v → j ∉ old → j ∉ k :: old := by
        rintro j v cached absent found
        rcases List.mem_cons.mp found with rfl | h
        · exact miss _ cached
        · exact absent h
      cases next with
      | some pair =>
        obtain ⟨j,y⟩ := pair
        cases rest
        have more := (ih tail).1
        refine ⟨⟨p.trans more.effect,more.owner.trans owner,more.body.trans body,?_,?_⟩,
          fun _ _ _ => .inl (more.retained (.head _))⟩
        · exact fun _ h => more.retained (.tail _ h)
        · exact fun key v hit h => more.fresh key v ((p.tables rfl).cache key v hit) (fresh key v hit h)
      | none =>
        obtain ⟨v,w,last,ret⟩ := bindRun rest
        cases ret; cases tail
        have e := p.trans ((show Safe _ from fun _ _ =>
          Safe.inDeclaration fun _ _ => ty _ _ _).progress last)
        have l := restore last
        exact ⟨⟨e,l.1.trans owner,l.2.trans body,fun _ h => .tail _ h,fresh⟩,
          fun _ _ _ => .inl (.head _)⟩
    · rename_i h
      obtain ⟨_,_,qrun,tailRun⟩ := bindRun one
      cases qrun
      split at tailRun
      · obtain ⟨_,_,sr,rest⟩ := bindRun tailRun
        split at rest
        · cases rest
          cases tail
          have pureState {name result s m} (eq : (Check.scalarType? name).run s = .ok (result,m)) :
              m = s := by
            simp only [Check.scalarType?,StateT.run_bind,StateT.run_get,pure_bind,Check.q,Check.unit,
              StateT.run_pure] at eq
            split at eq <;> cases eq <;> rfl
          have eql := pureState sr
          subst_vars
          exact ⟨done,by intros; simp_all⟩
        · obtain ⟨_,_,bad,_⟩ := bindRun rest; contradiction
      · obtain ⟨_,_,bad,_⟩ := bindRun tailRun; contradiction

private theorem materialize (ks : List String) (a : Check.Ty) (m : Std.HashMap String Check.Ty)
    (key : String) :
    (ks.foldl (fun m k => m.insert k a) m).get? key =
      if key ∈ ks then some a else m.get? key := by
  induction ks generalizing m with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons,ih,Std.HashMap.get?_insert]
    simp only [List.mem_cons,beq_iff_eq]
    grind

/-- Successful resolution of an alias fills the very key used to
enter the loop. No assumption about unvisited aliases is needed. -/
theorem aliasRun (bare : ∀ a, Safe (Check.bareAliasStepAt n a))
    (ty : ∀ te, Safe (Check.tyAt n te)) {v}
    (run : (Check.typeNamedAt (n+1) k x).run s = .ok (v,t)) :
    Progress true s t ∧ t.within = s.within ∧ t.body = s.body ∧
    ∀ target i, s.names.get? k = some (.alias target i) → t.aliasTys.get? k = some v := by
  rw [Check.typeNamedAt.eq_def] at run
  dsimp only at run
  obtain ⟨r,z,loop,finish⟩ := bindRun run
  clear run
  change (forIn [:checkDepth] (k,x,[],none,false) (aliasLink n)).run s = .ok (r,z) at loop
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  split at finish
  · rename_i ok
    obtain ⟨seen,found⟩ := walk bare ty loop ok
    cases finish
    have e := seen.effect
    refine ⟨⟨e.toEffect.trans (.same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl),e.clear,e.ledger,e.located,
      (fun _ => ?_),e.bounds,e.resolutions,e.plan,e.clashes,⟨e.getters.keep,e.getters.valid⟩,
    e.patterns.scope (.same rfl rfl rfl) (.same rfl rfl rfl),e.writers⟩,seen.owner,seen.body,?_⟩
    · have keep := e.tables rfl
      refine ⟨keep.units,keep.names,keep.generic,keep.globals,keep.size,keep.rows,keep.origin,?_⟩
      intro key a h
      exact (materialize _ _ _ key).trans ((ite_eq_right (seen.fresh key a h (by simp))).trans
        (keep.cache key a h))
    · intro target i decl
      apply (materialize _ _ _ k).trans
      split
      · rfl
      · rename_i miss
        exact (e.tables rfl).cache _ _ ((found target i decl).resolve_left miss)
  · contradiction

theorem aliasCached {v target i} (decl : s.names.get? k = some (.alias target i))
    (cached : s.aliasTys.get? k = some v) (x : Ident) (n : Nat) :
    (Check.typeNamedAt (n+1) k x).run s = .ok (v,s) := by
  rw [Check.typeNamedAt.eq_def]
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have first {l : List Nat} {a : Nat} :
      (forIn (a :: l) (k,x,[],none,false) (aliasLink n)).run s =
        .ok ((k,x,[],some v,true),s) := by
    rw [List.forIn_cons]
    simp only [aliasLink, StateT.run_bind,StateT.run_get,pure_bind,decl,cached]
    rfl
  rw [StateT.run_bind]
  have init : (forIn (List.range' 0 checkDepth) (k,x,[],none,false) (aliasLink n)).run s =
      .ok ((k,x,[],some v,true),s) := first
  erw [init,okBind]
  simp [StateT.run_modify]
  rw [List.filter_eq_self.mpr (by intros; rfl)]
  rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Pass
