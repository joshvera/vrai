import Pipeline.Surface.Tr.Whole.Records.BodyStmtTable

/-! #440. Transport a constructor observation from a checker prefix
to a later state. A bare binding has at most one segment. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard
open _root_.Surface TypedTLA
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
open Front (CTy)

variable {a : Cx} {b m u z : St} {d i : Nat} {p : _root_.Surface.Path} {t : CTy}
  {cs : List Check.Ctor} {sp : Span}

private def shortResult (b : St) (t : CTy) (p : _root_.Surface.Path) :
    Option (CTy × Nat) := do
  let some cs := variants b t | none
  let [x] := p.segments | none
  if let some i := cs.findIdx? (·.name == x.text) then return (t,i)
  if x.text == "None" || x.text == "Some" then none else
    match b.ctors.get? (b.units[b.cur]!.pre ++ x.text) with
    | some [(id,i)] => some (.def_ id,i)
    | _ => none

private theorem shortQuery (d : Nat) (b : St) (t : CTy)
    (short : p.segments.length ≤ 1) :
    (bare (d+1) p t).run b = .ok (shortResult b t p,b) := by
  have scopeRun : (Check.scopedPath p).run b = .ok ((b.cur,p.segments),b) := by
    unfold Check.scopedPath
    simp only [StateT.run_bind,StateT.run_get,pure_bind]
    rw [Check.scopedPath.go.eq_def]
    split
    · rename_i eq
      rw [eq] at short
      simp at short
    · rfl
  unfold bare shortResult
  rw [StateT.run_bind,variantRun]
  cases h : variants b t with
  | none => rfl
  | some cs =>
    change tryCatch ((Check.resolveCtorAt (d+1) p (some t)).run b)
      (fun _ => Except.ok (none,b)) = _
    rw [Check.resolveCtorAt.eq_def,StateT.run_bind,scopeRun]
    simp only [BodyHistory.okBind,StateT.run_bind,StateT.run_get,pure_bind]
    obtain ⟨xs,s⟩ := p
    match xs with
    | [] => rfl
    | [x] =>
      dsimp only
      simp only [StateT.run_bind,variantRun,h,BodyHistory.okBind]
      cases cs.findIdx? (·.name == x.text) with
      | some => rfl
      | none =>
        dsimp only
        split
        · rfl
        · simp only [StateT.run_bind,StateT.run_get,pure_bind]
          generalize b.ctors.get? (b.units[b.cur]!.pre ++ x.text) = result
          match result with
          | some [(_,_)] | some (_::_::_) => rfl
          | none | some [] =>
            by_cases special : (x.text == "Ok" || x.text == "Err") = true <;>
              simp only [List.length_cons,List.length_nil,beq_self_eq_true,Bool.true_and,special,
                Bool.false_eq_true,↓reduceIte] <;> rfl
    | _::_::_ => simp at short

theorem bareHit {r : CTy × Nat}
    (someRows : variants b t = some cs)
    (hit : (bare d p t).run b = .ok (some r,m)) :
    (Check.resolveCtorAt d p (some t)).run b = .ok (some r,m) := by
  rw [bare,StateT.run_bind,variantRun,someRows,BodyHistory.okBind] at hit
  change tryCatch ((Check.resolveCtorAt d p (some t)).run b)
    (fun _ => Except.ok (none,b)) = _ at hit
  cases eq : (Check.resolveCtorAt d p (some t)).run b with
  | error _ => rw [eq] at hit; cases hit
  | ok _ => rw [eq] at hit; exact hit

theorem bareMiss (unit : a.unit < a.st.units.size)
    (miss : (bare checkDepth p t).run (replay a) = .ok (none,m)) :
    ctorOf a t p = .ok none := by
  rw [ctorOf,lookupAgreement _ unit,resolved]
  rw [bare,StateT.run_bind,variantRun] at miss
  cases decl : variants (replay a) t with
  | none => rfl
  | some cs =>
    rw [decl,BodyHistory.okBind] at miss
    change tryCatch ((Check.resolveCtor p (some t)).run (replay a))
      (fun _ => Except.ok (none,replay a)) = _ at miss
    cases eq : (Check.resolveCtor p (some t)).run (replay a) with
    | error => rfl
    | ok pair =>
      rw [eq] at miss
      change Except.ok pair = _ at miss
      cases miss; rfl

/-- Short paths do not consult the alias or generic tables. Equality
at the checked type suffices even if other types have been allocated. -/
structure ShortTables (a : Cx) (b : St) (t : CTy) : Prop where
  unit : b.cur = a.unit
  units : b.units = a.st.units
  tags : variants b t = variants a.st t
  globals : b.ctors = a.st.ctors

theorem ShortTables.transfer {r} (same : ShortTables a b t)
    (short : p.segments.length ≤ 1) (query : (bare (d+1) p t).run b = .ok (r,m)) :
    m = b ∧ (bare checkDepth p t).run (replay a) = .ok (r,replay a) := by
  rw [shortQuery d b t short] at query
  cases query
  refine ⟨rfl,?_⟩
  rw [show checkDepth = (checkDepth-1)+1 from rfl,shortQuery _ _ _ short]
  unfold shortResult
  rw [replayVariants,same.tags,same.units,same.unit,same.globals]

/-- A flat field probe rebuilds a singleton path with the identifier's
span. The successful short lookup depends only on its segments. -/
theorem ShortTables.singleton {r} {x : Ident} (same : ShortTables a b t)
    (query : (bare (d+1) ⟨[x],sp⟩ t).run b = .ok (r,m)) :
    m = b ∧ (bare checkDepth ⟨[x],x.span⟩ t).run (replay a) = .ok (r,replay a) := by
  apply same.transfer (d := d) (by exact Nat.le_refl 1)
  rw [shortQuery (p := ⟨[x],sp⟩) _ _ _ (Nat.le_refl 1)] at query
  rw [shortQuery (p := ⟨[x],x.span⟩) _ _ _ (Nat.le_refl 1)]
  exact query

theorem probeThen {α β : Type} (cond : Prop) [Decidable cond]
    (f g : M α) (k : α → M β) :
    (if cond then f >>= k else g >>= k) = ((if cond then f else g) >>= k) := by
  split <;> rfl

/-- The bare checker tests the index before reading its fields. Derive
that bound from success, even for a singleton resolved by a global key. -/
theorem ShortTables.lookups {pat : Check.IPat} (same : ShortTables a b t)
    (unit : a.unit < a.st.units.size) (clear : a.st.opaqueTys = [])
    (short : p.segments.length ≤ 1)
    (run : (Check.patternAt (d+2) (.mk (.path p) sp) t none).run b = .ok (pat,z)) :
    Lookups a (d+2) b (.mk (.path p) sp) t := by
  rw [Lookups]
  refine ⟨?_,?_⟩
  · intro m _ miss
    obtain ⟨rfl,final⟩ := same.transfer short miss
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,bareMiss unit final⟩
  · intro i m cs u hit query
    obtain ⟨state,final⟩ := same.transfer short hit
    subst m
    rw [variantRun] at query
    obtain ⟨rfl,hu⟩ := Prod.mk.inj (Except.ok.inj query)
    subst u
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
    rw [Check.patternAt.eq_def] at run
    obtain ⟨_,_,read,flow⟩ := bindRun run
    clear run
    dsimp only at flow
    rw [probeThen] at flow
    obtain ⟨opt,m,probe,rest⟩ := bindRun flow
    have resolve : (bare (d+1) p t).run b = .ok (opt,m) := by
      rw [bare,StateT.run_bind,read]
      exact probe
    rw [hit] at resolve
    cases resolve
    obtain ⟨_,_,table,after⟩ := bindRun rest
    rw [variantRun] at table
    cases table
    split at after
    · obtain ⟨_,_,_,bad⟩ := bindRun after
      contradiction
    rename_i good
    cases eq : variants b t with
    | none => simp [eq] at good
    | some cs =>
      cases found : cs[i]? with
      | none => simp [eq,found] at good
      | some k =>
        have decl := same.tags.symm.trans eq
        have check := bareHit ((replayVariants a t).trans decl) final
        have present := List.getElem?_eq_some_iff.mp found
        rw [show (some cs).getD [] = cs from rfl,getElem!_pos cs i present.choose,present.choose_spec]
        exact tableOfResolution clear unit decl check found

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard
