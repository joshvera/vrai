import Pipeline.Surface.Tr.Whole.Records.BodyRecordLocals

/-! F0019, #440. Locals introduced by testing patterns on an
action prefix, paired with the actual post-pattern checker state. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyHistory (bindRun)
open BodyBindings (visible)
open BodyStmt.Guard

variable {a c next : Cx} {b u z : St} {d n : Nat} {Φ : FnTyEnv}
  {t : Check.Ty} {p : Pattern} {s : Span} {pat : Check.IPat}
  {τ : Ty} {v : Open Φ τ} {r : PRes Φ}

def GuardLocals (b z : St) (c next : Cx) : Prop :=
  ∀ name, visible z name = none →
    visible b name = none ∧ next.locals.lookup name = c.locals.lookup name

theorem GuardLocals.trans {mid : Cx}
    (first : GuardLocals b u c mid) (later : GuardLocals u z mid next) :
    GuardLocals b z c next := by
  intro name absent
  obtain ⟨old,second⟩ := later name absent
  obtain ⟨prior,same⟩ := first name old
  exact ⟨prior,second.trans same⟩

private theorem barePayload {pts i tmp}
    (ok : payload n c tmp pts i [] [] τ v = .ok r) :
    r.cx.locals = c.locals := by
  cases n with
  | zero => rw [payload] at ok; contradiction
  | succ n =>
    rw [payload] at ok
    cases n <;> simp only [List.mapM_nil,List.map_nil,Bind.bind,Except.bind,pure,Except.pure,
      subPats] at ok
    · contradiction
    cases ok
    rfl

theorem guardPathLocals {path : _root_.Surface.Path}
    (checked : (Check.patternAt (d+1) (.mk (.path path) s) t none).run b = .ok (pat,z))
    (sites : Lookups a (d+1) b (.mk (.path path) s) t)
    (same : c.st = a.st) (unit : c.unit = a.unit)
    (layout : Front.lay a.st Front.layDepth t = some τ)
    (matched : matchPat .testing (n+1) c (.mk (.path path) s) t τ v = .ok r) :
    GuardLocals b z c r.cx := by
  rw [Lookups] at sites
  rw [Check.patternAt.eq_def] at checked
  obtain ⟨_,_,read,flow⟩ := bindRun checked
  dsimp only at flow
  rw [probeThen] at flow
  obtain ⟨opt,m,probe,rest⟩ := bindRun flow
  have resolved : (bare d path t).run b = .ok (opt,m) := by
    rw [bare,StateT.run_bind,read]
    exact probe
  cases opt with
  | none =>
    obtain ⟨_,_,get,rest⟩ := bindRun rest
    cases get
    split at rest
    · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
    rename_i short
    have one : path.segments.length ≤ 1 := by
      apply Nat.le_of_not_lt
      intro high
      simp [show path.segments.length > 1 from high] at short
    obtain ⟨lex,miss⟩ := sites.1 one resolved
    cases rest
    rw [BodyStmt.guardName ((sameCtor same unit).trans miss) one] at matched
    cases matched
    intro name absent
    change visible (BodyBindings.push m ⟨.source (Check.pathText path),t,.none⟩) name = none at absent
    rw [BodyBindings.visiblePush] at absent
    split at absent
    · contradiction
    rename_i ne
    unfold visible at absent
    rw [lex.locals] at absent
    refine ⟨absent,?_⟩
    change name ≠ Check.pathText path at ne
    simp only [Cx.bind,Cx.bindVar,List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
  | some pair =>
    obtain ⟨vt,i⟩ := pair
    obtain ⟨_,_,table,after⟩ := bindRun rest
    split at after
    · obtain ⟨_,_,_,bad⟩ := bindRun after; contradiction
    rename_i good
    have eq : vt = t := Classical.byContradiction fun diff =>
      good (Bool.or_eq_true_iff.mpr (.inr (bne_iff_ne.mpr diff)))
    subst vt
    obtain ⟨lex,look⟩ := sites.2 resolved table
    split at after
    · rename_i nil
      cases after
      obtain ⟨_,_,ctor,_⟩ := look.2 τ layout
      have hit := (sameCtor same unit).trans ctor
      rw [List.isEmpty_iff.mp nil] at hit
      rw [matchPat.eq_def] at matched
      simp only [hit,Bind.bind,Except.bind] at matched
      intro name absent
      unfold visible at absent
      rw [lex.locals] at absent
      exact ⟨absent,by rw [barePayload matched]⟩
    contradiction

def GuardLocalStep (a : Cx) (d : Nat) : Prop :=
  ∀ {b z p t pat}, (Check.patternAt d p t none).run b = .ok (pat,z) →
    Lookups a d b p t → ∀ {Φ : FnTyEnv} {n : Nat} {c : Cx} {τ : Ty}
      {v : Open Φ τ} {r : PRes Φ}, c.st = a.st → c.unit = a.unit →
      Front.lay a.st Front.layDepth t = some τ →
      matchPat .testing n c p t τ v = .ok r → GuardLocals b z c r.cx

/-- Fields supplies the projection indices and layouts. The intermediate
checker states come from the list run, and target contexts from subPats. -/
theorem guardFieldLocals {ts qs rs pats} {cx : Cx} {acc : PRes Φ}
    {input : Open Φ (Front.tupTy ts)}
    (child : GuardLocalStep a d)
    (fields : Fields a ts b qs rs z)
    (checks : (checkList d qs).run b = .ok (pats,z))
    (sites : Each d (Lookups a d) b qs)
    (same : acc.cx.st = a.st) (unit : acc.cx.unit = a.unit)
    (run : subPats .testing n cx ts input rs acc = .ok r) :
    GuardLocals b z acc.cx r.cx := by
  suffices ∀ {start stop}, (checkList d qs).run start = .ok (pats,stop) →
      Each d (Lookups a d) start qs → GuardLocals start stop acc.cx r.cx from
    this checks sites
  clear checks sites
  induction fields generalizing n acc pats with
  | nil =>
    intro start stop checked _
    cases checked
    cases n with
    | zero => rw [subPats] at run; contradiction
    | succ => cases run; exact fun _ miss => ⟨miss,rfl⟩
  | @cons _ _ _ q t i σ qs rs hit layout _ _ ih =>
    intro start stop checked look
    unfold checkList at checked
    rw [List.mapM_cons] at checked
    obtain ⟨pat,m,first,rest⟩ := bindRun checked
    obtain ⟨_,_,later,last⟩ := bindRun rest
    cases last
    rw [Each] at look
    cases n with
    | zero => rw [subPats] at run; contradiction
    | succ n =>
      rw [subPats.eq_def] at run
      have get : ts.getD i .bool = σ := by simp [List.getD,hit]
      subst σ
      simp only [Bind.bind,Except.bind] at run
      split at run
      · contradiction
      rename_i sub matched
      have head := child first look.1 same unit layout matched
      have caller := (BodyStmt.patternCaller Φ n).1 _ _ _ _ _ _ matched
      have state := (congrArg Cx.st caller).trans same
      have home := (congrArg Cx.unit caller).trans unit
      exact head.trans (ih (acc := BodyStmt.Guard.join acc sub) state home run later (look.2 _ _ first))

theorem guardTupleLocals {ps cs}
    (child : GuardLocalStep a d)
    (checked : (Check.patternAt (d+1) (.mk (.tuple ps) s) (.tuple cs) none).run b =
      .ok (pat,z))
    (sites : Lookups a (d+1) b (.mk (.tuple ps) s) (.tuple cs))
    (same : c.st = a.st) (unit : c.unit = a.unit)
    (layout : Front.lay a.st Front.layDepth (.tuple cs) = some τ)
    (matched : matchPat .testing (n+1) c (.mk (.tuple ps) s) (.tuple cs) τ v = .ok r) :
    GuardLocals b z c r.cx := by
  rw [Check.patternAt.eq_def] at checked
  simp only [Check.tupleTys?] at checked
  split at checked
  · contradiction
  rename_i len
  obtain ⟨subs,_,checks,last⟩ := bindRun checked
  cases last
  rw [Lookups] at sites
  obtain ⟨ts,rfl,mapped,items⟩ := tupleLayout layout
  have fields := ordered (i := 0) (BodyStmt.Guard.checked a d) (pats := subs) checks
    (sites cs rfl) (zipLayouts items ps)
  have eq : ps.length = cs.length := by symm; simpa only [bne_iff_ne,Decidable.not_not] using len
  rw [matchPat.eq_def] at matched
  simp only [sameLay same,eq,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    mapped,Bind.bind,Except.bind] at matched
  exact guardFieldLocals child fields checks (sites cs rfl) same unit matched

private theorem GuardLocals.before (h : GuardLocals u z c next)
    (prior : Lexical b u) : GuardLocals b z c next := by
  intro name absent
  obtain ⟨old,same⟩ := h name absent
  unfold visible at old
  rw [prior.locals] at old
  exact ⟨old,same⟩

/-- Payload tests introduce a temporary before the children and wrap
their lets afterwards. Neither operation adds a name to locals. -/
theorem guardPayloadLocals {ts qs fs subs pats tmp pts i}
    (child : GuardLocalStep a d)
    (fields : Fields a ts b qs (projected fs subs) z)
    (checks : (checkList d qs).run b = .ok (pats,z))
    (sites : Each d (Lookups a d) b qs)
    (same : c.st = a.st) (unit : c.unit = a.unit)
    (mapped : fs.mapM (a.lay ·.ty) = .ok ts)
    (run : payload n c tmp pts i fs subs τ v = .ok r) :
    GuardLocals b z c r.cx := by
  cases n with
  | zero => rw [payload] at run; contradiction
  | succ n =>
    rw [payload.eq_def] at run
    simp only [sameLay same,mapped,Bind.bind,Except.bind,pure,Except.pure] at run
    split at run
    · contradiction
    rename_i sub children
    cases run
    exact guardFieldLocals child fields checks sites same unit children

theorem guardPositionalLocals {path ps}
    (child : GuardLocalStep a d)
    (checked : (Check.patternAt (d+1) (.mk (.positional path ps) s) t none).run b =
      .ok (pat,z))
    (sites : Lookups a (d+1) b (.mk (.positional path ps) s) t)
    (same : c.st = a.st) (unit : c.unit = a.unit)
    (layout : Front.lay a.st Front.layDepth t = some τ)
    (matched : matchPat .testing (n+1) c (.mk (.positional path ps) s) t τ v = .ok r) :
    GuardLocals b z c r.cx := by
  rw [Check.patternAt.eq_def] at checked
  obtain ⟨opt,_,resolve,rest⟩ := bindRun checked
  obtain _ | ⟨vt,i⟩ := opt
  · contradiction
  dsimp only at rest
  split at rest
  · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
  rename_i eq
  have sameTy : vt = t := Classical.byContradiction fun diff => eq (bne_iff_ne.mpr diff)
  subst vt
  obtain ⟨cs,_,ctors,fields⟩ := bindRun rest
  split at fields
  · contradiction
  rename_i len
  let k := (cs.getD [])[i]!
  have length : ps.length = k.fields.length := by
    symm; simpa only [bne_iff_ne,Decidable.not_not] using len
  obtain ⟨_,_,checks,last⟩ := bindRun fields
  cases last
  rw [Lookups] at sites
  obtain ⟨lex,table,children⟩ := sites resolve ctors
  obtain ⟨pts,_,ctor,_,_,mapped,items⟩ := table.2 τ layout
  rw [positionalChecks] at checks
  have order := ordered (BodyStmt.Guard.checked a d) checks children (zipLayouts items ps)
  rw [← positionalOrder (fs := k.fields) length (fun j f h => by simpa using h)] at order
  have hit := (sameCtor same unit).trans ctor
  change ctorOf c t path = .ok (some (i,k.fields,pts)) at hit
  rw [matchPat.eq_def] at matched
  simp only [hit,Bind.bind,Except.bind,length,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at matched
  exact (guardPayloadLocals child order checks children same unit mapped matched).before lex

/-- Erase the slot array only after the checker has validated each
name, duplicate check and child pattern. Keep the source visit order. -/
theorem namedGuardChecks {k : Check.Ctor} {xs : Named} {acc last : Slots}
    (checks : (forIn xs acc (visitNamed d k)).run b = .ok (last,z)) :
    ∃ pats, (checkList d (namedSites k.fields xs)).run b = .ok (pats,z) := by
  induction xs generalizing b acc with
  | nil => cases checks; exact ⟨[],rfl⟩
  | cons pair xs ih =>
    obtain ⟨f,q⟩ := pair
    rw [List.forIn_cons] at checks
    obtain ⟨step,u,head,tail⟩ := bindRun checks
    unfold visitNamed at head
    dsimp only at head
    split at head
    · rename_i j index
      obtain ⟨field,_,direct,_,read,_⟩ := fieldFound index
      split at head
      · contradiction
      simp only [read] at head
      have lifted : (do
          let sp ← Check.patternAt d (shorthand f q) field.ty none
          pure (ForInStep.yield (acc.set! j (some sp)))).run b = .ok (step,u) := by
        cases q <;> exact head
      obtain ⟨pat,_,first,done⟩ := bindRun lifted
      cases done
      obtain ⟨pats,later⟩ := ih tail
      have names : namedSites k.fields ((f,q)::xs) =
          (shorthand f q,field.ty) :: namedSites k.fields xs := by simp [namedSites,direct]
      refine ⟨pat::pats,?_⟩
      rw [names]
      unfold checkList at *
      rw [List.mapM_cons,StateT.run_bind,first,BodyHistory.okBind,StateT.run_bind,later]
      rfl
    · contradiction

theorem guardNamedLocals {path xs other}
    (child : GuardLocalStep a d)
    (checked : (Check.patternAt (d+1) (.mk (.named path xs other) s) t none).run b =
      .ok (pat,z))
    (sites : Lookups a (d+1) b (.mk (.named path xs other) s) t)
    (same : c.st = a.st) (unit : c.unit = a.unit)
    (layout : Front.lay a.st Front.layDepth t = some τ)
    (matched : matchPat .testing (n+1) c (.mk (.named path xs other) s) t τ v = .ok r) :
    GuardLocals b z c r.cx := by
  rw [Lookups] at sites
  obtain ⟨miss,sites⟩ := sites
  rw [Check.patternAt.eq_def,StateT.run_bind,miss,BodyHistory.okBind] at checked
  obtain ⟨opt,_,resolve,rest⟩ := bindRun checked
  obtain _ | ⟨vt,i⟩ := opt
  · contradiction
  dsimp only at rest
  split at rest
  · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
  rename_i eq
  have sameTy : vt = t := Classical.byContradiction fun diff => eq (bne_iff_ne.mpr diff)
  subst vt
  obtain ⟨cs,_,ctors,fields⟩ := bindRun rest
  let k := (cs.getD [])[i]!
  obtain ⟨after,w,checks,last⟩ := bindRun fields
  have back : z.body.scopes = w.body.scopes := by
    repeat' first | split at last | contradiction | (cases last; rfl)
  unfold GuardLocals visible
  rw [back]
  obtain ⟨lex,table,children⟩ := sites resolve ctors
  obtain ⟨pts,_,ctor,_,_,mapped,items⟩ := table.2 τ layout
  obtain ⟨subs,args,order⟩ := namedOrder (k := k) (last := after) (xs := xs)
    (acc := k.fields.toArray.map fun _ => none) (BodyStmt.Guard.checked a d) checks children items
  obtain ⟨_,runs⟩ := namedGuardChecks (k := k) (last := after) (xs := xs) (d := d)
    (acc := k.fields.toArray.map fun _ => none) checks
  have noStruct : ∀ id, t = .def_ id → ∀ name fs,
      c.st.types[id]? ≠ some ⟨name,.struct fs⟩ := by
    rintro id rfl name fs row
    have fields := table.1
    rw [same] at row
    simp [BodyLimits.constructorFields,Cx.lookupCtor,Cx.ctorInfo,row,throw] at fields
  have plan : payload n c (generated "m") pts i k.fields subs τ v = .ok r := by
    rw [matchPat.eq_def] at matched
    simp only [(sameCtor same unit).trans ctor,Bind.bind,Except.bind] at matched
    split at matched
    · split at matched
      · exact False.elim (noStruct _ rfl _ _ (by assumption))
      · change (namedArgs k.fields xs >>= fun us =>
          payload n c (generated "m") pts i k.fields us τ v) = .ok r at matched
        rw [args] at matched
        exact matched
    change (namedArgs k.fields xs >>= fun us =>
      payload n c (generated "m") pts i k.fields us τ v) = .ok r at matched
    rw [args] at matched
    exact matched
  exact (guardPayloadLocals child order runs children same unit mapped plan).before lex

/-- No extra absence premise for a nested child. The depth decreases
on the checker side even when a constructor introduces a temporary. -/
theorem guardLocalsAt (a : Cx) (d : Nat) : GuardLocalStep a d := by
  induction d with
  | zero =>
    intro b z p t pat checked
    rw [Check.patternAt.eq_def] at checked
    contradiction
  | succ d child =>
    rintro b z ⟨kind,s⟩ t pat checked sites Φ n c τ v r same unit layout matched
    cases n with
    | zero => rw [matchPat.eq_def] at matched; contradiction
    | succ n =>
      cases kind with
      | path => exact guardPathLocals checked sites same unit layout matched
      | positional => exact guardPositionalLocals child checked sites same unit layout matched
      | named => exact guardNamedLocals child checked sites same unit layout matched
      | tuple =>
        have tuple : ∃ cs, t = .tuple cs := by
          rw [Check.patternAt.eq_def] at checked
          dsimp only at checked
          split at checked
          · cases t <;> first | contradiction | exact ⟨_,rfl⟩
          · obtain ⟨_,_,_,bad⟩ := bindRun checked; contradiction
        obtain ⟨_,rfl⟩ := tuple
        exact guardTupleLocals child checked sites same unit layout matched
      | wild =>
        rw [Check.patternAt.eq_def] at checked
        cases checked
        rw [matchPat.eq_def] at matched
        cases matched
        exact fun _ miss => ⟨miss,rfl⟩
      | bool =>
        rw [Check.patternAt.eq_def] at checked
        obtain ⟨_,_,test,last⟩ := bindRun checked
        cases last
        rw [matchPat.eq_def] at matched
        cases matched
        have body := ((BodyExpr.Lexical.Safe.expectTy _ _ _).run test).1
        intro name absent
        unfold visible at absent
        rw [body] at absent
        exact ⟨absent,rfl⟩
      | int =>
        obtain ⟨rfl,ty⟩ := intRun checked layout
        rcases ty with rfl | ⟨_,_,rfl,_⟩ <;> rw [matchPat.eq_def] at matched <;>
          cases matched <;> exact fun _ miss => ⟨miss,rfl⟩
      | or | bitVec => rw [matchPat.eq_def] at matched; contradiction

open BodyStmt (StmtPath Move)

variable {st : St} {rs : BodyLimits.RequestRoots st} {g : Graph} {model : String}

/-- A matching guard cannot be the first local disagreement, even
when a later shorthand occurs under a different lexical frame. -/
theorem matchingGuardLocals {tail e ss cost Γ Δ}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (path : StmtPath rs tail true (d+1) b (.requireLet p e s :: ss) (n+cost) Γ c)
    (head : (Check.stepStmtAt (d+1) (.requireLet p e s)).run b = .ok ((),z))
    (move : Move Γ c n z true (.requireLet p e s) cost Δ next) : GuardLocals b z c next := by
  rw [Check.stepStmtAt] at head
  obtain ⟨value,_,expr,rest⟩ := bindRun head
  obtain ⟨_,_,pattern,rest⟩ := bindRun rest
  obtain ⟨miss,_,missing,finish⟩ := bindRun rest
  cases miss
  · contradiction
  cases finish
  cases move with
  | matching read layout matched =>
    have ty := guardPrefixRead hc selected scan path expr read
    rw [ty] at layout matched
    obtain ⟨lookup,_⟩ := guardPrefixLookups hc selected scan path expr pattern
    have agree := guardLocalsAt (BodyStmt.scanCx c) d pattern lookup (c := c.deeper)
      rfl rfl layout matched
    have state := BodyStmt.missingState missing
    intro name absent
    unfold visible at absent
    rw [state] at absent
    obtain ⟨old,same⟩ := agree name absent
    unfold visible at old
    rw [(BodyExpr.exprPreserves expr).1] at old
    exact ⟨old,same⟩

theorem LocalConflict.step {name : String} (bad : LocalConflict rs name)
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ()) :
    name = "(step)" ∧ ∃ tail d b p ann e sp ss n cost Γ c z Δ next w u m,
      StmtPath rs tail true (d+1) b (.let_ p ann e sp :: ss) (n+cost) Γ c ∧
      (Check.stepStmtAt (d+1) (.let_ p ann e sp)).run b = .ok ((),z) ∧
      Move Γ c n z true (.let_ p ann e sp) cost Δ next ∧
      (ann.mapM (Check.tyAt d)).run b = .ok (w,u) ∧
      (Check.actionCallAt d e).run u = .ok (none,m) ∧ calledAction c e ≠ none := by
  obtain ⟨_,_,_,stmt,_,_,_,_,_,_,_,_,path,head,move,old,absent,hit,kind⟩ := bad
  cases stmt with
  | require => exact False.elim kind
  | requireLet =>
    obtain ⟨before,same⟩ := matchingGuardLocals hc selected scan path head move _ absent
    exact (hit (same.trans (old before))).elim
  | let_ =>
    obtain ⟨eq,called,_,_,_,read,probe⟩ := kind
    exact ⟨eq,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,path,head,move,read,probe,called⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
