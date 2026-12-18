import Pipeline.Surface.Tr.Whole.Records.BodyStmtAgreement

/-! F0019, #440. Translation of a checked require-let pattern by
induction on the checker depth, under constructor table agreement. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
open Front (CTy lay layDepth)

namespace Guard
variable {Φ : FnTyEnv} {a c : Cx} {b u m z : St} {n d i j : Nat}
  {x : Var} {ξ τ : Ty} {t : CTy} {p : Pattern} {s : Span}
  {ts pts : List Ty} {fs : List Check.Field} {ps : List Pattern}
  {qs : List (Pattern × CTy)} {rs : List (Nat × Pattern × CTy)}

variable {pat : Check.IPat} {path : _root_.Surface.Path}

private theorem boolRun {value}
    (h : (Check.patternAt (d+1) (.mk (.bool value) s) t none).run b = .ok (pat,z)) :
    t = .bool ∧ z = b := by
  rw [Check.patternAt.eq_def] at h
  obtain ⟨_,_,check,last⟩ := bindRun h
  cases last
  unfold Check.expectTy at check
  split at check
  · rename_i yes
    cases check
    cases t <;> first | exact ⟨rfl,rfl⟩ | contradiction
  · obtain ⟨_,_,_,rest⟩ := bindRun check
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

private theorem checkedBounds {i : Int} {signed : Bool} {w : IntWidth}
    (h : Check.bvFits (.bv signed w.bits) i = true) :
    inBvBounds (if signed then .signed else .unsigned) w i = true := by
  cases signed <;> simp [Check.bvFits,inBvBounds,bvMin,bvMax] at h ⊢ <;> omega

theorem intRun {i : Int} {st : St}
    (h : (Check.patternAt (d+1) (.mk (.int i) s) t none).run b = .ok (pat,z))
    (layout : lay st layDepth t = some τ) :
    z = b ∧ (τ = .int ∨ ∃ sign width, τ = .bv sign width ∧ inBvBounds sign width i = true) := by
  rw [Check.patternAt.eq_def] at h
  obtain ⟨v,m,probe,rest⟩ := bindRun h
  clear h
  unfold Check.bvWant at probe
  split at probe
  · split at probe
    · cases probe
      cases rest
      refine ⟨rfl,Or.inr ?_⟩
      rename_i signed bits eq fits
      cases Option.some.inj eq
      by_cases h8 : bits = 8
      · subst bits; cases layout; exact ⟨_,_,rfl,checkedBounds fits⟩
      by_cases h16 : bits = 16
      · subst bits; cases layout; exact ⟨_,_,rfl,checkedBounds fits⟩
      by_cases h32 : bits = 32
      · subst bits; cases layout; exact ⟨_,_,rfl,checkedBounds fits⟩
      by_cases h64 : bits = 64
      · subst bits; cases layout; exact ⟨_,_,rfl,checkedBounds fits⟩
      rw [show layDepth = (layDepth-1)+1 from rfl,lay] at layout <;> first | assumption | contradiction
    · obtain ⟨_,_,_,bad⟩ := bindRun probe
      contradiction
  · cases probe
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte] at rest
    split at rest
    · rename_i yes
      cases rest
      refine ⟨rfl,Or.inl ?_⟩
      cases t <;> first | contradiction | exact (Option.some.inj layout).symm
    · obtain ⟨_,_,_,bad⟩ := bindRun rest
      contradiction

private theorem literal {v : Open Φ τ} (read : Reads x ξ v) (term : ∀ Γ, Tm Φ Γ τ)
    (msg : String) :
    Valid x ξ b b c ⟨fun Γ => do return Tm.eq (← (← v Γ).at? τ msg) (term Γ),false,[],c⟩ := by
  apply unchanged _ (by simp)
  intro Δ get
  obtain ⟨val,h⟩ := read get
  simp [h,Tm.at?,Bind.bind,Except.bind,pure,Except.pure]

private theorem tupleCase {cs : List CTy} (ih : Induction a d)
    (h : (Check.patternAt (d+1) (.mk (.tuple ps) s) (.tuple cs) none).run b = .ok (pat,z))
    (sites : Lookups a (d+1) b (.mk (.tuple ps) s) (.tuple cs)) :
    Translates a b (.mk (.tuple ps) s) (.tuple cs) z := by
  rw [Check.patternAt.eq_def] at h
  simp only [Check.tupleTys?] at h
  split at h
  · contradiction
  rename_i len
  obtain ⟨sub,m,checks,done⟩ := bindRun h
  cases done
  rw [Lookups] at sites
  intro Φ c x ξ τ v n same unit layout safe input scan
  obtain ⟨ts,rfl,mapped,items⟩ := tupleLayout layout
  have fields := ordered (i := 0) ih (pats := sub) checks (sites cs rfl) (zipLayouts items ps)
  cases n with
  | zero => rw [BodyLimits.pattern.eq_def] at scan; contradiction
  | succ n =>
    rw [BodyLimits.pattern.eq_def] at scan
    have budget := fieldBudget (s := s) (n := n) (cost := 1) (a := a) (qs := ps.zip cs) scan
    obtain ⟨r,run,post⟩ := fields.run (cx := c) budget same unit safe (input.cast "a tuple") empty
    refine ⟨r,?_,post⟩
    have eq : ps.length = cs.length := by symm; simpa only [bne_iff_ne,Decidable.not_not] using len
    rw [matchPat.eq_def]
    simp only [sameLay same,eq,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
      mapped,Bind.bind,Except.bind]
    exact run

private theorem Valid.recorded {r : PRes Φ} (h : Valid x ξ b u c r)
    (same : Lexical u z) : Valid x ξ b z c r := by
  refine ⟨⟨h.state,h.unit,h.keep,?_⟩,h.trivial,h.test,h.ready⟩
  intro outer Δ frame sep spare
  obtain ⟨next,sep',spare'⟩ := h.postAt outer frame sep spare
  exact ⟨(same.under outer).frame next,sep',spare'⟩

private theorem positionalCase (ih : Induction a d)
    (h : (Check.patternAt (d+1) (.mk (.positional path ps) s) t none).run b = .ok (pat,z))
    (sites : Lookups a (d+1) b (.mk (.positional path ps) s) t) :
    Translates a b (.mk (.positional path ps) s) t z := by
  rw [Check.patternAt.eq_def] at h
  obtain ⟨result,m,resolve,rest⟩ := bindRun h
  clear h
  obtain _ | pair := result
  · contradiction
  obtain ⟨vt,i⟩ := pair
  dsimp only at rest
  split at rest
  · obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction
  rename_i eq
  have sameTy : vt = t := by
    apply Classical.byContradiction; intro diff; exact eq (bne_iff_ne.mpr diff)
  subst vt
  obtain ⟨cs,u,ctors,fields⟩ := bindRun rest
  split at fields
  · contradiction
  rename_i len
  let k := (cs.getD [])[i]!
  have length : ps.length = k.fields.length := by
    symm; simpa only [bne_iff_ne,Decidable.not_not] using len
  obtain ⟨subs,_,checks,last⟩ := bindRun fields
  cases last
  rw [Lookups] at sites
  obtain ⟨lex,table,children⟩ := sites resolve ctors
  intro Φ c x ξ τ v n same unit layout safe input scan
  obtain ⟨pts,ts,ctor,rfl,index,mapped,items⟩ := table.2 τ layout
  rw [positionalChecks] at checks
  have orderedFields := ordered ih checks children (zipLayouts items ps)
  rw [← positionalOrder (fs := k.fields) length (fun j f h => by simpa using h)] at orderedFields
  cases n with
  | zero => rw [BodyLimits.pattern.eq_def] at scan; contradiction
  | succ n =>
    rw [BodyLimits.pattern.eq_def] at scan
    simp only [table.1] at scan
    have budget := fieldBudget (s := s) (n := n) (cost := 2) (a := a)
      (qs := ps.zip (k.fields.map (fun f : Check.Field => f.ty))) scan
    cases n
    · exact False.elim (Nat.not_lt_zero _ budget.1)
    obtain ⟨r,run,post⟩ := orderedFields.payload budget same unit input index mapped
    refine ⟨r,?_,(post.before lex).recorded ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    rw [matchPat.eq_def]
    have hit := (sameCtor same unit).trans ctor
    change ctorOf c t path = .ok (some (i,k.fields,pts)) at hit
    simp only [hit,Bind.bind,Except.bind,length,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    exact run

private theorem namedCase {xs : Named} {other : Bool} (ih : Induction a d)
    (h : (Check.patternAt (d+1) (.mk (.named path xs other) s) t none).run b = .ok (pat,z))
    (sites : Lookups a (d+1) b (.mk (.named path xs other) s) t) :
    Translates a b (.mk (.named path xs other) s) t z := by
  rw [Lookups] at sites
  obtain ⟨miss,sites⟩ := sites
  rw [Check.patternAt.eq_def,StateT.run_bind,miss,BodyHistory.okBind] at h
  obtain ⟨result,m,resolve,rest⟩ := bindRun h
  clear h
  obtain _ | pair := result
  · contradiction
  obtain ⟨vt,i⟩ := pair
  dsimp only at rest
  split at rest
  · obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction
  rename_i eq
  have sameTy : vt = t := by
    apply Classical.byContradiction; intro diff; exact eq (bne_iff_ne.mpr diff)
  subst vt
  obtain ⟨cs,u,ctors,fields⟩ := bindRun rest
  let k := (cs.getD [])[i]!
  obtain ⟨after,w,checks,last⟩ := bindRun fields
  have back : Lexical w z := by
    repeat' first | split at last | contradiction | (cases last; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
  obtain ⟨lex,table,children⟩ := sites resolve ctors
  intro Φ c x ξ τ v n same unit layout safe input scan
  obtain ⟨pts,ts,ctor,rfl,index,mapped,items⟩ := table.2 τ layout
  obtain ⟨subs,args,orderedFields⟩ := namedOrder (k := k) (last := after) (xs := xs)
    (acc := k.fields.toArray.map fun _ => none) ih checks children items
  cases n with
  | zero => rw [BodyLimits.pattern.eq_def] at scan; contradiction
  | succ n =>
    rw [BodyLimits.pattern.eq_def] at scan
    simp only [table.1] at scan
    have budget := fieldBudget (s := s) (n := n) (cost := 2) (a := a)
      (qs := namedSites k.fields xs) scan
    cases n
    · exact False.elim (Nat.not_lt_zero _ budget.1)
    obtain ⟨r,run,post⟩ := orderedFields.payload budget same unit input index mapped
    refine ⟨r,?_,(post.before lex).recorded back⟩
    have noStruct : ∀ id, t = .def_ id → ∀ name fs,
        c.st.types[id]? ≠ some ⟨name,.struct fs⟩ := by
      rintro id rfl name fs row
      have fields := table.1
      rw [same] at row
      simp [BodyLimits.constructorFields,Cx.lookupCtor,Cx.ctorInfo,row,throw] at fields
    rw [matchPat.eq_def]
    simp only [(sameCtor same unit).trans ctor,Bind.bind,Except.bind]
    split
    · split
      · exact False.elim (noStruct _ rfl _ _ (by assumption))
      · change (namedArgs k.fields xs >>= fun subs =>
          Tr.payload _ c (generated "m") pts i k.fields subs (Front.sumTy pts) v) = .ok r
        rw [args]
        exact run
    change (namedArgs k.fields xs >>= fun subs =>
      Tr.payload _ c (generated "m") pts i k.fields subs (Front.sumTy pts) v) = .ok r
    rw [args]
    exact run

private theorem pathCase
    (h : (Check.patternAt (d+1) (.mk (.path path) s) t none).run b = .ok (pat,z))
    (sites : Lookups a (d+1) b (.mk (.path path) s) t) :
    Translates a b (.mk (.path path) s) t z := by
  rw [Lookups] at sites
  rw [Check.patternAt.eq_def] at h
  obtain ⟨cs,u,read,flow⟩ := bindRun h
  clear h
  dsimp only at flow
  rw [probeThen] at flow
  obtain ⟨opt,m,probe,rest⟩ := bindRun flow
  have resolve : (bare d path t).run b = .ok (opt,m) := by
    unfold bare
    rw [StateT.run_bind,read]
    exact probe
  clear flow probe read
  cases opt with
  | none =>
    dsimp only at rest
    obtain ⟨_,_,get,rest⟩ := bindRun rest
    cases get
    split at rest
    · obtain ⟨_,_,_,bad⟩ := bindRun rest
      contradiction
    rename_i short
    have one : path.segments.length ≤ 1 := by
      apply Classical.byContradiction; intro high
      have gt : path.segments.length > 1 := by omega
      simp [gt] at short
    obtain ⟨lex,miss⟩ := sites.1 one resolve
    cases rest
    intro Φ c x ξ τ v n same unit layout safe input scan
    cases n with
    | zero => rw [BodyLimits.pattern.eq_def] at scan; contradiction
    | succ n =>
      rw [← same] at layout
      exact ⟨_,guardName ((sameCtor same unit).trans miss) one,
        (named (b := { m with patternRoles := m.observePattern s t .binding })
          (y := Check.pathText path) layout input).before
          ⟨lex.owner,lex.unit,lex.record,lex.receiver,lex.selfTy,lex.locals⟩⟩
  | some pair =>
    obtain ⟨vt,i⟩ := pair
    obtain ⟨ctors,w,table,after⟩ := bindRun rest
    split at after
    · obtain ⟨_,_,_,bad⟩ := bindRun after
      contradiction
    rename_i good
    have eq : vt = t := by
      apply Classical.byContradiction; intro diff
      exact good (Bool.or_eq_true_iff.mpr (.inr (bne_iff_ne.mpr diff)))
    subst vt
    obtain ⟨lex,look⟩ := sites.2 resolve table
    split at after
    · rename_i nil
      cases after
      intro Φ c x ξ τ v n same unit layout safe input scan
      obtain ⟨pts,ts,ctor,rfl,index,mapped,_⟩ := look.2 τ layout
      have hit := (sameCtor same unit).trans ctor
      rw [List.isEmpty_iff.mp nil] at hit
      have enough := bareConstructorRoom same.symm unit.symm hit scan
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le enough
      rw [Nat.add_comm,matchPat.eq_def]
      simp only [hit,Bind.bind,Except.bind]
      rw [List.isEmpty_iff.mp nil] at mapped
      cases mapped
      obtain ⟨r,run,post⟩ := Fields.payload (n := k+1) (b := { w with patternRoles := w.observePattern s t (.ctor t i) }) (fs := []) (subs := [])
        (a := a) (ts := []) .nil ⟨Nat.succ_pos _,by simp⟩ same unit input index rfl
      exact ⟨r,run,post.before ⟨lex.owner,lex.unit,lex.record,lex.receiver,lex.selfTy,lex.locals⟩⟩
    · contradiction

private theorem tupleType
    (h : (Check.patternAt (d+1) (.mk (.tuple ps) s) t none).run b = .ok (pat,z)) :
    ∃ cs, t = .tuple cs := by
  rw [Check.patternAt.eq_def] at h
  dsimp only at h
  split at h
  · rename_i eq
    cases t <;> first | contradiction | exact ⟨_,rfl⟩
  · obtain ⟨_,_,_,bad⟩ := bindRun h
    contradiction

/-- All pattern forms are handled here. The only external equations
are the constructor and scope lookups in Lookups. -/
theorem checked (a : Cx) (d : Nat) : Induction a d := by
  induction d with
  | zero =>
    intro b p t pat z run
    rw [Check.patternAt.eq_def] at run
    contradiction
  | succ d ih =>
    rintro b ⟨kind,s⟩ t pat z run sites
    cases kind with
    | tuple ps =>
      obtain ⟨cs,rfl⟩ := tupleType run
      exact tupleCase ih run sites
    | positional => exact positionalCase ih run sites
    | named => exact namedCase ih run sites
    | path => exact pathCase run sites
    | wild =>
      rw [Check.patternAt.eq_def] at run
      cases run
      intro Φ c x ξ τ v n same unit layout safe input scan
      cases n
      · rw [BodyLimits.pattern.eq_def] at scan; contradiction
      · rw [matchPat.eq_def]; exact ⟨_,rfl,empty⟩
    | bool value =>
      obtain ⟨rfl,rfl⟩ := boolRun run
      intro Φ c x ξ τ v n same unit layout safe input scan
      cases layout
      cases n
      · rw [BodyLimits.pattern.eq_def] at scan; contradiction
      · rw [matchPat.eq_def]
        exact ⟨_,rfl,literal input (fun _ => Tm.boolLit value) "a boolean"⟩
    | int value =>
      intro Φ c x ξ τ v n same unit layout safe input scan
      obtain ⟨rfl,ty⟩ := intRun run layout
      cases n
      · rw [BodyLimits.pattern.eq_def] at scan; contradiction
      · rw [matchPat.eq_def]
        rcases ty with rfl | ⟨sg,w,rfl,fits⟩
        · exact ⟨_,rfl,literal input (fun _ => Tm.intLit value) "an integer"⟩
        · refine ⟨_,rfl,?_⟩
          apply unchanged _ (by simp)
          intro Δ get
          obtain ⟨val,h⟩ := input get
          simp [h,Tm.at?,checkedBvLit,fits,Bind.bind,Except.bind,pure,Except.pure]
    | bitVec | or =>
      intro Φ c x ξ τ v n same unit layout safe input scan
      cases n <;> rw [BodyLimits.pattern.eq_def] at scan <;> contradiction

theorem matching {missing σ} {Γ : TyEnv}
    (frame : Frame b Γ c) (sep : Separate c) (spare : Spare c)
    (same : c.st = a.st) (unit : c.unit = a.unit) (look : Lookups a d b p t)
    (run : (Check.patternAt d p t none).run b = .ok (pat,u))
    (miss : (Check.missing t [pat]).run u = .ok (some missing,z))
    (layout : lay a.st layDepth t = some σ) (scan : BodyLimits.pattern a false n t p = .ok ()) :
    ∃ r : PRes Φ, matchPat .testing n c.deeper p t σ (fun _ => varAt (c.temp "l") σ) = .ok r ∧
      (∃ test, r.cond (Γ.extend (c.temp "l") σ) = .ok test) ∧
      Ready r.lets (Γ.extend (c.temp "l") σ) ∧ z.within = b.within ∧
      BodyEntry.Scope z (letEnv r.lets (Γ.extend (c.temp "l") σ)) r.cx := by
  have state := missingState miss
  subst z
  obtain ⟨r,result,ok⟩ := checked a d run look (Φ := Φ) (c := c.deeper) same unit layout
    (protectedTemp (c := c) (.inl rfl)) variableRead scan
  have bound : Γ.extend (c.temp "l") σ (c.temp "l") = some σ := by simp [TyEnv.extend]
  obtain ⟨post,_,_⟩ := ok.post (frame.temp (σ := σ) spare (.inl rfl)) sep spare.deeper
  have caller := (patternCaller Φ n).1 _ _ _ _ _ _ result
  have key := congrArg Cx.key caller
  exact ⟨r,result,ok.test bound,ok.ready bound,
    post.owner.trans ((congrArg some key).trans frame.owner.symm),post.scope⟩

end Guard

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
