import Pipeline.Surface.Tr.Whole.Records.BodyExprReach

/-! #440. Recover the checker scope at a match arm in checker order.
For flat matching, recover the original row in source order. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

variable {b a u z : St} {c : Cx} {d k : Nat} {arms : List Arm} {w : Option Check.Ty}
  {input target t : Check.Ty} {v : V} {sp : Span}

/-- A pattern may write the newly opened scope. A successful expression
checks under those names and restores them when it finishes. Only ask
for the two effects on actual prefixes of the match's checker order. -/
def ArmEffects (d : Nat) (arms : List Arm) (input : Check.Ty) (b : St) (w : Option Check.Ty) : Prop :=
  ∀ {pre i post s hint a pat u}, armOrder arms b w (pre ++ i :: post) →
    Prefix d arms input b pre w s hint → Check.enter.run s = .ok ((),a) →
    (Check.patternAt d (armPattern arms[i]!) input none).run a = .ok (pat,u) →
    (∃ names, Preserves { s with body := { s.body with scopes := names :: s.body.scopes } } u) ∧
    ∀ {y m}, (Check.exprAt d (armBody arms[i]!) hint).run u = .ok (y,m) → Preserves u m

private theorem Prefix.append {xs ys h f}
    (first : Prefix d arms input b xs w a h) (next : Prefix d arms input a ys h u f) :
    Prefix d arms input b (xs ++ ys) w u f := by
  induction first with
  | nil => exact next
  | cons enter pattern body leave _ ih => exact .cons enter pattern body leave (ih next)

private theorem closedScope {m n : St} {names}
    (localScope : Preserves { b with body := { b.body with scopes := names :: b.body.scopes } } u)
    (body : Preserves u m) (leave : Check.leave.run m = .ok ((),n)) : Preserves b n := by
  cases leave
  obtain ⟨lex,unit,owner,record,mode⟩ := localScope
  obtain ⟨same,unit',owner',record',mode'⟩ := body
  refine ⟨?_,unit'.trans unit,owner'.trans owner,record'.trans record,mode'.trans mode⟩
  change { m.body with scopes := m.body.scopes.tail } = b.body
  rw [same,lex]
  rfl

theorem ArmEffects.restore (effects : ArmEffects d arms input b w)
    {pre i post s hint} (order : armOrder arms b w (pre ++ i :: post))
    (seen : Prefix d arms input b pre w s hint) : Preserves b s := by
  suffices ∀ {start xs q front}, Prefix d arms input start xs q s hint →
      Prefix d arms input b front w start q →
      armOrder arms b w (front ++ xs ++ i :: post) → Preserves start s from
    this seen .nil order
  clear seen order
  intro start xs q front tail
  induction tail generalizing front with
  | nil => exact fun _ _ => ⟨rfl,rfl,rfl,rfl,rfl⟩
  | @cons start entered u m n j js q p y endState last enter pattern body leave _ ih =>
    intro earlier perm
    rw [List.append_assoc] at perm
    obtain ⟨⟨names,localScope⟩,stable⟩ := effects perm earlier enter pattern
    obtain ⟨lex,unit,owner,record,mode⟩ := closedScope localScope (stable body) leave
    have step : Prefix d arms input start [j] q n (some (inferred q y)) :=
      .cons enter pattern body leave .nil
    obtain ⟨same,unit',owner',record',mode'⟩ :=
      ih (earlier.append step) (by simpa [List.append_assoc] using perm)
    exact ⟨same.trans lex,unit'.trans unit,owner'.trans owner,record'.trans record,mode'.trans mode⟩

theorem ArmEffects.mode (effects : ArmEffects d arms input b w) {p e hint}
    (row : RowAt d arms input target b w p e a u hint) : u.staticOnly = a.staticOnly := by
  obtain ⟨_,_,_,_,_,order,pre,hit,entered⟩ := row.start
  obtain ⟨pat,run⟩ := row.pattern
  obtain ⟨names,lex⟩ := (effects order pre entered (pat := pat) (u := u) (by rw [hit]; exact run)).1
  cases entered
  exact lex.2.2.2.2

/-- A successful flat search identifies an actual source arm, even
when several arms have identical bodies. Keep the pattern hit too. -/
theorem pickedArm {name fields k arms binds body}
    (pick : ctorArm name fields k arms = .ok (binds,body)) :
    ∃ p sp, Arm.mk p body sp ∈ arms ∧ patBinds name fields k p = some (.ok binds) := by
  induction arms with
  | nil => contradiction
  | cons arm rest ih =>
    obtain ⟨p,e,s⟩ := arm
    cases hit : patBinds name fields k p with
    | none =>
      obtain ⟨q,u,mem,ok⟩ := ih (by simpa [ctorArm,List.findSome?,hit] using pick)
      exact ⟨q,u,List.mem_cons_of_mem _ mem,ok⟩
    | some result =>
      cases result with
      | error msg => simp [ctorArm,List.findSome?,hit,Bind.bind,Except.bind] at pick
      | ok ys =>
        simp [ctorArm,List.findSome?,hit,Bind.bind,Except.bind,Pure.pure,Except.pure] at pick
        obtain ⟨rfl,rfl⟩ := pick
        exact ⟨p,s,List.mem_cons_self,hit⟩

private theorem flatPath {path : _root_.Surface.Path} {s pat}
    (run : (Check.patternAt d (.mk (.path path) s) input none).run b = .ok (pat,u))
    (sites : BodyStmt.Guard.Lookups c d b (.mk (.path path) s) input)
    (known : c.flatCtor input path = true) : Exports b u := by
  cases d with
  | zero => rw [Check.patternAt.eq_def] at run; contradiction
  | succ d =>
    rw [BodyStmt.Guard.Lookups] at sites
    rw [Check.patternAt.eq_def] at run
    obtain ⟨cs,a,read,flow⟩ := bindRun run
    dsimp only at flow
    rw [BodyStmt.Guard.probeThen] at flow
    obtain ⟨opt,m,probe,rest⟩ := bindRun flow
    have resolve : (BodyStmt.Guard.bare d path input).run b = .ok (opt,m) := by
      unfold BodyStmt.Guard.bare
      rw [StateT.run_bind,read]
      exact probe
    cases opt with
    | none =>
      -- A successful binding rules out a qualified path. The shared
      -- bare lookup law only applies to an unqualified name.
      dsimp only at rest
      obtain ⟨_,_,get,rest⟩ := bindRun rest
      cases get
      split at rest
      · obtain ⟨_,_,_,bad⟩ := bindRun rest
        contradiction
      rename_i short
      have one : path.segments.length ≤ 1 := by
        apply Classical.byContradiction
        intro high
        have gt : path.segments.length > 1 := by omega
        simp [gt] at short
      have miss := (sites.1 one resolve).2
      unfold Cx.flatCtor at known
      split at known <;> try contradiction
      rename_i hit
      unfold ctorOf at miss
      rw [hit] at miss
      simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at miss
      split at miss <;> cases miss
    | some pair =>
      obtain ⟨vt,i⟩ := pair
      obtain ⟨ctors,w,table,after⟩ := bindRun rest
      split at after
      · obtain ⟨_,_,_,bad⟩ := bindRun after
        contradiction
      rename_i good
      have eq : vt = input := by
        apply Classical.byContradiction
        intro diff
        exact good (Bool.or_eq_true_iff.mpr (.inr (bne_iff_ne.mpr diff)))
      subst vt
      have lex := (sites.2 resolve table).1
      split at after <;> try contradiction
      cases after
      exact ⟨lex.unit,lex.owner,lex.record,lex.receiver,lex.selfTy,
        fun _ _ _ hit => ⟨_,by rwa [lex.locals] at hit⟩⟩

private theorem flatMember {ps q} (ok : flatAlts c input ps = true) (hit : q ∈ ps) :
    flatPattern c input q = true := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rw [flatAlts,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp hit with rfl | rest
    · exact ok.1
    · exact ih ok.2 rest

/-- Follow the first successful alternative, including nested groups,
without replacing a source match by a search on body equality. -/
theorem flatLeaf {p q name fields binds}
    (parent : Alternative p q) (flat : flatPattern c input q = true)
    (pick : patBinds name fields k q = some (.ok binds)) :
    ∃ r j, Alternative p r ∧ (∀ ps s, r ≠ Pattern.mk (.or ps) s) ∧
      flatPattern c input r = true ∧ patBinds name fields (j+1) r = some (.ok binds) := by
  induction k generalizing q with
  | zero => rw [patBinds] at pick; cases pick
  | succ k ih =>
    by_cases group : ∃ ps s, q = Pattern.mk (.or ps) s
    · obtain ⟨ps,s,rfl⟩ := group
      rw [patBinds] at pick
      rw [flatPattern] at flat
      obtain ⟨before,r,after,rfl,hit,_⟩ := List.findSome?_eq_some_iff.mp pick
      have mem : r ∈ before ++ r :: after := by simp
      exact ih (.pick parent mem) (flatMember flat mem) hit
    exact ⟨q,k,parent,fun ps s eq => group ⟨ps,s,eq⟩,flat,pick⟩

private theorem compatible {s m} (same : Preserves a s) (step : Exports s m)
    (out : Exports m u) : Exports a u := by
  obtain ⟨lex,unit,owner,record,_⟩ := same
  refine ⟨out.unit.trans (step.unit.trans unit),out.owner.trans (step.owner.trans owner),
    out.record.trans (step.record.trans record),?_,?_,?_⟩
  · rw [out.receiver,step.receiver,lex]
  · rw [out.selfTy,step.selfTy,lex]
  intro x ty info read
  obtain ⟨o,hit⟩ := out.names x ty info read
  have original := step.names x ty o hit
  rwa [lex] at original

inductive PayloadPattern : Pattern → Prop where
  | positional {p xs s} : PayloadPattern (.mk (.positional p xs) s)
  | named {p fs other s} : PayloadPattern (.mk (.named p fs other) s)

/-- Only payloads require a correspondence between field indices and
checker writes. Wildcards and nullary constructors produce no writes. -/
def PayloadHistory (c : Cx) (d : Nat) (arms : List Arm) (input target : Check.Ty)
    (b : St) (w : Option Check.Ty) (k : Nat) : Prop :=
  ∀ {cs ctor p e a u hint q j binds}, c.ctorInfo input = .ok cs →
    flatNames c input arms = true → ctor ∈ cs →
    ctorArm ctor.1 (ctor.2.map c.patternField) k arms = .ok (binds,e) →
    patBinds ctor.1 (ctor.2.map c.patternField) k p = some (.ok binds) →
    RowAt d arms input target b w p e a u hint → Alternative p q → PayloadPattern q →
    flatPattern c input q = true →
    patBinds ctor.1 (ctor.2.map c.patternField) (j+1) q = some (.ok binds) →
    ∃ z, FieldWrites ctor.2 binds a z ∧ Exports z u

theorem ArmHistory.flat (rows : ArmHistory c d arms input v.ty b w)
    (schedule : ArmSchedule d arms input sp b w v z)
    (origin : t = input ∨ (Check.narrowsToNat input .nat = true ∧ t = .nat))
    (payload : PayloadHistory c d arms input v.ty b w k) :
    FlatHistory c d arms input v.ty b w t k := by
  intro cs ctor binds e table names member pick
  rcases origin with rfl | ⟨_,rfl⟩
  case inr => contradiction
  obtain ⟨p,asp,mem,found⟩ := pickedArm pick
  obtain ⟨a,u,hint,row⟩ := schedule.atArm mem
  have known : flatPattern c t p = true := List.all_eq_true.mp names _ mem
  obtain ⟨q,j,choice,single,flat,hit⟩ := flatLeaf Alternative.same known found
  suffices ∃ z, FieldWrites ctor.2 binds a z ∧ Exports z u by
    obtain ⟨endState,fields,agree⟩ := this
    exact ⟨p,a,u,hint,endState,row,fields,agree⟩
  obtain ⟨depth,s,pat,m,same,run,sites,out⟩ := rows.replay row choice single
  obtain ⟨kind,sp⟩ := q
  cases kind
  case positional =>
    exact payload table names member pick found row choice .positional flat hit
  case named =>
    exact payload table names member pick found row choice .named flat hit
  case or => exact False.elim (single _ _ rfl)
  case wild =>
    rw [patBinds] at hit
    cases hit
    cases depth with
    | zero => rw [Check.patternAt.eq_def] at run; contradiction
    | succ d =>
      rw [Check.patternAt.eq_def] at run
      cases run
      exact ⟨a,.nil,compatible same ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ _ h => ⟨_,h⟩⟩ out⟩
  case path =>
    rw [flatPattern] at flat
    rw [patBinds] at hit
    dsimp only at hit
    split at hit <;> try contradiction
    cases hit
    exact ⟨a,.nil,compatible same (flatPath run sites flat) out⟩
  all_goals rw [patBinds.eq_def] at hit; cases hit

/-- The three checker premises left after exposing the checker order,
the selected source rows and the zero-write flat patterns. -/
structure PatternFacts (c : Cx) (d : Nat) (arms : List Arm) (input target : Check.Ty)
    (b : St) (w : Option Check.Ty) (k : Nat) : Prop where
  effects : ArmEffects d arms input b w
  reads : PatternReads c d arms input target b w
  fields : PayloadHistory c d arms input target b w k

theorem PatternFacts.history (facts : PatternFacts c d arms input v.ty b w k)
    (schedule : ArmSchedule d arms input sp b w v z)
    (origin : t = input ∨ (Check.narrowsToNat input .nat = true ∧ t = .nat)) :
    ArmHistory c d arms input v.ty b w ∧ FlatHistory c d arms input v.ty b w t k := by
  have rows : ArmHistory c d arms input v.ty b w :=
    ⟨facts.reads,ArmEffects.restore facts.effects,ArmEffects.mode facts.effects⟩
  exact ⟨rows,rows.flat schedule origin facts.fields⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
