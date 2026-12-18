import Pipeline.Surface.Tr.Whole.Records.BodyImplicitName

/-! F0019, #440. Transfer implicit-name absence through an ordinary
let, including the annotation, pattern and all subsequent statements. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open BodyStmt (Suffixes binding)
open BodyLimits (ScanCx roots RequestRoots)

variable {d n : Nat} {a b t u z : St} {r : Check.Ty} {v : V} {out : Option V}
  {k : FocusAt true} {act : Bool} {ss before after : List SStmt} {stmt : SStmt}
  {tail x : SExpr} {s sp loc : Span} {ann : Option TypeExpr} {pat : Pattern}
  {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}

private theorem grows : ByRole.Grows sp (suffixSites n ss tail) .resolution :=
  ByRole.Grows.seq (ByRole.growsList fun _ => ByRole.growsStmt) ByRole.growsVisit

private theorem afterStatement (trace : Suffixes d r tail z act out b ss)
    (apart : ByRole.Apart k.key.span (suffixSites n ss tail) .resolution)
    (h : State k b) : State k z := by
  induction trace with
  | value run =>
    rw [suffixNil] at apart
    exact ((Slots.step d).exprAt _ _ (child.expr fun _ => apart) h run).1
  | action run =>
    rw [suffixNil] at apart
    exact ((Slots.step d).stepAt _ _ (child.expr fun _ => apart) h run).1
  | cons run _ _ ih =>
    rw [suffixCons] at apart
    obtain ⟨first,last⟩ := apart.seq ByRole.growsStmt grows
    exact ih last (prefixStep (child.stmt fun _ => first) h run)

/-- Preserve the name from the input of the chosen statement to its
output. No resolution is read from the type slot of its operand. -/
structure VacantHead (stmt : SStmt) (pos : Span) (b t : St) : Prop where
  cost : ∀ n, ByRole.Cost pos (statements n stmt) 1 .resolution
  keep : ∀ {k : FocusAt true} {n}, k.key.span = pos →
    ByRole.Room pos (statements n stmt) 1 .resolution → State k b → State k t

theorem VacantHead.suffix (site : VacantHead stmt sp b t)
    (rest : Suffixes d r tail z act out t ss) : VacantSuffix (stmt :: ss) tail sp b z := by
  constructor
  · intro n; rw [suffixCons]; exact ByRole.Cost.seq (site.cost n) grows
  intro k n eq room h
  rw [suffixCons] at room
  obtain ⟨rhs,last⟩ := room.split (site.cost n) grows
  rw [← eq] at last
  exact afterStatement rest (last.none grows) (site.keep eq rhs h)

local notation "walk" => BodyLimits.Occurrence.visit

theorem Vacant.input {w}
    (site : Vacant x sp a u) (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,a))
    (post : ∀ {k : FocusAt true}, State k u → State k t) :
    VacantHead (.let_ pat ann x loc) sp b t := by
  constructor
  · intro n
    rw [statements]
    exact ByRole.Cost.seq ByRole.growsVisit
      (ByRole.Cost.seq (ByRole.growsOpt fun _ => ByRole.growsVisit) (site.cost n))
  intro k n eq room h
  rw [statements] at room
  have types := ByRole.growsOpt (sp := sp) (role := .resolution)
    (o := ann) (f := fun te => walk n (.ty te)) fun _ => ByRole.growsVisit
  obtain ⟨annotation,rhs⟩ :=
    (room.split ByRole.growsVisit (ByRole.Cost.seq types (site.cost n))).2.split types (site.cost n)
  rw [← eq] at annotation types
  have clear : Good k ann := fun _ hit => child.ty fun _ => (annotation.none types).opt _ hit
  have start := (optMap clear (fun te ok => (Slots.step d).tyAt te ok) h read).1
  exact post (site.keep eq rhs start)

theorem statement {f : FnItem}
    (evidence : RecordedSuffix g m c f act (before ++ stmt :: after) tail)
    (selected : roots c.st = .ok rs) (body : f.body = .mk (before ++ stmt :: after) tail s) :
    ∃ a t, BodyStmt.Head a t act (checkDepth-1) stmt ∧
      (if act then Check.stepStmtAt (checkDepth-1) stmt else binding (checkDepth-1) stmt).run a =
        .ok ((),t) ∧
      Index.State (Index.extent a) a ∧ a.cur = c.unit ∧ Pass.During t c.st ∧
      (act = true → ProbeScope c a) ∧
      (∀ {y u}, StatementSlot.Inside (checkDepth-1) act a stmt y u → Saved c u y.sp) ∧
      ∀ {pos}, VacantHead stmt pos a t → BodyLimits.resolved c pos = none := by
  obtain ⟨_,_,_,_,loop,entry,result,loc,tables,base,save,frame⟩ := interval evidence selected body
  obtain ⟨a,t,pre,head,actual,more⟩ := StatementSlot.splitAt loop
  obtain ⟨valid,_,home⟩ := pre.indices entry result
  refine ⟨a,t,head,actual,valid,home.trans loc,(StatementSlot.during more).trans tables,?_,?_,
    fun site => frame ((site.suffix more).prefix pre)⟩
  · intro action
    subst act
    have prior := StatementSlot.probesAt (rest := stmt :: after) pre .here
    exact (base.scope selected).move prior.progress.toEffect (beforeOwner prior)
  intro y u site
  exact save (x := y) site.costSuffix fun _ h active room {_ _} trace =>
    site.keep pre h active room trace

/-- Type and resolution evidence for the same run. Name absence needs
the surrounding state transition as well as the final type slot. -/
structure Framed (c : ScanCx) (x : SExpr) : Prop where
  visit : ∃ d a w u, ValueRun d a x w u ∧
    Index.State (Index.extent a) a ∧ Index.Good (Index.extent a) w ∧
    a.cur = c.unit ∧ Pass.During u c.st ∧
    (∀ {y z}, InsideValue a u x y z → Saved c z y.sp) ∧
    ∀ {pos}, Vacant x pos a u → BodyLimits.resolved c pos = none

theorem Framed.letValue {f : FnItem}
    (evidence : RecordedSuffix g m c f false (before ++ .let_ pat ann x loc :: after) tail)
    (selected : roots c.st = .ok rs)
    (body : f.body = .mk (before ++ .let_ pat ann x loc :: after) tail s) :
    Framed c x := by
  obtain ⟨_,_,head,actual,valid,home,later,_,keep,frame⟩ := statement evidence selected body
  cases head with
  | value read expr pattern _ _ =>
    obtain ⟨start,want⟩ := StatementSlot.inputStart valid read
    obtain ⟨_,run⟩ := ValueRun.full expr
    have bound := ((Pass.step _).letPatternAt _ _ _).progress (b := true) pattern
    refine ⟨_,_,_,_,run,start,want,(BodyBindings.annotationPass read).cur.trans home,
      bound.during.trans later,?_,?_⟩
    · intro y u site
      exact keep (StatementSlot.Inside.input site actual read fun h =>
        ((Slots.step _).letPatternAt _ _ _ h pattern).1)
    intro pos site
    exact frame (site.input read fun h => ((Slots.step _).letPatternAt _ _ _ h pattern).1)

theorem Framed.tailValue {f : FnItem}
    (evidence : RecordedSuffix g m c f act ss x)
    (selected : roots c.st = .ok rs) (body : f.body = .mk ss x s)
    (plain : act = true → BodyLimits.directValue x.k = true) : Framed c x := by
  obtain ⟨_,_,_,_,trace,valid,ret,home,tables,save,frame⟩ := returned evidence selected body
  obtain ⟨_,_,_,expr⟩ := TailSlot.result (d := checkDepth-2) plain trace
  obtain ⟨_,hit⟩ := ValueRun.full expr
  exact ⟨_,_,_,_,hit,valid,Index.Good.some ret,home,tables,
    fun site => save (site.returned trace),frame⟩

theorem Framed.noCall {p : _root_.Surface.Path} {args : List Arg} {i err}
    (seen : Framed c (.mk (.call (.mk (.path p) sp) args) s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (lookup : CompoundLookup c n (.call (.mk (.path p) sp) args) s err)
    (gap : Frontier err i (.job c n (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (bad : Child.run i (.job c n (.value (.mk (.call (.mk (.path p) sp) args) s))) = .error err) :
    False := by
  cases i with
  | zero => cases gap
  | succ i =>
    rcases valueFailure hc (d := i) (n := n)
        (e := .mk (.call (.mk (.path p) sp) args) s) bad with ⟨_,_,tag,_⟩ | clean
    · rw [gap.missingRecord] at tag; contradiction
    obtain ⟨_,_,_,_,run,valid,want,home,tables,save,frame⟩ := seen.visit
    have site := run.choose_spec.elim (fun h => InsideValue.here h) (fun h => InsideValue.intrinsic h)
    exact noGap hc selected lookup clean.clean run valid want home tables (save site) frame

open BodyLimits.Failure (Eligible draw? boundKey)
open StatementSlot (Revisit negative)

private theorem bindings (ws : List BodyBindings.Write) (h : State k z) :
    State k (ws.foldl BodyBindings.push z) := by
  induction ws generalizing z with
  | nil => exact h
  | cons _ _ ih =>
    exact ih (h.plain rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

/-- A direct name probe does not visit any operands on failure. Transfer
both occurrence roles back to the state immediately after annotation. -/
theorem Framed.letAction {f : FnItem}
    (evidence : RecordedSuffix g m c f true (before ++ .let_ pat ann x loc :: after) tail)
    (selected : roots c.st = .ok rs)
    (body : f.body = .mk (before ++ .let_ pat ann x loc :: after) tail s)
    (ready : Eligible c true pat x) (plain : draw? x = none) (ordinary : boundKey c x = none)
    (once : ¬ Revisit x) : Framed c x := by
  obtain ⟨_,t,head,actual,valid,home,later,probed,keep,frame⟩ := statement evidence selected body
  cases head with
  | step read intro post =>
    obtain ⟨start,want⟩ := StatementSlot.inputStart valid read
    have unit := (BodyBindings.annotationPass read).cur.trans home
    subst t
    cases intro with
    | choice draw one =>
      obtain ⟨_,shape⟩ := draw
      simp [draw?,shape,one] at plain
    | action probe edge _ | destruct probe edge _ _ _ =>
      have more := ((Pass.Safe.addStep _).progress (b := true) edge).during
      have scope := (probed rfl).move (BodyBindings.annotationPass read) (annotationOwner read)
      exact (scope.noFallback selected probe unit (more.trans ((writesDuring _ _).trans later))
        (ready.key rfl plain) ordinary).elim
    | value probe expr =>
      obtain ⟨le,prior,_⟩ := (Index.step _).actionCallAt _ (Index.Extent.refl _) start probe
      have check := ((Pass.step _).actionCallAt _).progress (b := true) probe
      obtain ⟨_,run⟩ := ValueRun.full expr
      refine ⟨_,_,_,_,run,prior,Index.Bound.more le want,check.cur.trans unit,
        (writesDuring _ _).trans later,?_,?_⟩
      · intro y u site
        refine keep (StatementSlot.Inside.input ⟨site.later,site.cost,?_⟩ actual read (afterWrites _))
        intro mode n k h active room
        exact site.protect (negative once h probe) (check.record.trans active) room
      intro pos site
      refine frame (Vacant.input ⟨site.cost,?_⟩ read (bindings _))
      intro k n eq room h
      exact site.keep eq room (negative once h probe)

/-- No added premise about name resolution, including at a path whose
span differs from the callee expression. -/
theorem noReturn {f : FnItem} {outer err i} {p : _root_.Surface.Path} {args : List Arg}
    (evidence : RecordedSuffix g m c f false ss (.mk (.call (.mk (.path p) sp) args) s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (body : f.body = .mk ss (.mk (.call (.mk (.path p) sp) args) s) outer)
    (lookup : CompoundLookup c n (.call (.mk (.path p) sp) args) s err)
    (gap : Frontier err i (.job c n (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (bad : Child.run i (.job c n (.value (.mk (.call (.mk (.path p) sp) args) s))) = .error err) :
    False :=
  (Framed.tailValue evidence selected body (by simp)).noCall hc selected lookup gap bad

theorem Framed.guard {f : FnItem}
    (evidence : RecordedSuffix g m c f act (before ++ .require x loc :: after) tail)
    (selected : roots c.st = .ok rs)
    (body : f.body = .mk (before ++ .require x loc :: after) tail s) : Framed c x := by
  obtain ⟨_,_,head,actual,valid,home,later,_,keep,frame⟩ := statement evidence selected body
  cases head with
  | guard test =>
    obtain ⟨_,run⟩ := ValueRun.full test
    refine ⟨_,_,_,_,run,valid,Index.Good.some (Index.Nominal.scalar (by trivial)),home,later,?_,?_⟩
    · intro y u site
      refine keep ⟨site.cost,?_⟩
      intro mode n z k h active room other
      rw [actual] at other
      cases other
      exact site.protect h active room
    intro pos site
    exact frame ⟨site.cost,site.keep⟩

theorem Framed.matching {f : FnItem}
    (evidence : RecordedSuffix g m c f act (before ++ .requireLet pat x loc :: after) tail)
    (selected : roots c.st = .ok rs)
    (body : f.body = .mk (before ++ .requireLet pat x loc :: after) tail s) : Framed c x := by
  obtain ⟨_,_,head,actual,valid,home,later,_,keep,frame⟩ := statement evidence selected body
  cases head with
  | matching test pattern miss =>
    obtain ⟨_,run⟩ := ValueRun.full test
    have patEff := ((Pass.step _).patternAt _ _ _).progress (b := true) pattern
    have missEff := (Pass.Safe.missing _ _).progress (b := true) miss
    refine ⟨_,_,_,_,run,valid,Index.Good.none,home,
      patEff.during.trans (missEff.during.trans later),?_,?_⟩
    · intro y u site
      refine keep ⟨fun n => Cost.seq growsVisit (site.cost n),?_⟩
      intro mode n z k h active room other
      rw [actual] at other
      cases other
      rw [statements] at room
      obtain ⟨held,snap⟩ := site.protect h active (room.split growsVisit (site.cost n)).2
      have after := ((Slots.step _).patternAt _ _ _ held pattern).1
      exact ⟨(Slots.Safe.missing _ _ after miss).1,snap⟩
    intro pos site
    refine frame ⟨fun n => ByRole.Cost.seq ByRole.growsVisit (site.cost n),?_⟩
    intro k n eq room h
    rw [statements] at room
    have held := site.keep eq (room.split ByRole.growsVisit (site.cost n)).2 h
    exact (Slots.Safe.missing _ _ (((Slots.step _).patternAt _ _ _ held pattern).1) miss).1

/-- The ordinary plan is sufficient for an action let. A specialized
callee is resolved independently of the negative probe's type arguments. -/
theorem noLet {f : FnItem} {fn : SExpr} {args : List Arg} {i err}
    (evidence : RecordedSuffix g m c f act
      (before ++ .let_ pat ann (.mk (.call fn args) sp) loc :: after) tail)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (body : f.body = .mk (before ++ .let_ pat ann (.mk (.call fn args) sp) loc :: after) tail s)
    (ready : Eligible c act pat (.mk (.call fn args) sp))
    (plain : act = true → draw? (.mk (.call fn args) sp) = none ∧
      boundKey c (.mk (.call fn args) sp) = none)
    (lookup : CompoundLookup c n (.call fn args) sp err)
    (gap : Frontier err i (.job c n (.value (.mk (.call fn args) sp))))
    (bad : Child.run i (.job c n (.value (.mk (.call fn args) sp))) = .error err) : False := by
  cases ValueRecording.namedOrPredicate lookup.root lookup.notPredicate with
  | specialized => exact (lookup.noSpecialized hc selected).elim
  | ordinary =>
    cases act with
    | false => exact (Framed.letValue evidence selected body).noCall hc selected lookup gap bad
    | true =>
      obtain ⟨draw,key⟩ := plain rfl
      exact (Framed.letAction evidence selected body ready draw key (by intro h; cases h)).noCall
        hc selected lookup gap bad

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
