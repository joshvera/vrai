import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleArms

/-! F0019, #440. Project the outer recording intervals onto each
child of a checked payload in the order its bindings are introduced. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory

/-- The source walk starts three steps below the replay scan. Each
alternative consumes one step in both, even through nested groups. -/
structure ReplayAt (cx : Cx) (u : St) (p : _root_.Surface.Pattern) (t : Check.Ty)
    (level : Nat) : Prop where
  room : ∀ sp, BodyHistory.Slots.ByRole.Room sp
    (BodyLimits.Occurrence.visit (level+1) (.pat p)) 1 .pattern
  replayed : BodyLimits.replayPattern cx (level+4) t p = none
  valid : cx.unit < cx.st.units.size
  clear : cx.st.opaqueTys = []
  active : u.record = true
  unit : u.cur = cx.unit
  owner : u.within = some cx.key

open Guard.Observed RecordingFrame in
/-- The remaining recording inputs live at the outer arm. For each
charged role, account for the surrounding calls and the resolver. -/
structure ArmIntervals (cx : Cx) (d : Nat) (u z : St) (p : _root_.Surface.Pattern) : Prop where
  walk : WalksPatternRoles
  outside : ∀ sp, Charged sp p →
    Interval cx sp (BodyEntry.recordingStart cx.st) u ∧ Interval cx sp z cx.st
  active : ∃ f : Slots.Focus, Active f u ∧ ∀ sp, Charged sp p →
    ∀ i, i < d → ∀ path w, Walks (policy cx sp) f (Check.resolveCtorAt i path w)

open Guard.Observed RecordingFrame Slots BodyLimits.Occurrence

variable {cx : Cx} {d n : Nat} {b z : St} {sp : Span} {f : Focus}
  {qs : List (_root_.Surface.Pattern × Check.Ty)} {pats : List Check.IPat}

private theorem apartChecks (walk : WalksPatternRoles)
    (resolve : ∀ i, i < d → ∀ path w, Walks (policy cx sp) f (Check.resolveCtorAt i path w))
    (away : ∀ r ∈ qs, ByRole.Apart sp (visit n (.pat r.1)) .pattern)
    (checks : (Guard.checkList d qs).run b = .ok (pats,z)) (start : Active f b) :
    Interval cx sp b z := by
  unfold Guard.checkList at checks
  induction qs generalizing b pats with
  | nil => cases checks; exact .empty
  | cons pair qs ih =>
    obtain ⟨q,t⟩ := pair
    rw [List.mapM_cons] at checks
    obtain ⟨pat,m,head,rest⟩ := bindRun checks
    obtain ⟨_,_,tail,last⟩ := bindRun rest
    cases last
    dsimp only at head
    obtain ⟨active,left⟩ := apartPattern walk resolve (away _ (.head _)) head start
    exact .seq left (ih (fun r mem => away r (.tail _ mem)) tail active)

def AtChild (cx : Cx) (d : Nat) (b : St) (q : _root_.Surface.Pattern) (t : Check.Ty) : Prop :=
  ∀ {pat z}, (Check.patternAt d q t none).run b = .ok (pat,z) → ArmIntervals cx d b z q

/-- For the head, frame the remaining children. For any later child,
frame the head and transfer the extended prefix to the tail. -/
theorem childIntervals (walk : WalksPatternRoles)
    (checks : (Guard.checkList d qs).run b = .ok (pats,z))
    (room : ∀ sp, ByRole.Room sp (alternatives n (qs.map Prod.fst)) 1 .pattern)
    (start : Active f b)
    (resolve : ∀ row ∈ qs, ∀ sp, Charged sp row.1 →
      ∀ i, i < d → ∀ path w, Walks (policy cx sp) f (Check.resolveCtorAt i path w))
    (outside : ∀ row ∈ qs, ∀ sp, Charged sp row.1 →
      Interval cx sp (BodyEntry.recordingStart cx.st) b ∧ Interval cx sp z cx.st) :
    Guard.Each d (AtChild cx d) b qs := by
  unfold Guard.checkList at checks
  induction qs generalizing b pats with
  | nil => exact True.intro
  | cons pair qs ih =>
    obtain ⟨q,t⟩ := pair
    rw [List.mapM_cons] at checks
    obtain ⟨pat,m,head,rest⟩ := bindRun checks
    obtain ⟨_,_,tail,last⟩ := bindRun rest
    cases last
    dsimp only at head
    have res := resolve (q,t) (.head _)
    have active := selectedActive walk (res q.sp (fun _ => Guard.Observed.patternCost q)) head start
    rw [Guard.Each]
    constructor
    · intro pat' z' actual
      rw [head] at actual
      cases actual
      refine ⟨walk,?_,f,start,res⟩
      intro sp cost
      obtain ⟨left,right⟩ := outside (q,t) (.head _) sp cost
      have sides := separate (pre := []) (post := qs.map Prod.fst) (room sp) (cost n)
      exact ⟨left,.seq (apartChecks walk (res sp cost)
        (fun r mem => sides.2 r.1 (List.mem_map_of_mem mem)) tail active) right⟩
    · intro pat' z' actual
      rw [head] at actual
      cases actual
      refine ih tail ?_ active (fun r mem => resolve r (.tail _ mem)) ?_
      · intro sp
        have h := room sp
        change ByRole.Room sp (visit n (.pat q) >>= fun _ =>
          alternatives n (qs.map Prod.fst)) 1 .pattern at h
        exact (h.split ByRole.growsVisit (ByRole.growsList (fun _ => ByRole.growsVisit))).2
      · intro r mem sp cost
        have h := room sp
        change ByRole.Room sp (visit n (.pat q) >>= fun _ =>
          alternatives n (qs.map Prod.fst)) 1 .pattern at h
        have later := charged (ps := qs.map Prod.fst) (List.mem_map_of_mem mem) (cost n)
        have away := (h.split ByRole.growsVisit later).1.none ByRole.growsVisit
        have left := apartPattern walk (resolve r (.tail _ mem) sp cost) away head start
        obtain ⟨before,after⟩ := outside r (.tail _ mem) sp cost
        exact ⟨.seq before left.2,after⟩

variable {ps : List _root_.Surface.Pattern} {us : List Check.Ty} {pos : Span}
  {level : Nat} {pat : Check.IPat}

private theorem tupleCharge {q : _root_.Surface.Pattern}
    (mem : q ∈ ps) (cost : Charged sp q) :
    Charged sp (.mk (.tuple ps) pos) := by
  intro n
  cases n with
  | zero => intro x y run; rw [BodyLimits.Occurrence.visit] at run; contradiction
  | succ n =>
    rw [BodyLimits.Occurrence.visit.eq_def]
    exact ByRole.Cost.seq (i := 0) (j := 1) ByRole.growsAdd (charged mem (cost n))

theorem ReplayAt.tupleRoom (facts : ReplayAt cx b (.mk (.tuple ps) pos) (.tuple us) level)
    (sp : Span) : ByRole.Room sp (alternatives level ps) 1 .pattern := by
  have h := facts.room sp
  rw [BodyLimits.Occurrence.visit.eq_def] at h
  change ByRole.Room sp (add .pattern pos >>= fun _ => alternatives level ps) 1 .pattern at h
  exact (h.split ByRole.growsAdd (ByRole.growsList (fun _ => ByRole.growsVisit))).2

/-- Tuple checks perform no role write of their own. The length test
identifies the full source walk with the checker's zipped list. -/
theorem ArmIntervals.tupleChildren
    (outer : ArmIntervals cx (d+1) b z (.mk (.tuple ps) pos))
    (run : (Check.patternAt (d+1) (.mk (.tuple ps) pos) (.tuple us) none).run b = .ok (pat,z))
    (facts : ReplayAt cx b (.mk (.tuple ps) pos) (.tuple us) level) :
    Guard.Each d (AtChild cx d) b (ps.zip us) := by
  rw [Check.patternAt.eq_def] at run
  simp only [Check.tupleTys?] at run
  split at run
  · contradiction
  rename_i len
  simp at len
  obtain ⟨subs,m,checks,last⟩ := bindRun run
  cases last
  obtain ⟨f,start,resolve⟩ := outer.active
  refine childIntervals (n := level) (pats := subs) outer.walk checks ?_ start ?_ ?_
  · intro sp
    rw [List.map_fst_zip (Nat.le_of_eq len.symm)]
    exact facts.tupleRoom sp
  · intro r mem sp cost i lt
    exact resolve sp (tupleCharge (List.of_mem_zip mem).1 cost) i (Nat.lt_succ_of_lt lt)
  · intro r mem sp cost
    exact outer.outside sp (tupleCharge (List.of_mem_zip mem).1 cost)

/-- Recursive lookup is requested only at an actual child visit, with
the recording intervals and replay facts derived at that input. -/
def ChildStep (cx : Cx) (d : Nat) (b : St) (q : _root_.Surface.Pattern) (t : Check.Ty) : Prop :=
  ∀ {ip m level}, (Check.patternAt d q t none).run b = .ok (ip,m) →
    ReplayAt cx b q t level → ArmIntervals cx d b m q → Guard.Lookups cx d b q t

theorem childCases
    (valid : cx.unit < cx.st.units.size) (clear : cx.st.opaqueTys = [])
    (active : b.record = true) (unit : b.cur = cx.unit) (owner : b.within = some cx.key)
    (room : ∀ r ∈ qs, ∀ sp, ByRole.Room sp (visit level (.pat r.1)) 1 .pattern)
    (windows : Guard.Each d (AtChild cx d) b qs)
    (step : Guard.Each d (ChildStep cx d) b qs) :
    Guard.Each d (ChildCase cx d (level+3)) b qs := by
  induction qs generalizing b with
  | nil => exact True.intro
  | cons pair qs ih =>
    obtain ⟨q,t⟩ := pair
    rw [Guard.Each] at windows step ⊢
    constructor
    · intro ip m run replay
      have sub := room (q,t) (.head _)
      cases level with
      | zero =>
        obtain ⟨_,_,bad,_⟩ := sub q.sp
        rw [BodyLimits.Occurrence.visit] at bad
        contradiction
      | succ l =>
        exact step.1 run (level := l) ⟨sub,replay,valid,clear,active,unit,owner⟩ (windows.1 run)
    · intro ip m run
      have eff := ((Pass.step d).patternAt q t none).run (b := true) run
      have keep := (BodyExpr.Lexical.step d).patternAt q t none b ⟨rfl,rfl⟩ run
      exact ih (eff.record.trans active) (eff.cur.trans unit) (keep.owner.trans owner)
        (fun r mem => room r (.tail _ mem)) (windows.2 ip m run) (step.2 ip m run)

theorem ArmIntervals.tupleLookups
    (outer : ArmIntervals cx (d+1) b z (.mk (.tuple ps) pos))
    (run : (Check.patternAt (d+1) (.mk (.tuple ps) pos) (.tuple us) none).run b = .ok (pat,z))
    (facts : ReplayAt cx b (.mk (.tuple ps) pos) (.tuple us) level)
    (step : Guard.Each d (ChildStep cx d) b (ps.zip us)) :
    Guard.Lookups cx (d+1) b (.mk (.tuple ps) pos) (.tuple us) := by
  apply Guard.Observed.tupleLookups run facts.replayed
  refine childCases facts.valid facts.clear facts.active facts.unit facts.owner ?_
    (outer.tupleChildren run facts) step
  intro r mem sp
  exact (facts.tupleRoom sp).each (fun _ => ByRole.growsVisit) r.1 (List.of_mem_zip mem).1

variable {p : _root_.Surface.Pattern} {t : Check.Ty} {path : _root_.Surface.Path}
  {i : Nat} {u v : St}

/-- A constructor is resolved before the payload checks and observed
afterwards. Each child sees the resolver in its prefix and the parent
write in its suffix. The parent sees all children in its prefix. -/
theorem ArmIntervals.payloadCases
    (outer : ArmIntervals cx (d+1) b z p)
    (facts : ReplayAt cx b p t level)
    (root : Charged pos p)
    (hit : (Check.resolveCtorAt d path (some t)).run b = .ok (some (t,i),u))
    (checks : (Guard.checkList d qs).run u = .ok (pats,v))
    (write : z = { v with patternRoles := v.observePattern pos t (.ctor t i) })
    (room : ∀ sp, ByRole.Room sp
      (add .pattern pos >>= fun _ => alternatives level (qs.map Prod.fst)) 1 .pattern)
    (lift : ∀ r ∈ qs, ∀ sp, Charged sp r.1 → Charged sp p) :
    Interval cx pos (BodyEntry.recordingStart cx.st) v ∧ Interval cx pos z cx.st ∧
    (Guard.Each d (ChildStep cx d) u qs → Guard.Each d (ChildCase cx d (level+3)) u qs) := by
  obtain ⟨f,start,resolve⟩ := outer.active
  have fields (sp : Span) : ByRole.Room sp (alternatives level (qs.map Prod.fst)) 1 .pattern :=
    ((room sp).split ByRole.growsAdd (ByRole.growsList (fun _ => ByRole.growsVisit))).2
  have cost : ByRole.Cost pos (add .pattern pos) 1 .pattern := by
    have paid := Guard.Observed.patternCost (d := 1) (.mk .wild pos)
    rw [BodyLimits.Occurrence.visit.eq_def] at paid
    rw [← show (add .pattern pos >>= fun _ => pure ()) = add .pattern pos from bind_pure _]
    exact paid
  have free := ((room pos).split cost (ByRole.growsList (fun _ => ByRole.growsVisit))).2
  have away (r) (mem : r ∈ qs) :
      ByRole.Apart pos (visit level (.pat r.1)) .pattern :=
    (free.each (fun _ => ByRole.growsVisit) r.1 (List.mem_map_of_mem mem)).none ByRole.growsVisit
  obtain ⟨active,first⟩ := resolve pos root d (Nat.lt_succ_self _) path _ hit start
  have checked := apartChecks outer.walk
    (fun j lt => resolve pos root j (Nat.lt_succ_of_lt lt)) away checks active
  have lex := resolvedScope hit
  refine ⟨.seq (outer.outside pos root).1 (.seq first checked),(outer.outside pos root).2,
    fun step => childCases facts.valid facts.clear (lex.record.trans facts.active)
      (lex.unit.trans facts.unit) (lex.owner.trans facts.owner) ?_ ?_ step⟩
  · exact fun r mem sp => (fields sp).each (fun _ => ByRole.growsVisit) r.1
      (List.mem_map_of_mem mem)
  · refine childIntervals outer.walk checks fields active ?_ ?_
    · exact fun r mem sp charge j lt => resolve sp (lift r mem sp charge) j (Nat.lt_succ_of_lt lt)
    · intro r mem sp charge
      have parent := lift r mem sp charge
      have diff : pos ≠ sp := by
        rintro rfl
        exact Nat.not_succ_le_zero 0 (free.bound (charged (ps := qs.map Prod.fst)
          (List.mem_map_of_mem mem) (charge level)))
      have before := (resolve sp parent d (Nat.lt_succ_self _) path _ hit start).2
      obtain ⟨left,right⟩ := outer.outside sp parent
      exact ⟨.seq left before,throughParent write diff .empty right⟩

private theorem zipPrefix (ps : List _root_.Surface.Pattern) (us : List Check.Ty) :
    ∃ more, ps = (ps.zip us).map Prod.fst ++ more := by
  induction ps generalizing us with
  | nil => exact ⟨[],rfl⟩
  | cons q ps ih =>
    cases us with
    | nil => exact ⟨q::ps,rfl⟩
    | cons t us =>
      obtain ⟨more,eq⟩ := ih us
      exact ⟨more,congrArg (q :: ·) eq⟩

private theorem positionalRoom
    (facts : ReplayAt cx b (.mk (.positional path ps) pos) t level)
    (sp : Span) : ByRole.Room sp
      (add .pattern pos >>= fun _ => alternatives level ((ps.zip us).map Prod.fst)) 1 .pattern := by
  have h := facts.room sp
  rw [BodyLimits.Occurrence.visit.eq_def] at h
  change ByRole.Room sp (add .pattern pos >>= fun _ => alternatives level ps) 1 .pattern at h
  obtain ⟨more,eq⟩ := zipPrefix ps us
  have append (xs : List _root_.Surface.Pattern) : alternatives level (xs ++ more) =
      (alternatives level xs >>= fun _ => alternatives level more) := List.forM_append
  rw [eq,append,← bind_assoc] at h
  exact (h.split (ByRole.Grows.seq ByRole.growsAdd
    (ByRole.growsList (fun _ => ByRole.growsVisit))) (ByRole.growsList (fun _ => ByRole.growsVisit))).1

theorem ArmIntervals.positionalLookups
    (outer : ArmIntervals cx (d+1) b z (.mk (.positional path ps) pos))
    (run : (Check.patternAt (d+1) (.mk (.positional path ps) pos) t none).run b = .ok (pat,z))
    (facts : ReplayAt cx b (.mk (.positional path ps) pos) t level)
    (site : PositionalVisit d b path ps pos t i u v z)
    (good : Index.Good (Index.extent b) t)
    (row : ∀ id, t = .def_ id → cx.st.types[id]? = b.types[id]?)
    (step : BodyLimits.constructorFields cx t path = some (Guard.Observed.selectedFields u t i) →
      Guard.Each d (ChildStep cx d) u (ps.zip ((Guard.Observed.selectedFields u t i).map (·.ty)))) :
    Guard.Lookups cx (d+1) b (.mk (.positional path ps) pos) t := by
  obtain ⟨_,checks⟩ := site.checks
  have lift : ∀ r ∈ ps.zip ((Guard.Observed.selectedFields u t i).map (·.ty)), ∀ sp, Charged sp r.1 →
      Charged sp (.mk (.positional path ps) pos) := by
    intro r mem sp cost n
    cases n with
    | zero => intro x y bad; rw [BodyLimits.Occurrence.visit] at bad; contradiction
    | succ n =>
      rw [BodyLimits.Occurrence.visit.eq_def]
      exact ByRole.Cost.seq (i := 0) (j := 1) ByRole.growsAdd
        (charged (List.of_mem_zip mem).1 (cost n))
  obtain ⟨before,after,children⟩ := outer.payloadCases facts
    (fun _ => Guard.Observed.patternCost _) site.hit checks site.write
    (positionalRoom facts) lift
  have seen := writtenRole run site.write facts.active facts.unit facts.owner before after
  obtain ⟨_,_,hit,table,_⟩ := Guard.Observed.positional facts.replayed seen facts.clear
  have inputs := step (table.1.trans (congrArg some (Guard.resolvedFields good row site.hit hit)))
  rw [Guard.Lookups]
  intro j m cs a actual rows
  exact positionalOfIntervals run site facts.active facts.unit facts.owner before after facts.replayed
    facts.clear (fun _ _ found => Guard.resolvedFields good row site.hit found) (children inputs) actual rows

variable {xs : Guard.Named} {other : Bool}

private theorem shorthandReplay (short : ∀ row ∈ xs, row.2 = none) :
    BodyLimits.replayPattern cx 5 t (.mk (.named path xs other) pos) =
    BodyLimits.replayPattern cx 4 t (.mk (.named path xs other) pos) := by
  let scan (n : Nat) (fs : List Check.Field) (row : Ident × Option _root_.Surface.Pattern) :=
    match fs.find? (·.name == row.1.text) with
    | none => some row.1.span
    | some field => BodyLimits.replayPattern cx n field.ty (Guard.shorthand row.1 row.2)
  have same (fs : List Check.Field) : xs.findSome? (scan 4 fs) = xs.findSome? (scan 3 fs) := by
    induction xs with
    | nil => rfl
    | cons row xs ih =>
      obtain ⟨x,o⟩ := row
      have empty : o = none := short _ (.head _)
      subst o
      have first : scan 4 fs (x,none) = scan 3 fs (x,none) := by
        unfold scan
        split
        · rfl
        · simp only [Guard.shorthand,Option.getD,BodyLimits.replayPattern]
      rw [List.findSome?_cons,List.findSome?_cons,first,ih (fun r mem => short r (.tail _ mem))]
  rw [BodyLimits.replayPattern,BodyLimits.replayPattern]
  dsimp only
  split
  · exact same _
  split
  · rfl
  split
  · exact same _
  · rfl

theorem ReplayAt.namedDepth
    (facts : ReplayAt cx b (.mk (.named path xs other) pos) t level) :
    ∃ n, ReplayAt cx b (.mk (.named path xs other) pos) t (n+1) := by
  cases level with
  | succ n => exact ⟨n,facts⟩
  | zero =>
    have short := namedZero (facts.room pos)
    exact ⟨0,fun sp => raiseNamedRoom short (facts.room sp),
      (shorthandReplay short).trans facts.replayed,facts.valid,facts.clear,
      facts.active,facts.unit,facts.owner⟩

theorem ArmIntervals.namedLookups
    (outer : ArmIntervals cx (d+1) b z (.mk (.named path xs other) pos))
    (run : (Check.patternAt (d+1) (.mk (.named path xs other) pos) t none).run b = .ok (pat,z))
    (facts : ReplayAt cx b (.mk (.named path xs other) pos) t level)
    (miss : (Check.structFields t).run b = .ok (none,b))
    (variant : (cx.structFields t).isOk = false)
    (site : NamedVisit d b path xs pos t i u v z)
    (good : Index.Good (Index.extent b) t)
    (row : ∀ id, t = .def_ id → cx.st.types[id]? = b.types[id]?)
    (step : BodyLimits.constructorFields cx t path = some (Guard.Observed.selectedFields u t i) →
      Guard.Each d (ChildStep cx d) u (Guard.namedSites (Guard.Observed.selectedFields u t i) xs)) :
    Guard.Lookups cx (d+1) b (.mk (.named path xs other) pos) t := by
  obtain ⟨n,raised⟩ := facts.namedDepth
  obtain ⟨_,checks⟩ := site.checks
  have order := site.order
  have room (sp : Span) := namedChildRoom (raised.room sp)
  simp only [← order] at room
  have lift : ∀ r ∈ Guard.namedSites (Guard.Observed.selectedFields u t i) xs, ∀ sp,
      Charged sp r.1 → Charged sp (.mk (.named path xs other) pos) := by
    intro r mem sp cost
    apply namedChildCharge _ cost
    rw [← order]
    exact List.mem_map_of_mem mem
  obtain ⟨before,after,children⟩ := outer.payloadCases raised
    (fun _ => Guard.Observed.patternCost _) site.hit checks site.write room lift
  have seen := writtenRole run site.write raised.active raised.unit raised.owner before after
  obtain ⟨_,_,hit,table,_⟩ := Guard.Observed.named raised.replayed seen raised.clear variant
  have inputs := step (table.1.trans (congrArg some (Guard.resolvedFields good row site.hit hit)))
  exact namedOfIntervals run miss site raised.active raised.unit raised.owner before after
    raised.replayed raised.clear variant
    (fun _ _ found => Guard.resolvedFields good row site.hit found) (children inputs)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
