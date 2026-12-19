import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleNeighbors
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleNested

/-! F0019, #440. Split each actual checker visit into the receiver,
block, and the restoration of the job's previous scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots

variable {c : Cx} {sp : Span} {v : Visit} {q : BodyHistory.Block}

private theorem enterJob (v : Visit) :
    Interval c sp v.before (v.job.localState v.before) :=
  unchanged (f := modify fun a => v.job.localState a) (y := ()) rfl (by cases v.job <;> rfl)

private theorem restoreJob (v : Visit) (s : St) :
    Interval c sp s (Log.restoreVisit v s) := by
  apply unchanged (f := modify (Log.restoreVisit v)) (y := ()) rfl
  unfold Log.restoreVisit
  cases v.job <;> rfl

/-- Only a direct method can check a named receiver. Use its actual
input after the job's unit switch, before the callable mark. -/
def OwnerSteps (c : Cx) (sp : Span) (v : Visit) : Prop :=
  ∀ name pair t z, v.job = .ordinary (home v.job) (some name,pair) →
    (Check.namedType name).run (v.job.localState v.before) = .ok (t,z) →
    Interval c sp (v.job.localState v.before) z

/-- This observer watches pattern roles only. Use an expression focus
in another unit with a specialized owner. The unit rules out a local
expression hit, and declarations reset the owner at their home. -/
def expressionFocus (c : Cx) (s : St) : Focus :=
  ⟨⟨s.cur+1,some c.key,default,none,none⟩,Mode.ofState s⟩

theorem expressionOff (c : Cx) (s : St) : ¬ (expressionFocus c s).live := by
  intro h
  exact Nat.ne_of_lt (Nat.lt_succ_self s.cur) h.1

theorem expressionActive (c : Cx) (s : St) :
    BodyHistory.RecordingFrame.Active (expressionFocus c s) s := by
  apply Want.resumeSources _ rfl
  apply Tables.inactive
  intro u h
  have bad : (none : Option String) = some c.key := h.2
  contradiction

/-- A checked type can use the full depth, including an annotation
that reaches a range through an uncached alias. Only the watched
pattern site needs a disjointness proof. -/
theorem typeInterval {s t : St} {d term ty}
    (support : Tables (site c sp) c.st) (backed : Backed c s)
    (good : Good (localSite c sp (Mode.ofState s)) (term : _root_.Surface.TypeExpr))
    (limit : d ≤ checkDepth) (run : (Check.tyAt d term).run s = .ok (ty,t)) :
    Backed c t ∧ Interval c sp s t := by
  let k := expressionFocus c s
  have work := Alias.supportedBounds (k := k) (d := checkDepth+3) support (by omega)
  have src : Good k term := .source (fun h => (expressionOff c s h).elim)
  have walk : SiteWalk c sp k (Check.tyAt d term) :=
    work.type (mode := Mode.ofState s) support (by omega) (by omega) src good
  obtain ⟨next,steps⟩ := walk run ⟨expressionActive c s,backed⟩
  exact ⟨next.2,steps⟩

theorem annotationInterval {s t : St} {d ann ty}
    (support : Tables (site c sp) c.st) (backed : Backed c s)
    (good : Good (localSite c sp (Mode.ofState s)) (ann : Ann))
    (limit : d ≤ checkDepth) (run : (ann.mapM (Check.tyAt d)).run s = .ok (ty,t)) :
    Backed c t ∧ Interval c sp s t := by
  cases ann with
  | none => cases run; exact ⟨backed,.empty⟩
  | some term =>
    rw [Option.mapM_some,← bind_pure_comp] at run
    obtain ⟨_,_,check,last⟩ := bindRun run
    cases last
    exact typeInterval support backed (good _ rfl) limit check

theorem expressionInterval {s t : St} {d e hint val}
    (support : Tables (site c sp) c.st) (backed : Backed c s)
    (good : Good (localSite c sp (Mode.ofState s)) (e : SExpr))
    (limit : d ≤ checkDepth) (run : (Check.exprAt d e hint).run s = .ok (val,t)) :
    Backed c t ∧ Interval c sp s t := by
  have src : Good (expressionFocus c s) e := .inr (fun h => (expressionOff c s h).elim)
  have intrinsic := Alias.supportedIntrinsic (w := hint) support limit src good
  obtain ⟨next,steps⟩ := intrinsic.walk run ⟨expressionActive c s,backed⟩
  exact ⟨next.2,steps⟩

theorem namedWalk {k : Focus} (support : Tables (site c sp) c.st) (name : Ident) :
    SiteWalk c sp k (Check.namedType name) := by
  unfold Check.namedType
  apply Alias.byName
  intro i lt key nm
  cases i with
  | zero => intro _ _ _ h; rw [Check.typeNamedAt.eq_def] at h; contradiction
  | succ i =>
    have work := Alias.supportedBounds (k := k) (d := checkDepth+3) support (by omega)
    exact atSite ((work.targets support (by omega)).chain support (by omega) (by omega))

/-- The receiver uses namedType at the full checker depth. Only an
uncached alias target can demand a recursive type check here. -/
theorem ownerAtVisit {g m} {w : History g m c.st}
    (mem : v ∈ w.visits) (support : Tables (site c sp) c.st) : OwnerSteps c sp v := by
  intro name pair t z _ run
  let k := expressionFocus c (v.job.localState v.before)
  have walk := namedWalk (k := k) support name
  exact (walk run ⟨expressionActive c _,backedOfReady (Sites.Ready.visit mem)⟩).2

theorem OwnerSteps.owner {o y} (steps : OwnerSteps c sp v)
    (run : v.job.owner.run (v.job.localState v.before) = .ok (o,y)) :
    Interval c sp (v.job.localState v.before) y := by
  unfold OwnerSteps at steps
  cases j : v.job with
  | instanceOf => rw [j] at run; cases run; exact .empty
  | ordinary u pair =>
    obtain ⟨name,i,f⟩ := pair
    rw [j] at run steps
    cases name with
    | none => cases run; exact .empty
    | some name =>
      change ((some name).mapM Check.namedType).run _ = _ at run
      rw [Option.mapM_some,← bind_pure_comp] at run
      obtain ⟨_,_,call,last⟩ := bindRun run
      cases last
      exact steps _ _ _ _ rfl call

theorem visitSides (done : Completed v) (own : OwnerSteps c sp v)
    (hit : blockAt v = some q) :
    Interval c sp v.before q.start ∧
      ∃ d, (checkBlock q.sig q.item).run q.start = .ok ((),d) ∧ Interval c sp d v.after := by
  cases (Log.visitLog done).route with
  | skip miss => rw [miss] at hit; contradiction
  | @body r o y args d z found receiver mark run reset exit =>
    cases Option.some.inj (found.symm.trans hit)
    refine ⟨.seq (enterJob v) (.seq (own.owner receiver) ?_),d,run,?_⟩
    · rw [mark]
      apply unchanged (f := modify fun a => {v.job.mark q.key a with selfTy? := o,body := args})
        (y := ()) rfl
      cases v.job <;> rfl
    · rw [exit]
      refine .seq ?_ (restoreJob v z)
      let a := v.job.mark q.key y
      refine .seq (unchanged (b := d) (f := modify fun s =>
        {s with body := a.body,selfTy? := a.selfTy?}) (y := ()) rfl rfl) (unchanged reset ?_)
      cases j : v.job <;> rw [j] at reset <;> cases reset <;> rfl

theorem wholeVisit (done : Completed v) (own : OwnerSteps c sp v)
    (block : ∀ r, blockAt v = some r → ∀ d, (checkBlock r.sig r.item).run r.start = .ok ((),d) →
      Interval c sp r.start d) : Interval c sp v.before v.after := by
  cases hit : blockAt v with
  | none =>
    cases (Log.visitLog done).route with
    | body found => rw [hit] at found; contradiction
    | skip _ eq => rw [eq]; exact .seq (enterJob v) (restoreJob v _)
  | some r =>
    obtain ⟨before,d,run,after⟩ := visitSides done own hit
    exact .seq before (.seq (block r hit _ run) after)

/-- Only the checker calls themselves remain. No job wrapper or
restoration premise is required at either boundary of the selected block. -/
theorem aroundBlock {g m} {w : History g m c.st} {rs : BodyLimits.RequestRoots c.st}
    {i} (ph : Phases w) (selected : BodyLimits.roots c.st = .ok rs)
    (atQ : At w i q) (pos : w.visits[i]? = some v) (hit : blockAt v = some q)
    (unit : c.unit = home v.job) (key : c.key = q.key)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .pattern)
    (setup : Interval c sp w.source ph.declared)
    (model : Interval c sp ph.defined ph.lowered)
    (support : Tables (site c sp) c.st)
    (others : ∀ j ∈ w.visits, Neighbor c.unit c.key sp j → ∀ r, blockAt j = some r →
      ∀ d, (checkBlock r.sig r.item).run r.start = .ok ((),d) → Interval c sp r.start d) :
    Interval c sp (BodyEntry.recordingStart c.st) q.start ∧
      ∃ d, (checkBlock q.sig q.item).run q.start = .ok ((),d) ∧ Interval c sp d c.st := by
  have own : ∀ j ∈ w.visits, OwnerSteps c sp j := by
    intro j mem
    exact ownerAtVisit mem support
  have jobs := aroundJobs ph selected atQ pos cost setup model (by
    intro j mem apart
    rw [← unit,← key] at apart
    exact wholeVisit (w.completed j mem) (own j mem) (others j mem apart))
  have mem := List.mem_of_getElem? pos
  obtain ⟨before,d,run,after⟩ := visitSides (w.completed v mem) (own v mem) hit
  exact ⟨.seq jobs.1 before,d,run,.seq after jobs.2⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
