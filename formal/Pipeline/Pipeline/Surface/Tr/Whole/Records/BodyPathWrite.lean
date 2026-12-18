import Pipeline.Surface.Tr.Whole.Records.BodyConstantSlot
import Pipeline.Surface.Tr.Whole.Records.BodyResolutionMode

/-! F0019, #440. Invert a value path into its checker resolution write.
Both paths use the name span, even when it differs from the expression span. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (M Res)
open BodyHistory BodyHistory.Pass

namespace PathVisit
variable {sp : Span} {α β : Type} {f : M α} {k : α → M β} {d : Nat}
  {p : _root_.Surface.Path} {want : Option Check.Ty}

/-- Charge the name span, independently of the surrounding type slot. -/
theorem Form.resolutionCost {kind s} (n : Nat) (form : Form kind sp) :
    Slots.ByRole.Cost sp (BodyLimits.Occurrence.visit n (.expr (.mk kind s))) 1 .resolution := by
  open BodyLimits.Occurrence Slots.ByRole in
    have one (t : Span) : Cost t (add .resolution t) 1 .resolution := by
      intro a b r
      cases r
      change a.count (pin t .resolution) + 1 ≤ (pin t .resolution :: a).count (pin t .resolution)
      simp
    cases n with
    | zero => intro _ _ r; contradiction
    | succ n =>
      cases form with
      | plain => exact Cost.seq (i := 0) growsAdd (one _)
      | generic => exact Cost.seq (i := 0) growsAdd ((one _).seq (growsList fun _ => growsVisit))

def Present (s : Check.St) (r : Res) : Prop :=
  ∀ key, r = .const key → s.consts.contains key = true

def WritesAt (sp : Span) (b : Check.St) (f : M α) : Prop :=
  ∀ {v z}, f.run b = .ok (v,z) →
    ∃ a r u, Progress true b a ∧ (∀ key, r ≠ Res.fn key) ∧ Present a r ∧
      (Check.noteRes sp r).run a = .ok ((),u) ∧ Progress true u z ∧ owner z = owner a

def Writes (sp : Span) (f : M α) : Prop := ∀ {b}, WritesAt sp b f

private theorem readState {b} {g : Check.St → M α} (h : WritesAt sp b (g b)) :
    WritesAt sp b (get >>= g) := by
  intro v z run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  exact h run

private theorem found {b r} {g : Unit → M α} (value : ∀ key, r ≠ Res.fn key)
    (defined : Present b r) (after : Pass.Safe (g ())) (mode : Preserves (g ())) :
    WritesAt sp b (Check.noteRes sp r >>= g) := by
  intro v z run
  obtain ⟨_,_,written,rest⟩ := bindRun run
  exact ⟨b,r,_,.refl _,value,defined,written,after.progress rest,(mode rest).trans (resOwner written)⟩

private theorem before {b} (safe : Pass.Safe f) (next : ∀ x, Writes sp (k x)) :
    WritesAt sp b (f >>= k) := by
  intro v z run
  obtain ⟨x,_,left,right⟩ := bindRun run
  obtain ⟨_,_,_,pre,form,defined,write,post,mode⟩ := next x right
  exact ⟨_,_,_,(safe.progress left).trans pre,form,defined,write,post,mode⟩

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

local macro "path_writes" : tactic => `(tactic|
  repeat' first
    | solve | intro v z h; contradiction
    | with_reducible apply readState
    | refine found (fun x h => by cases h) (by intro x h; cases h <;> assumption) ?_ ?_
      · checker_effect
      first | exact returns _ | apply afterConst; intro ty; exact returns _
    | apply before
      · checker_effect
      intro a state
    | split)

theorem plainWrites : Writes p.span (Check.pathExprAt (d+1) p want) := by
  have _ih := step d
  rw [Check.pathExprAt.eq_def]
  dsimp only
  intro b
  path_writes

theorem genericWrites {ts member s} :
    Writes p.span (Check.exprBodyAt (d+1) (.mk (.genericPath p ts member) s) want) := by
  have _ih := step d
  rw [Check.exprBodyAt.eq_def]
  dsimp only [Expr.k]
  intro b
  path_writes

theorem Form.innerWrites {kind s i} (form : Form kind sp) :
    Writes sp (Check.exprInnerAt (i+1) (.mk kind s) want) := by
  intro b v z inner
  obtain ⟨_,body⟩ := BodyExpr.innerRun inner
  have writes : Writes sp (Check.exprBodyAt i (.mk kind s) want) := by
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      cases form with
      | generic => exact genericWrites
      | plain =>
        rw [Check.exprBodyAt.eq_def]
        dsimp only [Expr.k]
        cases i with
        | zero => rw [Check.pathExprAt]; intro b v z h; contradiction
        | succ i => exact plainWrites
  obtain ⟨a,r,u,pre,val,defined,write,post,mode⟩ := writes body
  have kept := (innerOwner body inner).trans mode
  rw [Check.exprInnerAt.eq_def] at inner
  dsimp -zeta only at inner
  obtain ⟨_,_,hit,after⟩ := bindRun inner
  rw [body] at hit
  cases hit
  refine ⟨a,r,u,pre,val,defined,write,post.trans ?_,kept⟩
  exact Pass.Safe.progress (by checker_effect) after

theorem Form.writes {kind s} (form : Form kind sp) :
    Writes sp (Check.exprAt d (.mk kind s) want) := by
  intro b v z run
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
  obtain ⟨_,inner,last,_⟩ := trace.continuation
  obtain ⟨a,r,u,pre,val,defined,write,post,mode⟩ := form.innerWrites inner
  exact ⟨a,r,u,pre,val,defined,write,post.trans ((Pass.Safe.expectedV _ _ _).progress last),
    (expectedOwner last).trans mode⟩

variable {c : BodyLimits.ScanCx} {kind : ExprKind} {s : Span}

/-- A resolution write between the entry and exit of one value check.
The name span can differ from the type slot used to recover its owner. -/
def Note (c : BodyLimits.ScanCx) (sp : Span) (b z : Check.St) (r : Res) : Prop :=
  ∃ a u, Progress true b a ∧ a.cur = c.unit ∧ a.record = true ∧
    (Check.noteRes sp r).run a = .ok ((),u) ∧ Progress true u z ∧
    ((a.inMono || a.synthetic) = true → a.within = some c.key) ∧
    ((a.inMono || a.synthetic) = false → c.st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) = none)

theorem Form.noteWith {b z} (form : Form kind sp) (visit : ValueRun d b (.mk kind s) want z)
    (unit : b.cur = c.unit) (keep : ∀ k, z.consts.contains k = true → c.st.consts.contains k = true)
    (active : z.record = true)
    (within : (z.inMono || z.synthetic) = true → z.within = some c.key)
    (free : (z.inMono || z.synthetic) = false → NoOverlap c z) :
    ∃ r, (∀ key, r ≠ Res.fn key) ∧ Present c.st r ∧ Note c sp b z r := by
  obtain ⟨_,run⟩ := visit
  have written : ∃ a r u, Progress true b a ∧ (∀ key, r ≠ Res.fn key) ∧ Present a r ∧
      (Check.noteRes sp r).run a = .ok ((),u) ∧ Progress true u z ∧ owner z = owner a := by
    rcases run with full | inner
    · exact form.writes full
    · exact form.innerWrites inner
  obtain ⟨a,r,u,pre,value,defined,write,post,mode⟩ := written
  have wrote := (Pass.Safe.noteRes _ _).progress (b := true) write
  refine ⟨r,value,?_,a,u,pre,pre.cur.trans unit,wrote.record.symm.trans (post.record.symm.trans active),
    write,post,?_,?_⟩
  · intro key h
    apply keep
    rw [post.constants,wrote.constants]
    exact defined key h
  · intro mono
    have h := Prod.mk.inj mode
    exact h.1.symm.trans (within (h.2.trans mono))
  · exact atRecordedSite free write (wrote.record.symm.trans (post.record.symm.trans active))
      post.during.resolutions (Prod.mk.inj mode).2 (pre.cur.trans unit)

theorem Form.note {b z} (form : Form kind sp) (visit : ValueRun d b (.mk kind s) want z)
    (unit : b.cur = c.unit) (later : During z c.st) (active : z.record = true)
    (within : (z.inMono || z.synthetic) = true → z.within = some c.key)
    (free : (z.inMono || z.synthetic) = false → NoOverlap c z) :
    ∃ r, (∀ key, r ≠ Res.fn key) ∧ Present c.st r ∧ Note c sp b z r := by
  exact form.noteWith visit unit (by rw [later.constants]; exact fun _ => id) active within free

theorem Form.recorded (form : Form kind sp) (ok : ValueRecording c (.mk kind s)) :
    ∃ a r u, a.cur = c.unit ∧ a.record = true ∧ (∀ key, r ≠ Res.fn key) ∧
      Present c.st r ∧ (Check.noteRes sp r).run a = .ok ((),u) ∧ Pass.During u c.st ∧
      ((a.inMono || a.synthetic) = true → a.within = some c.key) ∧
      ((a.inMono || a.synthetic) = false →
        c.st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) = none) := by
  obtain ⟨_,_,_,z,visit,_,_,unit,later,keep⟩ := ok.visit
  have saved : Saved c z s := by
    obtain ⟨_,run | run⟩ := visit
    · exact keep (.here run)
    exact keep (.intrinsic run)
  obtain ⟨r,val,decl,a,u,_,home,on,write,post,within,free⟩ :=
    form.note visit unit later saved.active (fun h => (saved.stable.1 h).1) saved.noShadow
  exact ⟨a,r,u,home,on,val,decl,write,post.during.trans later,within,free⟩

/-- The table selected for the write, before the scanner's fallback. -/
theorem Form.committed (form : Form kind sp) (ok : ValueRecording c (.mk kind s)) :
    ∃ a r, (∀ key, r ≠ Res.fn key) ∧ Present c.st r ∧ ResFrame.Wrote a c.st
      (if a.inMono || a.synthetic then some c.key else none) (c.unit,sp.lo,sp.hi) r ∧
      ((a.inMono || a.synthetic) = false →
        c.st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) = none) := by
  obtain ⟨a,r,u,unit,active,value,defined,write,later,within,free⟩ := form.recorded ok
  refine ⟨a,r,value,defined,?_,free⟩
  rw [← unit]
  split
  · exact (ResFrame.specialized write active (by assumption) (within (by assumption))).later
      later.resolutions
  · exact (ResFrame.ordinary write active (Bool.eq_false_iff.mpr (by assumption))).later
      later.resolutions

theorem selected {a : Check.St} {r : Res}
    (w : ResFrame.Wrote a c.st (if a.inMono || a.synthetic then some c.key else none)
      (c.unit,sp.lo,sp.hi) r)
    (free : (a.inMono || a.synthetic) = false →
        c.st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) = none)
    (clean : BodyLimits.Failure.resolutionClash c sp = false) :
    BodyLimits.resolved c sp = some r := by
  unfold BodyLimits.resolved Cx.resAtRec
  unfold BodyLimits.Failure.resolutionClash at clean
  rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?] at clean
  cases hit : c.st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) with
  | none =>
    rw [hit] at clean
    split at w
    · exact nomatch hit.symm.trans (w.2 (.inr hit))
    exact w.2 (.inl clean)
  | some x =>
    rw [hit] at clean
    split at w
    · exact hit.symm.trans (w.2 (.inl clean))
    · exact nomatch hit.symm.trans (free (Bool.eq_false_iff.mpr (by assumption)))

open BodyLimits.Failure (visit resolutionClash)

theorem Form.noClash {g m n i p} (form : Form kind sp)
    (hc : Check.checkModel g m true = .ok c.st)
    (failed : visit (i+1) c n (.value (.mk kind s)) = .error p)
    (missing : p.kind = .missingRecord) : resolutionClash c sp = false := by
  rcases valueFailure hc failed with ⟨_,_,tag,_⟩ | good
  · rw [missing] at tag; contradiction
  rw [form.run (s := s) good.clean good.room,PathVisit.run,resolutionRun] at failed
  rcases failedBind failed with fuel | ⟨_,_,rest⟩
  · generalize valueBudget c n s = fuelLeft at fuel
    cases fuelLeft with
    | zero => cases fuel; contradiction
    | succ => contradiction
  cases clash : resolutionClash c sp
  · rfl
  rw [clash] at rest
  cases rest
  contradiction

theorem Issue.impossible {g m n z r} (bad : Issue c n s sp z .missingRecord)
    (hc : Check.checkModel g m true = .ok c.st)
    (value : ∀ key, r ≠ Res.fn key) (defined : Present c.st r)
    (read : BodyLimits.resolved c sp = some r) (typed : ∃ t, BodyLimits.typed c s = some t) :
    False := by
  have constant : ∀ k, BodyLimits.resolved c sp = some (.const k) →
      ∃ row x, c.st.consts.get? k = some row ∧ row.value = some x :=
    fun k eq => ConstantRows.value hc (defined k (Option.some.inj (read.symm.trans eq)))
  cases bad with
  | unresolved miss => exact nomatch read.symm.trans miss
  | function found => exact False.elim (value _ (Option.some.inj (read.symm.trans found)))
  | absent found miss =>
    obtain ⟨_,_,hit,_⟩ := constant _ found
    exact nomatch hit.symm.trans miss
  | unassigned found row miss =>
    obtain ⟨_,_,hit,someVal⟩ := constant _ found
    cases Option.some.inj (row.symm.trans hit)
    exact nomatch someVal.symm.trans miss
  | untyped _ miss =>
    obtain ⟨_,ty⟩ := typed
    rw [miss] at ty
    contradiction

/-- A committed path has no missing-record case. A constant lookup
is checked before noteRes, and its assigned value survives the pass. -/
theorem Form.remaining {g m n i p z} (form : Form kind sp) (ok : ValueRecording c (.mk kind s))
    (hc : Check.checkModel g m true = .ok c.st)
    (failed : visit (i+1) c n (.value (.mk kind s)) = .error p)
    (missing : p.kind = .missingRecord)
    (bad : Issue c (valueBudget c n s) s sp z .missingRecord) :
    False := by
  obtain ⟨a,r,value,defined,w,free⟩ := form.committed ok
  have read := selected w free (form.noClash hc failed missing)
  exact bad.impossible hc value defined read ok.checkedValue.recorded

end PathVisit

namespace ConstantRows
variable {g : Graph} {m : String} {st : Check.St} {w : History g m st}
  {p : Phases w} {k : String} {row : Check.ConstDef} {kind : ExprKind} {s sp : Span}

/-- Exclude a competing method resolution at the constant's path.
The method may share the byte range in a different observation table. -/
theorem Visit.pathApart {rs : BodyLimits.RequestRoots st} {j q}
    (v : Visit st p.declared k row (.mk kind s))
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some (.mk kind s))
    (form : PathVisit.Form kind sp) (mem : j ∈ w.visits) (hit : blockAt j = some q)
    (same : Slots.home j.job = row.valueUnit) :
    ¬ Slots.ByRole.Cost sp (Slots.bodySites q.item) 1 .resolution := by
  obtain ⟨a,b,run,eq⟩ := v.resolutionApart selected assigned (form.resolutionCost checkDepth) mem hit same
  intro paid
  have over := paid a b run
  rw [eq] at over
  exact Nat.not_succ_le_self _ over

/-- A path used as a constant's value writes the ordinary table, even
when a specialized caller later reads the constant. Carry that write
through the remaining assignments, callable checks and model lowering. -/
theorem Visit.pathWrite (v : Visit st p.declared k row (.mk kind s))
    (inj : BodyLimits.SpanInjective st) (form : PathVisit.Form kind sp) :
    ∃ a r, (∀ key, r ≠ Res.fn key) ∧ PathVisit.Present st r ∧
      ResFrame.Wrote a st none (row.valueUnit,sp.lo,sp.hi) r := by
  obtain ⟨a,r,u,pre,value,defined,write,post,mode⟩ := form.writes v.run
  have wrote := (Pass.Safe.noteRes _ _).progress (b := true) write
  have active := wrote.record.symm.trans (post.record.symm.trans v.active)
  have h := v.ordinary inj k
  have off : (a.inMono || a.synthetic) = false := by
    rw [← (Prod.mk.inj mode).2,h.instance_,h.synthetic]; rfl
  have unit : a.cur = row.valueUnit := pre.cur
  refine ⟨a,r,value,?_,?_⟩
  · unfold PathVisit.Present
    rw [v.later.constants,post.constants,wrote.constants]
    exact defined
  · rw [← unit]
    exact (ResFrame.ordinary write active off).later (post.during.trans v.later).resolutions

/-- Recover the scanner's actual path lookup in a constant read from
an ordinary block. The path span need not be the value's type span. -/
theorem Visit.pathSelected {rs : BodyLimits.RequestRoots st} {j q}
    (v : Visit st p.declared k row (.mk kind s))
    (selected : BodyLimits.roots st = .ok rs) (form : PathVisit.Form kind sp)
    (mem : j ∈ w.visits) (hit : blockAt j = some q)
    (plain : (Slots.localMode j.job q.key).owner = none)
    {c : BodyLimits.ScanCx} (state : c.st = st) (key : c.key = q.key)
    (unit : c.unit = row.valueUnit) (clean : BodyLimits.Failure.resolutionClash c sp = false) :
    ∃ r, (∀ key, r ≠ Res.fn key) ∧ PathVisit.Present st r ∧ BodyLimits.resolved c sp = some r := by
  have inj := BodyLimits.roots_spanInjective selected
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  obtain ⟨a,r,value,defined,record⟩ := v.pathWrite inj form
  have free := Slots.ordinaryVacant p inj uniq mem hit plain
  refine ⟨r,value,defined,?_⟩
  unfold BodyLimits.resolved Cx.resAtRec
  unfold BodyLimits.Failure.resolutionClash at clean
  rw [state,key,unit,Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?,free] at clean
  rw [state,key,unit,free]
  exact record.2 (.inl clean)

end ConstantRows

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
