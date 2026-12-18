import Pipeline.Surface.Tr.Whole.Records.BodyRecordSlots
import Pipeline.Surface.Tr.Whole.Records.BodyProbeResolution

/-! F0019, #440. A shorthand field has a path write, but no exprAt
type slot of its own. Use the enclosing literal's committed owner
and follow the write through later fields and the optional spread. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St Res)
open BodyHistory BodyHistory.Pass PathVisit
open BodyLimits (ScanCx resolved typed fields)
open BodyLimits.Failure (resolutionClash)

namespace RecordVisit
variable {b a z : St} {rows : List Row} {name : Ident} {s : Span}
  {p : _root_.Surface.Path} {ts : List TypeExpr} {base : Option Expr} {c : ScanCx}

theorem Visits.ownerEq (order : Visits b rows z) : owner z = owner b := by
  induction order with
  | nil => rfl
  | short step _ ih => exact ih.trans (inactiveOwner fun _ => step.frame.safe)
  | value run _ _ _ ih => exact ih.trans (exprOwner run)

/-- The prefix establishes the source unit. The suffix preserves the
recording owner, including when a variant writes its own resolution. -/
theorem Visits.shorthand (order : Visits b rows z) (hit : (name,none) ∈ rows) :
    ∃ a r u, Progress true b a ∧ (∀ key, r ≠ Res.fn key) ∧
      (Check.noteRes name.span r).run a = .ok ((),u) ∧ Progress true u z ∧ owner z = owner a := by
  induction order with
  | nil => contradiction
  | short step rest ih =>
    rcases List.mem_cons.mp hit with eq | later
    · cases eq
      obtain ⟨d,_,_,path⟩ := step.1
      cases d with
      | zero => rw [Check.pathExprAt] at path; contradiction
      | succ =>
        obtain ⟨_,_,_,pre,val,_,write,post,mode⟩ := plainWrites path
        exact ⟨_,_,_,pre,val,write,post.trans rest.progress,rest.ownerEq.trans mode⟩
    obtain ⟨_,_,_,pre,more⟩ := ih later
    exact ⟨_,_,_,step.frame.progress.trans pre,more⟩
  | value run _ dest _ ih =>
    rcases List.mem_cons.mp hit with eq | later
    · cases eq
    obtain ⟨_,_,_,pre,more⟩ := ih later
    exact ⟨_,_,_,(Operand.interval run dest).progress.trans pre,more⟩

theorem shorthandAfter {d b w z}
    (run : ValueRun d b (.mk (.struct p ts rows base) s) w z)
    (valid : Index.State (Index.extent b) b) (expect : Index.Good (Index.extent b) w)
    (unit : b.cur = c.unit) (later : ResFrame z c.st) (active : z.record = true)
    (withinKey : (z.inMono || z.synthetic) = true → z.within = some c.key)
    (free : (z.inMono || z.synthetic) = false → NoOverlap c z)
    (hit : (name,none) ∈ rows) (clean : resolutionClash c name.span = false) :
    ∃ r, resolved c name.span = some r ∧ ∀ key, r ≠ Res.fn key := by
  obtain ⟨_,_,body,_⟩ := run.body
  obtain ⟨post,mode⟩ := run.afterBody body
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    cases d with
    | zero => rw [Check.structExprAt] at body; contradiction
    | succ d =>
      obtain ⟨_,_,start,_,order,finish⟩ := trace body valid expect
      obtain ⟨a,r,u,pre,val,note,rest,same⟩ := order.shorthand (List.mem_append_left _ hit)
      have tail := rest.trans (finish.progress.trans post)
      have tables := tail.resolutions.trans later
      have eq := Prod.mk.inj (mode.trans ((inactiveOwner fun _ => finish.safe).trans same))
      have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
      have on := wrote.record.symm.trans (tail.record.symm.trans active)
      have home := pre.cur.trans (start.cur.trans unit)
      refine ⟨r,PathVisit.selected (a := a) ?_
        (atRecordedSite free note on tail.during.resolutions eq.2 home) clean,val⟩
      rw [← home]
      split
      · rename_i special
        have within := eq.1.symm.trans (withinKey (eq.2.trans special))
        exact (ResFrame.specialized note on special within).later tables
      · exact (ResFrame.ordinary note on (Bool.eq_false_iff.mpr (by assumption))).later tables

theorem committedShorthand (ok : RootRecording c (.mk (.struct p ts rows base) s))
    (hit : (name,none) ∈ rows) (clean : resolutionClash c name.span = false) :
    ∃ r, resolved c name.span = some r ∧ ∀ key, r ≠ Res.fn key := by
  obtain ⟨d,b,w,z,run,valid,expect,unit,later,saved⟩ := ok.visit
  exact shorthandAfter run valid expect unit later.resolutions saved.active
    (fun on => (saved.stable.1 on).1) saved.noShadow hit clean

theorem ShortIssue.excludes {n t}
    (read : resolutionClash c name.span = false →
      ∃ r, resolved c name.span = some r ∧ ∀ key, r ≠ Res.fn key)
    (why : ShortIssue c n name t .missingRecord) : False := by
  cases why with
  | unresolved clean miss =>
    obtain ⟨_,found,_⟩ := read clean
    exact nomatch found.symm.trans miss
  | function clean found =>
    obtain ⟨_,hit,val⟩ := read clean
    exact val _ (Option.some.inj (hit.symm.trans found))

theorem noMissingShorthand {n t} (ok : RootRecording c (.mk (.struct p ts rows base) s))
    (hit : (name,none) ∈ rows) (why : ShortIssue c n name t .missingRecord) : False :=
  why.excludes (committedShorthand ok hit)

/-- The literal type and every shorthand resolution have been recorded.
Only a missing constructor or a field absent from the selected declaration
can still explain a local missing-record report. -/
inductive DeclarationGap (cx : ScanCx) (sp : Span) : ExprKind → Prop where
  | lookup {path : _root_.Surface.Path} (read : typed cx sp = some t)
      (miss : LookupIssue cx t path.span .missingRecord) :
      DeclarationGap cx sp (.struct path args rs spreadBase)
  | field {id : Ident} (read : typed cx sp = some t)
      (found : fields cx t path = .ok decl) (mem : (id,value) ∈ rs)
      (miss : decl.find? (·.name == id.text) = none) :
      DeclarationGap cx sp (.struct path args rs spreadBase)

theorem remainingWith {n pos} (ok : CheckedValue c (.mk (.struct p ts rows base) s))
    (short : ∀ {id : Ident}, (id,none) ∈ rows → resolutionClash c id.span = false →
      ∃ r, resolved c id.span = some r ∧ ∀ key, r ≠ Res.fn key)
    (why : Issue c n s p rows base pos .missingRecord) : DeclarationGap c s (.struct p ts rows base) := by
  cases why with
  | absent miss =>
    obtain ⟨_,hit⟩ := ok.recorded
    change typed c s = _ at hit
    exact nomatch hit.symm.trans miss
  | lookup read miss => exact .lookup read miss
  | field read found mem issue =>
    cases issue with
    | absent miss => exact .field read found mem miss
    | shorthand _ bad => exact (bad.excludes (short mem)).elim

theorem remaining {n pos} (ok : RootRecording c (.mk (.struct p ts rows base) s))
    (why : Issue c n s p rows base pos .missingRecord) : DeclarationGap c s (.struct p ts rows base) :=
  remainingWith ok.checkedValue (fun hit => committedShorthand ok hit) why

end RecordVisit
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
