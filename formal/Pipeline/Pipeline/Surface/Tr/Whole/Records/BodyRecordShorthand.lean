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
      obtain ⟨d,_,_,path⟩ := step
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

theorem committedShorthand (ok : ValueRecording c (.mk (.struct p ts rows base) s))
    (hit : (name,none) ∈ rows) (clean : resolutionClash c name.span = false) :
    ∃ r, resolved c name.span = some r ∧ ∀ key, r ≠ Res.fn key := by
  obtain ⟨d,b,w,z,run,valid,expect,unit,later,keep⟩ := ok.visit
  obtain ⟨_,_,body,_⟩ := run.body
  obtain ⟨post,mode⟩ := run.afterBody body
  obtain ⟨active,stable,free⟩ := keep (u := z)
    (run.choose_spec.elim (fun h => .here h) (fun h => .intrinsic h))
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
      have tables := tail.during.trans later
      have eq := Prod.mk.inj (mode.trans ((inactiveOwner fun _ => finish.safe).trans same))
      have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
      have on := wrote.record.symm.trans (tail.record.symm.trans active)
      have home := pre.cur.trans (start.cur.trans unit)
      refine ⟨r,PathVisit.selected (a := a) ?_
        (atRecordedSite free note on tail.during.resolutions eq.2 home) clean,val⟩
      rw [← home]
      split
      · rename_i special
        have within := eq.1.symm.trans (stable.1 (eq.2.trans special)).1
        exact (ResFrame.specialized note on special within).later tables.resolutions
      · exact (ResFrame.ordinary note on (Bool.eq_false_iff.mpr (by assumption))).later tables.resolutions

theorem noMissingShorthand {n t} (ok : ValueRecording c (.mk (.struct p ts rows base) s))
    (hit : (name,none) ∈ rows) (why : ShortIssue c n name t .missingRecord) : False := by
  cases why with
  | unresolved clean miss =>
    obtain ⟨_,read,_⟩ := committedShorthand ok hit clean
    exact nomatch read.symm.trans miss
  | function clean found =>
    obtain ⟨_,read,val⟩ := committedShorthand ok hit clean
    exact val _ (Option.some.inj (read.symm.trans found))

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

theorem remaining {n pos} (ok : ValueRecording c (.mk (.struct p ts rows base) s))
    (why : Issue c n s p rows pos .missingRecord) : DeclarationGap c s (.struct p ts rows base) := by
  cases why with
  | absent miss =>
    obtain ⟨_,hit⟩ := ok.checkedValue.recorded
    change typed c s = _ at hit
    exact nomatch hit.symm.trans miss
  | lookup read miss => exact .lookup read miss
  | field read found mem issue =>
    cases issue with
    | absent miss => exact .field read found mem miss
    | shorthand _ bad => exact (noMissingShorthand ok mem bad).elim

end RecordVisit
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
