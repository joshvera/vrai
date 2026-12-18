import Pipeline.Surface.Tr.Whole.Records.BodyExprResolution
import Pipeline.Surface.Tr.Whole.Records.BodyRecordShortSlot

/-! F0019, #440. Shorthand fields are checked in source order, then
read in declaration order. Only the enclosing literal is an expression
visit, and that visit can end at the inner check. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V Res)
open BodyHistory.Pass (Progress step ResFrame)
open BodyLayout.PathVisit (owner exprOwner resOwner inactiveOwner constOwner)
open BodyRecords (RowChecks FieldRoute)
open Families.Records (Entries)

variable {st b mid z a m u v : St} {rs : BodyLimits.RequestRoots st}
  {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty} {w : Option Check.Ty}
  {raw result : V} {d n k depth id : Nat} {s : Span} {p : _root_.Surface.Path}
  {args : List TypeExpr} {gs : Entries} {base : Option SExpr} {fs : List Check.Field}

/-- The body endpoint suffices for nested writes, independently of
whether the enclosing visit goes on to apply expectedV. -/
theorem BodyUse.nameWrite {e : SExpr} {pos : Span} {r : Res}
    (here : BodyUse rs d b e w raw mid result z n Φ Γ c τ)
    (pre : Progress true b u) (note : (Check.noteRes pos r).run u = .ok ((),v))
    (post : Progress true v mid) (mode : owner mid = owner u)
    (clean : BodyLimits.Failure.resolutionClash c pos = false) :
    c.resAtRec c.unit pos = some r := by
  have body := here.finish.body
  have later := here.path.afterExit here.selected body
  rw [← here.finalState] at later
  have same := Prod.mk.inj mode
  have own := ((Lexical.step d).exprBodyAt _ _).run body
  have key := same.1.symm.trans (own.2.trans here.owner)
  have active := pre.record.trans here.recording
  have unit := pre.cur.trans here.unit
  refine BodyLayout.PathVisit.selected (c := ⟨c,Thunk.mk fun _ => some b⟩)
    (sp := pos) (a := u) ?_ (fun off =>
      here.path.anchored.noShadow here.path here.selected body (same.2.trans off) _) clean
  rw [← unit]
  have rest := post.resolutions.trans later.resolutions
  split
  · exact (ResFrame.specialized note active (by assumption) key).later rest
  · exact (ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))).later rest

/-- Only the suffix following the shorthand and the optional spread
or constructor tag must preserve its owner. -/
theorem rowSuffix {rest : Entries}
    (later : RowChecks d fs v rest m)
    (route : FieldRoute d b p args gs w id base fs a m mid) :
    Progress true v mid ∧ owner mid = owner v := by
  have unchanged : owner m = owner v := by
    clear route
    induction later with
    | nil => rfl
    | cons _ checked _ ih =>
      cases checked with
      | explicit run => exact ih.trans (exprOwner run)
      | shorthand run _ =>
        exact ih.trans (inactiveOwner fun {focus} _ h =>
          (((BodyHistory.Slots.step d).pathExprAt (k := focus) _ _ trivial) h run).1)
  cases route with
  | record _ _ finish =>
    cases finish with
    | whole => exact ⟨later.progress,unchanged⟩
    | update run =>
      exact ⟨later.progress.trans (((step d).exprAt _ _).progress run),
        (exprOwner run).trans unchanged⟩
  | named _ _ _ _ note =>
    exact ⟨later.progress.trans ((BodyHistory.Pass.Safe.noteRes _ _).progress note),
      (resOwner note).trans unchanged⟩

/-- Follow a field-name write past a possible constant lookup, all
later field checks, and the final action of the chosen route. -/
theorem BodyUse.shortWrite {pre rest : Entries} {x : Ident} {start stop : St} {r : Res}
    (here : BodyUse rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result z n Φ Γ c τ)
    (scan : BodyRecords.RecordScan depth k c fs gs base)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (position : gs = pre ++ (x,none)::rest)
    (earlier : RowChecks d fs a pre u) (later : RowChecks d fs v rest m)
    (before : Progress true u start)
    (note : (Check.noteRes x.span r).run start = .ok ((),stop))
    (post : Progress true stop v) (mode : owner v = owner start) :
    c.resAtRec c.unit x.span = some r := by
  have mem : (x,none) ∈ gs := by rw [position]; simp
  obtain ⟨suffix,same⟩ := rowSuffix later route
  exact here.nameWrite (route.before.1.trans (earlier.progress.trans before)) note
    (post.trans suffix) (same.trans mode) (scan.shortResolution mem).1

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
