import Pipeline.Surface.Tr.Whole.Records.BodyStmtSpread
import Pipeline.Surface.Tr.Whole.Records.BodyRecordShortSlot

/-! F0019, #440. Follow a shorthand path at its position in a row,
including a row reached after a negative action probe. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Braces.Short
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory
open BodyRecords (RowChecks FieldRoute RecordScan ShortSources)
open Families.Records (Entries)

variable {c : Cx} {b a m mid u z st : St} {Γ : TyEnv} {k d id : Nat}
  {p : _root_.Surface.Path} {args : List _root_.Surface.TypeExpr} {gs : Entries}
  {base : Option SExpr} {fs : List Check.Field} {w : Option Check.Ty}

private theorem registry (tables : RhsTables c b mid) : Guard.Registry b := by
  intro key id i hit
  rw [tables.globals.globals] at hit
  obtain ⟨cs,item,decl,slot⟩ := tables.registry key id i hit
  obtain ⟨_,row⟩ := tables.globals.listed id (.inr ⟨key,_,i,hit,by simp⟩)
  exact ⟨cs,item,by simpa only [Guard.variants,getElem!_def,row] using decl,slot⟩

theorem afterRow (post : RhsSuffix c mid)
    (route : FieldRoute d b p args gs w id base fs a m mid) : RhsSuffix c m := by
  cases route with
  | record _ _ finish =>
    cases finish with
    | whole => exact post
    | update child =>
      exact post.before (((Pass.step d).exprAt _ _).progress (b := true) child).during
        (((Log.step d).exprAt _ _).run child)
  | named _ _ _ _ note =>
    exact post.before ((Pass.Safe.noteRes _ _).progress (b := true) note).during
      ((Log.Safe.noteRes _ _).run note)

theorem beforeFields (route : FieldRoute d b p args gs w id base fs a m mid) :
    Log.owner a = Log.owner b := by
  have initial {u} (start : BodyRecords.RowStart d p args b u) : Log.owner u = Log.owner b := by
    rcases start with rfl | ⟨_,_,_,_,_,_,inst⟩
    · rfl
    exact (((Log.step d).instGenericAt _ _ _).run inst).mode
  cases route with
  | record start => exact initial start
  | named start ctor =>
    exact (((Log.step d).resolveCtorAt _ _).run ctor).mode.trans (initial start)

theorem rowLog (rows : RowChecks d fs a gs m) : Log.Progress true a m := by
  induction rows with
  | nil => exact .refl _
  | cons _ check _ ih =>
    cases check with
    | explicit run => exact (((Log.step d).exprAt _ _).run run).trans ih
    | shorthand path _ => exact (((Log.step d).pathExprAt _ _).run path).trans ih

theorem beforeRow (post : RhsSuffix c m) (rows : RowChecks d fs a gs m) :
    RhsSuffix c a :=
  post.before rows.progress.during (rowLog rows)

/-- The suffix includes the later entries and any spread or final
constructor write. The prefix fixes the local scope and registry. -/
theorem sources (tables : RhsTables c b mid) (frame : BodyExpr.Frame st b Γ c)
    (reflects : BodyRecords.ReflectsLocals b c)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (rows : RowChecks d fs a gs m) (scan : RecordScan 999 k c fs gs base) :
    ShortSources b c fs gs := by
  intro f x σ first found layout
  have test := List.find?_some found
  have name : x.text = f.name := eq_of_beq test
  have mem := List.mem_of_find?_eq_some found
  have ⟨clean,allowed⟩ := scan.shortResolution mem
  obtain ⟨pre,rest,rfl⟩ := List.mem_iff_append.mp mem
  obtain ⟨u,g,z,earlier,decl,checked,later⟩ := rows.atField
  rw [name,first] at decl
  cases decl
  have post := beforeRow (afterRow tables.toRhsSuffix route) later
  have prior := route.before.1.trans earlier.progress
  obtain ⟨scope,owner⟩ := earlier.scope (BodyRecords.fieldScopes d pre)
  have same := scope.trans route.before.2.1
  cases checked with
  | @shorthand v _ path accepted =>
    have effect := prior.trans (((Pass.step d).pathExprAt _ _).progress path)
    have active := effect.record.trans frame.recording
    have unit := effect.cur.trans frame.unit
    have caller := (BodyRecords.pathScope path).2.trans
      (owner.trans (route.before.2.2.trans frame.owner))
    cases visible : BodyBindings.visible b f.name with
    | some pair =>
      obtain ⟨t,info⟩ := pair
      have localHit : BodyBindings.visible u x.text = some (t,info) := by
        unfold BodyBindings.visible
        rw [same,name]
        exact visible
      obtain ⟨ty,note⟩ := BodyRecords.localPathRun (x := x) rfl localHit path
      have hit := Paths.read post note active unit caller clean
      rw [name] at hit
      exact .inl ⟨t,info,visible,ty ▸ accepted,hit⟩
    | none =>
      have absent : BodyBindings.visible u x.text = none := by
        unfold BodyBindings.visible
        rw [same,name]
        exact visible
      have reg := BodyRecords.registryLater (registry tables) (prior.tables rfl)
      cases d with
      | zero => rw [Check.pathExprAt] at path; contradiction
      | succ d =>
        rcases BodyRecords.pathAlternatives reg path with localHit | other | ctor
        · obtain ⟨y,_,_,seg,seen⟩ := localHit
          cases List.cons.inj seg |>.1
          exact nomatch absent.symm.trans seen
        · rcases other with ⟨key,q,pos,note,run⟩ | ⟨_,_,_,note⟩
          · have after := post.before (((Pass.step d).constTyAt _ _).progress (b := true) run).during
              (((Log.step d).constTyAt _ _).run run)
            have eff := prior.trans ((Pass.Safe.noteRes _ _).progress note)
            have own := (congrArg Prod.fst (BodyLayout.PathVisit.constOwner run)).symm.trans caller
            have hit := Paths.read after note (eff.record.trans frame.recording)
              (eff.cur.trans frame.unit) own clean
            simp [hit] at allowed
          have hit := Paths.read post note active unit caller clean
          simp [hit] at allowed
        obtain ⟨q,cs,i,tag,_,row,index,note⟩ := ctor
        have hit := Paths.read post note active unit caller clean
        have tail := ((Pass.Safe.noteRes _ _).tables note).trans post.during.toTables
        have lay : Front.lay c.st Front.layDepth v.ty = some σ := by
          rw [BodyExpr.compatibleLayout accepted]
          rw [Cx.lay] at layout
          split at layout <;> cases layout
          assumption
        obtain ⟨pts,types⟩ := BodyRecords.nullarySlot tables.visible tail row index lay
        exact .inr ⟨_,_,pts,reflects _ visible,hit,types⟩

/-- Move absence back along the actual action prefix. For a binding
the only possible extra local would require a dispatch disagreement. -/
theorem actionLocals {rs : BodyLimits.RequestRoots st} {xs tail n}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true d b xs tail n Γ c) :
    BodyRecords.ReflectsLocals b c := by
  obtain ⟨_,_,hc⟩ := here.checked
  have passed := here.scan
  have plain := here.plain selected
  have path := here.path
  clear here
  induction path with
  | root entry _ => exact .root hc selected entry
  | @suffix d b z stmt rest j cost Γ c Δ next parent head move ih =>
    have off := (headEffect head).structLets.symm.trans plain
    have prev := ih off
    change (Check.stepStmtAt d stmt).run b = .ok ((),z) at head
    cases d with
    | zero => rw [Check.stepStmtAt] at head; contradiction
    | succ d =>
      cases stmt with
      | require =>
        cases move
        obtain ⟨_,expr⟩ := guardRun head
        exact prev.restore (BodyExpr.exprPreserves expr).1
      | requireLet =>
        intro name absent
        obtain ⟨old,same⟩ := BodyRecords.matchingGuardLocals hc selected passed parent head move
          name absent
        exact same.trans (prev name old)
      | let_ =>
        intro name absent
        obtain ⟨old,same | extra⟩ := BodyRecords.actionLetLocal off head move absent
        · exact same.trans (prev name old)
        exact Classical.byContradiction fun hit =>
          BodyRecords.noLocalConflict hc selected passed
            ⟨_,_,_,_,_,_,_,_,_,_,_,_,parent,head,move,prev name,absent,hit,extra⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Braces.Short
