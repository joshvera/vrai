import Pipeline.Surface.Tr.Whole.Records.BodyRecordVisit
import Pipeline.Surface.Tr.Whole.Records.BodyRecordRowChecks
import Pipeline.Surface.Tr.Whole.Records.BodyRecordFieldScan

/-! F0019, #440. Read a struct declaration at the point where the
checker selected it and retain it through row checks and the spread. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory.Pass (step Tables)
open Families.Records (Entries Layout)

variable {st a b m mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {d fuel id : Nat} {p : _root_.Surface.Path} {args : List TypeExpr} {s : Span}
  {gs : Entries} {fields : List Check.Field} {base : Option SExpr}

theorem RowChecks.tables (rows : RowChecks d fields a gs m) : Tables a m := by
  induction rows with
  | nil => exact .refl _
  | cons _ checked _ ih =>
    cases checked with
    | explicit run => exact (((step d).exprAt _ _).tables run).trans ih
    | shorthand path _ => exact (((step d).pathExprAt _ _).tables path).trans ih

theorem RowFinish.tables (finish : RowFinish d id fields gs m base mid) : Tables m mid := by
  cases finish with
  | whole => exact .refl _
  | update run => exact ((step d).exprAt _ _).tables run

private theorem sameDef {t : Check.Ty}
    (ok : Check.compatible (.def_ id) t = true ∨ Check.compatible t (.def_ id) = true) :
    t = .def_ id := by
  cases ok with
  | inl left =>
    rw [Check.compatible.eq_def] at left
    split at left
    · exact (eq_of_beq (by assumption : (Check.Ty.def_ id == t) = true)).symm
    cases t <;> contradiction
  | inr right =>
    rw [Check.compatible.eq_def] at right
    split at right
    · exact eq_of_beq (by assumption)
    cases t <;> contradiction

/-- Compatibility can change other type slots, but no conversion
changes a user-defined type into a different definition. -/
theorem Visit.readDef {e : SExpr}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (ty : raw.ty = .def_ id) : c.checkTy e.sp = .ok (.def_ id) := by
  obtain ⟨t,read,ok,_⟩ := BodyStmt.TypeWrite.agreement here.effective here.frame.recording
    (here.survives selected kind)
  obtain ⟨_,_,meet⟩ := here.recorded
  obtain ⟨accept,resultEq⟩ := BodyExpr.expectedResult meet
  have same : result.ty = .def_ id := by
    rw [resultEq]
    cases w with
    | none => exact ty
    | some target =>
      have compat := accept target rfl
      rw [ty] at compat
      have eq := sameDef (.inl compat)
      change (Check.coerce raw target).ty = .def_ id
      rw [eq]
      simp [Check.coerce,ty,Check.needsCoerce]
  rw [same] at ok
  rw [Cx.checkTy,read,sameDef (.inr ok)]
  rfl

private theorem declaration {i : Nat}
    (decl : a.types[i]!.kind = .struct fields) :
    ∃ name, a.types[i]? = some ⟨name,.struct fields⟩ := by
  rw [getElem!_def] at decl
  cases hit : a.types[i]? with
  | none => rw [hit] at decl; contradiction
  | some defn =>
    obtain ⟨name,k⟩ := defn
    rw [hit] at decl
    cases decl
    exact ⟨_,rfl⟩

/-- The layout needed by the record translator comes from the selected
visit, including for an empty row or a freshly allocated instance. -/
theorem Visit.structLayout
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none)
    (ty : raw.ty = .def_ id) (decl : a.types[id]!.kind = .struct fields)
    (rows : RowChecks d fields a gs m) (finish : RowFinish d id fields gs m base mid) :
    ∃ name ts, τ = Front.tupTy ts ∧ Layout c s id name fields ts ∧
      BodyStmt.Guard.Layouts c (fields.map (·.ty)) ts := by
  obtain ⟨name,row⟩ := declaration decl
  have tables := rows.tables.trans (finish.tables.trans (here.tables selected))
  have kept := (tables.rows id (Array.getElem?_eq_some_iff.mp row).1).trans row
  have layout : Front.lay c.st Front.layDepth (.def_ id) = some τ := by
    rw [here.finalState,← ty]; exact here.rawLayout
  obtain ⟨_,_,tuple⟩ := recordLayout here kept layout
  obtain ⟨ts,rfl,mapped,slots⟩ := BodyStmt.Guard.tupleLayout tuple
  exact ⟨name,ts,rfl,⟨plain,here.readDef selected trivial ty,by rw [Cx.lay,layout]; rfl,
    kept,(mappedFields fields).trans mapped⟩,slots⟩

open BodyLimits (Scanned AtTypeScan ScanCx)
open BodyLimits.Failure (visit)
open BodyStmt (scanCx)
open BodyLayout

/-- A record field and the spread share the declaration scan. Preserve
the scanner's source when reopening an explicit field as a value. -/
def RecordScan (depth k : Nat) (c : Cx) (fs : List Check.Field) (gs : Entries)
    (base : Option SExpr) : Prop :=
  (∃ a : ScanCx, a.toCx = scanCx c ∧
    (∀ j n job, visit j a n job = .ok () → Scanned j (scanCx c) n job) ∧
    ∀ r ∈ gs, RecordVisit.row depth a (k+1) fs r = .ok ()) ∧
  ∀ e, base = some e → AtTypeScan depth (scanCx c) (k+1) e

/-- A successful scan spends one unit on the record and another on
its fields, even when the list of written fields is empty. -/
theorem structBudget {depth n : Nat} {name ts}
    (layout : Layout c s id name fields ts)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s))) :
    ∃ k, n = k+2 ∧ RecordScan (depth-1) k c fields gs base := by
  obtain ⟨a,same,job,atType,_⟩ := contextOf (scanCx c)
  have ok := (job _ _ _).mpr scan
  cases depth with
  | zero => contradiction
  | succ depth =>
    have paid : valueBudget a n s ≠ 0 :=
      fun short => RecordVisit.Issue.rejects (.spent short) ok
    have plain : a.wantAtRec a.unit s = none := by rw [same]; exact layout.plain
    have left : valueBudget a n s = n-1 := by
      simp [valueBudget,BodyLimits.Failure.charge,plain]
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    have read : BodyLimits.typed a s = some (.def_ id) := by
      rw [BodyLimits.typed,same]
      change c.tyAtRec c.unit s = _
      have ty := layout.ty
      rw [Cx.checkTy] at ty
      split at ty <;> cases ty
      assumption
    have found : BodyLimits.fields a (.def_ id) p = .ok fields := by
      rw [same]
      have decl : (scanCx c).st.types[id]? = some ⟨name,.struct fields⟩ := layout.decl
      simp [BodyLimits.fields,decl,pure,Except.pure]
    refine ⟨k,rfl,⟨a,same,fun _ _ _ => (job _ _ _).mp,?_⟩,?_⟩
    · intro r mem
      change RecordVisit.row depth a (k+1) fields r = .ok ()
      rw [show k+1 = valueBudget a (k+2) s from left.symm]
      cases h : RecordVisit.row depth a (valueBudget a (k+2) s) fields r with
      | ok u => cases u; rfl
      | error problem =>
        rcases RecordVisit.rowFailure h with ⟨_,why⟩ | ⟨child,edge,bad⟩
        · exact False.elim (RecordVisit.Issue.rejects (.field read found mem why) ok)
        have pass := RecordVisit.Edge.passes (.field read found mem edge) ok
        rw [pass] at bad
        contradiction
    · intro e eq
      subst base
      apply (atType _ _ _).mp
      rw [show k+1 = valueBudget a (k+2) s from left.symm]
      exact RecordVisit.Edge.passes .spread ok

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
