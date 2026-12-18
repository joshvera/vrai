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
private theorem rowBudget {depth n : Nat}
    (noWant : c.wantAtRec c.unit s = none) (ty : c.checkTy s = .ok (.def_ id))
    (identify : ∀ fs, BodyLimits.fields (scanCx c) (.def_ id) p = .ok fs → fs = fields)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s))) :
    ∃ k, n = k+2 ∧ RecordScan (depth-1) k c fields gs base := by
  obtain ⟨a,same,job,atType,_⟩ := contextOf (scanCx c)
  have ok := (job _ _ _).mpr scan
  cases depth with
  | zero => contradiction
  | succ depth =>
    have paid : valueBudget a n s ≠ 0 :=
      fun short => RecordVisit.Issue.rejects (.spent short) ok
    have plain : a.wantAtRec a.unit s = none := by rw [same]; exact noWant
    have left : valueBudget a n s = n-1 := by
      simp [valueBudget,BodyLimits.Failure.charge,plain]
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    have read : BodyLimits.typed a s = some (.def_ id) := by
      rw [BodyLimits.typed,same]
      change c.tyAtRec c.unit s = _
      rw [Cx.checkTy] at ty
      split at ty <;> cases ty
      assumption
    have found : BodyLimits.fields a (.def_ id) p = .ok fields := by
      cases h : BodyLimits.fields a (.def_ id) p with
      | error err =>
        obtain ⟨_,why⟩ := RecordVisit.lookupFailure h
        exact (RecordVisit.Issue.rejects (.lookup read why) ok).elim
      | ok fs =>
        rw [same] at h
        exact congrArg Except.ok (identify fs h)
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

theorem structBudget {depth n : Nat} {name ts}
    (layout : Layout c s id name fields ts)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s))) :
    ∃ k, n = k+2 ∧ RecordScan (depth-1) k c fields gs base := by
  refine rowBudget layout.plain layout.ty ?_ scan
  intro fs found
  have decl : (scanCx c).st.types[id]? = some ⟨name,.struct fields⟩ := layout.decl
  simpa [BodyLimits.fields,decl,pure,Except.pure,eq_comm] using found

/-- Named fields share the record budget. A successful lookup must
use the recorded constructor, since its owner cannot be a struct. -/
theorem namedBudget {depth n i : Nat}
    (plain : c.wantAtRec c.unit s = none) (ty : c.checkTy s = .ok (.def_ id))
    (lookup : c.literalCtor (.def_ id) (c.resAtRec c.unit p.span) = some (i,fields))
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs none) s))) :
    ∃ k, n = k+2 ∧ RecordScan (depth-1) k c fields gs none := by
  refine rowBudget plain ty ?_ scan
  intro fs found
  have noStruct : ∀ name other, c.st.types[id]? ≠ some ⟨name,.struct other⟩ := by
    intro name other decl
    cases res : c.resAtRec c.unit p.span with
    | none => rw [res] at lookup; contradiction
    | some r =>
      rw [res] at lookup
      cases r <;> try contradiction
      simp [Cx.literalCtor,Cx.ctorInfo,decl] at lookup
  change BodyLimits.fields c (.def_ id) p = .ok fs at found
  rw [BodyLimits.fields] at found
  split at found
  · exact (noStruct _ _ (by assumption)).elim
  simp only [BodyLimits.resolution] at found
  split at found <;> split at found <;> try contradiction
  all_goals
    simp only [BodyLimits.resolved,lookup,Bind.bind,Except.bind,pure,Except.pure] at found
    cases found
    rfl

variable {k depth : Nat} {f : Check.Field}

/-- The translator searches in declaration order. Recover the source
occurrence, its actual checker state and the scan at that occurrence.
The checker searches the declarations by name, so keep its result
separate until uniqueness of the declared names is available. -/
theorem RecordScan.written {x : Ident} {rhs : Option SExpr}
    (scan : RecordScan depth k c fields gs base) (rows : RowChecks d fields a gs m)
    (found : gs.find? (·.1.text == f.name) = some (x,rhs)) :
    ∃ pre rest u v g, ∃ sc : ScanCx, gs = pre ++ (x,rhs)::rest ∧
      RowChecks d fields a pre u ∧ fields.find? (·.name == f.name) = some g ∧
      FieldCheck d u x g.ty rhs v ∧ RowChecks d fields v rest m ∧
      sc.toCx = scanCx c ∧
      (∀ j n job, visit j sc n job = .ok () → Scanned j (scanCx c) n job) ∧
      match rhs with
      | some e => BodyLimits.Failure.destination depth sc k g.ty e = .ok ()
      | none => RecordVisit.shorthand sc (k+1) x g.ty = .ok () := by
  obtain ⟨⟨sc,same,child,all⟩,_⟩ := scan
  have mem := List.mem_of_find?_eq_some found
  have passed := all _ mem
  have key := List.find?_some found
  have name : x.text = f.name := eq_of_beq key
  obtain ⟨pre,rest,rfl⟩ := List.mem_iff_append.mp mem
  obtain ⟨u,g,v,first,decl,check,last⟩ := rows.atField
  refine ⟨pre,rest,u,v,g,sc,rfl,first,by rw [← name]; exact decl,check,last,same,child,?_⟩
  cases rhs <;> simp only [RecordVisit.row,decl] at passed <;> exact passed

/-- A declaration with no written value must have an actual spread
check and the corresponding expected-type scan. -/
theorem RecordScan.inherited
    (scan : RecordScan depth k c fields gs base)
    (finish : RowFinish d id fields gs m base mid)
    (mem : f ∈ fields) (missing : gs.find? (·.1.text == f.name) = none) :
    ∃ e v, base = some e ∧ (Check.exprAt d e (some (.def_ id))).run m = .ok (v,mid) ∧
      AtTypeScan depth (scanCx c) (k+1) e := by
  cases finish with
  | whole complete =>
    obtain ⟨r,entry,eq⟩ := List.mem_map.mp (complete _ mem)
    exact False.elim ((List.find?_eq_none.mp missing r entry) (beq_iff_eq.mpr eq))
  | update expr => exact ⟨_,_,rfl,expr,scan.2 _ rfl⟩

/-- With no overrides the only possible recursive translation is
the actual spread. A computed spread still uses the deeper context
for every inherited projection. -/
theorem scannedUnwritten {n : Nat}
    (here : Visit rs (d+2) b (.mk (.struct p args [] base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args [] base) s)))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fields)
    (finish : RowFinish d id fields [] a base mid)
    (spread : ∀ {e v k}, base = some e → n = k+2 →
      a.body = b.body → a.within = b.within →
      (Check.exprAt d e (some (.def_ id))).run a = .ok (v,mid) →
      AtTypeScan (depth-1) (scanCx c) (k+1) e →
      ∃ term, trAt (k+1) Φ Γ c τ e = .ok term) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args [] base) s) τ := by
  obtain ⟨_,ts,rfl,layout,_⟩ := here.structLayout selected plain ty decl .nil finish
  obtain ⟨k,rfl,pass⟩ := structBudget layout scan
  apply BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
  refine BodyExpr.rowTerm layout ?_ p args
  cases finish with
  | whole complete =>
    intro f mem
    have bad := complete _ mem
    contradiction
  | update check =>
    obtain ⟨term,child⟩ := spread rfl rfl start.scope.1 start.scope.2 check (pass.2 _ rfl)
    exact ⟨term,child,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

/-- Any ordinary explicit value has a smaller value scan, including
entries after a shorthand and overrides before a computed spread. -/
theorem RecordScan.explicit {x : Ident} {e : SExpr}
    (scan : RecordScan depth k c fields gs base) (rows : RowChecks d fields a gs m)
    (found : gs.find? (·.1.text == f.name) = some (x,some e))
    (regular : BodyLimits.Failure.immediate c e = false) :
    ∃ pre rest u v g val j, gs = pre ++ (x,some e)::rest ∧
      RowChecks d fields a pre u ∧ fields.find? (·.name == f.name) = some g ∧
      (Check.exprAt d e (some g.ty)).run u = .ok (val,v) ∧ RowChecks d fields v rest m ∧
      k = j+2 ∧ Scanned depth (scanCx c) j (.value e) := by
  obtain ⟨pre,rest,u,v,g,sc,pos,first,decl,check,last,same,child,dest⟩ :=
    scan.written (f := f) rows found
  obtain ⟨j,eq,passed⟩ := destinationValue (a := sc) (d := depth) (t := g.ty) (e := e) (n := k)
    dest (by rw [same]; exact regular)
  cases check with
  | explicit run =>
    exact ⟨pre,rest,u,v,g,_,j,pos,first,decl,run,last,eq,child _ _ _ passed⟩

private theorem natField (x : Var) (value : Tm Φ Γ .int) :
    ∃ a, toNat x value = .ok a := by
  obtain ⟨v,read⟩ := freshRead (Φ := Φ) (Γ := Γ) (τ := .int) x
  unfold toNat
  split
  · split
    · exact ⟨_,rfl⟩
    · rw [read]; exact ⟨_,rfl⟩
  · rw [read]; exact ⟨_,rfl⟩

/-- Use the smaller expected-layout translation at an explicit
destination. This covers ranges, a top-level Nat check, and any
conversion already recorded at the value. -/
theorem fieldDestination {e : SExpr} {t : Check.Ty}
    (layout : c.lay t = .ok τ)
    (direct : c.wantAtRec c.unit e.sp ≠ none ∨ natNested t = false)
    (ready : BodyExpr.Ready k Φ Γ c e τ) :
    ∃ a, trDest (k+2) Φ Γ c t τ e = .ok a := by
  obtain ⟨v,atTy⟩ := ready.2
  rw [trDest]
  cases want : c.wantAtRec c.unit e.sp with
  | some _ => simp [atTy]
  | none =>
    have plain := direct.resolve_left (fun bad => bad want)
    by_cases nat : t = .nat
    · subst t
      change Except.ok (ε := String) Ty.int = .ok τ at layout
      cases layout
      obtain ⟨a,checked⟩ := natField (c.temp "n") v
      exact ⟨a,by simp [plain,natDest,atTy,checked,Bind.bind,Except.bind,pure,
        Except.pure,Tm.at?,Tm.cast]⟩
    · have no : natDest t = .ok false := by simp [natDest,nat,pure,Except.pure]
      exact ⟨v,by simp [plain,no,atTy,Bind.bind,Except.bind]⟩

/-- The base has a recorded nominal type, so the expected-type
scan never takes the immediate bit-vector shortcut. -/
theorem Visit.spreadScan {e : SExpr} {j k : Nat}
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some e)) s)
      w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (last : CheckedSpread d b p args gs s w m e id)
    (passed : AtTypeScan j (scanCx c) (k+1) e) :
    Scanned j (scanCx c) k (.value e) := by
  have site := last
  obtain ⟨_,_,start,_,rows,run⟩ := last
  have active := (start.progress.trans rows.progress).record.trans here.frame.recording
  obtain ⟨t,read,ok,_⟩ := BodyStmt.TypeWrite.agreement run active
    (here.path.spreadSurvives selected site run)
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
  have rawTy := sameDef (.inr (trace.accepts _ rfl))
  rw [trace.resultEq] at ok
  simp [Check.coerce,rawTy,Check.needsCoerce] at ok
  have found : BodyLimits.typed (scanCx c) e.sp = some (.def_ id) :=
    read.trans (congrArg some (sameDef (.inr ok)))
  obtain ⟨sc,same,job,atType,_⟩ := contextOf (scanCx c)
  have scan := (atType _ _ _).mpr passed
  have regular : BodyLimits.Failure.immediate sc e = false := by
    simp only [BodyLimits.Failure.immediate,same,found]
  rw [BodyLimits.Failure.expectedSucc,regular] at scan
  exact (job _ _ _).mp scan

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
