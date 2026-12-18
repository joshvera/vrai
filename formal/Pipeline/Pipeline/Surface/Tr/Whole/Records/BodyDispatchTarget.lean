import Pipeline.Surface.Tr.Whole.Records.BodyInvokeRecorded

/-! F0019, #440. A checked call supplies either a signature or a payload
row. Preserve that particular read through argument and callee checks. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St Res V)
open BodyHistory BodyHistory.Pass
open BodyLimits (ScanCx resolved roots)
open BodyStmt.Guard (Registry variants)
open BodyLimits.Failure (resolutionClash)
variable {g : Graph} {m : String} {c : ScanCx} {rs : BodyLimits.RequestRoots c.st}
  {b a z : St} {sp site loc : Span} {r : Res} {d : Nat}

inductive DispatchTarget (c : ScanCx) : Res → Prop where
  | function {key : String} (read : c.st.callables.get? key = some (.fn ps t)) : DispatchTarget c (.fn key)
  | constructorRow (read : (BodyLimits.ctors c t)[i]? = some k) : DispatchTarget c (.ctor t i)

theorem DispatchTarget.excludes (hit : DispatchTarget c r) (read : resolved c site = some r)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (gap : Requirements.CallGap c site loc) : False := by
  rcases gap.unresolved hc selected with ⟨_,fn,bad,_⟩ | ⟨_,_,ctor,bad⟩
  · cases Option.some.inj (read.symm.trans fn)
    cases hit with
    | function sig => rw [sig] at bad; contradiction
  cases Option.some.inj (read.symm.trans ctor)
  cases hit with
  | constructorRow row => rw [row] at bad; contradiction

theorem DispatchTarget.functionAt {key ps t} (read : b.callables.get? key = some (.fn ps t))
    (later : CallFrame b c.st) (selected : roots c.st = .ok rs) : DispatchTarget c (.fn key) :=
  .function (later.read (Pass.unique (BodyLimits.roots_distinctDeclarations selected)).order read)

theorem DispatchTarget.fn {key ps t} (read : b.callables.get? key = some (.fn ps t))
    (later : During b c.st) (selected : roots c.st = .ok rs) : DispatchTarget c (.fn key) :=
  .functionAt read later.calls selected

private theorem constructors (c : ScanCx) (t : Check.Ty) :
    BodyLimits.ctors c t = (variants c.st t).getD [] := by
  cases t <;> try rfl
  case def_ id =>
    simp only [BodyLimits.ctors,variants,getElem!_def]
    cases slot : c.st.types[id]? with
    | none => rfl
    | some row => obtain ⟨_,k⟩ := row; cases k <;> rfl

theorem DispatchTarget.tag {t i} (found : RecordVisit.Tag a t i)
    (valid : Index.Good (Index.extent a) t) (later : During a c.st)
    (reg : Registry c.st) : DispatchTarget c (.ctor t i) := by
  have hit := found.payload (c := c) valid later.toTables reg
  simp only [Cx.literalCtor,BodyStmt.Guard.ctorInfo,BodyStmt.Guard.rows,
    beq_self_eq_true] at hit
  cases rows : variants c.st t with
  | none => rw [rows] at hit; contradiction
  | some cs =>
    simp only [rows,List.getElem?_map] at hit
    cases row : cs[i]? with
    | none => rw [row] at hit; contradiction
    | some k => exact .constructorRow (k := k) (by rw [constructors,rows]; exact row)

open PathVisit

/-- A terminal resolution write carries the target picked before checking
the arguments, plus evidence that this target is still available. -/
def DispatchWrite (c : ScanCx) (site : Span) (a : St) :=
  ∃ u r, (Check.noteRes site r).run u = .ok ((),a) ∧ DispatchTarget c r

/-- The callable or constructor selected before checking the arguments.
This evidence ends at the name write. A bound may be checked before
ordinary registration has finished, so keep its later history separate. -/
inductive LocalTarget (z : St) : Res → Prop where
  | fn {b : St} {key : String} (read : b.callables.get? key = some (.fn ps t))
      (later : During b z) : LocalTarget z (.fn key)
  | tag {b : St} (found : RecordVisit.Tag b t i) (valid : Index.Good (Index.extent b) t)
      (later : During b z) : LocalTarget z (.ctor t i)

def LocalWrite (site : Span) (z : St) : Prop :=
  ∃ u r, (Check.noteRes site r).run u = .ok ((),z) ∧ LocalTarget z r

theorem LocalWrite.commit (write : LocalWrite site z) (later : During z c.st)
    (reg : Registry c.st) (selected : roots c.st = .ok rs) : DispatchWrite c site z := by
  obtain ⟨u,r,note,hit⟩ := write
  refine ⟨u,r,note,?_⟩
  cases hit with
  | fn read after => exact .fn read (after.trans later) selected
  | tag found valid after => exact .tag found valid (after.trans later) reg

theorem ValueRun.resolvedWrite {e w v u} (run : ValueRun d b e w z)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,a))
    (unit : b.cur = c.unit) (later : ResFrame z c.st) (active : z.record = true)
    (withinKey : (z.inMono || z.synthetic) = true → z.within = some c.key)
    (free : (z.inMono || z.synthetic) = false → NoOverlap c z)
    (clean : resolutionClash c site = false) (note : (Check.noteRes site r).run u = .ok ((),a)) :
    resolved c site = some r := by
  obtain ⟨post,mode⟩ := run.afterBody body
  have eq := Prod.mk.inj (mode.trans (resOwner note))
  have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
  have on := wrote.record.symm.trans (post.record.symm.trans active)
  have home := wrote.cur.symm.trans ((((Pass.step d).exprBodyAt _ _).progress (b := true) body).cur.trans unit)
  refine PathVisit.selected (a := u) ?_
    (atRecordedSite free note on post.resolutions eq.2 home) clean
  rw [← home]
  split
  · rename_i special
    have within := eq.1.symm.trans (withinKey (eq.2.trans special))
    exact (ResFrame.specialized note on special within).later (post.resolutions.trans later)
  · exact (ResFrame.ordinary note on (Bool.eq_false_iff.mpr (by assumption))).later
      (post.resolutions.trans later)

theorem ValueRun.dispatch {e w v} (run : ValueRun d b e w z)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,a))
    (unit : b.cur = c.unit) (later : During z c.st) (saved : Saved c z e.sp)
    (clean : resolutionClash c site = false) (write : DispatchWrite c site a) :
    ∃ r, resolved c site = some r ∧ DispatchTarget c r := by
  obtain ⟨u,r,note,hit⟩ := write
  exact ⟨_,run.resolvedWrite body unit later.resolutions saved.active
    (fun on => (saved.stable.1 on).1) saved.noShadow clean note,hit⟩

namespace Specialized
variable {p : _root_.Surface.Path} {ts : List TypeExpr} {mem : Ident} {args : List Arg} {s : Span}

theorem localWrite {w v}
    (run : (Check.callExprAt (d+1) (.mk (.genericPath p ts (some mem)) sp) args w s).run b =
      .ok (v,z)) (valid : Index.State (Index.extent b) b) :
    LocalWrite p.span z := by
  rw [Check.callExprAt.eq_def] at run
  dsimp only [Expr.k,Expr.sp] at run
  obtain ⟨_,_,first,rest⟩ := bindRun run
  have ok := ((Index.Safe.qualify p) (Index.Extent.refl _) valid first).2.1
  obtain ⟨_,_,read,more⟩ := bindRun rest
  cases read
  split at more
  · obtain ⟨t,u,inst,check⟩ := bindRun more
    have good := ((Index.step d).instGenericAt _ _ _ (Index.Extent.refl _) ok inst).2.2
    rw [StateT.run_bind,BodyStmt.Guard.variantRun,okBind] at check
    dsimp only at check
    split at check
    case h_2 => contradiction
    rename_i ks rows
    split at check
    case h_2 => contradiction
    rename_i i idx
    obtain ⟨k,row⟩ := BodyStmt.Guard.foundIndex idx
    obtain ⟨_,_,params,last⟩ := bindRun check
    obtain ⟨_,_,note,done⟩ := bindRun last
    cases done
    have after := ((Pass.step d).callArgsAt _ _ _ _).progress (b := true) params
    have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
    exact ⟨_,_,note,.tag (.localIndex rows row) good
      (after.during.trans wrote.during)⟩
  obtain ⟨_,_,read,rest⟩ := bindRun more
  cases read
  split at rest
  case isFalse => contradiction
  obtain ⟨_,_,_,rest⟩ := bindRun rest
  split at rest
  case h_2 => contradiction
  obtain ⟨_,_,_,rest⟩ := bindRun rest
  obtain ⟨_,_,_,rest⟩ := bindRun rest
  obtain ⟨_,_,read,last⟩ := bindRun rest
  cases read
  split at last
  case h_2 => contradiction
  case h_3 => contradiction
  rename_i lookup
  obtain ⟨_,_,params,extra⟩ := bindRun last
  obtain ⟨_,_,add,tail⟩ := bindRun extra
  obtain ⟨_,_,note,done⟩ := bindRun tail
  cases done
  have after := ((Pass.step d).callArgsAt _ _ _ _).progress (b := true) params
  have refs := (Pass.Safe.addRef _).progress (b := true) add
  have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
  exact ⟨_,_,note,.fn lookup (after.during.trans
    (refs.during.trans wrote.during))⟩

theorem dispatchWrite {w v}
    (run : (Check.callExprAt (d+1) (.mk (.genericPath p ts (some mem)) sp) args w s).run b =
      .ok (v,z)) (valid : Index.State (Index.extent b) b)
    (later : During z c.st) (reg : Registry c.st) (selected : roots c.st = .ok rs) :
    DispatchWrite c p.span z :=
  (localWrite run valid).commit later reg selected

end Specialized

theorem CompoundLookup.noSpecialized {p : _root_.Surface.Path} {ts mem args s n err}
    (lookup : CompoundLookup c n (.call (.mk (.genericPath p ts (some mem)) sp) args) s err)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs) : False := by
  obtain ⟨loc,_,issue⟩ := lookup.missing
  obtain ⟨clean,_,gap⟩ := Requirements.callReady (p := p)
    (x := .mk (.genericPath p ts (some mem)) sp) (.inr ⟨_,_,_,rfl⟩) issue
  obtain ⟨d,b,w,z,run,valid,_,unit,later,saved⟩ := lookup.root.visit
  obtain ⟨_,a,body,after⟩ := run.body
  suffices DispatchWrite c p.span a from by
    obtain ⟨_,read,target⟩ := run.dispatch body unit later saved clean this
    exact target.excludes read hc selected gap
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    cases d with
    | zero => rw [Check.callExprAt] at body; contradiction
    | succ => exact Specialized.dispatchWrite body valid (after.trans later) lookup.root.registry selected

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
