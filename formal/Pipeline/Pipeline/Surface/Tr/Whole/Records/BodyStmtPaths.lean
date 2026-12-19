import Pipeline.Surface.Tr.Whole.Records.BodyStmtFields
import Pipeline.Surface.Tr.Whole.Records.BodyStmtScalarKeys
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutTerms

/-! F0019, #440. Initializer paths keep the enclosing type span and
the inner name span separate through a recorded conversion. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit charge)
open Front (lay layDepth)

variable {st b z u : St} {c : Cx} {Γ : TyEnv} {depth n d : Nat}
  {p : _root_.Surface.Path} {s : Span} {w : Option Check.Ty} {v : V} {σ : Ty}
  {mark : Option (Nat × Nat × Nat)}

namespace Paths
open BodyHistory.Pass (ResFrame)
open BodyLayout.PathVisit (Form)
open BodyLimits.Failure (resolutionClash)

variable {pos : Span} {k : ExprKind}

/-- The scanner charges the inner name and checks the selected table
even when the enclosing expression has a different span. -/
theorem visited {depth : Nat} {q : ScanCx} (form : Form k pos)
    (ok : visit (depth+1) q n (.value (.mk k s)) = .ok ()) :
    1 < n - charge q s ∧ resolutionClash q pos = false := by
  have room : BodyLayout.valueBudget q n s ≠ 0 := fun h =>
    (BodyLayout.PathVisit.Issue.spent h).rejects form ok
  change n - charge q s - 1 ≠ 0 at room
  exact ⟨by omega,Bool.eq_false_iff.mpr fun h =>
    (BodyLayout.PathVisit.Issue.conflict h).rejects form ok⟩

theorem scan {depth : Nat} (form : Form k pos)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk k s))) :
    1 < n - charge c s ∧ resolutionClash c pos = false :=
  visited form seen

/-- A clean effective read keeps the exact tag and payload, including
the local name. In ordinary mode the committed caller rules out an
instance-specific shadow of the same name span. -/
theorem read {r : Check.Res} (post : RhsSuffix c z)
    (note : (Check.noteRes pos r).run u = .ok ((),z))
    (record : z.record = true) (unit : z.cur = c.unit)
    (owner : z.within = some c.key) (clean : resolutionClash c pos = false) :
    c.resAtRec c.unit pos = some r := by
  have keep := (Pass.Safe.noteRes _ _).run (b := true) note
  have active := keep.record.symm.trans record
  have home := keep.cur.symm.trans unit
  have within := (congrArg Prod.fst (BodyLayout.PathVisit.resOwner note)).symm.trans owner
  refine BodyLayout.PathVisit.selected (c := ⟨c,Thunk.mk fun _ => none⟩) (a := u) ?_ ?_ clean
  · rw [← home]
    split
    · exact (ResFrame.specialized note active (by assumption) within).later post.during.resolutions
    · exact (ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))).later
        post.during.resolutions
  · intro off
    apply post.retained.fallback
    rw [((Log.Safe.noteRes _ _).run note).mode]
    simp [Log.owner,off]

theorem unwrapped (form : BodyExpr.PathForm p k)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi)) :
    let a := { c with met := mark }
    tr (n+1) .empty Γ a (.mk k s) = trPath n .empty Γ a p.span s := by
  dsimp only
  rcases skipMeeting skip with eq | ⟨_,eq,off⟩
  · cases form <;> rw [tr,eq] <;> rfl
  · cases form <;> rw [tr,eq] <;> simp only [off,Bool.false_eq_true,↓reduceIte]

theorem lexical {x : String} {t info}
    (frame : BodyExpr.Frame st b Γ c)
    (layout : lay st layDepth t = some σ)
    (visible : (b.body.scopes.findSome? fun sc => sc.lookup x) = some (t,info))
    (hit : c.resAtRec c.unit pos = some (.local_ x)) :
    ∃ a, trPath (n+1) .empty Γ { c with met := mark } pos s = .ok ⟨σ,a⟩ := by
  obtain ⟨y,τ,whereAt,decl,bound⟩ := frame.scope.visible _ _ _ visible
  rw [frame.finalState,layout] at decl
  cases decl
  let a := { c with met := mark }
  have res : a.res pos = .ok (.local_ x) := by
    change c.res pos = _
    rw [Cx.res,hit]; rfl
  rw [trPath,res]
  rcases whereAt with found | ⟨miss,rfl,self⟩
  · simp only [Bind.bind,Except.bind,found]
    exact BodyLayout.Reads.variable bound
  · simp only [Bind.bind,Except.bind,miss,Cx.receiverFor,beq_self_eq_true,↓reduceIte,self]
    exact BodyLayout.Reads.variable bound

theorem constructorTerm {t i cs a}
    (tables : Pass.Tables z c.st) (visible : c.st.opaqueTys = [])
    (layout : lay c.st layDepth t = some σ)
    (hit : c.resAtRec c.unit pos = some (.ctor t i))
    (decl : (Check.variantCtors t).run a = .ok (cs,u))
    (note : (Check.noteRes pos (.ctor t i)).run u = .ok ((),z))
    (empty : (cs.getD [])[i]!.fields.isEmpty = true)
    (bound : i < (cs.getD []).length) :
    ∃ tm, trPath (n+1) .empty Γ { c with met := mark } pos s = .ok ⟨σ,tm⟩ := by
  let cx := { c with met := mark }
  have rows := BodyExpr.retainsTypeOfTables tables t
  have constructors := rows.constructors visible (BodyExpr.variantAfter decl note) bound
  obtain ⟨ts,payload,rfl,slot⟩ := constructors.payload (c := cx) bound empty layout
  obtain ⟨tm,ok⟩ := BodyExpr.nullaryAt (Φ := .empty) (Γ := Γ) slot
  have res : cx.res pos = .ok (.ctor t i) := by
    change c.res pos = _
    rw [Cx.res,hit]; rfl
  refine ⟨tm,?_⟩
  rw [trPath,res]
  unfold cx at payload
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,payload,ok]

private theorem terminal {r : Check.Res} {e : SExpr}
    (frame : BodyExpr.Frame st b Γ c) (tables : RhsTables c b z)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,z))
    (note : (Check.noteRes pos r).run u = .ok ((),z))
    (clean : resolutionClash c pos = false) :
    c.resAtRec c.unit pos = some r := by
  have eff := ((Pass.step d).exprBodyAt _ _).run (b := true) body
  exact read tables.toRhsSuffix note (eff.record.trans frame.recording)
    (eff.cur.trans frame.unit) ((exprBodyOwner body).trans frame.owner) clean

/-- Generic members select a nullary constructor. The index comes
from the actual instantiated variant, including a cache hit. -/
theorem genericTerm {ts name}
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.genericPath p ts (some name)) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (tables : RhsTables c b z)
    (clean : resolutionClash c p.span = false)
    (layout : lay st layDepth v.ty = some σ) :
    ∃ t, tr (n+2) .empty Γ { c with met := mark }
      (.mk (.genericPath p ts (some name)) s) = .ok ⟨σ,t⟩ := by
  obtain ⟨i,raw,m,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  rw [← frame.finalState] at intrinsic
  have post := tables.body run body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨_,_,_,cs,j,_,_,_,decl,found,empty,note⟩ := BodyExpr.genericRun body
    have bound : j < cs.length := (List.findIdx?_eq_some_iff_getElem.mp found).choose
    have hit := terminal frame post body note clean
    rw [unwrapped .member skip]
    exact constructorTerm post.during.toTables post.visible intrinsic hit decl note empty bound

theorem generic {ts name}
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.genericPath p ts (some name)) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (tables : RhsTables c b z)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.genericPath p ts (some name)) s)))
    (layout : lay st layDepth v.ty = some σ) :
    ∃ t, tr (n-charge c s) .empty Γ { c with met := mark }
      (.mk (.genericPath p ts (some name)) s) = .ok ⟨σ,t⟩ := by
  obtain ⟨room,clean⟩ := scan .generic seen
  rw [show n-charge c s = n-charge c s-2+2 by omega]
  exact genericTerm skip run frame tables clean layout

open BodyLayout.PathVisit (home Edge Issue)

/-- Both a cache hit and a fresh declaration leave the returned
type at the requested key. This says nothing about later visits. -/
theorem constTypeResult {key z} {t : Check.Ty}
    (run : (Check.constTyAt d key s).run b = .ok (t,z)) :
    z.constTys.get? key = some t := by
  cases d with
  | zero => rw [Check.constTyAt] at run; contradiction
  | succ d =>
    rw [Check.constTyAt.eq_def] at run
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · cases run; assumption
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · rw [StateT.run_bind,StateT.run_modify,pure_bind] at run
      obtain ⟨_,_,_,rest⟩ := bindRun run
      cases rest
      simp
    contradiction

/-- The path's intrinsic type is still present after all later visits. -/
def Cached (c : Cx) (key : String) (σ : Ty) : Prop :=
  ∃ ty, c.st.constTys.get? key = some ty ∧ lay c.st layDepth ty = some σ

/-- Only the definition's value recurses. Keep the value unit, active
constant stack, enclosing type read and paid destination budget. -/
def ConstantChild (depth : Nat) (c : Cx) (Γ : TyEnv) (mark : Option (Nat × Nat × Nat))
    (n : Nat) (p : _root_.Surface.Path) (s : Span) (σ : Ty) : Prop :=
  ∀ {q : ScanCx} {key item value t}, q.toCx = scanCx c →
    c.resAtRec c.unit p.span = some (.const key) → Cached c key σ →
    c.consts.contains key = false →
    c.st.consts.get? key = some item → item.value = some value →
    c.tyAtRec c.unit s = some t → lay c.st layDepth t = some σ →
    BodyLimits.Failure.destination depth (home q key item) n t value = .ok () →
    ∃ tm, trDest n .empty Γ (Picks.constantCx { c with met := mark } key item.valueUnit)
      t σ value = .ok tm

/-- A caller with a matching marker can spend the scanner's reserved
conversion step on the destination. Lift only the reached trAt call. -/
theorem destinationMore {k j : Nat} {e : SExpr} {t : Check.Ty} {tm : Tm .empty Γ σ}
    (le : k ≤ j) (run : trDest k .empty Γ c t σ e = .ok tm) :
    trDest j .empty Γ c t σ e = .ok tm := by
  cases k with
  | zero => rw [trDest] at run; contradiction
  | succ k =>
    cases j with
    | zero => omega
    | succ j =>
      have enough := Nat.le_of_succ_le_succ le
      rw [trDest] at run ⊢
      by_cases hit : (c.wantAtRec c.unit e.sp).isSome
      · simp only [hit,↓reduceIte] at run ⊢
        exact Fuel.atType enough run
      simp only [hit,Bool.false_eq_true,↓reduceIte] at run ⊢
      by_cases nested : natNested t
      · simp only [nested,↓reduceIte] at run ⊢
        cases src : c.tyAtRec c.unit e.sp with
        | none => rw [src] at run; contradiction
        | some srcTy =>
          rw [src] at run
          cases step : trAt k .empty Γ c σ e with
          | error => simp [step,Bind.bind,Except.bind] at run
          | ok => simp only [step,Bind.bind,Except.bind] at run
                  simpa only [Fuel.atType enough step,Bind.bind,Except.bind] using run
      simp only [nested,Bool.false_eq_true,↓reduceIte] at run ⊢
      cases dest : natDest t with
      | error => rw [dest] at run; contradiction
      | ok flag =>
        rw [dest] at run
        cases flag <;> simp only [Bind.bind,Except.bind,Bool.not_false,Bool.not_true,
          Bool.false_eq_true,↓reduceIte] at run ⊢
        · exact Fuel.atType enough run
        · cases step : trAt k .empty Γ c .int e with
          | error => rw [step] at run; contradiction
          | ok => rw [step] at run; rw [Fuel.atType enough step]; exact run

theorem constantVisit {key} {q : ScanCx} {j : Nat}
    (hit : c.resAtRec c.unit p.span = some (.const key)) (cached : Cached c key σ)
    (eq : q.toCx = scanCx c) (ok : visit (depth+1) q n (.value (.mk (.path p) s)) = .ok ())
    (enough : n-charge c s-2 ≤ j)
    (recorded : BodyExpr.NumericRead c s σ)
    (child : ConstantChild depth c Γ mark (n-charge c s-2) p s σ) :
    ∃ tm, trPath (j+1) .empty Γ { c with met := mark } p.span s = .ok ⟨σ,tm⟩ := by
  have found : BodyLimits.resolved q p.span = some (.const key) := by rw [eq]; exact hit
  have free : q.consts.contains key = false :=
    Bool.eq_false_iff.mpr fun h => (Issue.cycle found h).rejects .plain ok
  cases defn : q.st.consts.get? key with
  | none => exact ((Issue.absent found defn).rejects .plain ok).elim
  | some item =>
    cases body : item.value with
    | none => exact ((Issue.unassigned found defn body).rejects .plain ok).elim
    | some value =>
      obtain ⟨t,slot,layout⟩ := Option.bind_eq_some_iff.mp recorded
      have ty : BodyLimits.typed q s = some t := by rw [eq]; exact slot
      have pass := (Edge.constant found defn body ty).passes .plain ok
      change BodyLimits.Failure.destination depth (home q key item)
        (n-charge q s-1-1) t value = .ok () at pass
      rw [eq] at free defn
      have budget : charge q s = charge c s := by rw [eq]; rfl
      rw [budget] at pass
      obtain ⟨tm,paid⟩ := child eq hit cached free defn body slot layout pass
      have dest := destinationMore enough paid
      let a := { c with met := mark }
      have res : a.res p.span = .ok (.const key) := by
        change c.res p.span = _
        rw [Cx.res,hit]; rfl
      have check : a.checkTy s = .ok t := by
        change c.checkTy s = _
        rw [Cx.checkTy,slot]; rfl
      have final : a.tyAt s = .ok σ := BodyExpr.collectionRead recorded
      change c.st.consts.get? key = some item at defn
      change c.consts.contains key = false at free
      refine ⟨tm,?_⟩
      rw [trPath,res]
      unfold a at check final
      unfold Picks.constantCx at dest
      simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,defn,body,free,
        Bool.false_eq_true,↓reduceIte,final,check,dest]

/-- The check writes a constant's name before consulting its type.
The other successful reads end at the write itself. -/
theorem plainTerm
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.path p) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (tables : RhsTables c b z)
    (clean : resolutionClash c p.span = false)
    (layout : lay st layDepth v.ty = some σ)
    (constant : ∀ {key}, c.resAtRec c.unit p.span = some (.const key) → Cached c key σ →
      ∃ tm, trPath (n+1) .empty Γ { c with met := mark } p.span s = .ok ⟨σ,tm⟩) :
    ∃ t, tr (n+2) .empty Γ { c with met := mark } (.mk (.path p) s) = .ok ⟨σ,t⟩ := by
  rw [unwrapped .simple skip]
  obtain ⟨i,raw,m,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  have post := tables.body run body
  match i with
  | 0 => rw [Check.exprBodyAt] at body; contradiction
  | 1 =>
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k] at body
    rw [Check.pathExprAt.eq_def] at body
    contradiction
  | i+2 =>
    cases BodyExpr.pathRun body with
    | local_ _ visible note =>
      exact lexical frame intrinsic visible (terminal frame post body note clean)
    | atom _ _ _ _ ctx _ => exact nomatch ctx.symm.trans tables.ordinary
    | ctor pick decl empty note =>
      have global := post.globals.later (((Pass.step _).exprBodyAt _ _).tables body)
      have bound := (BodyExpr.ctorSource pick).bound post.registry decl note global
      rw [← frame.finalState] at intrinsic
      exact constructorTerm post.during.toTables post.visible intrinsic (terminal frame post body note clean) decl note empty bound
    | const _ _ _ note look =>
      have after := post.before (((Pass.step i).constTyAt _ _).progress (b := true) look).during
        (((Log.step i).constTyAt _ _).run look)
      have eff := (Pass.Safe.noteRes _ _).run (b := true) note
      have owner := congrArg Prod.fst (BodyLayout.PathVisit.resOwner note)
      have hit := read after note (eff.record.trans frame.recording) (eff.cur.trans frame.unit)
        (owner.trans frame.owner) clean
      rw [← frame.finalState] at intrinsic
      exact constant hit ⟨_,post.retained.constants _ _ (constTypeResult look),intrinsic⟩

theorem plain
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.path p) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (tables : RhsTables c b z)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.path p) s)))
    (layout : lay st layDepth v.ty = some σ) (recorded : BodyExpr.NumericRead c s σ)
    (child : ConstantChild depth c Γ mark (n-charge c s-2) p s σ) :
    ∃ t, tr (n-charge c s) .empty Γ { c with met := mark } (.mk (.path p) s) = .ok ⟨σ,t⟩ := by
  obtain ⟨room,clean⟩ := scan .plain seen
  rw [show n-charge c s = n-charge c s-2+2 by omega]
  unfold Scanned at seen
  exact plainTerm skip run frame tables clean layout fun hit cached =>
    constantVisit hit cached rfl seen (Nat.le_refl _) recorded child

end Paths
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
