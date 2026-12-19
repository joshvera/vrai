import Pipeline.Surface.Tr.Whole.Records.BodyStmtPaths
import Pipeline.Surface.Tr.Whole.Records.BodyRecordReceiver

/-! F0019, #440. A path in a spread or a quantified body may be
translated under a different lexical prefix from the scanned caller. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Paths
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned)
open BodyLimits.Failure (charge resolutionClash)
open Front (lay layDepth)

variable {c : Cx} {Γ : TyEnv} {d : Nat} {u m : St} {w : Option Check.Ty} {v : V}

/-- Read the surviving resolution at the inner path span. Only the
outer expression span pays for a possible recorded conversion. -/
theorem localTerm {k τ mark s} {p : _root_.Surface.Path}
    (localPath : BodyRecords.LocalPath m p)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (frame : BodyExpr.Frame c.st m Γ c) (post : RhsSuffix c u)
    (run : (Check.exprAt d (.mk (.path p) s) w).run m = .ok (v,u))
    (safe : resolutionClash c p.span = false) (layout : lay c.st layDepth v.ty = some τ) :
    ∃ a, tr (k+2) .empty Γ { c with met := mark } (.mk (.path p) s) = .ok ⟨τ,a⟩ := by
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  have later := post.body run body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨x,t,info,seg,visible⟩ := localPath
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    obtain ⟨ty,note⟩ := BodyRecords.localPathRun seg visible body
    have eff := (BodyHistory.Pass.Safe.noteRes _ _).run (b := true) note
    have owner := congrArg Prod.fst (BodyLayout.PathVisit.resOwner note)
    have hit := Paths.read later note (eff.record.trans frame.recording)
      (eff.cur.trans frame.unit) (owner.trans frame.owner) safe
    rw [ty] at intrinsic
    rw [Paths.unwrapped .simple skip]
    exact Paths.lexical frame intrinsic visible hit

theorem localValue {src : Cx} {k τ depth mark s} {p : _root_.Surface.Path}
    (localPath : BodyRecords.LocalPath m p)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (frame : BodyExpr.Frame c.st m Γ c) (post : RhsSuffix c u)
    (run : (Check.exprAt d (.mk (.path p) s) w).run m = .ok (v,u))
    (seen : Scanned (depth+1) (scanCx src) k (.value (.mk (.path p) s)))
    (same : (c.st,c.unit,c.key) = (src.st,src.unit,src.key))
    (layout : lay c.st layDepth v.ty = some τ) :
    ∃ a, tr (k - charge c s) .empty Γ { c with met := mark }
      (.mk (.path p) s) = .ok ⟨τ,a⟩ := by
  obtain ⟨room,clean⟩ := scan .plain seen
  obtain ⟨state,unit,key⟩ : c.st = src.st ∧ c.unit = src.unit ∧ c.key = src.key := by
    simpa only [Prod.mk.injEq] using same
  have fuel : charge c s = charge src s := by rw [charge,charge,Cx.wantAtRec,Cx.wantAtRec,state,unit,key]
  rw [← fuel] at room
  have safe : resolutionClash c p.span = false := by
    rw [resolutionClash,state,unit,key]; exact clean
  rw [show k - charge c s = k - charge c s - 2 + 2 by omega]
  exact localTerm localPath skip frame post run safe layout

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Paths
