import Pipeline.Surface.Tr.Whole.Records.BodyRecordingBlocks
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuard

/-! F0019, #440. A one_of action let checks only its set argument.
Other action lets probe for a call before checking the ordinary RHS. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open Slots (Focus Good)
variable {policy : Policy} {k : Focus} {d : Nat}

theorem Walks.annotation {ann : Option TypeExpr} (src : Good k ann)
    (ty : ∀ t, Good k t → Walks policy k (Check.tyAt d t)) :
    Walks policy k (ann.mapM (Check.tyAt d)) := by
  cases ann with
  | none => exact Walks.pure _
  | some t => exact (ty t (src t rfl)).bind fun _ => Walks.pure _

theorem Walks.binding {s : SStmt} (src : Good k s)
    (ty : ∀ t, Good k t → Walks policy k (Check.tyAt d t))
    (expr : ∀ e w, Good k e → Walks policy k (Check.exprAt d e w))
    (pat : ∀ p t o, Walks policy k (Check.letPatternAt d p t o)) :
    Walks policy k (BodyStmt.binding d s) := by
  cases s with
  | let_ p ann e sp =>
    obtain ⟨a,v⟩ := src.takeStmt_let_
    exact (Walks.annotation a ty).bind fun w => (expr e w v).bind fun _ => pat p _ _
  | _ => exact Walks.failure _

theorem Walks.addStep (ok : Passive policy) (key : String) :
    Walks policy k (Check.addStep key) := by
  unfold Check.addStep Check.addRef
  apply Walks.bind
  all_goals
    try intro _
    apply Walks.read
    intro s _
    split
    · apply Walks.edit ok
      · exact fun _ => ⟨rfl,rfl,rfl⟩
      · exact fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩
    · exact Walks.pure _

private theorem positional (args : List Arg) : Walks policy k (Check.positional args) := by
  unfold Check.positional
  apply Walks.bind
  · apply Walks.loop
    intro a _ _
    split
    · intro _ _ _ run; cases run
    · exact Walks.pure _
  · intro _; exact Walks.pure _

private theorem missing (t pats) : Walks policy k (Check.missing t pats) := by
  intro s x z run
  obtain rfl := BodyStmt.missingState run
  exact .refl _

private theorem afterProbe {p : Pattern} {v : SExpr} {w : Option Check.Ty}
    (ok : Passive policy)
    (probe : Walks policy k (Check.actionCallAt d v))
    (rhs : Walks policy k (Check.exprAt d v w))
    (pat : ∀ t o, Walks policy k (Check.letPatternAt d p t o)) :
    Walks policy k (do
      if let some call ← Check.actionCallAt d v then
        Check.addStep call.key
        if let .mk (.path name) _ := p then
          Check.bind (Check.pathText name) call.state ((← get).plainReturns.getD call.key .none)
          return
        if (Check.tupleTys? call.state).isNone then Check.err p.sp "a step binds a name"
        Check.bind "(step)" call.state
        Check.letPatternAt d p call.state ((← get).plainReturns.getD call.key .none)
        return
      let vv ← Check.exprAt d v w
      Check.letPatternAt d p vv.ty vv.plain) := by
  apply Walks.bind probe
  rintro (_|call)
  · exact rhs.bind fun _ => pat _ _
  · apply Walks.bind (Walks.addStep ok _)
    intro _
    split
    · apply Walks.bind (Walks.read (fun _ _ => Walks.pure _))
      intro _
      exact (Walks.bindName ok _ _ _).bind fun _ => Walks.pure _
    · split
      · intro _ _ _ run; cases run
      · apply Walks.bind (Walks.bindName ok _ _ _)
        intro _
        apply Walks.bind (Walks.read (fun _ _ => Walks.pure _))
        intro _
        exact (pat _ _).bind fun _ => Walks.pure _

/-- Both the optional annotation and the probe may have effects.
On a draw the expression callback receives the set expectation. The
call expression itself has no value stamp on this path. -/
theorem Walks.stepStmtAt {s : SStmt} (ok : Passive policy) (src : Good k s)
    (ty : ∀ t, Good k t → Walks policy k (Check.tyAt d t))
    (expr : ∀ e w, Good k e → Walks policy k (Check.exprAt d e w))
    (probe : ∀ e, Good k e → Walks policy k (Check.actionCallAt d e))
    (pat : ∀ p t o, Walks policy k (Check.letPatternAt d p t o))
    (guardPat : ∀ p t, Walks policy k (Check.patternAt d p t none)) :
    Walks policy k (Check.stepStmtAt (d+1) s) := by
  rw [Check.stepStmtAt.eq_def]
  cases s with
  | require e _ =>
    exact (expr e _ src.takeStmt_require).bind fun _ => Walks.pure _
  | requireLet p e _ =>
    apply Walks.bind (expr e _ src.takeStmt_requireLet)
    intro sv
    apply Walks.bind (guardPat p sv.ty)
    intro pv
    apply Walks.bind (missing _ _)
    intro _
    split
    · exact Walks.failure _
    · exact Walks.pure _
  | let_ p ann e sp =>
    obtain ⟨a,v⟩ := src.takeStmt_let_
    apply Walks.bind (Walks.annotation a ty)
    intro w
    have rest := afterProbe (p := p) ok (probe e v) (expr e w v) (pat p)
    dsimp only
    split
    · rename_i path fn args shape
      split
      · have call := v.ofExpr
        rw [shape] at call
        have good := call.takeExprKind_call.2
        apply Walks.bind (positional args)
        intro _
        split
        · rename_i label setE
          have input := (good _ (.head _)).takeArg_mk
          apply Walks.bind (expr setE (w.map Check.Ty.set) input)
          intro sv
          split
          · split
            · exact (Walks.bindName ok _ _ _).bind fun _ => Walks.pure _
            · exact Walks.failure _
          · intro _ _ _ run
            obtain ⟨_,_,_,bad⟩ := bindRun run
            contradiction
        · exact Walks.failure _
      · exact rest
    · exact rest

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
