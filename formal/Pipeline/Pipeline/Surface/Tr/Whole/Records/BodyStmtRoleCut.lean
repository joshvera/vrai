import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleSuffix

/-! F0019, #440. The selected match arm spends the entire pattern
budget. Separate earlier statements, the optional annotation and the
later suffix using that charge, independently of expression spans. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory hiding visit
open BodyHistory.Slots BodyHistory.RecordingFrame BodyLimits.Occurrence

variable {c : Cx} {sp s loc pos : Span} {n d : Nat} {act : Bool} {b a z u : St}
  {xs : List SStmt} {tail x e : SExpr} {arms : List _root_.Surface.Arm}
  {p pat : _root_.Surface.Pattern} {ann : Ann} {w : Option Check.Ty} {v : V}

private theorem suffixGrowth : ByRole.Grows sp (suffixSites n xs tail) .pattern :=
  ByRole.Grows.seq (ByRole.growsList fun _ => ByRole.growsStmt) ByRole.growsVisit

theorem matchLetRoom
    (mem : _root_.Surface.Arm.mk p e loc ∈ arms) (cost : Charged sp p)
    (room : ByRole.Room sp (suffixSites n
      (.let_ pat ann (.mk (.match_ x arms) s) pos :: xs) tail) 1 .pattern) :
    ByRole.Apart sp (visit n (.pat pat)) .pattern ∧
    ByRole.Apart sp (ann.forM fun t => visit n (.ty t)) .pattern ∧
    ByRole.Room sp (visit n (.expr (.mk (.match_ x arms) s))) 1 .pattern ∧
    ByRole.Apart sp (suffixSites n xs tail) .pattern := by
  rw [suffixCons,statements] at room
  have opt := ByRole.growsOpt (sp := sp) (role := .pattern) (o := ann)
    (f := fun t => visit n (.ty t)) fun _ => ByRole.growsVisit
  have charge := matchCharge (d := n) (x := x) (s := s) mem cost
  have pair := ByRole.Cost.seq opt charge
  obtain ⟨head,rest⟩ := room.split (ByRole.Cost.seq ByRole.growsVisit pair) suffixGrowth
  obtain ⟨binder,rhs⟩ := head.split ByRole.growsVisit pair
  obtain ⟨annotation,inner⟩ := rhs.split opt charge
  exact ⟨binder.none ByRole.growsVisit,annotation.none opt,inner,rest.none suffixGrowth⟩

/-- The two intervals leave the initializer itself open. Its own
expression and pattern writes are handled by the ordered arm schedule. -/
structure MatchCut (sp : Span) (act : Bool) (d : Nat) (b : St) (xs : List SStmt)
    (tail : SExpr) (z u : St) : Prop where
  cost : ∀ n, ByRole.Cost sp (suffixSites n xs tail) 1 .pattern
  sides : ∀ {c k n ret finish out}, LocalChecks c sp k → d < checkDepth →
    ByRole.Room sp (suffixSites n xs tail) 1 .pattern →
    Suffixes d ret tail finish act out b xs →
    Carries (policy c sp) (Ready c k) b z ∧ Carries (policy c sp) (Ready c k) u finish

theorem MatchCut.before {stmt}
    (head : (if act then Check.stepStmtAt d stmt else BodyStmt.binding d stmt).run b = .ok ((),a))
    (cut : MatchCut sp act d a xs tail z u) :
    MatchCut sp act d b (stmt :: xs) tail z u where
  cost n := by
    rw [suffixCons]
    exact ByRole.Cost.seq ByRole.growsStmt (cut.cost n)
  sides := by
    intro c k n ret finish out checks limit room trace
    rw [suffixCons] at room
    obtain ⟨front,rest⟩ := room.split ByRole.growsStmt (cut.cost n)
    cases trace with
    | cons run _ more =>
      rw [head] at run
      cases run
      obtain ⟨left,right⟩ := cut.sides checks limit rest more
      exact ⟨(checks.line limit (fun _ => front.none ByRole.growsStmt) head).trans left,right⟩

theorem MatchCut.binding
    (mem : _root_.Surface.Arm.mk p e loc ∈ arms) (cost : Charged sp p)
    (start : BeforeRhs (p := pat) act d b ann (.mk (.match_ x arms) s) w z)
    (run : (Check.exprAt d (.mk (.match_ x arms) s) w).run z = .ok (v,u)) :
    MatchCut sp act (if act then d+1 else d) b
      (.let_ pat ann (.mk (.match_ x arms) s) pos :: xs) tail z u where
  cost n := by
    rw [suffixCons,statements]
    exact ByRole.Cost.seq (ByRole.Cost.seq ByRole.growsVisit
      (ByRole.Cost.seq (ByRole.growsOpt fun _ => ByRole.growsVisit)
        (matchCharge mem cost))) suffixGrowth
  sides := by
    intro c k n ret finish out checks limit room trace
    obtain ⟨_,first,_,last⟩ := matchLetRoom mem cost room
    have good : Good (localSite c sp k.mode) ann := fun _ i => child.ty fun _ => first.opt _ i
    refine ⟨checks.beforeMatch (by split at limit <;> omega) good start,?_⟩
    cases act <;> simp only [Bool.false_eq_true,↓reduceIte] at trace limit
    · cases trace with
      | cons _ hd more =>
        cases hd with
        | value read rhs _ post _ =>
          change (ann.mapM (Check.tyAt d)).run b = .ok (w,z) at start
          rw [start] at read
          cases read
          rw [run] at rhs
          cases rhs
          apply Carries.trans _ (checks.remaining limit more last)
          rw [post]
          exact LocalChecks.installed _ _
    · obtain ⟨_,_,read,probe⟩ := start
      cases trace with
      | cons _ hd more =>
        cases hd with
        | step check intro post =>
          rw [read] at check
          cases check
          cases intro with
          | action test | destruct test => rw [probe] at test; cases test
          | choice draw _ => obtain ⟨_,eq⟩ := draw; contradiction
          | value test rhs _ =>
            rw [probe] at test
            cases test
            rw [run] at rhs
            cases rhs
            apply Carries.trans _ (checks.remaining limit more last)
            rw [post]
            exact LocalChecks.installed _ _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed

