import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleVisit

/-! F0019, #440. A neighboring function can check ordinary lets or
propagate an error from a Result operand. The latter bypasses the
outer try expression and checks its operand at full depth. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {c : Cx} {sp : Span} {k : Focus} {d : Nat}

/-- Expression recording is inactive for this observer. Declaration
and local pattern support are still required at the watched address. -/
structure LocalChecks (c : Cx) (sp : Span) (k : Focus) : Prop where
  tables : Tables (site c sp) c.st
  off : ¬ k.live

namespace LocalChecks

theorem value {e : SExpr} (checks : LocalChecks c sp k) (depth : d ≤ checkDepth)
    (good : Good ((site c sp).home k.mode.cur) e) (hint) :
    SiteWalk c sp k (Check.exprAt d e hint) :=
  (Alias.supportedIntrinsic (k := k) checks.tables depth
    (.inr fun live => (checks.off live).elim) good).walk

theorem ty {t : _root_.Surface.TypeExpr} (checks : LocalChecks c sp k) (depth : d ≤ checkDepth)
    (good : Good ((site c sp).home k.mode.cur) t) :
    SiteWalk c sp k (Check.tyAt d t) := by
  have work := Alias.supportedBounds (k := k) (d := checkDepth+3) checks.tables (by omega)
  exact work.type (mode := k.mode) checks.tables (by omega) (by omega)
    (.source fun live => (checks.off live).elim) good

theorem valueBlock {body : _root_.Surface.Block} (checks : LocalChecks c sp k)
    (depth : d ≤ checkDepth) (good : Good ((site c sp).home k.mode.cur) body) (hint) :
    SiteWalk c sp k (Check.blockAt (d+1) body hint) := by
  obtain ⟨ss,tail,pos⟩ := body
  obtain ⟨lines,last⟩ := good.unwrapBlock
  apply Alias.valueBlock _ (checks.value depth last hint)
  intro p ann rhs loc mem
  have form := (lines _ mem).takeStmt_let_
  exact ⟨fun t h => checks.ty depth (form.1 t h),checks.value depth form.2⟩

private theorem parts (ty : Check.Ty) : SiteWalk c sp k (Check.resultParts ty) := by
  unfold Check.resultParts
  split
  · apply SiteWalk.read
    intro _ _
    split <;> exact SiteWalk.ret _
  · exact SiteWalk.ret _

theorem resultLine {s : SStmt} (checks : LocalChecks c sp k)
    (good : Good ((site c sp).home k.mode.cur) s) (failure) :
    SiteWalk c sp k (Check.resultStmt failure s) := by
  unfold Check.resultStmt
  split
  · have work := checks.value (Nat.le_refl checkDepth)
      good.takeStmt_let_.2.ofMk.takeExprKind_try_ none
    intro b v z run
    obtain ⟨_,_,expr,rest⟩ := bindRun run
    obtain ⟨_,_,read,finish⟩ := bindRun rest
    apply Carries.trans (work expr)
    apply Carries.trans (parts _ read)
    split at finish
    · split at finish
      · obtain ⟨_,_,_,h⟩ := bindRun finish
        obtain ⟨_,_,_,h⟩ := bindRun h
        obtain ⟨_,_,bad,_⟩ := bindRun h
        contradiction
      · exact atSite (rolePassive.bindName _ _ _) finish
    · obtain ⟨_,_,_,h⟩ := bindRun finish
      obtain ⟨_,_,_,h⟩ := bindRun h
      contradiction
  · rename_i p ann e loc _
    have form := good.takeStmt_let_
    apply SiteWalk.bind
    · cases ann with
      | none => exact SiteWalk.ret _
      | some t => exact (checks.ty (Nat.le_refl _) (form.1 t rfl)).bind fun _ => SiteWalk.ret _
    intro hint
    exact (checks.value (Nat.le_refl _) form.2 hint).bind fun _ => Alias.letNames _ _ _ _
  all_goals exact atSite (Walks.failure _)

theorem function {body : _root_.Surface.Block} (checks : LocalChecks c sp k)
    (good : Good ((site c sp).home k.mode.cur) body) (ret) :
    SiteWalk c sp k (Check.fnBlock body ret) := by
  have ordinary : SiteWalk c sp k (Check.block body (some ret)) :=
    checks.valueBlock (d := checkDepth-1) (by decide) good _
  unfold Check.fnBlock
  split
  · obtain ⟨ss,tail,pos⟩ := body
    unfold Check.resultBlock
    by_cases has : Check.hasTryLet ss = true
    · simp only [has,↓reduceIte]
      apply SiteWalk.bind (parts _)
      intro pair
      split
      · apply Alias.scope
        apply SiteWalk.bind _ (fun _ => checks.value (Nat.le_refl _) good.unwrapBlock.2 _)
        apply SiteWalk.loop
        intro s mem _
        exact (checks.resultLine (good.unwrapBlock.1 s mem) _).bind fun _ => SiteWalk.ret _
      · exact atSite (Walks.failure _)
    · simp only [has]
      exact ordinary
  · exact ordinary

end LocalChecks

variable {g : Graph} {m : String} {w : History g m c.st} {j : Visit} {r : BodyHistory.Block}

theorem Neighbor.ordinary (mem : j ∈ w.visits) (other : Neighbor c.unit c.key sp j)
    (hit : blockAt j = some r) (plain : (localMode j.job r.key).owner = none) :
    Good ((site c sp).home r.start.cur) r.item.body := by
  apply child.block (d := checkDepth)
  intro live
  exact (other r hit).2 plain (((Log.visitLog (w.completed j mem)).block _ hit).1.symm.trans live.1)

theorem ordinaryFunction {z : St} (support : Tables (site c sp) c.st)
    (mem : j ∈ w.visits) (other : Neighbor c.unit c.key sp j)
    (hit : blockAt j = some r) (plain : (localMode j.job r.key).owner = none)
    (fn : r.sig.action = false) (run : (checkBlock r.sig r.item).run r.start = .ok ((),z)) :
    Interval c sp r.start z := by
  have checks : LocalChecks c sp (expressionFocus c r.start) := ⟨support,expressionOff c _⟩
  unfold checkBlock at run
  simp only [fn,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨_,_,call,last⟩ := bindRun run
  cases last
  exact (checks.function (other.ordinary mem hit plain) r.sig.result call
    ⟨expressionActive c _,backedOfReady ((Sites.Ready.visit mem).block hit)⟩).2

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
