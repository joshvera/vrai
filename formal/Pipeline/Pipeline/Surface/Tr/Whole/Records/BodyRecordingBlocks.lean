import Pipeline.Surface.Tr.Whole.Records.BodyRecordingScope

/-! F0019, #440. Recording intervals for action, function and Result
blocks. The Result loop starts its checks at full depth. A propagating
let visits the operand, bypassing the enclosing try expression. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St M V)
open Slots (Address Focus Good localMode)

variable {policy : Policy} {r : Address} {k : Focus} {d : Nat}
  {ret : Check.Ty} {w : Option Check.Ty} {body : _root_.Surface.Block}

/-- The scope frame includes both the statements and the final step. -/
theorem Walks.stepBlockAt (ok : Passive policy) (src : Good k body)
    (stmt : ∀ s, Good k s → Walks policy k (Check.stepStmtAt d s))
    (step : ∀ e, Good k e → Walks policy k (Check.stepAt d e ret)) :
    Walks policy k (Check.stepBlockAt (d+1) body ret) := by
  cases body with
  | mk ss tail sp =>
    obtain ⟨lines,last⟩ := src.unwrapBlock
    rw [BodyStmt.stepBlockRun]
    apply Walks.scope ok
    unfold BodyStmt.steps
    apply Walks.bind
    · apply Walks.loop
      intro s mem _
      exact (stmt s (lines _ mem)).bind fun _ => Walks.pure _
    · intro _; exact step tail last

theorem Walks.blockAt (ok : Passive policy) (src : Good k body)
    (stmt : ∀ s, Good k s → Walks policy k (BodyStmt.binding d s))
    (value : ∀ e, Good k e → Walks policy k (Check.exprAt d e w)) :
    Walks policy k (Check.blockAt (d+1) body w) := by
  cases body with
  | mk ss tail sp =>
    obtain ⟨lines,last⟩ := src.unwrapBlock
    rw [BodyStmt.blockRun]
    apply Walks.scope ok
    apply Walks.bind _ (fun _ => Walks.pure _)
    unfold BodyStmt.values
    apply Walks.bind
    · apply Walks.loop
      intro s mem _
      exact (stmt s (lines _ mem)).bind fun _ => Walks.pure _
    · intro _; exact value tail last

private theorem parts (ty : Check.Ty) : Walks policy k (Check.resultParts ty) := by
  unfold Check.resultParts
  split
  · apply Walks.read
    intro _ _
    split <;> exact Walks.pure _
  · exact Walks.pure _

theorem Walks.bindName (ok : Passive policy) (name ty plain) :
    Walks policy k (Check.bind name ty plain) := by
  unfold Check.bind
  exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
    (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)

/-- The propagating branch has a read-only Result test. The identifier
binding changes the scope but leaves all recording tables intact. -/
theorem Walks.propagate {x : Ident} {path pat inner pos loc failure} (ok : Passive policy)
    (operand : Walks policy k (Check.expr inner none)) :
    Walks policy k (Check.resultStmt failure
      (.let_ (.mk (.path ⟨[x],path⟩) pat) none (.mk (.try_ inner) pos) loc)) := by
  unfold Check.resultStmt
  intro b v z run
  obtain ⟨val,a,expr,rest⟩ := bindRun run
  obtain ⟨pair,c,read,finish⟩ := bindRun rest
  apply Carries.trans (operand expr)
  apply Carries.trans (parts _ read)
  split at finish
  · split at finish
    · obtain ⟨_,_,_,h⟩ := bindRun finish
      obtain ⟨_,_,_,h⟩ := bindRun h
      obtain ⟨_,_,bad,_⟩ := bindRun h
      contradiction
    · exact Walks.bindName ok _ _ _ finish
  · obtain ⟨_,_,_,h⟩ := bindRun finish
    obtain ⟨_,_,_,h⟩ := bindRun h
    contradiction

theorem Walks.resultStmt {s : SStmt} {failure} (ok : Passive policy) (src : Good k s)
    (plain : Walks policy k (BodyStmt.binding checkDepth s))
    (operand : ∀ e, Good k e → Walks policy k (Check.expr e none)) :
    Walks policy k (Check.resultStmt failure s) := by
  unfold Check.resultStmt
  split
  · rename_i x path pat inner pos loc
    exact Walks.propagate (path := path) (pat := pat) (loc := loc) ok
      (operand inner src.takeStmt_let_.2.ofMk.takeExprKind_try_)
  · exact plain
  all_goals exact Walks.failure _

/-- A Result return alone does not enable the full-depth loop. Without
a propagating let the ordinary block checker still consumes one step. -/
theorem Walks.fnBlock (ok : Passive policy) (src : Good k body)
    (ordinary : Walks policy k (Check.block body (some ret)))
    (binding : ∀ s, Good k s → Walks policy k (BodyStmt.binding checkDepth s))
    (operand : ∀ e, Good k e → Walks policy k (Check.expr e none))
    (value : ∀ e, Good k e → Walks policy k (Check.expr e (some ret))) :
    Walks policy k (Check.fnBlock body ret) := by
  unfold Check.fnBlock
  split
  · cases body with
    | mk ss tail sp =>
      obtain ⟨lines,last⟩ := src.unwrapBlock
      unfold Check.resultBlock
      by_cases has : Check.hasTryLet ss = true
      · simp only [has,↓reduceIte]
        apply Walks.bind (parts _)
        intro pair
        split
        · apply Walks.scope ok
          apply Walks.bind
          · apply Walks.loop
            intro s mem _
            have good := lines s mem
            apply Walks.bind (Walks.resultStmt ok good (binding s good) operand)
            intro _; exact Walks.pure _
          · intro _; exact value tail last
        · exact Walks.failure _
      · simp only [has]
        exact ordinary
  · exact ordinary

/-- The callbacks see the job's actual recording mode, with its key.
Ordinary blocks and actions consume one step before calling a child.
Only the Result loop can start at full depth. -/
theorem Blocks.ofStatements (ok : Passive policy)
    (stmt : ∀ j key s, let k : Focus := ⟨r,localMode j key⟩
      Good k s → Walks policy k (Check.stepStmtAt (checkDepth-1) s))
    (step : ∀ j key e ty, let k : Focus := ⟨r,localMode j key⟩
      Good k e → Walks policy k (Check.stepAt (checkDepth-1) e ty))
    (binding : ∀ j key d, d = checkDepth-1 ∨ d = checkDepth → ∀ s,
      let k : Focus := ⟨r,localMode j key⟩
      Good k s → Walks policy k (BodyStmt.binding d s))
    (expr : ∀ j key d, d = checkDepth-1 ∨ d = checkDepth → ∀ e w,
      let k : Focus := ⟨r,localMode j key⟩
      Good k e → Walks policy k (Check.exprAt d e w)) :
    Blocks policy r := by
  intro j q z active src run
  suffices Walks policy ⟨r,localMode j q.key⟩ (checkBlock q.sig q.item) from this run active
  unfold checkBlock
  split
  · exact Walks.stepBlockAt (d := checkDepth-1) ok src (stmt j q.key)
      (fun e => step j q.key e _)
  · apply Walks.bind
    · apply Walks.fnBlock ok src
      · exact Walks.blockAt (d := checkDepth-1) ok src (binding j q.key _ (.inl rfl))
          (fun e => expr j q.key _ (.inl rfl) e _)
      · exact binding j q.key _ (.inr rfl)
      · exact fun e => expr j q.key _ (.inr rfl) e _
      · exact fun e => expr j q.key _ (.inr rfl) e _
    · intro _; exact Walks.pure _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
