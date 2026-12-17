import Pipeline.Surface.Tr.Whole.Records.BodyStmtApartBinary

/-! F0019, #440. The iterative value conditional accumulates source
branches and can check a later branch first to infer a type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyLimits.Occurrence Sites
open BodyHistory (bindRun)
variable {r : Slot} {d : Nat}

private def Arms (sp : Span) (bs : Array (Expr × Block)) :=
  ∀ a ∈ bs, Clear sp (.expr a.1) ∧ Clear sp (.block a.2)

private theorem index {sp bs} (h : Arms sp bs) (i : Nat) :
    Clear sp (.expr bs[i]!.1) ∧ Clear sp (.block bs[i]!.2) := by
  rw [getElem!_def]
  cases eq : bs[i]? with
  | some a => exact h _ (Array.mem_of_getElem? eq)
  | none =>
    exact ⟨defaultClear _,⟨2,[],[(.expression,0,0)],rfl,by simp [resolution]⟩⟩

private theorem finalElse {sp x} (h : Clear sp (.expr x)) :
    Clear sp (.expr (match x.k with | .block (.mk [] t _) => t | _ => x)) := by
  split
  · rename_i eq
    exact (blockParts (clearBlock h eq)).2
  · exact h

theorem conditional {x w} (values : Values r d) (room : Clear r.sp (.expr x)) :
    Safe r (Check.ifExprAt d x w) := by
  cases d with
  | zero => rw [Check.ifExprAt.eq_def]; exact failure
  | succ d =>
    rw [Check.ifExprAt.eq_def]
    dsimp only
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    apply loopThen (fun a => Arms r.sp a.1 ∧ Clear r.sp (.expr a.2.2.1))
    · exact ⟨by simp [Arms],room⟩
    · intro i a h s out t run
      split at run
      · rename_i c b o eq
        obtain ⟨cond,yes,no⟩ := ifParts h.2 eq
        split at run
        · have more : Arms r.sp (a.1.push (c,b)) := by
            intro a mem
            rcases Array.mem_push.mp mem with old | rfl
            · exact h.1 _ old
            · exact ⟨cond,yes⟩
          split at run <;> cases run <;> exact ⟨id,more,no _ rfl⟩
        · contradiction
      · cases run; exact ⟨id,h⟩
    · intro a h
      have cond : ∀ i : Nat, Safe r (Check.exprAt d a.1[i]!.1 (some .bool)) :=
        fun i => values.prev.here _ _ (index h.1 i).1
      have branch : ∀ (i : Nat) w, Safe r (Check.blockAt d a.1[i]!.2 w) :=
        fun i _ => valueBlock values.prev (index h.1 i).2
      have last : ∀ w, Safe r (Check.exprAt d
          (match a.2.2.1.k with | .block (.mk [] t _) => t | _ => a.2.2.1) w) :=
        fun _ => values.prev.here _ _ (finalElse h.2)
      simp only [← Array.forIn_toList]
      check_apart

theorem dispatch {x : Expr} {w} (values : Values r d)
    (b : Bodies r d) (room : Clear r.sp (.expr x)) :
    Safe r (Check.exprBodyAt (d+1) x w) := by
  obtain ⟨kind,pos⟩ := x
  cases kind
  case mapOf => rw [Check.exprBodyAt.eq_def]; exact comprehension values room
  case struct => rw [Check.exprBodyAt.eq_def]; exact fields values room
  case match_ => exact plainMatch values room
  case guardedMatch => exact guarded values room
  case call => rw [Check.exprBodyAt.eq_def]; exact call values room
  case method => rw [Check.exprBodyAt.eq_def]; exact method values room
  case binary => rw [Check.exprBodyAt.eq_def]; exact binary values b room
  case if_ => rw [Check.exprBodyAt.eq_def]; exact conditional values room
  all_goals exact simple values room (fun h => False.elim h)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
