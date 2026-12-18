import Pipeline.Surface.Tr.Whole.Records.BodyStmtWant
import Pipeline.Surface.Tr.Whole.Records.BodyQuantWant

/-! F0019, #440. Destination frames needed at an initializer. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory.Slots (Address)

open BodyHistory.RecordingFrame (CommittedInterval)
open BodyQuant (wantPolicy wantFrame wantAddress wantSlot LiteralTree)

abbrev Interval (k : Address) := CommittedInterval (wantPolicy k)

/-- Leave out the initializer's own stamp and expected-type check.
Literal trees already preserve both destination tables. -/
def Outside (c : Cx) (d : Nat) (b : St) (x : SExpr)
    (w : Option Check.Ty) (y : V) (z : St) : Prop :=
  ∃ start : St, start.wantAt = ∅ ∧ start.monoWant = ∅ ∧
    ∀ owner, owner = some c.key ∨ owner = none →
      let k := wantAddress c x.sp owner
      Interval k start b ∧ Interval k z c.st ∧
      (¬ RhsLeaf x → ¬ LiteralTree (fun _ => True) x → ∀ {i v m}, d = i+2 → BodyExpr.Trace i b x w v m y z → Interval k b m)

private theorem read {c : Cx} {sp : Span} {b z : St}
    (runs : ∀ owner, owner = some c.key ∨ owner = none → Interval (wantAddress c sp owner) b z) :
    atState c sp z = atState c sp b := by
  change (wantSlot (wantAddress c sp (some c.key)) z).orElse (fun _ => wantSlot (wantAddress c sp none) z) =
    (wantSlot (wantAddress c sp (some c.key)) b).orElse (fun _ => wantSlot (wantAddress c sp none) b)
  rw [wantFrame (runs _ (.inl rfl)),wantFrame (runs _ (.inr rfl))]

theorem Outside.exclude {c : Cx} {d : Nat} {b z : St} {x : SExpr}
    {w : Option Check.Ty} {y : V} {dst : Check.Ty}
    (frames : Outside c d b x w y z) (want : c.wantAtRec c.unit x.sp = some dst)
    (run : (Check.exprAt d x w).run b = .ok (y,z))
    (source : Origin c d b x w y z dst) : False := by
  obtain ⟨start,ordinary,keyed,runs⟩ := frames
  have prior : atState c x.sp b = none := by
    rw [read (b := start) (fun o h => (runs o h).1)]
    simp [atState,Cx.wantAtRec,ordinary,keyed]
  have after : atState c x.sp z = some dst :=
    (read (z := c.st) (fun o h => (runs o h).2.1)).symm.trans want
  by_cases tree : LiteralTree (fun _ => True) x
  · have same : atState c x.sp z = atState c x.sp b :=
      read fun _ _ => .checked run (fun _ _ _ ok => tree.tables ok)
    rw [same,prior] at after
    contradiction
  rcases source with later | ⟨_,earlier | ⟨_,nonleaf,i,v,m,depth,trace,hit⟩⟩
  · exact later after
  · rw [prior] at earlier; contradiction
  · rw [read (b := b) (fun o h => (runs o h).2.2 nonleaf tree depth trace),prior] at hit
    contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
