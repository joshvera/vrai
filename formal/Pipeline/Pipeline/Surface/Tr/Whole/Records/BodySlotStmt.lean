import Pipeline.Surface.Tr.Whole.Records.BodySlotCore

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence
open _root_.Surface.Check (St M)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

theorem advance_ifExprAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.ifExprAt (n+1) a b) := by
  rw [Check.ifExprAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_blockAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.blockAt (n+1) a b) := by
  rw [Check.blockAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_letPatternAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c :
    Safe k (Check.letPatternAt (n+1) a b c) := by
  rw [Check.letPatternAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_domainWantAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.domainWantAt (n+1) a b) := by
  rw [Check.domainWantAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_valueDomainAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c (_a : Good k a) :
    Safe k (Check.valueDomainAt (n+1) a b c) := by
  rw [Check.valueDomainAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_bindersAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.bindersAt (n+1) a b) := by
  rw [Check.bindersAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_namesAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.namesAt (n+1) a b) := by
  rw [Check.namesAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_mapOfAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c d e (_a : Good k a) (_b : Good k b) (_c : Good k c) :
    Safe k (Check.mapOfAt (n+1) a b c d e) := by
  rw [Check.mapOfAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_patternAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c :
    Safe k (Check.patternAt (n+1) a b c) := by
  rw [Check.patternAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_actionCallAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a (_a : Good k a) :
    Safe k (Check.actionCallAt (n+1) a) := by
  rw [Check.actionCallAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_stepBlockAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.stepBlockAt (n+1) a b) := by
  rw [Check.stepBlockAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_stepStmtAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a (_a : Good k a) :
    Safe k (Check.stepStmtAt (n+1) a) := by
  rw [Check.stepStmtAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_stepBranchAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.stepBranchAt (n+1) a b) := by
  rw [Check.stepBranchAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_stepAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.stepAt (n+1) a b) := by
  rw [Check.stepAt.eq_def]
  try dsimp -zeta only
  checker_slots

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
