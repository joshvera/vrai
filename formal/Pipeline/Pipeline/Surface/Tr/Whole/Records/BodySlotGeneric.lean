import Pipeline.Surface.Tr.Whole.Records.BodySlotCore

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence
open _root_.Surface.Check (St M)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

theorem advance_instGenericAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c (_b : Good k b) :
    Safe k (Check.instGenericAt (n+1) a b c) := by
  rw [Check.instGenericAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_instTysAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c :
    Safe k (Check.instTysAt (n+1) a b c) := by
  rw [Check.instTysAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_matchPatAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c d e (_c : Good (k.home a) c) :
    Safe k (Check.matchPatAt (n+1) a b c d e) := by
  rw [Check.matchPatAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_declareMonoAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c (_c : Good k c) :
    Safe k (Check.declareMonoAt (n+1) a b c) := by
  rw [Check.declareMonoAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_stampImplAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c d (_b : Good (k.home a) b) :
    Safe k (Check.stampImplAt (n+1) a b c d) := by
  rw [Check.stampImplAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_ensureMonoAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a :
    Safe k (Check.ensureMonoAt (n+1) a) := by
  rw [Check.ensureMonoAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_pureMethodAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b :
    Safe k (Check.pureMethodAt (n+1) a b) := by
  rw [Check.pureMethodAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_selfCallAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c d e (_d : Good k d)
    (_name : k.named (Ident.span b)) :
    Safe k (Check.selfCallAt (n+1) a b c d e) := by
  rw [Check.selfCallAt.eq_def]
  try dsimp -zeta only
  checker_slots

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
