import Pipeline.Surface.Tr.Whole.Records.BodySlotCore

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence
open _root_.Surface.Check (St M)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

theorem advance_structExprAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c d e f (_b : Good k b) (_c : Good k c) (_d : Good k d)
    (_name : k.named (Path.span a)) :
    Safe k (Check.structExprAt (n+1) a b c d e f) := by
  rw [Check.structExprAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_callArgsAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c d (_a : Good k a) :
    Safe k (Check.callArgsAt (n+1) a b c d) := by
  rw [Check.callArgsAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_callExprAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c d (_a : Good k a) (_b : Good k b) :
    Safe k (Check.callExprAt (n+1) a b c d) := by
  rw [Check.callExprAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_defKey?At {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a :
    Safe k (Check.defKey?At (n+1) a) := by
  rw [Check.defKey?At.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_methodExprAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c d (_a : Good k a) (_c : Good k c)
    (_name : k.named (Ident.span b)) :
    Safe k (Check.methodExprAt (n+1) a b c d) := by
  rw [Check.methodExprAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_binaryAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c d e (_b : Good k b) (_c : Good k c) :
    Safe k (Check.binaryAt (n+1) a b c d e) := by
  rw [Check.binaryAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_defaultBinaryAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c d e (_b : Good k b) (_c : Good k c) :
    Safe k (Check.defaultBinaryAt (n+1) a b c d e) := by
  rw [Check.defaultBinaryAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_typedChainAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c d e (_b : Good k b) (_c : Good k c) :
    Safe k (Check.typedChainAt (n+1) a b c d e) := by
  rw [Check.typedChainAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_binaryValuesAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b c d :
    Safe k (Check.binaryValuesAt (n+1) a b c d) := by
  rw [Check.binaryValuesAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_pairAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) (_b : Good k b) :
    Safe k (Check.pairAt (n+1) a b) := by
  rw [Check.pairAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_pairRhsAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_b : Good k b) :
    Safe k (Check.pairRhsAt (n+1) a b) := by
  rw [Check.pairRhsAt.eq_def]
  try dsimp -zeta only
  checker_slots

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
