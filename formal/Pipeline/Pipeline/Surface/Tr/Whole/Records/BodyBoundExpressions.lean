import Pipeline.Surface.Tr.Whole.Records.BodyBoundStep

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem advance_exprAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe key k (Check.exprAt (n+1) a b) := by
  rw [Check.exprAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_exprInnerAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe key k (Check.exprInnerAt (n+1) a b) := by
  rw [Check.exprInnerAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_exprBodyAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe key k (Check.exprBodyAt (n+1) a b) := by
  rw [Check.exprBodyAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_sameTypeAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe key k (Check.sameTypeAt (n+1) a b) := by
  rw [Check.sameTypeAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_pathExprAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b :
    Safe key k (Check.pathExprAt (n+1) a b) := by
  rw [Check.pathExprAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_resolveCtorAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b :
    Safe key k (Check.resolveCtorAt (n+1) a b) := by
  rw [Check.resolveCtorAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_structExprAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b c d e f (_b : Good k b) (_c : Good k c) (_d : Good k d) :
    Safe key k (Check.structExprAt (n+1) a b c d e f) := by
  rw [Check.structExprAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_callArgsAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b c d (_a : Good k a) :
    Safe key k (Check.callArgsAt (n+1) a b c d) := by
  rw [Check.callArgsAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_callExprAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b c d (_a : Good k a) (_b : Good k b) :
    Safe key k (Check.callExprAt (n+1) a b c d) := by
  rw [Check.callExprAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_defKey?At {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a :
    Safe key k (Check.defKey?At (n+1) a) := by
  rw [Check.defKey?At.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_methodExprAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b c d (_a : Good k a) (_c : Good k c) :
    Safe key k (Check.methodExprAt (n+1) a b c d) := by
  rw [Check.methodExprAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_binaryAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b c d e (_b : Good k b) (_c : Good k c) :
    Safe key k (Check.binaryAt (n+1) a b c d e) := by
  rw [Check.binaryAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_defaultBinaryAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b c d e (_b : Good k b) (_c : Good k c) :
    Safe key k (Check.defaultBinaryAt (n+1) a b c d e) := by
  rw [Check.defaultBinaryAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_typedChainAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b c d e (_b : Good k b) (_c : Good k c) :
    Safe key k (Check.typedChainAt (n+1) a b c d e) := by
  rw [Check.typedChainAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_binaryValuesAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b c d :
    Safe key k (Check.binaryValuesAt (n+1) a b c d) := by
  rw [Check.binaryValuesAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_pairAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) (_b : Good k b) :
    Safe key k (Check.pairAt (n+1) a b) := by
  rw [Check.pairAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_pairRhsAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b (_b : Good k b) :
    Safe key k (Check.pairRhsAt (n+1) a b) := by
  rw [Check.pairRhsAt.eq_def]
  try dsimp -zeta only
  bound_flow

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
