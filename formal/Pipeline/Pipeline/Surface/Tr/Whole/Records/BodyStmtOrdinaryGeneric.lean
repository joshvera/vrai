import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryExpr

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open BodyHistory (bindRun bindResult okBind)
open BodyHistory.Slots (Mode)
open BodyLimits.Occurrence
open _root_.Surface.Check (St M)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

theorem advance_instGenericAt {n k} (_ih : Step n) a b c (_b : Good k b) :
    Safe k (Check.instGenericAt (n+1) a b c) := by
  rw [Check.instGenericAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_instTysAt {n k} (_ih : Step n) a b c :
    Safe k (Check.instTysAt (n+1) a b c) := by
  rw [Check.instTysAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_matchPatAt {n k} (_ih : Step n) a b c d e (_c : Good (k.home a) c) :
    Safe k (Check.matchPatAt (n+1) a b c d e) := by
  rw [Check.matchPatAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_declareMonoAt {n k} (_ih : Step n) a b c (_c : Good k c) :
    Safe k (Check.declareMonoAt (n+1) a b c) := by
  rw [Check.declareMonoAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_stampImplAt {n k} (_ih : Step n) a b c d (_b : Good (k.home a) b) :
    Safe k (Check.stampImplAt (n+1) a b c d) := by
  rw [Check.stampImplAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_ensureMonoAt {n k} (_ih : Step n) a :
    Safe k (Check.ensureMonoAt (n+1) a) := by
  rw [Check.ensureMonoAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_pureMethodAt {n k} (_ih : Step n) a b :
    Safe k (Check.pureMethodAt (n+1) a b) := by
  rw [Check.pureMethodAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_selfCallAt {n k} (_ih : Step n) a b c d e
    (_site : k.clear (Ident.span b)) (_d : Good k d) :
    Safe k (Check.selfCallAt (n+1) a b c d e) := by
  rw [Check.selfCallAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
