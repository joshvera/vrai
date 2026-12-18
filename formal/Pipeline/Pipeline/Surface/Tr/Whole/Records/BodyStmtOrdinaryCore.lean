import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryScope

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open BodyHistory (bindRun bindResult okBind)
open BodyHistory.Slots (Mode)
open BodyLimits.Occurrence
open _root_.Surface.Check (St M)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

structure Step (n : Nat) : Prop where
  tyAt : ∀ {k} a, Good k a → Safe k (Check.tyAt n a)
  namedTypeAt : ∀ {k} a, Safe k (Check.namedTypeAt n a)
  bareAliasStepAt : ∀ {k} a, Safe k (Check.bareAliasStepAt n a)
  typeNamedAt : ∀ {k} a b, Safe k (Check.typeNamedAt n a b)
  boundConstAt : ∀ {k} a b, Good k a → Safe k (Check.boundConstAt n a b)
  constTyAt : ∀ {k} a b, Safe k (Check.constTyAt n a b)
  exprAt : ∀ {k} a b, Good k a → Safe k (Check.exprAt n a b)
  exprInnerAt : ∀ {k} a b, Good k a → Safe k (Check.exprInnerAt n a b)
  exprBodyAt : ∀ {k} a b, Good k a → Safe k (Check.exprBodyAt n a b)
  sameTypeAt : ∀ {k} a b, Good k a → Safe k (Check.sameTypeAt n a b)
  pathExprAt : ∀ {k} a b, Safe k (Check.pathExprAt n a b)
  resolveCtorAt : ∀ {k} a b, Safe k (Check.resolveCtorAt n a b)
  structExprAt : ∀ {k} a b c d e f, Good k b → Good k c → Good k d → Safe k (Check.structExprAt n a b c d e f)
  callArgsAt : ∀ {k} a b c d, Good k a → Safe k (Check.callArgsAt n a b c d)
  callExprAt : ∀ {k} a b c d, Good k a → Good k b → Safe k (Check.callExprAt n a b c d)
  defKey?At : ∀ {k} a, Safe k (Check.defKey?At n a)
  methodExprAt : ∀ {k} a b c d, Good k a → k.clear (Ident.span b) → Good k c → Safe k (Check.methodExprAt n a b c d)
  binaryAt : ∀ {k} a b c d e, Good k b → Good k c → Safe k (Check.binaryAt n a b c d e)
  defaultBinaryAt : ∀ {k} a b c d e, Good k b → Good k c → Safe k (Check.defaultBinaryAt n a b c d e)
  typedChainAt : ∀ {k} a b c d e, Good k b → Good k c → Safe k (Check.typedChainAt n a b c d e)
  binaryValuesAt : ∀ {k} a b c d, Safe k (Check.binaryValuesAt n a b c d)
  pairAt : ∀ {k} a b, Good k a → Good k b → Safe k (Check.pairAt n a b)
  pairRhsAt : ∀ {k} a b, Good k b → Safe k (Check.pairRhsAt n a b)
  ifExprAt : ∀ {k} a b, Good k a → Safe k (Check.ifExprAt n a b)
  blockAt : ∀ {k} a b, Good k a → Safe k (Check.blockAt n a b)
  letPatternAt : ∀ {k} a b c, Safe k (Check.letPatternAt n a b c)
  domainWantAt : ∀ {k} a b, Good k a → Safe k (Check.domainWantAt n a b)
  valueDomainAt : ∀ {k} a b c, Good k a → Safe k (Check.valueDomainAt n a b c)
  bindersAt : ∀ {k} a b, Good k a → Safe k (Check.bindersAt n a b)
  namesAt : ∀ {k} a b, Good k a → Safe k (Check.namesAt n a b)
  mapOfAt : ∀ {k} a b c d e, Good k a → Good k b → Good k c → Safe k (Check.mapOfAt n a b c d e)
  patternAt : ∀ {k} a b c, Safe k (Check.patternAt n a b c)
  actionCallAt : ∀ {k} a, Good k a → Safe k (Check.actionCallAt n a)
  stepBlockAt : ∀ {k} a b, Good k a → Safe k (Check.stepBlockAt n a b)
  stepStmtAt : ∀ {k} a, Good k a → Safe k (Check.stepStmtAt n a)
  stepBranchAt : ∀ {k} a b, Good k a → Safe k (Check.stepBranchAt n a b)
  stepAt : ∀ {k} a b, Good k a → Safe k (Check.stepAt n a b)
  instGenericAt : ∀ {k} a b c, Good k b → Safe k (Check.instGenericAt n a b c)
  instTysAt : ∀ {k} a b c, Safe k (Check.instTysAt n a b c)
  matchPatAt : ∀ {k} a b c d e, Good (k.home a) c → Safe k (Check.matchPatAt n a b c d e)
  declareMonoAt : ∀ {k} a b c, Good k c → Safe k (Check.declareMonoAt n a b c)
  stampImplAt : ∀ {k} a b c d, Good (k.home a) b → Safe k (Check.stampImplAt n a b c d)
  ensureMonoAt : ∀ {k} a, Safe k (Check.ensureMonoAt n a)
  pureMethodAt : ∀ {k} a b, Safe k (Check.pureMethodAt n a b)
  selfCallAt : ∀ {k} a b c d e, k.clear (Ident.span b) → Good k d → Safe k (Check.selfCallAt n a b c d e)

theorem advance_tyAt {n k} (_ih : Step n) a (_a : Good k a) :
    Safe k (Check.tyAt (n+1) a) := by
  rw [Check.tyAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_namedTypeAt {n k} (_ih : Step n) a :
    Safe k (Check.namedTypeAt (n+1) a) := by
  rw [Check.namedTypeAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_bareAliasStepAt {n k} (_ih : Step n) a :
    Safe k (Check.bareAliasStepAt (n+1) a) := by
  rw [Check.bareAliasStepAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_typeNamedAt {n k} (_ih : Step n) a b :
    Safe k (Check.typeNamedAt (n+1) a b) := by
  rw [Check.typeNamedAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

theorem advance_boundConstAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.boundConstAt (n+1) a b) := by
  rw [Check.boundConstAt.eq_def]
  dsimp only
  apply seq
  · ordinary_writes
  intro value v
  split <;> apply seq
  all_goals try ordinary_writes
  all_goals
    intro name _ s ok key t run
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    obtain ⟨⟨r,z⟩,w,write,last⟩ := bindRun run
    cases last
    generalize payload : Check.boundPayload a s.cur _ = pay at write
    cases e : Check.recordBound s pay name with
    | error => rw [e] at write; contradiction
    | ok pair =>
      obtain ⟨l,post⟩ := pair
      rw [e] at write
      cases write
      unfold Check.recordBound at e
      dsimp only at e
      repeat' first | split at e | contradiction |
        (cases e; exact ⟨by apply State.plain ok <;> rfl,trivial⟩)

theorem advance_constTyAt {n k} (_ih : Step n) a b :
    Safe k (Check.constTyAt (n+1) a b) := by
  rw [Check.constTyAt.eq_def]
  try dsimp -zeta only
  ordinary_writes

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
