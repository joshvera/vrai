import Pipeline.Surface.Tr.Whole.Records.BodySlotExpected

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence
open _root_.Surface.Check (St M)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

structure Step (n : Nat) : Prop where
  tyAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a, Good k a → Safe k (Check.tyAt n a)
  namedTypeAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a, Safe k (Check.namedTypeAt n a)
  bareAliasStepAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a, Safe k (Check.bareAliasStepAt n a)
  typeNamedAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Safe k (Check.typeNamedAt n a b)
  boundConstAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k a → Safe k (Check.boundConstAt n a b)
  constTyAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Safe k (Check.constTyAt n a b)
  exprAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k a → Safe k (Check.exprAt n a b)
  exprInnerAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k a → Safe k (Check.exprInnerAt n a b)
  exprBodyAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k a → Safe k (Check.exprBodyAt n a b)
  sameTypeAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k a → Safe k (Check.sameTypeAt n a b)
  pathExprAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, k.named (Path.span a) → Safe k (Check.pathExprAt n a b)
  resolveCtorAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Safe k (Check.resolveCtorAt n a b)
  structExprAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c d e f, Good k b → Good k c → Good k d → k.named (Path.span a) → Safe k (Check.structExprAt n a b c d e f)
  callArgsAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c d, Good k a → Safe k (Check.callArgsAt n a b c d)
  callExprAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c d, Good k a → Good k b → Safe k (Check.callExprAt n a b c d)
  defKey?At : ∀ {ρ : SlotRole} {k : FocusFor ρ} a, Safe k (Check.defKey?At n a)
  methodExprAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c d, Good k a → Good k c → k.named (Ident.span b) → Safe k (Check.methodExprAt n a b c d)
  binaryAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c d e, Good k b → Good k c → Safe k (Check.binaryAt n a b c d e)
  defaultBinaryAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c d e, Good k b → Good k c → Safe k (Check.defaultBinaryAt n a b c d e)
  typedChainAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c d e, Good k b → Good k c → Safe k (Check.typedChainAt n a b c d e)
  binaryValuesAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c d, Safe k (Check.binaryValuesAt n a b c d)
  pairAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k a → Good k b → Safe k (Check.pairAt n a b)
  pairRhsAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k b → Safe k (Check.pairRhsAt n a b)
  ifExprAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k a → Safe k (Check.ifExprAt n a b)
  blockAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k a → Safe k (Check.blockAt n a b)
  letPatternAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c, Safe k (Check.letPatternAt n a b c)
  domainWantAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k a → Safe k (Check.domainWantAt n a b)
  valueDomainAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c, Good k a → Safe k (Check.valueDomainAt n a b c)
  bindersAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k a → Safe k (Check.bindersAt n a b)
  namesAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k a → Safe k (Check.namesAt n a b)
  mapOfAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c d e, Good k a → Good k b → Good k c → Safe k (Check.mapOfAt n a b c d e)
  patternAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c, Safe k (Check.patternAt n a b c)
  actionCallAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a, Good k a → Safe k (Check.actionCallAt n a)
  stepBlockAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k a → Safe k (Check.stepBlockAt n a b)
  stepStmtAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a, Good k a → Safe k (Check.stepStmtAt n a)
  stepBranchAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k a → Safe k (Check.stepBranchAt n a b)
  stepAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Good k a → Safe k (Check.stepAt n a b)
  instGenericAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c, Good k b → Safe k (Check.instGenericAt n a b c)
  instTysAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c, Safe k (Check.instTysAt n a b c)
  matchPatAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c d e, Good (k.home a) c → Safe k (Check.matchPatAt n a b c d e)
  declareMonoAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c, Good k c → Safe k (Check.declareMonoAt n a b c)
  stampImplAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c d, Good (k.home a) b → Safe k (Check.stampImplAt n a b c d)
  ensureMonoAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a, Safe k (Check.ensureMonoAt n a)
  pureMethodAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b, Safe k (Check.pureMethodAt n a b)
  selfCallAt : ∀ {ρ : SlotRole} {k : FocusFor ρ} a b c d e, Good k d → k.named (Ident.span b) → Safe k (Check.selfCallAt n a b c d e)

theorem advance_tyAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a (_a : Good k a) :
    Safe k (Check.tyAt (n+1) a) := by
  rw [Check.tyAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_namedTypeAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a :
    Safe k (Check.namedTypeAt (n+1) a) := by
  rw [Check.namedTypeAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_bareAliasStepAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a :
    Safe k (Check.bareAliasStepAt (n+1) a) := by
  rw [Check.bareAliasStepAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_typeNamedAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b :
    Safe k (Check.typeNamedAt (n+1) a b) := by
  rw [Check.typeNamedAt.eq_def]
  try dsimp -zeta only
  checker_slots

theorem advance_boundConstAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.boundConstAt (n+1) a b) := by
  rw [Check.boundConstAt.eq_def]
  dsimp only
  apply seq
  · checker_slots
  intro value v
  split <;> apply seq
  all_goals try checker_slots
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


theorem advance_constTyAt {n} {ρ : SlotRole} {k : FocusFor ρ} (_ih : Step n) a b :
    Safe k (Check.constTyAt (n+1) a b) := by
  rw [Check.constTyAt.eq_def]
  try dsimp -zeta only
  checker_slots

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
