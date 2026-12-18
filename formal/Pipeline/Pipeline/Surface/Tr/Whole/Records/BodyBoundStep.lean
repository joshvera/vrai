import Pipeline.Surface.Tr.Whole.Records.BodyBoundQueries

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

structure Step (n : Nat) : Prop where
  tyAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a, Good k a → Safe key k (Check.tyAt n a)
  namedTypeAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a, Safe key k (Check.namedTypeAt n a)
  bareAliasStepAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a, Safe key k (Check.bareAliasStepAt n a)
  typeNamedAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Safe key k (Check.typeNamedAt n a b)
  boundConstAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k a → Safe key k (Check.boundConstAt n a b)
  constTyAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Safe key k (Check.constTyAt n a b)
  exprAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k a → Safe key k (Check.exprAt n a b)
  exprInnerAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k a → Safe key k (Check.exprInnerAt n a b)
  exprBodyAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k a → Safe key k (Check.exprBodyAt n a b)
  sameTypeAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k a → Safe key k (Check.sameTypeAt n a b)
  pathExprAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Safe key k (Check.pathExprAt n a b)
  resolveCtorAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Safe key k (Check.resolveCtorAt n a b)
  structExprAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c d e f, Good k b → Good k c → Good k d → Safe key k (Check.structExprAt n a b c d e f)
  callArgsAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c d, Good k a → Safe key k (Check.callArgsAt n a b c d)
  callExprAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c d, Good k a → Good k b → Safe key k (Check.callExprAt n a b c d)
  defKey?At : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a, Safe key k (Check.defKey?At n a)
  methodExprAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c d, Good k a → Good k c → Safe key k (Check.methodExprAt n a b c d)
  binaryAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c d e, Good k b → Good k c → Safe key k (Check.binaryAt n a b c d e)
  defaultBinaryAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c d e, Good k b → Good k c → Safe key k (Check.defaultBinaryAt n a b c d e)
  typedChainAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c d e, Good k b → Good k c → Safe key k (Check.typedChainAt n a b c d e)
  binaryValuesAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c d, Safe key k (Check.binaryValuesAt n a b c d)
  pairAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k a → Good k b → Safe key k (Check.pairAt n a b)
  pairRhsAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k b → Safe key k (Check.pairRhsAt n a b)
  ifExprAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k a → Safe key k (Check.ifExprAt n a b)
  blockAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k a → Safe key k (Check.blockAt n a b)
  letPatternAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c, Safe key k (Check.letPatternAt n a b c)
  domainWantAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k a → Safe key k (Check.domainWantAt n a b)
  valueDomainAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c, Good k a → Safe key k (Check.valueDomainAt n a b c)
  bindersAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k a → Safe key k (Check.bindersAt n a b)
  namesAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k a → Safe key k (Check.namesAt n a b)
  mapOfAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c d e, Good k a → Good k b → Good k c → Safe key k (Check.mapOfAt n a b c d e)
  patternAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c, Safe key k (Check.patternAt n a b c)
  actionCallAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a, Good k a → Safe key k (Check.actionCallAt n a)
  stepBlockAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k a → Safe key k (Check.stepBlockAt n a b)
  stepStmtAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a, Good k a → Safe key k (Check.stepStmtAt n a)
  stepBranchAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k a → Safe key k (Check.stepBranchAt n a b)
  stepAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Good k a → Safe key k (Check.stepAt n a b)
  instGenericAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c, Good k b → Safe key k (Check.instGenericAt n a b c)
  instTysAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c, Safe key k (Check.instTysAt n a b c)
  matchPatAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c d e, Good (k.home a) c → Safe key k (Check.matchPatAt n a b c d e)
  declareMonoAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c, Good k c → Safe key k (Check.declareMonoAt n a b c)
  stampImplAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c d, Good (k.home a) b → Safe key k (Check.stampImplAt n a b c d)
  ensureMonoAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a, Safe key k (Check.ensureMonoAt n a)
  pureMethodAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b, Safe key k (Check.pureMethodAt n a b)
  selfCallAt : ∀ {ρ : SlotRole} {key : String} {k : FocusFor ρ} a b c d e, Good k d → Safe key k (Check.selfCallAt n a b c d e)

theorem advance_tyAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a (_a : Good k a) :
    Safe key k (Check.tyAt (n+1) a) := by
  rw [Check.tyAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_namedTypeAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a :
    Safe key k (Check.namedTypeAt (n+1) a) := by
  rw [Check.namedTypeAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_bareAliasStepAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a :
    Safe key k (Check.bareAliasStepAt (n+1) a) := by
  rw [Check.bareAliasStepAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_typeNamedAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b :
    Safe key k (Check.typeNamedAt (n+1) a b) := by
  rw [Check.typeNamedAt.eq_def]
  try dsimp -zeta only
  bound_flow

theorem advance_boundConstAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b (_a : Good k a) :
    Safe key k (Check.boundConstAt (n+1) a b) := by
  rw [Check.boundConstAt.eq_def]
  dsimp only
  apply seq
  · bound_flow
  intro value v
  split <;> apply seq
  all_goals try bound_flow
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
      rw [← payload] at e
      exact ⟨ok.record _a e,trivial⟩

theorem advance_constTyAt {n} {ρ : SlotRole} {key : String} {k : FocusFor ρ} (_ih : Step n) a b :
    Safe key k (Check.constTyAt (n+1) a b) := by
  rw [Check.constTyAt.eq_def]
  try dsimp -zeta only
  bound_flow

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
