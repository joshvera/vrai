import Pipeline.Surface.Tr.Whole.Records.BodyLayoutBounds
import Pipeline.Surface.Tr.Whole.Records.CheckerIndexQueries

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)

set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

/-- At each depth the checker only needs bounds on inputs that flow to
its result or to a later checker read. Source syntax needs no premise. -/
structure Step (n : Nat) : Prop where
  tyAt : ∀ {k} a, Safe k (Check.tyAt n a)
  namedTypeAt : ∀ {k} a, Safe k (Check.namedTypeAt n a)
  bareAliasStepAt : ∀ {k} a, Safe k (Check.bareAliasStepAt n a)
  typeNamedAt : ∀ {k} a b, Safe k (Check.typeNamedAt n a b)
  boundConstAt : ∀ {k} a b, Safe k (Check.boundConstAt n a b)
  constTyAt : ∀ {k} a b, Safe k (Check.constTyAt n a b)
  exprAt : ∀ {k} a b, Good k b → Safe k (Check.exprAt n a b)
  exprInnerAt : ∀ {k} a b, Good k b → Safe k (Check.exprInnerAt n a b)
  exprBodyAt : ∀ {k} a b, Good k b → Safe k (Check.exprBodyAt n a b)
  sameTypeAt : ∀ {k} a b, Good k b → Safe k (Check.sameTypeAt n a b)
  pathExprAt : ∀ {k} a b, Good k b → Safe k (Check.pathExprAt n a b)
  resolveCtorAt : ∀ {k} a b, Good k b → Safe k (Check.resolveCtorAt n a b)
  structExprAt : ∀ {k} a b c d e f, Good k e → Safe k (Check.structExprAt n a b c d e f)
  callArgsAt : ∀ {k} a b c d, Good k b → Safe k (Check.callArgsAt n a b c d)
  callExprAt : ∀ {k} a b c d, Good k c → Safe k (Check.callExprAt n a b c d)
  defKey?At : ∀ {k} a, Good k a → Safe k (Check.defKey?At n a)
  methodExprAt : ∀ {k} a b c d, Safe k (Check.methodExprAt n a b c d)
  binaryAt : ∀ {k} a b c d e, Good k d → Safe k (Check.binaryAt n a b c d e)
  defaultBinaryAt : ∀ {k} a b c d e, Good k d → Safe k (Check.defaultBinaryAt n a b c d e)
  typedChainAt : ∀ {k} a b c d e, Good k d → Safe k (Check.typedChainAt n a b c d e)
  binaryValuesAt : ∀ {k} a b c d, Good k b → Good k c → Safe k (Check.binaryValuesAt n a b c d)
  pairAt : ∀ {k} a b, Safe k (Check.pairAt n a b)
  pairRhsAt : ∀ {k} a b, Good k a → Safe k (Check.pairRhsAt n a b)
  ifExprAt : ∀ {k} a b, Good k b → Safe k (Check.ifExprAt n a b)
  blockAt : ∀ {k} a b, Good k b → Safe k (Check.blockAt n a b)
  letPatternAt : ∀ {k} a b c, Good k b → Safe k (Check.letPatternAt n a b c)
  domainWantAt : ∀ {k} a b, Good k b → Safe k (Check.domainWantAt n a b)
  valueDomainAt : ∀ {k} a b c, Good k b → Safe k (Check.valueDomainAt n a b c)
  bindersAt : ∀ {k} a b, Safe k (Check.bindersAt n a b)
  namesAt : ∀ {k} a b, Safe k (Check.namesAt n a b)
  mapOfAt : ∀ {k} a b c d e, Good k d → Safe k (Check.mapOfAt n a b c d e)
  patternAt : ∀ {k} a b c, Good k b → Good k c → Safe k (Check.patternAt n a b c)
  actionCallAt : ∀ {k} a, Safe k (Check.actionCallAt n a)
  stepBlockAt : ∀ {k} a b, Good k b → Safe k (Check.stepBlockAt n a b)
  stepStmtAt : ∀ {k} a, Safe k (Check.stepStmtAt n a)
  stepBranchAt : ∀ {k} a b, Good k b → Safe k (Check.stepBranchAt n a b)
  stepAt : ∀ {k} a b, Good k b → Safe k (Check.stepAt n a b)
  instGenericAt : ∀ {k} a b c, Safe k (Check.instGenericAt n a b c)
  instTysAt : ∀ {k} a b c, Good k b → Safe k (Check.instTysAt n a b c)
  matchPatAt : ∀ {k} a b c d e, Good k d → Good k e → Safe k (Check.matchPatAt n a b c d e)
  declareMonoAt : ∀ {s t : St} {key owner f}, State (extent s) s → Good (extent s) owner →
    s.callables.get? key = none → (Check.declareMonoAt n key owner f).run s = .ok ((),t) →
    extent s ≤ extent t ∧ State (extent t) t ∧
      ∃ a : St, State (extent a) a ∧ Pass.Progress true s a ∧
        t.callableOrder = key :: a.callableOrder ∧ a.boundExprs = t.boundExprs ∧
        a.boundNames = t.boundNames ∧ TypeTrail a t ∧ Pass.CallFrame a t
  stampImplAt : ∀ {k} a b c d, Good k c → Good k d → Safe k (Check.stampImplAt n a b c d)
  ensureMonoAt : ∀ {k} a, Good k (Check.Ty.def_ a) → Safe k (Check.ensureMonoAt n a)
  pureMethodAt : ∀ {k} a b, Good k a → Safe k (Check.pureMethodAt n a b)
  selfCallAt : ∀ {k} a b c d e, Good k a → Safe k (Check.selfCallAt n a b c d e)

/-- The checker constructs a range only after both endpoint checks.
Keep that execution, even if a later type reaches the range through a
cache, a generic substitution or a field of a recursive declaration. -/
private theorem checkedRange {n k} (ih : Step n) lo hi inclusive sp :
    Safe k (Check.tyAt (n+1) (.mk (.range lo hi inclusive) sp)) := by
  intro s small ok ty t run
  have checked := run
  rw [Check.tyAt.eq_def] at run
  dsimp only at run
  obtain ⟨l,mid,left,rest⟩ := bindRun run
  obtain ⟨h,z,right,last⟩ := bindRun rest
  cases last
  obtain ⟨le,valid,_⟩ := ih.boundConstAt _ _ small ok left
  obtain ⟨more,post,_⟩ := ih.boundConstAt _ _ le valid right
  exact ⟨more,post,Nominal.range ⟨n+1,lo,hi,inclusive,sp,s,t,checked,Pass.BoundFrame.same rfl rfl⟩⟩

theorem advance_tyAt {n k} (_ih : Step n) a :
    Safe k (Check.tyAt (n+1) a) := by
  obtain ⟨kind,sp⟩ := a
  cases kind
  case range => exact checkedRange _ih _ _ _ _
  all_goals rw [Check.tyAt.eq_def]; dsimp -zeta only; checker_index

theorem advance_namedTypeAt {n k} (_ih : Step n) a :
    Safe k (Check.namedTypeAt (n+1) a) := by
  rw [Check.namedTypeAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_bareAliasStepAt {n k} (_ih : Step n) a :
    Safe k (Check.bareAliasStepAt (n+1) a) := by
  rw [Check.bareAliasStepAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_typeNamedAt {n k} (_ih : Step n) a b :
    Safe k (Check.typeNamedAt (n+1) a b) := by
  rw [Check.typeNamedAt.eq_def]
  dsimp -zeta only
  checker_index

private theorem firstPayload {s t k b name}
    (write : Check.recordBound s b name = .ok (k,t))
    (fresh : s.boundExprs.get? k = none) : t.boundExprs.get? k = some b := by
  unfold Check.recordBound at write
  dsimp only at write
  split at write
  · contradiction
  split at write
  · rename_i old found
    split at write
    · cases write; rw [found] at fresh; contradiction
    contradiction
  cases write
  simp

theorem advance_boundConstAt {n k} (ih : Step n) a b :
    Safe k (Check.boundConstAt (n+1) a b) := by
  intro s small ok key t run
  obtain ⟨v,post,name,checked,write⟩ := BodyLayout.endpointWrite run
  have child : Safe k (Check.withBody (Check.freshBody (.const false))
      (Check.exprAt n a (some .int))) :=
    Safe.withBody Good.fresh fun _ _ => ih.exprAt _ _ (Good.some (Nominal.scalar True.intro))
  obtain ⟨le,valid,_⟩ := child small ok checked
  have frame : Pass.Progress true post t := Pass.boundWrite run checked rfl write
  have slots : occupied t = occupied post ∧ cells t = cells post ∧
      resHistory t = resHistory post ∧ callHistory t = callHistory post := by
    unfold Check.recordBound at write
    dsimp only at write
    repeat' first | split at write | contradiction | (cases write; exact ⟨rfl,rfl,rfl,rfl⟩)
  have trail : TypeTrail post t :=
    ⟨slots.1.symm ▸ KeepsSlots.refl post,slots.2.1.symm ▸ PreservesTypes.refl (cells post),
      frame.resolutions⟩
  have grew : extent post ≤ extent t :=
    ⟨(frame.tables rfl).size,fun _ prev => Pass.BoundFrame.trans prev frame.bounds,
      trail.occupied,trail.types,fun _ h => Pass.ResFrame.trans h frame.resolutions⟩
  have start := ((Pass.step (n+1)).boundConstAt a b).progress (b := true) run
  have entries : Entries t := by
    intro j payload hit
    cases old : post.boundExprs.get? j with
    | some earlier =>
      obtain ⟨later,scope⟩ := frame.bounds _ _ old
      cases Option.some.inj (hit.symm.trans later)
      rw [scope]
      have earlierWrite := valid.entries _ _ old
      unfold FirstWrite at earlierWrite ⊢
      rw [show BodyLimits.Cache.source t = BodyLimits.Cache.source post from frame.input,
        frame.flags,slots.1,slots.2.1,slots.2.2.1,slots.2.2.2,frame.constants]
      exact earlierWrite
    | none =>
      have eq : j = key := by
        by_cases ne : j = key
        · exact ne
        rw [((BodyLimits.recordBound_preserves write).2.1 j ne).1,old] at hit
        contradiction
      subst j
      cases Option.some.inj (hit.symm.trans (firstPayload write old))
      exact .first start.input start.flags run checked old rfl write
        ((BodyLimits.recordBound_preserves write).2.2 old) (ok.withEntries trivial) ok.entries
        trail.occupied trail.types frame.resolutions (by rw [start.constants]; exact .refl)
        ⟨CallTrail.ofFrame frame.toEffect.calls,by rw [(frame.tables rfl).globals]; exact .refl,
         VariantRows.later (frame.tables rfl)⟩
  have prior := newer grew valid
  refine ⟨Extent.trans le grew,?_,trivial⟩
  unfold Check.recordBound at write
  dsimp only at write
  repeat' first | split at write | contradiction |
    (cases write; cases prior; constructor <;> assumption)

theorem advance_constTyAt {n k} (_ih : Step n) a b :
    Safe k (Check.constTyAt (n+1) a b) := by
  rw [Check.constTyAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_exprAt {n k} (_ih : Step n) a b (_b : Good k b) :
    Safe k (Check.exprAt (n+1) a b) := by
  rw [Check.exprAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_exprInnerAt {n k} (_ih : Step n) a b (_b : Good k b) :
    Safe k (Check.exprInnerAt (n+1) a b) := by
  intro s small ok v z run
  obtain ⟨m,body⟩ := BodyExpr.innerRun run
  obtain ⟨le,valid,result⟩ := _ih.exprBodyAt a b _b small ok body
  have trail := TypeTrail.inner body run
  rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at run
  cases mono : m.inMono <;> cases syn : m.synthetic
  all_goals
    repeat' first
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
          pure_bind,Check.unit,mono,syn,Bool.not_false,Bool.not_true,
          Bool.true_or,Bool.false_or,Bool.and_false,Bool.and_true,
          Bool.false_eq_true,↓reduceIte] at run
      | split at run
      | contradiction
      | cases run
  all_goals refine afterTypeWrite le result trail rfl rfl rfl ?_
  all_goals try exact valid
  all_goals apply Indexed.mk
  all_goals first
    | have owner := valid.owned; simp only [Owned,mono,syn] at owner; exact owner
    | checker_index

theorem advance_exprBodyAt {n k} (_ih : Step n) a b (_b : Good k b) :
    Safe k (Check.exprBodyAt (n+1) a b) := by
  rw [Check.exprBodyAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_sameTypeAt {n k} (_ih : Step n) a b (_b : Good k b) :
    Safe k (Check.sameTypeAt (n+1) a b) := by
  rw [Check.sameTypeAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_pathExprAt {n k} (_ih : Step n) a b (_b : Good k b) :
    Safe k (Check.pathExprAt (n+1) a b) := by
  rw [Check.pathExprAt.eq_def]
  dsimp -zeta only
  checker_index

theorem advance_resolveCtorAt {n k} (_ih : Step n) a b (_b : Good k b) :
    Safe k (Check.resolveCtorAt (n+1) a b) := by
  rw [Check.resolveCtorAt.eq_def]
  dsimp -zeta only
  checker_index

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
