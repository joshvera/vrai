import Pipeline.Surface.Tr.Whole.Records.BodyLayoutBounds
import Pipeline.Surface.Tr.Whole.Records.CheckerAliases
/-! Strong induction on checker depth. Each step uses the same smaller
depth for all mutually recursive calls. Stamping a method consumes
another level before checking its parameter and result types. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

structure Step (n : Nat) : Prop where
  tyAt : ∀ a, Safe (Check.tyAt n a)
  namedTypeAt : ∀ a, Safe (Check.namedTypeAt n a)
  bareAliasStepAt : ∀ a, Safe (Check.bareAliasStepAt n a)
  typeNamedAt : ∀ a b, Safe (Check.typeNamedAt n a b)
  boundConstAt : ∀ a b, Safe (Check.boundConstAt n a b)
  constTyAt : ∀ a b, Safe (Check.constTyAt n a b)
  exprAt : ∀ a b, Safe (Check.exprAt n a b)
  exprInnerAt : ∀ a b, Safe (Check.exprInnerAt n a b)
  exprBodyAt : ∀ a b, Safe (Check.exprBodyAt n a b)
  sameTypeAt : ∀ a b, Safe (Check.sameTypeAt n a b)
  pathExprAt : ∀ a b, Safe (Check.pathExprAt n a b)
  resolveCtorAt : ∀ a b, Safe (Check.resolveCtorAt n a b)
  structExprAt : ∀ a b c d e f, Safe (Check.structExprAt n a b c d e f)
  callArgsAt : ∀ a b c d, Safe (Check.callArgsAt n a b c d)
  callExprAt : ∀ a b c d, Safe (Check.callExprAt n a b c d)
  defKey?At : ∀ a, Safe (Check.defKey?At n a)
  methodExprAt : ∀ a b c d, Safe (Check.methodExprAt n a b c d)
  binaryAt : ∀ a b c d e, Safe (Check.binaryAt n a b c d e)
  defaultBinaryAt : ∀ a b c d e, Safe (Check.defaultBinaryAt n a b c d e)
  typedChainAt : ∀ a b c d e, Safe (Check.typedChainAt n a b c d e)
  binaryValuesAt : ∀ a b c d, Safe (Check.binaryValuesAt n a b c d)
  pairAt : ∀ a b, Safe (Check.pairAt n a b)
  pairRhsAt : ∀ a b, Safe (Check.pairRhsAt n a b)
  ifExprAt : ∀ a b, Safe (Check.ifExprAt n a b)
  blockAt : ∀ a b, Safe (Check.blockAt n a b)
  letPatternAt : ∀ a b c, Safe (Check.letPatternAt n a b c)
  domainWantAt : ∀ a b, Safe (Check.domainWantAt n a b)
  valueDomainAt : ∀ a b c, Safe (Check.valueDomainAt n a b c)
  bindersAt : ∀ a b, Safe (Check.bindersAt n a b)
  namesAt : ∀ a b, Safe (Check.namesAt n a b)
  mapOfAt : ∀ a b c d e, Safe (Check.mapOfAt n a b c d e)
  patternAt : ∀ a b c, Safe (Check.patternAt n a b c)
  actionCallAt : ∀ a, Safe (Check.actionCallAt n a)
  stepBlockAt : ∀ a b, Safe (Check.stepBlockAt n a b)
  stepStmtAt : ∀ a, Safe (Check.stepStmtAt n a)
  stepBranchAt : ∀ a b, Safe (Check.stepBranchAt n a b)
  stepAt : ∀ a b, Safe (Check.stepAt n a b)
  instGenericAt : ∀ a b c, Safe (Check.instGenericAt n a b c)
  instTysAt : ∀ a b c, Safe (Check.instTysAt n a b c)
  matchPatAt : ∀ a b c d e, Safe (Check.matchPatAt n a b c d e)
  stampImplAt : ∀ u i o sub b r, (Located r → HasImpl r.units u i) → From b r (Check.stampImplAt n u i o sub)
  ensureMonoAt : ∀ a, Safe (Check.ensureMonoAt n a)
  pureMethodAt : ∀ a b, Safe (Check.pureMethodAt n a b)
  selfCallAt : ∀ a b c d e, Safe (Check.selfCallAt n a b c d e)

theorem boundWrite {b : Bool} {s k z p name n e dec start v}
    (run : (Check.boundConstAt (n+1) e dec).run start = .ok (k,z))
    (checked : (Check.withBody (Check.freshBody (.const false))
      (Check.exprAt n e (some .int))).run start = .ok (v,s))
    (payload : Check.boundPayload e s.cur dec = p)
    (write : Check.recordBound s p name = .ok (k,z)) :
    Progress b s z := by
  have h := write
  unfold Check.recordBound at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · split at h <;> first | contradiction | (cases h; exact .refl _)
  · rename_i absent
    cases h
    refine ⟨.same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl,rfl,
      .same rfl rfl,id,(fun _ => .same rfl rfl rfl rfl rfl rfl rfl),?_,.same rfl rfl rfl,
      rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl,?_⟩
    · intro j v old
      have ne : (Check.boundId s p).key ≠ j := by rintro rfl; rw [absent] at old; contradiction
      simp only [Std.HashMap.get?_insert,beq_iff_eq,ite_eq_right ne,old,and_self]
    intro _ j row miss hit
    simp only [Std.HashMap.get?_insert,beq_iff_eq,miss] at hit
    split at hit
    · rename_i same
      subst j
      cases hit
      exact ⟨n,e,dec,start,v,s,name,_,run,checked,absent,payload,write,
        by simp,rfl,List.suffix_refl _,.same rfl rfl rfl,fun {_ _} h => h⟩
    contradiction

theorem advance_boundConstAt {n} (ih : Step n) e dec :
    Safe (Check.boundConstAt (n+1) e dec) := by
  intro b r s pre key t run
  obtain ⟨v,post,name,checked,write⟩ := BodyLayout.endpointWrite run
  have check : Safe (Check.withBody (Check.freshBody (.const false))
      (Check.exprAt n e (some .int))) := fun _ _ => Safe.withBody (ih.exprAt _ _ _ _)
  exact (check b r pre checked).trans (boundWrite run checked rfl write)

/-- Result allocation appends one nominal type. Its origin occupies the
new index, so every previously installed constructor row survives. -/
theorem Safe.resultTy a b : Safe (Check.resultTy a b) := by
  intro lock r s pre v t run
  unfold Check.resultTy at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run; exact pre
  obtain ⟨_,_,left,run⟩ := bindRun run
  obtain ⟨_,z,right,run⟩ := bindRun run
  have kept := (pre.trans ((Safe.showTy a).progress left)).trans ((Safe.showTy b).progress right)
  cases run
  apply kept.trans
  refine ⟨.same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl,rfl,.same rfl rfl,
    fun h => h,(fun _ => ⟨rfl,rfl,rfl,rfl,?_,?_,?_,fun _ _ h => h⟩),.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl,fun _ => .same rfl⟩
  · simp
  · intro i lt
    exact (Array.getElem?_push_lt lt).trans (Array.getElem?_eq_getElem lt).symm
  · intro i lt
    exact (Std.HashMap.get?_insert).trans (ite_eq_right (by simpa using (Nat.ne_of_lt lt).symm))

theorem Safe.discard {α : Type} {f : M α} {b r} (h : From b r f) :
    From b r (discard f) := by
  exact seq h (fun _ => ret)

theorem advance_tyAt {n} (_ih : Step n) a : Safe (Check.tyAt (n+1) a) := by
  rw [Check.tyAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_namedTypeAt {n} (_ih : Step n) a : Safe (Check.namedTypeAt (n+1) a) := by
  rw [Check.namedTypeAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_bareAliasStepAt {n} (_ih : Step n) a : Safe (Check.bareAliasStepAt (n+1) a) := by
  rw [Check.bareAliasStepAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_typeNamedAt {n} (ih : Step n) a b : Safe (Check.typeNamedAt (n+1) a b) := by
  intro on r s pre v t run
  exact pre.trans (aliasRun ih.bareAliasStepAt ih.tyAt run).1.weaken

theorem advance_constTyAt {n} (_ih : Step n) a b : Safe (Check.constTyAt (n+1) a b) := by
  rw [Check.constTyAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_exprAt {n} (_ih : Step n) a b : Safe (Check.exprAt (n+1) a b) := by
  rw [Check.exprAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_exprInnerAt {n} (_ih : Step n) a b : Safe (Check.exprInnerAt (n+1) a b) := by
  rw [Check.exprInnerAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_exprBodyAt {n} (_ih : Step n) a b : Safe (Check.exprBodyAt (n+1) a b) := by
  rw [Check.exprBodyAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_sameTypeAt {n} (_ih : Step n) a b : Safe (Check.sameTypeAt (n+1) a b) := by
  rw [Check.sameTypeAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_pathExprAt {n} (_ih : Step n) a b : Safe (Check.pathExprAt (n+1) a b) := by
  rw [Check.pathExprAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_resolveCtorAt {n} (_ih : Step n) a b : Safe (Check.resolveCtorAt (n+1) a b) := by
  rw [Check.resolveCtorAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_structExprAt {n} (_ih : Step n) a b c d e f : Safe (Check.structExprAt (n+1) a b c d e f) := by
  rw [Check.structExprAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_callArgsAt {n} (_ih : Step n) a b c d : Safe (Check.callArgsAt (n+1) a b c d) := by
  rw [Check.callArgsAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_callExprAt {n} (_ih : Step n) a b c d : Safe (Check.callExprAt (n+1) a b c d) := by
  rw [Check.callExprAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_defKey?At {n} (_ih : Step n) a : Safe (Check.defKey?At (n+1) a) := by
  rw [Check.defKey?At.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_methodExprAt {n} (_ih : Step n) a b c d : Safe (Check.methodExprAt (n+1) a b c d) := by
  rw [Check.methodExprAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_binaryAt {n} (_ih : Step n) a b c d e : Safe (Check.binaryAt (n+1) a b c d e) := by
  rw [Check.binaryAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_defaultBinaryAt {n} (_ih : Step n) a b c d e : Safe (Check.defaultBinaryAt (n+1) a b c d e) := by
  rw [Check.defaultBinaryAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_typedChainAt {n} (_ih : Step n) a b c d e : Safe (Check.typedChainAt (n+1) a b c d e) := by
  rw [Check.typedChainAt.eq_def]
  dsimp -zeta only
  checker_effect

theorem advance_binaryValuesAt {n} (_ih : Step n) a b c d : Safe (Check.binaryValuesAt (n+1) a b c d) := by
  rw [Check.binaryValuesAt.eq_def]
  dsimp -zeta only
  checker_effect

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
