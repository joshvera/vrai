import Pipeline.Surface.Tr.Whole.Records.CheckerExprCore
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem advance_pairAt {n} (_ih : Step n) a b : Safe (Check.pairAt (n+1) a b) := by
  rw [Check.pairAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_pairRhsAt {n} (_ih : Step n) a b : Safe (Check.pairRhsAt (n+1) a b) := by
  rw [Check.pairRhsAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_ifExprAt {n} (_ih : Step n) a b : Safe (Check.ifExprAt (n+1) a b) := by
  rw [Check.ifExprAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_blockAt {n} (_ih : Step n) a b : Safe (Check.blockAt (n+1) a b) := by
  rw [Check.blockAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_letPatternAt {n} (_ih : Step n) a b c : Safe (Check.letPatternAt (n+1) a b c) := by
  rw [Check.letPatternAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_domainWantAt {n} (_ih : Step n) a b : Safe (Check.domainWantAt (n+1) a b) := by
  rw [Check.domainWantAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_valueDomainAt {n} (_ih : Step n) a b c : Safe (Check.valueDomainAt (n+1) a b c) := by
  rw [Check.valueDomainAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_bindersAt {n} (_ih : Step n) a b : Safe (Check.bindersAt (n+1) a b) := by
  rw [Check.bindersAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_namesAt {n} (_ih : Step n) a b : Safe (Check.namesAt (n+1) a b) := by
  rw [Check.namesAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_mapOfAt {n} (_ih : Step n) a b c d e : Safe (Check.mapOfAt (n+1) a b c d e) := by
  rw [Check.mapOfAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_patternAt {n} (_ih : Step n) a b c : Safe (Check.patternAt (n+1) a b c) := by
  rw [Check.patternAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_actionCallAt {n} (_ih : Step n) a : Safe (Check.actionCallAt (n+1) a) := by
  rw [Check.actionCallAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_stepBlockAt {n} (_ih : Step n) a b : Safe (Check.stepBlockAt (n+1) a b) := by
  rw [Check.stepBlockAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_stepStmtAt {n} (_ih : Step n) a : Safe (Check.stepStmtAt (n+1) a) := by
  rw [Check.stepStmtAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_stepBranchAt {n} (_ih : Step n) a b : Safe (Check.stepBranchAt (n+1) a b) := by
  rw [Check.stepBranchAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_stepAt {n} (_ih : Step n) a b : Safe (Check.stepAt (n+1) a b) := by
  rw [Check.stepAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem advance_instGenericAt {n} (_ih : Step n) a b c : Safe (Check.instGenericAt (n+1) a b c) := by
  rw [Check.instGenericAt.eq_def]
  dsimp -zeta only
  checker_effect

/-- Reserve the next id, elaborate the fields (which may allocate
further instances), then fill the reserved slot. Both writes are
outside the old array, and all old generic origins survive. -/
private theorem allocate {α : Type} {lock r} {key : String} {tys : List Check.Ty}
    {name unit initial} {f : M α} (kind : α → Check.DefKind) (safe : Safe f) :
    From lock r (do
      let reserve : M Nat := do
        let id := (← get).types.size
        modify fun s => {s with
          types := s.types.push ⟨name,initial⟩
          typeUnits := s.typeUnits.push unit
          monoTypes := ((key,tys),.def_ id) :: s.monoTypes
          monoOrigin := s.monoOrigin.insert id (key,tys) }
        pure id
      let id ← reserve
      let fields ← f
      modify fun s => {s with types := s.types.modify id fun d => {d with kind := kind fields}}
      return Check.Ty.def_ id) := by
  intro s pre v t ok
  obtain ⟨id,m,first,rest⟩ := bindRun ok
  obtain ⟨fields,z,body,last⟩ := bindRun rest
  cases first
  cases last
  have h : Progress true _ _ := safe.progress body
  have keep := h.tables rfl
  apply pre.trans
  refine Progress.weaken ⟨⟨h.input,h.cur,h.record,h.names,h.order,h.outside,?_⟩,h.clear,h.located,fun _ =>
    ⟨keep.units,keep.names,keep.generic,keep.globals,?_,?_,?_,keep.cache⟩⟩
  · intro nd
    refine (Growth.unchanged (s := s) (t := _) ?_ ?_ ?_).trans ((h.growth nd).trans
      (Growth.unchanged rfl rfl rfl)) <;> rfl
  · simpa only [Array.size_modify] using Nat.le_trans (Nat.le_succ s.types.size)
      (by simpa only [Array.size_push] using keep.size : s.types.size+1 ≤ z.types.size)
  · intro j lt
    rw [Array.getElem?_modify,ite_eq_right (Nat.ne_of_lt lt).symm,keep.rows j
      (by simp only [Array.size_push]; omega)]
    exact (Array.getElem?_push_lt lt).trans (Array.getElem?_eq_getElem lt).symm
  · intro j lt
    rw [keep.origin j (by simp only [Array.size_push]; omega)]
    exact (Std.HashMap.get?_insert).trans (ite_eq_right (by simpa using (Nat.ne_of_lt lt).symm))

private theorem advance_instTysAt {n} (_ih : Step n) a b c : Safe (Check.instTysAt (n+1) a b c) := by
  rw [Check.instTysAt.eq_def]
  dsimp only
  intro lock r
  apply read
  intro s pre
  split
  · apply ret
  apply seq
  · checker_effect
  intro shown
  apply read
  intro u stage
  split
  · apply allocate Check.DefKind.struct
    checker_effect
  apply read
  intro w previous
  split
  · split
    · checker_effect
    · apply allocate Check.DefKind.variant
      checker_effect
    · checker_effect
  · checker_effect

private theorem advance_matchPatAt {n} (_ih : Step n) a b c d e : Safe (Check.matchPatAt (n+1) a b c d e) := by
  rw [Check.matchPatAt.eq_def]
  dsimp -zeta only
  checker_effect

private theorem forMembers {b r} {α β : Type} {xs : List α} {init : β}
    {f : α → β → M (ForInStep β)}
    (h : ∀ a ∈ xs, ∀ c, From b r (f a c)) : From b r (forIn xs init f) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact ret
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (h x (.head _) init)
    intro n; cases n
    · exact ret
    · exact ih (fun a ha => h a (.tail _ ha))

private theorem advance_ensureMonoAt {n} (_ih : Step n) a : Safe (Check.ensureMonoAt (n+1) a) := by
  rw [Check.ensureMonoAt.eq_def]
  dsimp only
  intro b r
  apply read
  intro s pre
  split
  · exact ret
  apply seq
  · checker_effect
  intro _
  apply read
  intro _ _
  split
  · apply read
    intro t before
    split
    · rename_i impls find
      apply seq
      · apply forMembers
        rintro ⟨u,imp⟩ mem acc
        have valid : Located r → u < r.units.size := by
          intro h
          rw [← show t.units = r.units from congrArg BodyLimits.Cache.Source.units before.input]
          exact (before.located h).1 _ _ find _ _ mem
        checker_effect
      · checker_effect
    · checker_effect
  · checker_effect

private theorem advance_pureMethodAt {n} (_ih : Step n) a b : Safe (Check.pureMethodAt (n+1) a b) := by
  rw [Check.pureMethodAt.eq_def]
  dsimp only
  intro b r
  apply seq (Safe.showTy _ _ _)
  intro _
  apply read
  intro _ _
  split
  · exact ret
  apply read
  intro t before
  apply seq
  · apply forMembers
    rintro ⟨u,imp⟩ mem acc
    have valid : Located r → u < r.units.size := by
      intro h
      rw [← show t.units = r.units from congrArg BodyLimits.Cache.Source.units before.input]
      exact (before.located h).2.1 _ _ mem
    dsimp only
    checker_effect
  · checker_effect

private theorem advance_selfCallAt {n} (_ih : Step n) a b c d e : Safe (Check.selfCallAt (n+1) a b c d e) := by
  rw [Check.selfCallAt.eq_def]
  dsimp -zeta only
  checker_effect
private theorem zero : Step 0 := by
  constructor
  · intros; rw [Check.tyAt.eq_1]; checker_effect
  · intros; rw [Check.namedTypeAt.eq_1]; checker_effect
  · intros; rw [Check.bareAliasStepAt.eq_1]; checker_effect
  · intros; rw [Check.typeNamedAt.eq_1]; checker_effect
  · intros; rw [Check.boundConstAt.eq_1]; checker_effect
  · intros; rw [Check.constTyAt.eq_1]; checker_effect
  · intros; rw [Check.exprAt.eq_1]; checker_effect
  · intros; rw [Check.exprInnerAt.eq_1]; checker_effect
  · intros; rw [Check.exprBodyAt.eq_1]; checker_effect
  · intros; rw [Check.sameTypeAt.eq_1]; checker_effect
  · intros; rw [Check.pathExprAt.eq_1]; checker_effect
  · intros; rw [Check.resolveCtorAt.eq_1]; checker_effect
  · intros; rw [Check.structExprAt.eq_1]; checker_effect
  · intros; rw [Check.callArgsAt.eq_1]; checker_effect
  · intros; rw [Check.callExprAt.eq_1]; checker_effect
  · intros; rw [Check.defKey?At.eq_1]; checker_effect
  · intros; rw [Check.methodExprAt.eq_1]; checker_effect
  · intros; rw [Check.binaryAt.eq_1]; checker_effect
  · intros; rw [Check.defaultBinaryAt.eq_1]; checker_effect
  · intros; rw [Check.typedChainAt.eq_1]; checker_effect
  · intros; rw [Check.binaryValuesAt.eq_1]; checker_effect
  · intros; rw [Check.pairAt.eq_1]; checker_effect
  · intros; rw [Check.pairRhsAt.eq_1]; checker_effect
  · intros; rw [Check.ifExprAt.eq_1]; checker_effect
  · intros; rw [Check.blockAt.eq_1]; checker_effect
  · intros; rw [Check.letPatternAt.eq_1]; checker_effect
  · intros; rw [Check.domainWantAt.eq_1]; checker_effect
  · intros; rw [Check.valueDomainAt.eq_1]; checker_effect
  · intros; rw [Check.bindersAt.eq_1]; checker_effect
  · intros; rw [Check.namesAt.eq_1]; checker_effect
  · intros; rw [Check.mapOfAt.eq_1]; checker_effect
  · intros; rw [Check.patternAt.eq_1]; checker_effect
  · intros; rw [Check.actionCallAt.eq_1]; checker_effect
  · intros; rw [Check.stepBlockAt.eq_1]; checker_effect
  · intros; rw [Check.stepStmtAt.eq_1]; checker_effect
  · intros; rw [Check.stepBranchAt.eq_1]; checker_effect
  · intros; rw [Check.stepAt.eq_1]; checker_effect
  · intros; rw [Check.instGenericAt.eq_1]; checker_effect
  · intros; rw [Check.instTysAt.eq_1]; checker_effect
  · intros; rw [Check.matchPatAt.eq_1]; checker_effect
  · intro u imp o sub b r _; rw [Check.stampImplAt.eq_1]; checker_effect
  · intros; rw [Check.ensureMonoAt.eq_1]; checker_effect
  · intros; rw [Check.pureMethodAt.eq_1]; checker_effect
  · intros; rw [Check.selfCallAt.eq_1]; checker_effect

theorem step (n : Nat) : Step n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact zero
    | succ n =>
      have prev := ih n (Nat.lt_succ_self _)
      exact ⟨advance_tyAt prev,
        advance_namedTypeAt prev,
        advance_bareAliasStepAt prev,
        advance_typeNamedAt prev,
        advance_boundConstAt prev,
        advance_constTyAt prev,
        advance_exprAt prev,
        advance_exprInnerAt prev,
        advance_exprBodyAt prev,
        advance_sameTypeAt prev,
        advance_pathExprAt prev,
        advance_resolveCtorAt prev,
        advance_structExprAt prev,
        advance_callArgsAt prev,
        advance_callExprAt prev,
        advance_defKey?At prev,
        advance_methodExprAt prev,
        advance_binaryAt prev,
        advance_defaultBinaryAt prev,
        advance_typedChainAt prev,
        advance_binaryValuesAt prev,
        advance_pairAt prev,
        advance_pairRhsAt prev,
        advance_ifExprAt prev,
        advance_blockAt prev,
        advance_letPatternAt prev,
        advance_domainWantAt prev,
        advance_valueDomainAt prev,
        advance_bindersAt prev,
        advance_namesAt prev,
        advance_mapOfAt prev,
        advance_patternAt prev,
        advance_actionCallAt prev,
        advance_stepBlockAt prev,
        advance_stepStmtAt prev,
        advance_stepBranchAt prev,
        advance_stepAt prev,
        advance_instGenericAt prev,
        advance_instTysAt prev,
        advance_matchPatAt prev,
        stamp (fun d h => (ih d (by omega)).tyAt),
        advance_ensureMonoAt prev,
        advance_pureMethodAt prev,
        advance_selfCallAt prev⟩

theorem Safe.ty a : Safe (Check.ty a) :=
  (Pass.step checkDepth).tyAt a

theorem Safe.namedType a : Safe (Check.namedType a) :=
  (Pass.step checkDepth).namedTypeAt a

theorem Safe.constTy a b : Safe (Check.constTy a b) :=
  (Pass.step checkDepth).constTyAt a b

theorem Safe.expr a b : Safe (Check.expr a b) :=
  (Pass.step checkDepth).exprAt a b

theorem Safe.block a b : Safe (Check.block a b) :=
  (Pass.step checkDepth).blockAt a b

theorem Safe.stepBlock a b : Safe (Check.stepBlock a b) :=
  (Pass.step checkDepth).stepBlockAt a b

theorem Safe.ensureMono a : Safe (Check.ensureMono a) :=
  (Pass.step checkDepth).ensureMonoAt a

theorem Safe.names a b : Safe (Check.names a b) :=
  (Pass.step checkDepth).namesAt a b

theorem Safe.stepBranch a b : Safe (Check.stepBranch a b) :=
  (Pass.step checkDepth).stepBranchAt a b

theorem Safe.instGeneric a b c : Safe (Check.instGeneric a b c) :=
  (Pass.step checkDepth).instGenericAt a b c

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
