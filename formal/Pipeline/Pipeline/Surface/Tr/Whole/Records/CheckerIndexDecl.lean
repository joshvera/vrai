import Pipeline.Surface.Tr.Whole.Records.CheckerIndexHeaders
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {k : Extent}

theorem Safe.modelHasInductive : Safe k (Check.modelHasInductive) := by
  unfold Check.modelHasInductive
  checker_index

theorem Safe.declareTypeName a b (_b : Good k b) : Safe k (Check.declareTypeName a b) := by
  unfold Check.declareTypeName
  checker_index

theorem Safe.givenType a : Safe k (Check.givenType a) := by
  unfold Check.givenType
  checker_index

theorem Safe.givenConst a : Safe k (Check.givenConst a) := by
  unfold Check.givenConst
  checker_index

theorem Safe.declareGeneric a b : Safe k (Check.declareGeneric a b) := by
  unfold Check.declareGeneric
  checker_index

theorem Safe.declareTypes : Safe k (Check.declareTypes) := by
  unfold Check.declareTypes
  checker_index

theorem Safe.checkGivens : Safe k (Check.checkGivens) := by
  unfold Check.checkGivens
  checker_index

theorem Safe.declareSpecs : Safe k (Check.declareSpecs) := by
  unfold Check.declareSpecs
  checker_index

theorem Safe.fields a : Safe k (Check.fields a) := by
  unfold Check.fields
  checker_index

private theorem fill {s t : St} {id key kind} (ok : State (extent s) s)
    (good : Good (extent s) kind)
    (blank : Pass.OrderedTypes s.units → Pass.Reserved s.types id key)
    (same : PopulatedRows.Matching s.units s.types id kind)
    (write : (Check.setKind id kind).run s = .ok ((),t)) :
    State (extent t) t := by
  have keep := PopulatedRows.fill blank same
  cases write
  simp only [extent,Array.size_modify]
  checker_index

/-- Unlike an arbitrary setKind, each write in this traversal targets
the reserved row of the current declaration. -/
theorem definitionIndices {s t : St} (steps : Pass.Fills s t)
    (valid : State (extent s) s) : State (extent t) t := by
  induction steps with
  | refl => exact valid
  | trans _ _ left right => exact right (left valid)
  | unit =>
    cases valid
    constructor <;> assumption
  | fields read blank write =>
    obtain ⟨_,ok,fs⟩ := Safe.fields _ (Extent.refl _) valid read
    exact fill ok (Good.makeRecords fs) blank (fun _ _ _ _ => ⟨_,rfl⟩) write
  | @ctors s t z id key ds x cs owner read blank initial write =>
    have allocated : Good (extent s) (Check.Ty.def_ id) := by checker_index
    have safe : Safe (extent s)
        (forIn (ds.zip (List.range ds.length)) [] (Pass.extendVariant x id)) := by
      unfold Pass.extendVariant
      checker_index
    obtain ⟨_,ok,rows⟩ := safe (Extent.refl _) valid read
    refine fill ok (Good.makeVariants rows) blank ?_ write
    intro ordered name fs slot
    have reserved := initial ordered
    rw [slot] at reserved
    cases reserved
  | @mark s t id xs run =>
    have safe : Safe (extent s) (Pass.markPlain id xs) := by
      unfold Pass.markPlain
      checker_index
    exact (safe (Extent.refl _) valid run).2.1
  | alias read => exact (Safe.namedType _ (Extent.refl _) valid read).2.1

theorem Safe.declareConsts a : Safe k (Check.declareConsts a) := by
  unfold Check.declareConsts
  checker_index

theorem Safe.defineConsts : Safe k (Check.defineConsts) := by
  unfold Check.defineConsts
  checker_index

theorem Safe.builtinHead a : Safe k (Check.builtinHead a) := by
  unfold Check.builtinHead
  checker_index

theorem Safe.monoImpl a : Safe k (Check.monoImpl a) := by
  unfold Check.monoImpl
  checker_index

theorem Safe.fnItems : Safe k (Check.fnItems) := by
  unfold Check.fnItems
  checker_index

theorem Safe.callableKey a b c : Safe k (Check.callableKey a b c) := by
  unfold Check.callableKey
  checker_index

theorem Safe.declareCallables {s t : St} (env : HeaderEnv s) (valid : State (extent s) s)
    (run : Check.declareCallables.run s = .ok ((),t)) :
    extent s ≤ extent t ∧ State (extent t) t := by
  have interval := ordinaryHeaders env valid run
  exact ⟨interval.growth,interval.valid⟩

theorem Safe.declareDerived : Safe k (Check.declareDerived) := by
  unfold Check.declareDerived
  apply read
  intro start _ _
  apply seq _ (by checker_index)
  apply loop (by checker_index) (by checker_index)
  intro u _ _ _ _ _
  apply seq _ (by checker_index)
  apply Safe.inUnit
  intro _ _
  apply seq Safe.unit
  intro file _ _ _
  apply seq _ (by checker_index)
  apply loop (by checker_index) (by checker_index)
  intro item _ _ _ _ _
  split
  case h_2 => checker_index
  split
  · checker_index
  apply read
  intro st _ _
  apply seq (Safe.q _)
  intro k _ _ _
  split
  case h_2 => checker_index
  apply seq _ (by checker_index)
  apply loop (by checker_index) (by checker_index)
  intro d _ _ _ _ _
  dsimp only
  split
  · intro _ _ _ _ _ h; obtain ⟨_,_,bad,_⟩ := bindRun h; contradiction
  apply seq (Safe.callableKey _ _ _)
  intro key _ _ _
  -- The signature read and the row insertion use exactly the same state.
  intro s le valid v t run
  obtain ⟨_,_,query,check⟩ := bindRun run
  cases query
  split at check
  case h_2 => obtain ⟨_,_,bad,_⟩ := bindRun check; contradiction
  rename_i ps ty found
  cases check
  refine ⟨le,?_,by checker_index⟩
  apply Indexed.mk
  all_goals first | exact GetterIndex.append valid.getters found | checker_index

theorem Safe.resultParts a : Safe k (Check.resultParts a) := by
  unfold Check.resultParts
  checker_index

theorem Safe.fnBlock a b (_b : Good k b) : Safe k (Check.fnBlock a b) := by
  have step := Index.step checkDepth
  unfold Check.fnBlock Check.resultBlock Check.resultStmt
  checker_index

theorem Safe.defineMono a (_a : Good k a) : Safe k (Check.defineMono a) := by
  unfold Check.defineMono
  checker_index

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
