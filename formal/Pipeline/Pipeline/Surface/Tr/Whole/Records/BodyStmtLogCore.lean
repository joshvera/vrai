import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogQueries

/-! F0019, #440. Induct simultaneously on the checker fuel. A stamp
includes declaration of each specialized method's signature. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- The impl selected by a method lookup was already registered at
the snapshot for this traversal. -/
def Registered (locked : Bool) (r : St) (u : Nat) (i : ImplItem) :=
  locked = true → ∀ P, Registry.Sources P r → Registry.Methods P u i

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
  declareMonoAt : ∀ a b c, Safe (Check.declareMonoAt n a b c)
  stampImplAt : ∀ a b c d locked r, Registered locked r a b →
    From locked r (Check.stampImplAt n a b c d)
  ensureMonoAt : ∀ a, Safe (Check.ensureMonoAt n a)
  pureMethodAt : ∀ a b, Safe (Check.pureMethodAt n a b)
  selfCallAt : ∀ a b c d e, Safe (Check.selfCallAt n a b c d e)

/-- Structs and variants publish the reserved id before checking fields.
The fields can recursively allocate further instances. -/
private theorem allocate {α : Type} {locked r s t v} {key : String} {tys : List Check.Ty}
    {name unit initial} {f : M α} (kind : α → Check.DefKind) (safe : Safe f)
    (pre : Progress locked r s) (miss : r.monoTypes.lookup (key,tys) = none)
    (run : (show M Check.Ty from do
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
      return Check.Ty.def_ id).run s = .ok (v,t)) :
    Progress locked r t ∧ t.monoTypes.lookup (key,tys) = some v := by
  obtain ⟨id,m,first,rest⟩ := bindRun run
  obtain ⟨fields,z,body,last⟩ := bindRun rest
  have put : Progress locked r m ∧ m.monoTypes.lookup (key,tys) = some (.def_ id) := by
    cases first
    exact pre.insert miss rfl (by apply sameFields <;> rfl)
  have checked := safe locked m (.refl _) body
  cases last
  exact ⟨(put.1.trans checked).trans (by apply sameFields <;> rfl),
    checked.instances _ _ put.2⟩

/-- Aliases publish the target after elaboration. Compare the final
insertion to the miss before elaboration, even for nested allocations. -/
theorem instanceRun {n locked s t key tys sp v} (ih : Step n)
    (run : (Check.instTysAt (n+1) key tys sp).run s = .ok (v,t)) :
    Progress locked s t ∧ t.monoTypes.lookup (key,tys) = some v := by
  rw [Check.instTysAt.eq_def,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run; exact ⟨.refl _,by assumption⟩
  rename_i absent
  have miss : s.monoTypes.lookup (key,tys) = none := by
    cases h : s.monoTypes.lookup (key,tys) with
    | none => rfl
    | some x => exact (absent x h).elim
  obtain ⟨shown,m,showRun,rest⟩ := bindRun run
  have pre : Progress locked s m :=
    listMap (fun a _ => Safe.showTy a locked s) (.refl _) showRun
  rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
  split at rest
  · exact allocate Check.DefKind.struct (by check_log) pre miss rest
  rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
  split at rest
  · split at rest
    · rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
      split at rest
      · obtain ⟨_,_,bad,_⟩ := bindRun rest; contradiction
      obtain ⟨_,a,push,more⟩ := bindRun rest
      obtain ⟨_,b,target,last⟩ := bindRun more
      have start : Progress locked s a := by
        cases push; exact pre.trans (by apply sameFields <;> rfl)
      have checked : Progress locked s b :=
        Safe.inDeclaration (fun r => ih.tyAt _ locked r) start target
      cases last
      exact checked.insert miss rfl (by apply sameFields <;> rfl)
    · exact allocate Check.DefKind.variant (by check_log) pre miss rest
    · contradiction
  · contradiction

theorem advance_instTysAt {n} (ih : Step n) a b c :
    Safe (Check.instTysAt (n+1) a b c) := by
  intro locked r s pre v t run
  exact pre.trans (instanceRun ih run).1

private theorem boundWrite {locked s y k z p name}
    (hit : (liftM (Check.recordBound s p name) : M _).run s = .ok ((k,z),y)) :
    Progress locked s z := by
  cases h : Check.recordBound s p name with
  | error d => rw [h] at hit; contradiction
  | ok val =>
    obtain ⟨key,t⟩ := val
    rw [h] at hit
    cases hit
    unfold Check.recordBound at h
    dsimp only at h
    repeat' first | split at h | contradiction | (cases h; apply sameFields <;> rfl)

theorem advance_boundConstAt {n} (ih : Step n) e dec :
    Safe (Check.boundConstAt (n+1) e dec) := by
  rw [Check.boundConstAt.eq_def]
  dsimp only
  intro locked r
  apply seq (Safe.withBody (ih.exprAt _ _ locked r))
  intro v
  split <;> apply seq
  all_goals try check_log
  all_goals
    intro name s pre key t ok
    rw [StateT.run_bind,StateT.run_get,pure_bind] at ok
    dsimp only at ok
    obtain ⟨⟨k,z⟩,y,hit,rest⟩ := bindRun ok
    cases rest
    exact pre.trans (boundWrite hit)

theorem advance_tyAt {n} (_ih : Step n) a : Safe (Check.tyAt (n+1) a) := by
  rw [Check.tyAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_namedTypeAt {n} (_ih : Step n) a : Safe (Check.namedTypeAt (n+1) a) := by
  rw [Check.namedTypeAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_bareAliasStepAt {n} (_ih : Step n) a : Safe (Check.bareAliasStepAt (n+1) a) := by
  rw [Check.bareAliasStepAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_typeNamedAt {n} (_ih : Step n) a b : Safe (Check.typeNamedAt (n+1) a b) := by
  rw [Check.typeNamedAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_constTyAt {n} (ih : Step n) a b : Safe (Check.constTyAt (n+1) a b) := by
  intro locked r s pre v t run
  rw [Check.constTyAt.eq_def] at run
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run; exact pre
  rename_i miss
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · rw [StateT.run_bind,StateT.run_modify,pure_bind] at run
    obtain ⟨_,z,inside,rest⟩ := bindRun run
    have checked : Progress locked s z :=
      Safe.inDeclaration (fun r => ih.tyAt _ locked r) (by apply sameFields <;> rfl) inside
    cases rest
    have empty : s.constTys.get? a = none := by
      cases hit : s.constTys.get? a with
      | none => rfl
      | some x => exact (miss x hit).elim
    exact pre.trans (checked.insertConst empty rfl (by apply sameFields <;> rfl))
  contradiction

theorem advance_exprAt {n} (_ih : Step n) a b : Safe (Check.exprAt (n+1) a b) := by
  rw [Check.exprAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_exprInnerAt {n} (_ih : Step n) a b : Safe (Check.exprInnerAt (n+1) a b) := by
  rw [Check.exprInnerAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_exprBodyAt {n} (_ih : Step n) a b : Safe (Check.exprBodyAt (n+1) a b) := by
  rw [Check.exprBodyAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_sameTypeAt {n} (_ih : Step n) a b : Safe (Check.sameTypeAt (n+1) a b) := by
  rw [Check.sameTypeAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_pathExprAt {n} (_ih : Step n) a b : Safe (Check.pathExprAt (n+1) a b) := by
  rw [Check.pathExprAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_resolveCtorAt {n} (_ih : Step n) a b : Safe (Check.resolveCtorAt (n+1) a b) := by
  rw [Check.resolveCtorAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_structExprAt {n} (_ih : Step n) a b c d e f : Safe (Check.structExprAt (n+1) a b c d e f) := by
  rw [Check.structExprAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_callArgsAt {n} (_ih : Step n) a b c d : Safe (Check.callArgsAt (n+1) a b c d) := by
  rw [Check.callArgsAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_callExprAt {n} (_ih : Step n) a b c d : Safe (Check.callExprAt (n+1) a b c d) := by
  rw [Check.callExprAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_defKey?At {n} (_ih : Step n) a : Safe (Check.defKey?At (n+1) a) := by
  rw [Check.defKey?At.eq_def]
  dsimp -zeta only
  check_log

theorem advance_methodExprAt {n} (_ih : Step n) a b c d : Safe (Check.methodExprAt (n+1) a b c d) := by
  rw [Check.methodExprAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_binaryAt {n} (_ih : Step n) a b c d e : Safe (Check.binaryAt (n+1) a b c d e) := by
  rw [Check.binaryAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_defaultBinaryAt {n} (_ih : Step n) a b c d e : Safe (Check.defaultBinaryAt (n+1) a b c d e) := by
  rw [Check.defaultBinaryAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_typedChainAt {n} (_ih : Step n) a b c d e : Safe (Check.typedChainAt (n+1) a b c d e) := by
  rw [Check.typedChainAt.eq_def]
  dsimp -zeta only
  check_log

theorem advance_binaryValuesAt {n} (_ih : Step n) a b c d : Safe (Check.binaryValuesAt (n+1) a b c d) := by
  rw [Check.binaryValuesAt.eq_def]
  dsimp -zeta only
  check_log

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
