import Pipeline.Surface.Tr.Whole.Records.CheckerIndexCore

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)

set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

theorem advance_instGenericAt {n k} (_ih : Step n) a b c :
    Safe k (Check.instGenericAt (n+1) a b c) := by
  rw [Check.instGenericAt.eq_def]
  try dsimp -zeta only
  checker_index

/-- Reserve the row before checking fields. Recursive types can name
the reservation while field types can allocate further rows. -/
private theorem allocate {α : Type} [Bound α] {n : Extent} {key : String} {tys : List Check.Ty}
    {name unit initial} {f : M α} (kind : α → Check.DefKind) (ok : Good n initial)
    (args : Good n tys) (value : ∀ {m x}, Good m x → Good m (kind x))
    (safe : ∀ m, n ≤ m → Safe m f) :
    Safe n (do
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
  intro s small hs v t run
  obtain ⟨id,m,first,rest⟩ := bindRun run
  obtain ⟨fields,z,body,last⟩ := bindRun rest
  cases first
  cases last
  have le := Extent.grow (extent s)
  have args' := Bound.more (Extent.trans small le) args
  have fresh : Good (extent s).push (Check.Ty.def_ s.types.size) := Nominal.single (Nat.lt_succ_self _)
  have old := newer le hs
  have start : State (extent s).push {s with
      types := s.types.push ⟨name,initial⟩
      typeUnits := s.typeUnits.push unit
      monoTypes := ((key,tys),.def_ s.types.size) :: s.monoTypes
      monoOrigin := s.monoOrigin.insert s.types.size (key,tys) } := by
    refine ⟨Good.arrayPush old.types (Good.row (Bound.more (Extent.trans small le) ok)),
      old.names,old.ctors,old.atoms,old.aliases,old.consts,old.callables,old.derived,old.body,
      old.self,old.subst,Good.cons (Good.makePair (Good.makePair trivial args') fresh) old.monoTypes,
      Good.insert old.origin (Good.makePair trivial args'),old.pending,old.homes.push,old.entries,
      old.tyAt,old.monoTy,old.patTy,old.monoPat,old.owned⟩
  have lower := Extent.trans small le
  obtain ⟨large,post,payload⟩ := safe _ lower (by simp only [extent,Array.size_push]; exact Extent.refl _)
    (by simp only [extent,Array.size_push]; exact start) body
  simp only [extent,Array.size_modify]
  refine ⟨Extent.trans lower large,?_,Bound.more large fresh⟩
  exact ⟨Good.modifyArray post.types (fun _ _ => Good.row (value payload)),post.names,post.ctors,
    post.atoms,post.aliases,post.consts,post.callables,post.derived,post.body,post.self,post.subst,
    post.monoTypes,post.origin,post.pending,post.homes.modify,post.entries,
      post.tyAt,post.monoTy,post.patTy,post.monoPat,post.owned⟩

theorem advance_instTysAt {n k} (_ih : Step n) a b c (_b : Good k b) :
    Safe k (Check.instTysAt (n+1) a b c) := by
  rw [Check.instTysAt.eq_def]
  dsimp only
  apply read
  intro s pre hs
  split
  · checker_index
  apply seq
  · checker_index
  intro shown m h _
  apply read
  intro u hu vu
  split
  · apply allocate Check.DefKind.struct (Good.makeRecords Good.nil) _ Good.makeRecords
    all_goals checker_index
  apply read
  intro w hw vw
  split
  · split
    · checker_index
    · apply allocate Check.DefKind.variant (Good.makeVariants Good.nil) _ Good.makeVariants
      all_goals checker_index
    · checker_index
  · checker_index

theorem advance_matchPatAt {n k} (_ih : Step n) a b c d e (_d : Good k d) (_e : Good k e) :
    Safe k (Check.matchPatAt (n+1) a b c d e) := by
  rw [Check.matchPatAt.eq_def]
  try dsimp -zeta only
  checker_index

theorem advance_declareMonoAt {n k} (_ih : Step n) a b c (_b : Good k b) :
    Safe k (Check.declareMonoAt (n+1) a b c) := by
  rw [Check.declareMonoAt.eq_def]
  try dsimp -zeta only
  checker_index

theorem advance_stampImplAt {n k} (_ih : Step n) a b c d (_c : Good k c) (_d : Good k d) :
    Safe k (Check.stampImplAt (n+1) a b c d) := by
  rw [Check.stampImplAt.eq_def]
  try dsimp -zeta only
  checker_index

theorem advance_ensureMonoAt {n k} (_ih : Step n) a (_id : Good k (Check.Ty.def_ a)) :
    Safe k (Check.ensureMonoAt (n+1) a) := by
  rw [Check.ensureMonoAt.eq_def]
  try dsimp -zeta only
  checker_index

theorem advance_pureMethodAt {n k} (_ih : Step n) a b (_a : Good k a) :
    Safe k (Check.pureMethodAt (n+1) a b) := by
  rw [Check.pureMethodAt.eq_def]
  try dsimp -zeta only
  checker_index

theorem advance_selfCallAt {n k} (_ih : Step n) a b c d e (_a : Good k a) :
    Safe k (Check.selfCallAt (n+1) a b c d e) := by
  rw [Check.selfCallAt.eq_def]
  try dsimp -zeta only
  checker_index

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
