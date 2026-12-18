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
    (empty : Pass.Unfilled initial = true)
    (same : ∀ {fs}, initial = .struct fs → ∀ x, ∃ gs, kind x = .struct gs) (effects : Pass.Safe f)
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
      Good.insert old.origin (Good.makePair trivial args'),old.pending,old.homes.push,old.entries.rows .push,
      old.tyAt,old.monoTy,old.patTy,old.monoPat,old.owned,old.getters⟩
  have lower := Extent.trans small le
  obtain ⟨large,post,payload⟩ := safe _ lower (by simp only [extent,Array.size_push]; exact Extent.refl _)
    (by simp only [extent,Array.size_push]; exact start) body
  have blank : Pass.Reserved z.types s.types.size name :=
    ⟨initial,(effects.tables body).slot Array.getElem?_push_size,empty⟩
  have matchKind : PopulatedRows.Matching z.units z.types s.types.size (kind fields) := by
    intro _ key fs hit
    have slot := (effects.tables body).slot (id := s.types.size) Array.getElem?_push_size
    rw [hit] at slot
    cases slot
    exact same rfl fields
  simp only [extent,Array.size_modify]
  refine ⟨Extent.trans lower large,?_,Bound.more large fresh⟩
  exact ⟨Good.modifyArray post.types (fun _ _ => Good.row (value payload)),post.names,post.ctors,
    post.atoms,post.aliases,post.consts,post.callables,post.derived,post.body,post.self,post.subst,
    post.monoTypes,post.origin,post.pending,post.homes.modify,
    post.entries.rows (.fill (name := name) (fun _ => blank) matchKind),
      post.tyAt,post.monoTy,post.patTy,post.monoPat,post.owned,post.getters⟩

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
  · apply allocate Check.DefKind.struct (Good.makeRecords Good.nil) _ Good.makeRecords rfl
      (fun _ _ => ⟨_,rfl⟩)
      (by have _ih := Pass.step n; checker_effect)
    all_goals checker_index
  apply read
  intro w hw vw
  split
  · split
    · checker_index
    · apply allocate Check.DefKind.variant (Good.makeVariants Good.nil) _ Good.makeVariants rfl
        (by intros; contradiction)
        (by have _ih := Pass.step n; checker_effect)
      all_goals checker_index
    · checker_index
  · checker_index

theorem advance_matchPatAt {n k} (_ih : Step n) a b c d e (_d : Good k d) (_e : Good k e) :
    Safe k (Check.matchPatAt (n+1) a b c d e) := by
  rw [Check.matchPatAt.eq_def]
  try dsimp -zeta only
  checker_index

/-- Separate the type visits from the last registration. Parameter
and return types can install bounds and further generic methods. -/
theorem monoHeader {n : Nat} (ih : Step n) {s t : St} {key : String}
    {owner : Check.Ty} {f : FnItem} (valid : State (extent s) s)
    (ty : Good (extent s) owner)
    (run : (Check.declareMonoAt (n+1) key owner f).run s = .ok ((),t)) :
    ∃ a : St, ∃ row : Check.Callable, extent s ≤ extent a ∧ State (extent a) a ∧
      Good (extent a) row ∧ Pass.Progress true s a ∧
      t = {a with
        callables := a.callables.insert key row
        fnDefs := a.fnDefs.insert key (f,a.cur), callableOrder := key :: a.callableOrder} := by
  rw [Check.declareMonoAt.eq_def] at run
  dsimp only at run
  have inputs (init : List Check.Ty) (ok : Good (extent s) init) :
      Safe (extent s) (Pass.paramTypes (Check.tyAt n) f.params init) := by
    unfold Pass.paramTypes
    checker_index
  have visit {init ps y} (ok : Good (extent s) init)
      (par : (Pass.paramTypes (Check.tyAt n) f.params init).run s = .ok (ps,y)) :
      extent s ≤ extent y ∧ State (extent y) y ∧ Good (extent y) ps ∧ Pass.Progress true s y := by
    obtain ⟨le,mid,vals⟩ := inputs _ ok (Extent.refl _) valid par
    exact ⟨le,mid,vals,(Pass.params (Pass.step n).tyAt par).1⟩
  cases he : f.selfParam <;> simp only [he,Option.isSome_none,Option.isSome_some,
    Bool.false_eq_true,↓reduceIte] at run
  all_goals
    obtain ⟨ps,y,par,rest⟩ := bindRun run
    obtain ⟨r,a,ret,write⟩ := bindRun rest
    cases write
    obtain ⟨le,mid,vals,pre⟩ := visit (ps := ps) (y := y)
      (by first | exact Good.nil | exact Good.cons ty Good.nil) par
    obtain ⟨more,after,result⟩ := ih.tyAt _ (Extent.refl _) mid ret
    refine ⟨a,_,Extent.trans le more,after,?_,pre.trans (((Pass.step n).tyAt _).progress ret),rfl⟩
    cases f.kind
    · exact Good.makeFn (Bound.more more vals) result
    · exact Good.makeAction (Bound.more more vals) result

/-- The caller tests absence before checking the signature. If a
nested check registers this key, the last insertion duplicates it
in the log, contradicting selection. -/
theorem monoWriteFrame {s a t : St} {key : String} {row : Check.Callable}
    (fresh : s.callables.get? key = none) (pre : Pass.Progress true s a)
    (order : t.callableOrder = key :: a.callableOrder)
    (write : t.callables = a.callables.insert key row) : Pass.CallFrame a t := by
  refine ⟨by rw [order]; exact List.suffix_cons _ _,?_⟩
  intro nd k v hit
  rw [order] at nd
  have miss := (pre.outside key (List.nodup_cons.mp nd).1).1.trans fresh
  have ne : key ≠ k := by intro eq; rw [← eq,miss] at hit; contradiction
  simp only [write,Std.HashMap.get?_insert,beq_iff_eq,ne,↓reduceIte,hit]

theorem advance_declareMonoAt {n} (ih : Step n) {s t : St} {key owner f}
    (valid : State (extent s) s) (ty : Good (extent s) owner)
    (fresh : s.callables.get? key = none)
    (run : (Check.declareMonoAt (n+1) key owner f).run s = .ok ((),t)) :
    extent s ≤ extent t ∧ State (extent t) t ∧
      ∃ a : St, State (extent a) a ∧ Pass.Progress true s a ∧
        t.callableOrder = key :: a.callableOrder ∧ a.boundExprs = t.boundExprs ∧
        a.boundNames = t.boundNames ∧ TypeTrail a t ∧ Pass.CallFrame a t := by
  obtain ⟨a,row,le,mid,good,pre,rfl⟩ := monoHeader ih valid ty run
  have calls : Pass.CallFrame a {a with
      callables := a.callables.insert key row
      fnDefs := a.fnDefs.insert key (f,a.cur), callableOrder := key :: a.callableOrder} :=
    monoWriteFrame (row := row) fresh pre rfl rfl
  have log := CallTrail.ofFrame calls
  refine ⟨le,?_,a,mid,pre,rfl,rfl,rfl,⟨.refl _,.refl _,.same rfl rfl rfl⟩,
    calls⟩
  checker_index

theorem advance_stampImplAt {n k} (ih : Step n) a b c d (_c : Good k c) (_d : Good k d) :
    Safe k (Check.stampImplAt (n+1) a b c d) := by
  rw [Check.stampImplAt.eq_def]
  dsimp only
  apply seq (Safe.showTy _)
  intro name m lo _
  apply Safe.inDeclaration (Bound.more lo _d)
  intro j more
  apply Safe.withSelfTy (Good.some (Bound.more (Extent.trans lo more) _c))
  intro l hi
  apply seq
  · apply loop
    · checker_index
    · checker_index
    intro f acc u le _ _ s small valid v t ok
    rw [StateT.run_bind,StateT.run_get,pure_bind] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨_,_,bad,_⟩ := bindRun ok
      contradiction
    rename_i miss
    obtain ⟨⟨⟩,z,one,rest⟩ := bindRun ok
    have grow := Extent.trans (Extent.trans lo more) (Extent.trans hi (Extent.trans le small))
    obtain ⟨next,after,_⟩ := ih.declareMonoAt valid (Bound.more grow _c) (Pass.absent miss) one
    cases rest
    have owned : Good (extent z) c := Bound.more (Extent.trans grow next) _c
    have subst : Good (extent z) d := Bound.more (Extent.trans grow next) _d
    clear _c _d
    refine ⟨Extent.trans small next,?_,trivial⟩
    change State (extent z) _
    checker_index
  · intros; checker_index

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
