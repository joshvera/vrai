import Pipeline.Surface.Tr.Whole.Records.BodyRecordDeclarations

/-! F0019, #440. Ordinary type declarations reserve rows before any
field checks. Later definitions can rewrite several of those rows
and allocate additional generic specializations. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
open BodyHistory.Pass (Tables Safe inUnitEffect)

variable {b z : St} {α β : Type} {f : M α} {k : α → M β}
  {P : Array Check.TypeDef → Std.HashMap String Check.TypeName → Prop}

private def Across (P : Array Check.TypeDef → Std.HashMap String Check.TypeName → Prop) (f : M α) : Prop :=
  ∀ ⦃b z : St⦄ ⦃a⦄, P b.types b.names → f.run b = .ok (a,z) → P z.types z.names

private theorem sequenceRows (first : Across P f) (rest : ∀ x, Across P (k x)) :
    Across P (f >>= k) := by
  intro b z a pre run
  obtain ⟨x,_,one,more⟩ := bindRun run
  exact rest x (first pre one) more

private theorem loopRows {xs : List α} {init : β} {step : α → β → M (ForInStep β)}
    (one : ∀ x y, Across P (step x y)) : Across P (forIn xs init step) := by
  intro b z a pre run
  induction xs generalizing b init with
  | nil => rw [List.forIn_nil] at run; cases run; exact pre
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,_,first,rest⟩ := bindRun run
    have next := one x init pre first
    cases r with
    | done => cases rest; exact next
    | yield => exact ih next rest

private theorem unitRows {i} (inside : Across P f) : Across P (Check.inUnit i f) := by
  intro b z a pre run
  obtain ⟨m,ok,rfl⟩ := inUnitEffect run
  exact inside (z := m) (b := {b with cur := i}) pre ok

private theorem sameRows {g : St → St}
    (same : ∀ s : St, P s.types s.names → P (g s).types (g s).names) :
    Across P (modify g : M Unit) := by
  intro b z a pre run
  cases run
  exact same b pre

private theorem branchRows {p : Prop} [Decidable p] {g : M α}
    (left : Across P f) (right : Across P g) : Across P (if p then f else g) := by
  split <;> assumption

private theorem readRows : Across P (get : M St) := by intro _ _ _ h e; cases e; exact h
private theorem pureRows {a : α} : Across P (pure a) := by intro _ _ _ h e; cases e; exact h
private theorem failRows {e : Check.Diag} : Across P (throw e : M α) := by
  intro _ _ _ _ run; contradiction

/-- Every struct in the reserved table has a duplicate-free field list. -/
def DistinctRows (rows : Array Check.TypeDef) : Prop :=
  ∀ ⦃i : Nat⦄ ⦃name fs⦄, rows[i]? = some ⟨name,.struct fs⟩ → (fs.map (·.name)).Nodup

private theorem reserveRow {name kind}
    (valid : ∀ fs, kind = Check.DefKind.struct fs → (fs.map (·.name)).Nodup) :
    Across (fun rows _ => DistinctRows rows) (Check.pushType ⟨name,kind⟩) := by
  intro b z a pre run
  cases run
  intro i key fs slot
  simp only [Array.getElem?_push] at slot
  split at slot
  · cases slot; exact valid _ rfl
  · exact pre slot

/-- The original block of ordinary declarations. A generic allocation
while resolving a field type lies outside this prefix. -/
def DistinctPrefix (n : Nat) (rows : Array Check.TypeDef) : Prop :=
  n ≤ rows.size ∧ ∀ ⦃i : Nat⦄ ⦃name fs⦄, i < n →
    rows[i]? = some ⟨name,.struct fs⟩ → (fs.map (·.name)).Nodup

variable {n : Nat}

theorem DistinctPrefix.later (pre : DistinctPrefix n b.types) (tables : Tables b z) :
    DistinctPrefix n z.types := by
  refine ⟨Nat.le_trans pre.1 tables.size,?_⟩
  intro i name fs lt slot
  rw [tables.rows i (Nat.lt_of_lt_of_le lt pre.1)] at slot
  exact pre.2 lt slot

private def Registered (n : Nat) (initial : Std.HashMap String Check.TypeName)
    (rows : Array Check.TypeDef) (names : Std.HashMap String Check.TypeName) : Prop :=
  DistinctPrefix n rows ∧ names = initial

variable {initial : Std.HashMap String Check.TypeName}

private theorem safeRows (safe : BodyHistory.Pass.Safe f) : Across (Registered n initial) f := by
  intro b z a pre run
  exact ⟨pre.1.later (safe.tables run),(safe.tables run).names.trans pre.2⟩

private theorem setRow {id kind}
    (valid : ∀ fs, kind = Check.DefKind.struct fs → (fs.map (·.name)).Nodup) :
    Across (Registered n initial) (Check.setKind id kind) := by
  intro b z a pre run
  cases run
  refine ⟨⟨by simpa using pre.1.1,?_⟩,pre.2⟩
  intro i name fs lt slot
  simp only [Array.getElem?_modify] at slot
  split at slot
  · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp slot
    exact valid fs (congrArg Check.TypeDef.kind eq)
  · exact pre.1.2 lt slot

private theorem setVariant {id cs} :
    Across (Registered n initial) (Check.setKind id (.variant cs)) :=
  setRow (by intro _ h; contradiction)

private theorem postStruct {id decls} {rest : M α}
    (tail : Across (Registered n initial) rest) :
    Across (Registered n initial) (do
      Check.setKind id (.struct (← Check.fields decls))
      rest) := by
  intro b z a pre run
  obtain ⟨fs,m,checked,next⟩ := bindRun run
  obtain ⟨⟨⟩,t,posted,last⟩ := bindRun next
  have h : Across (Registered n initial) (Check.setKind id (.struct fs)) :=
    setRow (by intro gs eq; cases eq; exact (fieldNames checked).1)
  exact tail (h (safeRows (Safe.fields _) pre checked) posted) last

private theorem mapRows {xs : List α} {f : α → M β}
    (each : ∀ x, Across P (f x)) : Across P (xs.mapM f) := by
  induction xs with
  | nil => intro _ _ _ h e; cases e; exact h
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact sequenceRows (each _) fun _ => sequenceRows ih fun _ => pureRows

-- Follow the checker loops, as in CheckerOwners. The fields/setKind
-- bind is one step so the write consumes that exact checked list.
open Lean Meta Elab Tactic in
private partial def rowStep (g : MVarId) : TacticM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isForall then return ← rowStep (← g.intro1).2
  let mut e := t.appArg!.headBeta
  while e.isLet do e := (e.letBody!.instantiate1 e.letValue!).headBeta
  let g ← g.change (mkApp t.appFn! e)
  let n := e.getAppFn.constName?.getD .anonymous
  if n == ``modify then
    let [m] ← g.applyConst ``sameRows | throwError "expected a table equality"
    let (_,m) ← m.intro1
    return ← (← m.intro1).2.assumption
  if n == ``Check.pushType then
    let [m] ← g.applyConst ``reserveRow | throwError "expected a row kind"
    let (_,m) ← m.intro1
    let (eq,m) ← m.intro1
    for sub in ← m.cases eq do
      let [] ← sub.mvarId.applyConst ``List.nodup_nil | throwError "expected empty fields"
    return
  if n == ``Bind.bind && e.appFn!.appArg!.isAppOf ``Check.fields then
    -- Named variant payloads also call fields, without posting a struct.
    if let some [m] ← observing? (g.applyConst ``postStruct) then
      return ← rowStep m
  if n == ``Check.fields || n == ``Check.ty || n == ``Check.namedType then
    let [m] ← g.applyConst ``safeRows | throwError "expected a checker effect"
    let [] ← m.applyConst (if n == ``Check.fields then ``Safe.fields
      else if n == ``Check.ty then ``Safe.ty else ``Safe.namedType)
      | throwError "unexpected type action"
    return
  let gs ← if (← matchMatcherApp? e).isSome then Split.splitMatch g e
    else g.applyConst (← match n with
      | ``Check.setKind => pure ``setVariant
      | ``List.mapM => pure ``mapRows
      | ``Bind.bind => pure ``sequenceRows
      | ``MonadState.get => pure ``readRows
      | ``Pure.pure => pure ``pureRows
      | ``ite => pure ``branchRows
      | ``Check.inUnit => pure ``unitRows
      | ``ForIn.forIn => pure ``loopRows
      | ``MonadExcept.throw | ``Check.err => pure ``failRows
      | _ => throwError "unsupported declaration action {n}")
  for m in gs do rowStep m

open Lean Elab Tactic in
elab "ordinary_rows" : tactic => do
  rowStep (← getMainGoal)
  replaceMainGoal []

set_option maxHeartbeats 2000000 in
theorem reservedNames (empty : b.types = #[])
    (run : Check.declareTypes.run b = .ok ((),z)) : DistinctRows z.types := by
  suffices Across (fun rows _ => DistinctRows rows) Check.declareTypes from
    this (b := b) (z := z) (by rw [empty]; simp [DistinctRows]) run
  unfold Check.declareTypes Check.declareGeneric Check.declareTypeName Check.givenType
    Check.modelHasInductive Check.q Check.unit
  ordinary_rows

set_option maxHeartbeats 2000000 in
theorem definedNames (pre : DistinctPrefix n b.types)
    (run : Check.defineTypes.run b = .ok ((),z)) :
    DistinctPrefix n z.types ∧ z.names = b.names := by
  suffices Across (Registered n b.names) Check.defineTypes from this (b := b) (z := z) ⟨pre,rfl⟩ run
  unfold Check.defineTypes Check.q Check.unit
  ordinary_rows

/-- A lookup in the final ordinary name table identifies a row in
the original declaration prefix. In particular, a generic instance
allocated while checking a field cannot supply this slot. -/
theorem ordinaryNames {g model st key id name fs}
    (history : BodyHistory.History g model st)
    (hit : st.names.get? key = some (.def_ id))
    (row : st.types[id]? = some ⟨name,.struct fs⟩) : (fs.map (·.name)).Nodup := by
  obtain ⟨ph⟩ := BodyHistory.phases history
  have setup := ph.setup
  unfold BodyHistory.declarations at setup
  obtain ⟨⟨⟩,a,types,h⟩ := bindRun setup
  obtain ⟨⟨⟩,_,consts,h⟩ := bindRun h
  obtain ⟨_,_,givens,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,calls,h⟩ := bindRun h
  obtain ⟨_,_,derived,h⟩ := bindRun h
  obtain ⟨_,_,specs,finish⟩ := bindRun h
  have start := BodyHistory.recordingStartOfStable (w := history)
    (BodyHistory.resolvedInputStability history)
  have initial := reservedNames (by rw [start]; rfl) types
  have owners := BodyHistory.Pass.declaredOwners (by
    rw [start]
    exact ⟨rfl,by intro k i e; simp [BodyEntry.recordingStart] at e⟩) types
  have before := (BodyHistory.Pass.installConstants consts).2.2.2.2.trans
    (Safe.checkGivens.tables givens)
  have reserved : DistinctPrefix a.types.size a.types := ⟨Nat.le_refl _,fun _ _ _ _ eq => initial eq⟩
  obtain ⟨written,same⟩ := definedNames (reserved.later before) defs
  have after := (BodyHistory.Pass.declare calls).tables.trans ((Safe.declareDerived.tables derived).trans
    ((Safe.declareSpecs.tables specs).trans ((Safe.defineConsts.tables finish).trans
    (BodyHistory.Pass.intervals ph).total.toTables)))
  rw [after.names,same,before.names] at hit
  obtain ⟨_,slot,_⟩ := Option.map_eq_some_iff.mp (owners.named _ _ hit)
  exact (written.later after).2 (Array.getElem?_eq_some_iff.mp slot).choose row

def SelfHead (p : _root_.Surface.Path) : Prop :=
  ∃ n, p.segments = [n] ∧ n.text = "Self"

def GenericHead (b : St) (p : _root_.Surface.Path) (key : String) : Prop :=
  ∃ u n, Check.scopedPath.go b b.cur p.segments = (u,[n]) ∧
    key = b.units[u]!.pre ++ n.text ∧ b.genericStructs.contains key = true

set_option maxHeartbeats 1500000 in
/-- An update never falls through to a variant. Its result index is
the owner, an ordinary lookup, or the exact generic specialization
chosen by the checker. -/
theorem updateOwner {d p args gs base w sp v id}
    (run : (Check.structExprAt (d+1) p args gs (some base) w sp).run b = .ok (v,z))
    (tag : v.ty = .def_ id) :
    (SelfHead p ∧ b.body.owner = some (.def_ id)) ∨ (∃ key, b.names.get? key = some (.def_ id)) ∨
    ∃ key, GenericHead b p key ∧
      ((args.isEmpty = false ∧ ∃ a,
          (Check.instGenericAt d key args p.span).run b = .ok (.def_ id,a) ∧ Tables a z) ∨
        (args.isEmpty = true ∧ w = some (.def_ id) ∧
          (b.monoOrigin.get? id).map Prod.fst = some key)) := by
  rw [Check.structExprAt.eq_def] at run
  dsimp -zeta only at run
  extract_lets -underBinder +onlyGivenNames expr path resolve valueOf selfName go at run
  have selfPath : ∀ x, selfName = some x → SelfHead p := by
    intro x eq
    dsimp only [selfName] at eq
    split at eq
    · rename_i n seg
      split at eq
      · exact ⟨n,seg,eq_of_beq (by assumption)⟩
      · contradiction
    · contradiction
  clear_value selfName
  have self : ∃ this, (∀ j x, this = some (j,x) → SelfHead p ∧ b.body.owner = some (.def_ j)) ∧
      (go this).run b = .ok (v,z) := by
    clear_value go
    split at run
    · rw [StateT.run_bind,StateT.run_get,pure_bind] at run
      split at run
      · rw [pure_bind] at run
        refine ⟨_,?_,run⟩
        intro j x eq; cases eq; exact ⟨selfPath _ rfl,by assumption⟩
      · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
    · rw [pure_bind] at run; exact ⟨_,by intros; contradiction,run⟩
  clear run
  obtain ⟨this,owner,run⟩ := self
  dsimp -zeta only [go] at run
  extract_lets -underBinder +onlyGivenNames build at run
  clear go selfPath selfName
  have later : ∀ {a choice}, (build choice).run a = .ok (v,z) → Tables a z := by
    intro a choice checked
    refine (show BodyHistory.Pass.Safe (build choice) from ?_).tables checked
    dsimp only [build,expr,path,resolve,valueOf]
    have _steps := BodyHistory.Pass.step d
    checker_effect
  have chose : ∀ {a choice}, (build choice).run a = .ok (v,z) → ∃ x, choice = some (id,x) := by
    clear run later
    intro a choice step
    dsimp -zeta only [build] at step
    extract_lets -underBinder +onlyGivenNames variant at step
    clear build
    have fallback (h : (variant ()).run a = .ok (v,z)) : False := by
      dsimp only [variant,resolve] at h
      obtain ⟨_,_,_,rest⟩ := bindRun h
      split at rest
      · obtain ⟨_,_,bad,_⟩ := bindRun rest; contradiction
      · contradiction
    split at step
    · obtain ⟨_,_,read,tail⟩ := bindRun step
      cases read
      split at tail
      · obtain ⟨_,_,_,rest⟩ := bindRun tail
        obtain ⟨_,_,_,last⟩ := bindRun rest
        cases last
        cases tag
        exact ⟨_,rfl⟩
      · exact (fallback tail).elim
    · exact (fallback step).elim
  clear_value build
  dsimp only at run
  split at run
  · rw [pure_bind] at run
    obtain ⟨x,eq⟩ := chose run
    exact .inl (owner _ _ eq)
  obtain ⟨_,_,loc,rest⟩ := bindRun run
  cases loc
  clear run
  simp only [pure_bind] at rest
  split at rest
  · rename_i u x loc
    rw [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_bind,StateT.run_get,pure_bind] at rest
    split at rest
    · rename_i generic
      refine .inr (.inr ⟨_,⟨u,x,loc,rfl,generic⟩,?_⟩)
      split at rest
      · rename_i explicit
        obtain ⟨t,y,inst,finish⟩ := bindRun rest
        split at finish
        · obtain ⟨_,eq⟩ := chose finish
          cases eq
          exact .inl ⟨by simpa using explicit,_,inst,later finish⟩
        · obtain ⟨_,eq⟩ := chose finish; contradiction
      · rename_i inferred
        right
        refine ⟨by simpa using inferred,?_⟩
        split at rest
        · rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
          split at rest
          · obtain ⟨_,eq⟩ := chose rest
            cases eq
            rename_i origin
            split at origin
            · cases origin; exact ⟨rfl,eq_of_beq (by assumption)⟩
            · contradiction
          · contradiction
        · contradiction
    · split at rest
      case isFalse => obtain ⟨_,_,bad,_⟩ := bindRun rest; contradiction
      rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
      split at rest
      · obtain ⟨_,eq⟩ := chose rest
        cases eq
        exact .inr (.inl ⟨_,by assumption⟩)
      · obtain ⟨_,eq⟩ := chose rest; contradiction
  · obtain ⟨_,eq⟩ := chose rest; contradiction

/-- A cache hit returns the state reached by lowering the arguments,
even if that traversal itself allocated the requested instance. -/
theorem cachedGenericState {d key args sp item unit id tys a m}
    (found : b.genericStructs.get? key = some (item,unit))
    (inst : (Check.instGenericAt (d+2) key args sp).run b = .ok (.def_ id,a))
    (lower : (args.mapM (Check.tyAt (d+1))).run b = .ok (tys,m))
    (hit : m.monoTypes.lookup (key,tys) = some (.def_ id)) : m = a := by
  rw [Check.instGenericAt.eq_def] at inst
  dsimp only at inst
  obtain ⟨_,_,get,rest⟩ := bindRun inst
  cases get
  simp only [found,pure_bind] at rest
  split at rest
  · contradiction
  obtain ⟨_,_,checked,last⟩ := bindRun rest
  rw [lower] at checked
  cases checked
  rw [Check.instTysAt.eq_def] at last
  dsimp only at last
  obtain ⟨_,_,read,done⟩ := bindRun last
  cases read
  simp only [hit] at done
  cases done
  rfl

/-- These branches reuse an existing type. In the explicit case
the hit is at the cache reached after lowering the written arguments. -/
inductive ReusedRow (d : Nat) (b : St) (p : _root_.Surface.Path)
    (args : List TypeExpr) (w : Option Check.Ty) (id : Nat) (z : St) : Prop where
  | owner (path : SelfHead p) (self : b.body.owner = some (.def_ id))
  | inferred {key} (generic : GenericHead b p key)
      (implicitArgs : args.isEmpty = true) (want : w = some (.def_ id))
      (origin : (b.monoOrigin.get? id).map Prod.fst = some key)
  | cached {key m tys} (generic : GenericHead b p key)
      (explicitArgs : args.isEmpty = false)
      (inst : (Check.instGenericAt d key args p.span).run b = .ok (.def_ id,m))
      (lower : (args.mapM (Check.tyAt (d-1))).run b = .ok (tys,m))
      (hit : m.monoTypes.lookup (key,tys) = some (.def_ id)) (later : Tables m z)

theorem updateSource {d p args gs base w sp v id}
    (run : (Check.structExprAt (d+1) p args gs (some base) w sp).run b = .ok (v,z))
    (tag : v.ty = .def_ id) :
    (∃ key, b.names.get? key = some (.def_ id)) ∨ FieldOrigin z id ∨
      ReusedRow d b p args w id z := by
  rcases updateOwner run tag with self | named | ⟨key,generic,explicit | ⟨empty,want,origin⟩⟩
  · exact .inr (.inr (.owner self.1 self.2))
  · exact .inl named
  · right
    by_cases old : ReusedRow d b p args w id z
    · exact .inr old
    obtain ⟨written,a,inst,later⟩ := explicit
    have registered : b.genericStructs.contains key = true := by
      obtain ⟨_,_,_,_,h⟩ := generic
      exact h
    have present := Std.HashMap.contains_iff_mem.mp registered
    have found := Std.HashMap.getElem?_eq_some_getElem present
    rw [← Std.HashMap.get?_eq_getElem?] at found
    generalize b.genericStructs[key]'present = entry at found
    obtain ⟨item,unit⟩ := entry
    cases d with
    | zero => rw [Check.instGenericAt] at inst; contradiction
    | succ d =>
      cases d with
      | zero =>
        rw [Check.instGenericAt.eq_def] at inst
        dsimp only at inst
        obtain ⟨_,_,get,rest⟩ := bindRun inst
        cases get
        simp only [found,pure_bind] at rest
        split at rest
        · contradiction
        obtain ⟨_,_,_,bad⟩ := bindRun rest
        rw [Check.instTysAt] at bad
        contradiction
      | succ d =>
        refine .inl ((instGenericOrigin found inst ?_).later later)
        intro tys m lower hit
        cases cachedGenericState found inst lower hit
        exact (old (.cached generic written inst lower hit later)).elim
  · exact .inr (.inr (.inferred generic empty want origin))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
