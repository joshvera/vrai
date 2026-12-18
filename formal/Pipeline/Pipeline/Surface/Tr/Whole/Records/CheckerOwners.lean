import Pipeline.Surface.Tr.Whole.Records.CheckerTables

/-! F0019, #440. A nominal name is installed after allocating its
row. In particular two different names cannot refer to the same
declared type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Pass
open _root_.Surface
open _root_.Surface.Check (St M Diag)
open BodyHistory (bindRun)

/-- A reserved declaration can be filled without invalidating a
field or constructor already readable from the row. -/
def Unfilled : Check.DefKind → Bool
  | .variant (_ :: _) | .struct (_ :: _) => false
  | _ => true

def Reserved (rows : Array Check.TypeDef) (i : Nat) (k : String) : Prop :=
  ∃ kind, rows[i]? = some ⟨k,kind⟩ ∧ Unfilled kind = true

structure Owners (s : St) : Prop where
  empty : s.ctors = {}
  named : ∀ k i, s.names.get? k = some (.def_ i) →
    Reserved s.types i k

variable {s t : St} {α β : Type} {f : M α} {k : α → M β}

/-- The name and slot are installed together. Later declarations can
neither overwrite the name nor reuse the slot. -/
def VariantSlot (s : St) (key : String) :=
  ∃ i, s.names.get? key = some (.def_ i) ∧ s.types[i]? = some ⟨key,.variant []⟩

private structure OwnerStage (s : St) (keys : String → Prop) : Prop extends Owners s where
  pinned : ∀ k, keys k → VariantSlot s k

private def Keeps (f : M α) := ∀ ⦃s t a keys⦄, OwnerStage s keys → f.run s = .ok (a,t) → OwnerStage t keys

private theorem keepBind (h : Keeps f) (g : ∀ a, Keeps (k a)) : Keeps (f >>= k) := by
  intro s t a keys pre run
  obtain ⟨x,z,first,last⟩ := bindRun run
  exact g x (h pre first) last

private theorem keepLoop {xs : List α} {init : β} {f : α → β → M (ForInStep β)}
    (one : ∀ a b, Keeps (f a b)) : Keeps (forIn xs init f) := by
  intro s t a keys pre run
  induction xs generalizing s init with
  | nil => rw [List.forIn_nil] at run; cases run; exact pre
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,z,first,last⟩ := bindRun run
    have post := one x init pre first
    cases r with
    | done => cases last; exact post
    | yield => exact ih post last

private theorem keepUnit {i} (h : Keeps f) : Keeps (Check.inUnit i f) := by
  intro s t a keys pre run
  obtain ⟨z,ok,rfl⟩ := inUnitEffect run
  have inside := h (s := {s with cur := i}) ⟨⟨pre.empty,pre.named⟩,pre.pinned⟩ ok
  exact ⟨⟨inside.empty,inside.named⟩,inside.pinned⟩

private theorem keepFields {s t : St} {keys} (h : OwnerStage s keys) (x : t.ctors = s.ctors)
    (y : t.names = s.names) (z : t.types = s.types) : OwnerStage t keys :=
  ⟨⟨x.trans h.empty,by rw [y,z]; exact h.named⟩,by
    unfold VariantSlot; rw [y,z]; exact h.pinned⟩

private theorem keepName {x : Ident} {d : Check.TypeName} {s t : St}
    {keys} (h : OwnerStage s keys)
    (new : ∀ i, d = .def_ i →
      Reserved s.types i (s.units[s.cur]!.pre ++ x.text))
    (run : (Check.declareTypeName x d).run s = .ok ((),t)) : OwnerStage t keys := by
  unfold Check.declareTypeName at run
  split at run
  · contradiction
  simp only [Check.q,Check.unit,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run
  split at run
  · contradiction
  rename_i fresh
  cases run
  refine ⟨⟨h.empty,?_⟩,?_⟩
  case refine_2 =>
    intro key mem
    obtain ⟨i,hit,pos⟩ := h.pinned _ mem
    refine ⟨i,?_,pos⟩
    rw [Std.HashMap.get?_insert]
    split
    · rename_i eq
      rw [← eq_of_beq eq] at hit
      exact (fresh (Std.HashMap.contains_eq_isSome_getElem?.trans (by
        rw [← Std.HashMap.get?_eq_getElem?,hit]; rfl))).elim
    exact hit
  intro k i hit
  rw [Std.HashMap.get?_insert] at hit
  split at hit
  · rename_i eq; rw [← eq_of_beq eq]; exact new i (Option.some.inj hit)
  · exact h.named k i hit

private theorem declareRow {x : Ident} {kind : Check.DefKind} {f : Nat → M β}
    (blank : Unfilled kind = true) (rest : ∀ i, Keeps (f i)) :
    Keeps (do
      let id ← Check.pushType ⟨← Check.q x.text,kind⟩
      Check.declareTypeName x (.def_ id)
      f id) := by
  intro s t a keys h run
  obtain ⟨name,_,read,next⟩ := bindRun run
  cases read
  obtain ⟨id,_,push,tail⟩ := bindRun next
  cases push
  obtain ⟨⟨⟩,_,put,done⟩ := bindRun tail
  apply rest _ (keepName _ _ put) done
  · refine ⟨⟨h.empty,?_⟩,?_⟩
    case refine_2 =>
      intro key mem
      obtain ⟨i,hit,pos⟩ := h.pinned _ mem
      have lt := (Array.getElem?_eq_some_iff.mp pos).choose
      refine ⟨i,hit,?_⟩
      rw [Array.getElem?_push_lt lt,← Array.getElem?_eq_getElem lt]
      exact pos
    intro k j hit
    obtain ⟨prev,pos,empty⟩ := h.named k j hit
    refine ⟨prev,?_,empty⟩
    rw [Array.getElem?_push_lt (Array.getElem?_eq_some_iff.mp pos).choose]
    rwa [← Array.getElem?_eq_getElem (Array.getElem?_eq_some_iff.mp pos).choose]
  · rintro i eq; cases eq
    exact ⟨kind,Array.getElem?_push_size,blank⟩

private theorem declareAlias {x target u} : Keeps (Check.declareTypeName x (.alias target u)) := by
  rintro s t ⟨⟩ keys h run
  exact keepName h (by intros; contradiction) run

private theorem keepRead : Keeps Check.unit := by intro s t a keys h e; cases e; exact h
private theorem keepQ {x} : Keeps (Check.q x) := by intro s t a keys h e; cases e; exact h
private theorem keepGet : Keeps (get : M St) := by intro s t a keys h e; cases e; exact h
private theorem keepPure {x : α} : Keeps (pure x) := by intro s t a keys h e; cases e; exact h
private theorem keepFail {e : Diag} : Keeps (throw e : M α) := by intro s t a keys h r; contradiction
private theorem keepModify {f : St → St}
    (e : ∀ s, (f s).ctors = s.ctors ∧ (f s).names = s.names ∧ (f s).types = s.types) :
    Keeps (modify f : M Unit) := by
  intro s t a keys h r; cases r
  exact keepFields h (e s).1 (e s).2.1 (e s).2.2
private theorem keepIf {p : Prop} [Decidable p] {lhs rhs : M α}
    (l : Keeps lhs) (r : Keeps rhs) : Keeps (if p then lhs else rhs) := by split <;> assumption

open Lean Meta Elab Tactic in
private partial def ownerStep (g : MVarId) : TacticM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isAppOf ``Eq then return ← g.refl
  if t.isForall then return ← ownerStep (← g.intro1).2
  let mut e := t.appArg!.headBeta
  while e.isLet do e := (e.letBody!.instantiate1 e.letValue!).headBeta
  let g ← g.change (mkApp t.appFn! e)
  let n := e.getAppFn.constName?.getD .anonymous
  if n == ``modify then
    let [m] ← g.applyConst ``keepModify | throwError "unexpected goals"
    let (_,m) ← m.intro1
    let [x,y] ← m.applyConst ``And.intro | throwError "unexpected goals"
    x.refl
    for z in ← y.applyConst ``And.intro do z.refl
    return
  let gs ← if (← matchMatcherApp? e).isSome then Split.splitMatch g e
    else if n == ``Bind.bind && e.appFn!.appArg!.isAppOf ``Check.q then (g.applyConst ``declareRow <|> g.applyConst ``keepBind)
    else g.applyConst (← match n with
      | ``Check.declareTypeName => pure ``declareAlias
      | ``Check.q => pure ``keepQ
      | ``Check.unit => pure ``keepRead
      | ``Bind.bind => pure ``keepBind
      | ``MonadState.get => pure ``keepGet
      | ``Pure.pure => pure ``keepPure
      | ``ite => pure ``keepIf
      | ``Check.inUnit => pure ``keepUnit
      | ``ForIn.forIn => pure ``keepLoop
      | ``MonadExcept.throw | ``Check.err => pure ``keepFail
      | _ => throwError "owners: {n}\n{g}")
  for m in gs do ownerStep m

open Lean Elab Tactic in
elab "check_owners" : tactic => do
  ownerStep (← getMainGoal)
  replaceMainGoal []

theorem declaredOwners {a} (pre : Owners s) (run : Check.declareTypes.run s = .ok (a,t)) :
    Owners t := by
  suffices Keeps Check.declareTypes from (this (keys := fun _ => False) ⟨pre,by simp⟩ run).toOwners
  unfold Check.declareTypes Check.declareGeneric Check.givenType Check.modelHasInductive
  check_owners


def VariantName (units : Array Check.SrcUnit) (key : String) :=
  ∃ i ∈ List.range units.size, ∃ x : TypeItem, Item.type x ∈ units[i]!.file.items ∧
    x.typeParams.isEmpty = true ∧ (∃ ds, x.def_ = .variant ds) ∧
    key = units[i]!.pre ++ x.name.text

private theorem through {xs : List α} {init out : β} {f : α → β → M (ForInStep β)}
    {x : α} {key : String} (mem : x ∈ xs) (pre : Owners s)
    (run : (forIn xs init f).run s = .ok (out,t))
    (keeps : ∀ a b, Keeps (f a b))
    (next : ∀ a b u z r, (f a b).run u = .ok (r,z) →
      (∃ v, r = .yield v) ∧ z.units = u.units ∧ z.cur = u.cur)
    (here : ∀ b u z r, Owners u → u.units = s.units → u.cur = s.cur →
      (f x b).run u = .ok (r,z) → VariantSlot z key) : VariantSlot t key := by
  induction xs generalizing s init with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,z,first,last⟩ := bindRun run
    obtain ⟨⟨v,rfl⟩,units,cur⟩ := next a init _ _ _ first
    have post := (keeps _ _ (keys := fun _ => False) ⟨pre,by simp⟩ first).toOwners
    rcases List.mem_cons.mp mem with rfl | rest
    · have pinned : OwnerStage z (· = key) := ⟨post,fun k eq => eq.symm ▸ here _ _ _ _ pre rfl rfl first⟩
      exact (keepLoop keeps pinned last).pinned _ rfl
    exact ih rest post last fun b u z r ok hu hc => here b u z r ok (hu.trans units) (hc.trans cur)

set_option maxHeartbeats 2500000 in
theorem declaredVariant {key a} (pre : Owners s) (run : Check.declareTypes.run s = .ok (a,t))
    (name : VariantName t.units key) : VariantSlot t key := by
  have same := (Safe.declareTypes _ (.refl _) run).input
  rw [show t.units = s.units from congrArg BodyLimits.Cache.Source.units same] at name
  obtain ⟨i,inside,x,member,plain,⟨ds,variant⟩,rfl⟩ := name
  unfold Check.declareTypes at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨given,b,atoms,tail⟩ := bindRun run
  clear run
  have pass : Progress true s b := by
    refine (show Safe _ from ?_).progress atoms
    checker_effect
  have units := (pass.tables rfl).units
  have start : Owners b :=
    (show Keeps _ from by check_owners) (keys := fun _ => False) ⟨pre,by simp⟩ atoms |>.toOwners
  rw [StateT.run_bind,StateT.run_get,pure_bind] at tail
  obtain ⟨gs,mid,loop,last⟩ := bindRun tail
  clear tail
  dsimp only at last loop
  split at last
  · contradiction
  cases last
  rw [← units] at inside member ⊢
  refine through inside start loop ?_ ?_ ?_
  · intro i gs
    unfold Check.declareGeneric Check.givenType Check.modelHasInductive
    check_owners
  · intro i gs u z r h
    obtain ⟨_,_,inner,last⟩ := bindRun h
    cases last
    have after : Progress false u z := by
      refine (show ∀ q, From false q _ from ?_) u (.refl _) inner
      checker_effect
    exact ⟨⟨_,rfl⟩,congrArg BodyLimits.Cache.Source.units after.input,after.cur⟩
  intro acc u z r ok us _ run
  obtain ⟨v,_,inner,last⟩ := bindRun run
  cases last
  obtain ⟨y,body,rfl⟩ := inUnitEffect inner
  obtain ⟨_,_,read,items⟩ := bindRun body
  cases read
  obtain ⟨_,_,loopItems,ret⟩ := bindRun items
  cases ret
  change VariantSlot y _
  rw [← us] at member ⊢
  refine through member (s := {u with cur := i}) ⟨ok.empty,ok.named⟩ loopItems ?_ ?_ ?_
  · intro a gs
    unfold Check.declareGeneric Check.givenType Check.modelHasInductive
    check_owners
  · intro a gs w q v hit
    have after : Progress false w q := by
      refine (show ∀ p, From false p _ from ?_) w (.refl _) hit
      checker_effect
    refine ⟨?_,congrArg BodyLimits.Cache.Source.units after.input,after.cur⟩
    clear atoms loop loopItems inner body items after
    cases a <;> dsimp only at hit
    all_goals repeat' first | (solve | cases hit; exact ⟨_,rfl⟩) | contradiction | split at hit |
      (obtain ⟨_,_,_,hit⟩ := bindRun hit)
  intro before w q v _ hu cur hit
  clear atoms loop loopItems inner body items
  dsimp only at hit
  simp only [plain, Bool.not_true, Bool.false_eq_true, ↓reduceIte, variant] at hit
  obtain ⟨_,_,key,next⟩ := bindRun hit
  cases key
  obtain ⟨_,_,push,tail⟩ := bindRun next
  cases push
  obtain ⟨_,_,put,done⟩ := bindRun tail
  unfold Check.declareTypeName at put
  split at put
  · contradiction
  simp only [Check.q,Check.unit,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at put
  split at put
  · contradiction
  cases put
  cases done
  change w.units = u.units at hu
  change w.cur = i at cur
  refine ⟨w.types.size,?_,?_⟩
  · simp [hu,cur]
  · simp [hu,cur]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Pass
