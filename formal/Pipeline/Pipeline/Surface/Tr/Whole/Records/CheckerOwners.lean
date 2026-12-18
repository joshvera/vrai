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

private def Keeps (f : M α) := ∀ ⦃s t a⦄, Owners s → f.run s = .ok (a,t) → Owners t

private theorem keepBind (h : Keeps f) (g : ∀ a, Keeps (k a)) : Keeps (f >>= k) := by
  intro s t a pre run
  obtain ⟨x,z,first,last⟩ := bindRun run
  exact g x (h pre first) last

private theorem keepLoop {xs : List α} {init : β} {f : α → β → M (ForInStep β)}
    (one : ∀ a b, Keeps (f a b)) : Keeps (forIn xs init f) := by
  intro s t a pre run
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
  intro s t a pre run
  obtain ⟨z,ok,rfl⟩ := inUnitEffect run
  have inside := h (s := {s with cur := i}) ⟨pre.empty,pre.named⟩ ok
  exact ⟨inside.empty,inside.named⟩

private theorem keepFields {s t : St} (h : Owners s) (x : t.ctors = s.ctors)
    (y : t.names = s.names) (z : t.types = s.types) : Owners t :=
  ⟨x.trans h.empty,by rw [y,z]; exact h.named⟩

private theorem keepName {x : Ident} {d : Check.TypeName} {s t : St}
    (h : Owners s)
    (new : ∀ i, d = .def_ i →
      Reserved s.types i (s.units[s.cur]!.pre ++ x.text))
    (run : (Check.declareTypeName x d).run s = .ok ((),t)) : Owners t := by
  unfold Check.declareTypeName at run
  split at run
  · contradiction
  simp only [Check.q,Check.unit,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run
  split at run
  · contradiction
  cases run
  refine ⟨h.empty,?_⟩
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
  intro s t a h run
  obtain ⟨name,_,read,next⟩ := bindRun run
  cases read
  obtain ⟨id,_,push,tail⟩ := bindRun next
  cases push
  obtain ⟨⟨⟩,_,put,done⟩ := bindRun tail
  apply rest _ (keepName _ _ put) done
  · refine ⟨h.empty,?_⟩
    intro k j hit
    obtain ⟨prev,pos,empty⟩ := h.named k j hit
    refine ⟨prev,?_,empty⟩
    rw [Array.getElem?_push_lt (Array.getElem?_eq_some_iff.mp pos).choose]
    rwa [← Array.getElem?_eq_getElem (Array.getElem?_eq_some_iff.mp pos).choose]
  · rintro i eq; cases eq
    exact ⟨kind,Array.getElem?_push_size,blank⟩

private theorem declareAlias {x target u} : Keeps (Check.declareTypeName x (.alias target u)) := by
  rintro s t ⟨⟩ h run
  exact keepName h (by intros; contradiction) run

private theorem keepRead : Keeps Check.unit := by intro s t a h e; cases e; exact h
private theorem keepQ {x} : Keeps (Check.q x) := by intro s t a h e; cases e; exact h
private theorem keepGet : Keeps (get : M St) := by intro s t a h e; cases e; exact h
private theorem keepPure {x : α} : Keeps (pure x) := by intro s t a h e; cases e; exact h
private theorem keepFail {e : Diag} : Keeps (throw e : M α) := by intro s t a h r; contradiction
private theorem keepModify {f : St → St}
    (e : ∀ s, (f s).ctors = s.ctors ∧ (f s).names = s.names ∧ (f s).types = s.types) :
    Keeps (modify f : M Unit) := by
  intro s t a h r; cases r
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
  suffices Keeps Check.declareTypes from this pre run
  unfold Check.declareTypes Check.declareGeneric Check.givenType Check.modelHasInductive
  check_owners

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Pass
