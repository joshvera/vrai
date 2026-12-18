import Pipeline.Surface.Tr.Whole.Records.BodyExprCache
import Pipeline.Surface.Tr.Whole.Records.BodyRecordPublication

/-! F0019, #440. Recover the atom table at a constant visit from
the original declaration pass, including through earlier assignments. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.AtomTable
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
open BodyLayout.ConstantRows

/-- The declaration pass on the same input supplies all atom entries. -/
def Declared (s : St) : Prop :=
  ∃ a, Check.declareTypes.run (BodyEntry.recordingStart s) = .ok ((),a) ∧ s.atoms = a.atoms

private abbrev Stable {α : Type} (f : M α) := Lexical.Keeps Declared f

variable {α : Type} {f : M α}

private theorem discardResult (h : Stable f) : Stable (Functor.discard f) := by
  change Stable ((fun _ => PUnit.unit) <$> f)
  rw [← bind_pure_comp]
  exact BodyExpr.Lexical.seq h fun _ => BodyExpr.Lexical.ret

private theorem bound {s : St} {payload name}
    (ok : Declared s) : Stable (do
      let (key,after) ← liftM <| Check.recordBound s payload name
      set after
      return key : M String) := by
  intro b pre a z run
  obtain ⟨⟨_,_⟩,_,hit,next⟩ := bindRun run
  cases next
  cases eq : Check.recordBound s payload name with
  | error _ => rw [eq] at hit; contradiction
  | ok p =>
    rw [eq] at hit
    cases hit
    unfold Check.recordBound at eq
    dsimp only at eq
    split at eq
    · contradiction
    split at eq
    · split at eq <;> first | contradiction | (cases eq; exact ok)
    · cases eq; exact ok

open Lean Meta Elab Tactic
open BodyExpr.Lexical

private def action (g : MVarId) (e : Lean.Expr) (n : Name) :
    TacticM (Option (List MVarId)) := do
  if n == ``Bind.bind && e.appFn!.appArg!.isAppOf ``liftM then
    return some (← g.applyConst ``bound)
  let rule ← match n with
    | ``Bind.bind => pure <| if e.appFn!.appArg!.isAppOf ``MonadState.get then ``Lexical.read else ``seq
    | ``Functor.discard => pure ``discardResult
    | ``Pure.pure => pure ``ret
    | ``MonadState.get => pure ``query
    | ``MonadStateOf.set => pure ``replaceState
    | ``MonadExcept.throw | ``Check.err | ``Check.bad => pure ``Lexical.failure
    | ``MonadExcept.tryCatch => pure ``attempt
    | ``ite => pure ``either
    | ``dite => pure ``dependent
    | ``modify => pure ``changeState
    | ``ForIn.forIn => do
      let xs ← inferType e.appFn!.appFn!.appArg!
      pure <| if xs.isAppOf ``Array then ``arrayLoop
        else if xs.isConstOf ``Std.Legacy.Range then ``rangeLoop else ``loop
    | ``Array.mapM => pure ``arrayMap
    | ``List.mapM => pure ``listMap
    | ``Option.mapM => pure ``optMap
    | ``List.allM => pure ``allM
    | ``List.findM? => pure ``findM
    | _ => pure Name.anonymous
  if rule.isAnonymous then return none
  return some (← g.applyConst rule)

private def walk : BodyRecords.Publication.CheckerWalk where
  effect := ``Stable
  accepts t := t.isAppOf ``Stable || t.isAppOf ``Keeps
  action := action

elab "keep_atoms" : tactic => withMainContext do
  walk.prove (← getMainGoal)
  replaceMainGoal []

elab "atom_group" : tactic => withMainContext do
  walk.groupStep (← getMainGoal)
  replaceMainGoal []

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

private theorem showRows (t : Check.Ty) : Stable (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy] <;> keep_atoms

private theorem textRows (d : Nat) (e : _root_.Surface.Expr) :
    Stable (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; keep_atoms; done)
          | (simp only [Check.boundText.text]; keep_atoms)

private theorem finiteRows t xs n : Stable (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> keep_atoms

private theorem uncoveredRows (n : Nat) ts rows : Stable (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> keep_atoms

private theorem contextRows (n : Nat) e : Stable (Check.needsContextAt n e) := by
  induction n generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> keep_atoms

private theorem expressions (d : Nat) : checkerGroup% Stable Check.tyAt d := by
  induction d <;> atom_group

theorem throughTypes {s t keys} (steps : BodyLayout.ConstantRows.Visits checkType s keys t)
    (pre : Declared s) : Declared t := by
  have each (a k) : Stable (checkType a k) := by
    have checks := expressions checkDepth
    unfold checkType
    keep_atoms
  induction steps with
  | nil => exact pre
  | cons one _ ih => exact ih (each _ _ pre one)

theorem throughValues {s t keys} (steps : BodyLayout.ConstantRows.Visits checkValue s keys t)
    (pre : Declared s) : Declared t := by
  have each (a k) : Stable (checkValue a k) := by
    have checks := expressions checkDepth
    unfold checkValue
    keep_atoms
  induction steps with
  | nil => exact pre
  | cons one _ ih => exact ih (each _ _ pre one)

open BodyHistory.Pass (Safe)

/-- Seed the invariant at the one action that builds the label
table. The rest of the headers may allocate generic type rows. -/
theorem atHeaders {st t : St} (run : headers.run (BodyEntry.recordingStart st) = .ok ((),t)) :
    Declared t := by
  unfold headers at run
  obtain ⟨⟨⟩,a,types,rest⟩ := bindRun run
  have init := Safe.declareTypes _ (.refl _) types
  have pre : Declared a := ⟨a,by rw [BodyHistory.Index.sameInput init.input]; exact types,rfl⟩
  have after : Stable (do
      Check.declareConsts false
      Check.checkGivens
      Check.defineTypes
      Check.declareCallables
      Check.declareDerived
      Check.declareSpecs) := by
    have checks := expressions checkDepth
    keep_atoms
  exact after pre rest

open BodyHistory (History Phases recordingStartOfStable resolvedInputStability)

/-- Recover the actual declared table even for a value reached
via a chain of references from a different assignment unit. -/
theorem atVisit {st g model key item x} {h : History g model st} {p : Phases h}
    (visit : Visit st p.declared key item x) :
    ∃ a, Check.declareTypes.run (BodyEntry.recordingStart st) = .ok ((),a) ∧
      (entering visit.before item).atoms = a.atoms := by
  obtain ⟨a,types,same⟩ :=
    throughValues visit.prefixChecks (throughTypes visit.types (atHeaders visit.setup))
  have start := (BodyHistory.Pass.setupRun p.setup).1
  rw [recordingStartOfStable (w := h) (resolvedInputStability h)] at start
  have check := ((Safe.expr _ _).progress (b := true) visit.run).input
  have suffix := (visit.suffixChecks.progress valueSafe).input
  have stable : BodyHistory.Stable st visit.before :=
    Eq.trans (Eq.symm check) (Eq.trans (Eq.symm suffix) start)
  rw [BodyHistory.Index.sameInput stable] at types
  exact ⟨a,types,same⟩

/-- The row name comes from an actual abstract type declaration.
Its source item will distinguish this row from every definition
that writes a struct or variant kind. -/
def Row (st : St) (rows : Array Check.TypeDef) (id : Nat) : Prop :=
  ∃ u ∈ List.range st.units.size, ∃ x : TypeItem, Item.type x ∈ st.units[u]!.file.items ∧
    x.def_ = .atoms ∧ ∃ labels, rows[id]? = some ⟨st.units[u]!.pre ++ x.name.text,.atoms labels⟩

abbrev Labels := Std.HashMap String (List (Nat × Nat))

def Indexed (st : St) (rows : Array Check.TypeDef) (table : Labels) : Prop :=
  ∀ key id idx, (id,idx) ∈ table.getD key [] → Row st rows id

variable {st : St} {rows : Array Check.TypeDef} {table : Labels} {id idx : Nat}

theorem Indexed.push {row} (old : Indexed st rows table) :
    Indexed st (rows.push row) table := by
  intro key i j hit
  obtain ⟨u,lt,x,mem,kind,labels,pos⟩ := old key i j hit
  refine ⟨u,lt,x,mem,kind,labels,?_⟩
  have bound := (Array.getElem?_eq_some_iff.mp pos).choose
  rw [Array.getElem?_push_lt bound,← Array.getElem?_eq_getElem bound]
  exact pos

/-- A shared label appends a candidate without invalidating earlier
ones. No uniqueness of the label or of its index is required. -/
theorem Indexed.publish {key} (old : Indexed st rows table) (row : Row st rows id) :
    Indexed st rows (table.insert key (table.getD key [] ++ [(id,idx)])) := by
  intro name i j member
  rw [Std.HashMap.getD_insert] at member
  split at member
  · rcases List.mem_append.mp member with prev | last
    · exact old key i j prev
    cases List.mem_singleton.mp last
    exact row
  exact old name i j member

theorem Indexed.lookup {key entries} (old : Indexed st rows table)
    (found : table.get? key = some entries) (member : (id,idx) ∈ entries) :
    Row st rows id := by
  apply old key id idx
  rwa [Std.HashMap.getD_eq_getD_getElem?,← Std.HashMap.get?_eq_getElem?,found]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.AtomTable
