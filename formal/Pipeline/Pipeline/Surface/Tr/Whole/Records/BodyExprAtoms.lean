import Pipeline.Surface.Tr.Whole.Records.BodyExprCache
import Pipeline.Surface.Tr.Whole.Records.BodyRecordPublication
import Pipeline.Surface.Tr.Whole.Records.BodyExprGetterOwner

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
theorem atHeaders {st t : St} (run : BodyLayout.ConstantRows.headers.run (BodyEntry.recordingStart st) = .ok ((),t)) :
    Declared t := by
  unfold BodyLayout.ConstantRows.headers at run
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
  ∃ u ∈ List.range st.units.size, ∃ x : TypeItem, _root_.Surface.Item.type x ∈ st.units[u]!.file.items ∧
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

open BodyStmt.Log (forMembers)
open BodyHistory.Pass (inUnitEffect)

private def Stage (st : St) (u : Nat) (s : St) : Prop :=
  s.units = st.units ∧ s.cur = u ∧ Indexed st s.types s.atoms

elab "preserve_stage" : tactic => do
  Lexical.preserveProof ((``Indexed).getPrefix ++ `Rules) (fun goal => goal.assumption) (← getMainGoal)
  replaceMainGoal []

theorem Rules.q {p : St → Prop} {key} : Keeps p (Check.q key) := by
  intro _ pre _ _ run; cases run; exact pre

theorem Rules.unit {p : St → Prop} : Keeps p Check.unit := by
  intro _ pre _ _ run; cases run; exact pre

theorem Rules.givenType {p : St → Prop} {name} : Keeps p (Check.givenType name) := by
  unfold Check.givenType
  preserve_stage

theorem Rules.declareGeneric {p : St → Prop} {name params} :
    Keeps p (Check.declareGeneric name params) := by
  unfold Check.declareGeneric
  preserve_stage

private theorem nameOnly {u name kind} :
    Keeps (Stage st u) (Check.declareTypeName name kind) := by
  unfold Check.declareTypeName
  preserve_stage

private theorem reserved {s t : St} {u name kind idx}
    (pre : Stage st u s) (push : (Check.pushType ⟨name,kind⟩).run s = .ok (idx,t)) :
    Stage st u t := by
  cases push
  exact ⟨pre.1,pre.2.1,pre.2.2.push⟩

/-- Only a model-supplied atom declaration inserts labels. Each
insertion follows the fresh push and names the row it just allocated. -/
theorem allocation {s : St}
    (run : Check.declareTypes.run (BodyEntry.recordingStart st) = .ok ((),s)) :
    Indexed st s.types s.atoms := by
  unfold Check.declareTypes at run
  obtain ⟨_,_,read,next⟩ := bindRun run
  cases read
  obtain ⟨_,a,model,next⟩ := bindRun next
  have empty : Stage st 0 (BodyEntry.recordingStart st) := by
    refine ⟨rfl,rfl,?_⟩
    intro key id idx hit
    simp [BodyEntry.recordingStart] at hit
  have start : Stage st 0 a := by
    refine forMembers model empty ?_
    intro e _ _ _ _ _ h step
    dsimp only at step
    split at step
    · split at step
      · contradiction
      · cases step; exact h
    · cases step; exact h
  obtain ⟨_,_,read,next⟩ := bindRun next
  cases read
  obtain ⟨_,_,loop,last⟩ := bindRun next
  dsimp only at last
  split at last
  · contradiction
  cases last
  suffices Stage st 0 s from this.2.2
  refine forMembers loop start ?_
  intro u inRange _ b _ _ prev step
  rw [start.1] at inRange
  obtain ⟨_,_,inside,done⟩ := bindRun step
  cases done
  obtain ⟨endState,body,rfl⟩ := inUnitEffect inside
  obtain ⟨_,_,read,items⟩ := bindRun body
  cases read
  obtain ⟨_,_,loopItems,last⟩ := bindRun items
  cases last
  suffices Stage st u endState from ⟨this.1,prev.2.1,this.2.2⟩
  refine forMembers (P := Stage st u) loopItems ⟨prev.1,rfl,prev.2.2⟩ ?_
  intro i mem _ c _ z before one
  change i ∈ b.units[u]!.file.items at mem
  rw [prev.1] at mem
  cases i <;> dsimp only at one <;> try (cases one; exact before)
  case struct y =>
    split at one
    · refine (show Keeps (Stage st u) _ from ?_) before one; preserve_stage
    obtain ⟨_,_,read,tail⟩ := bindRun one
    cases read
    obtain ⟨_,_,push,tail⟩ := bindRun tail
    obtain ⟨⟨⟩,_,put,last⟩ := bindRun tail
    cases last
    exact nameOnly (reserved before push) put
  case type y =>
    split at one
    · refine (show Keeps (Stage st u) _ from ?_) before one; preserve_stage
    cases form : y.def_ <;> rw [form] at one <;> dsimp only at one
    case alias =>
      obtain ⟨_,_,read,tail⟩ := bindRun one
      cases read
      obtain ⟨⟨⟩,_,put,last⟩ := bindRun tail
      cases last
      exact nameOnly before put
    case variant =>
      obtain ⟨_,_,read,tail⟩ := bindRun one
      cases read
      obtain ⟨_,_,push,tail⟩ := bindRun tail
      obtain ⟨⟨⟩,_,put,last⟩ := bindRun tail
      cases last
      exact nameOnly (reserved before push) put
    case atoms =>
      obtain ⟨_,_,read,tail⟩ := bindRun one
      cases read
      split at tail
      · obtain ⟨⟨_,_⟩,_,given,tail⟩ := bindRun tail
        obtain ⟨⟨⟩,_,put,last⟩ := bindRun tail
        cases last
        exact nameOnly (Rules.givenType before given) put
      split at tail
      · obtain ⟨_,_,read,tail⟩ := bindRun tail
        cases read
        obtain ⟨_,_,push,tail⟩ := bindRun tail
        cases push
        obtain ⟨⟨⟩,_,put,tail⟩ := bindRun tail
        obtain ⟨_,_,atoms,last⟩ := bindRun tail
        cases last
        let P := fun t : St => Stage st u t ∧ Row st t.types c.types.size
        refine (show P z from ?_).1
        refine forMembers (P := P) atoms ?_ ?_
        · have keep : Keeps P (Check.declareTypeName y.name (.def_ c.types.size)) := by
            unfold Check.declareTypeName
            preserve_stage
          refine keep ?_ put
          refine ⟨⟨before.1,before.2.1,before.2.2.push⟩,u,inRange,y,mem,form,?_⟩
          simp only [Array.getElem?_push_size,before.1,before.2.1]
          exact ⟨_,rfl⟩
        · rintro ⟨_,_⟩ _ _ _ _ _ ⟨h,row⟩ action
          cases action
          exact ⟨⟨h.1,h.2.1,h.2.2.publish row⟩,row⟩
      · obtain ⟨_,_,_,tail⟩ := bindRun tail
        obtain ⟨_,_,_,tail⟩ := bindRun tail
        split at tail <;> contradiction

open BodyHistory

/-- The checker can fill only the row of the declaration whose key
it looked up. The selected key of an atom row belongs to its abstract
type item, so no struct or variant can fill it. -/
theorem Row.apart {s : St} {u other key target}
    (row : Row st s.types id) (owners : Pass.Owners s)
    (distinct : BodyLimits.Declaration.Distinct st)
    (lt : u ∈ List.range st.units.size) (mem : other ∈ st.units[u]!.file.items)
    (item : BodyLimits.Declaration.Key.typeName key ∈ Pass.itemKeys st.units[u]!.pre other)
    (writer : ∀ x : TypeItem, other = .type x → x.def_ ≠ .atoms)
    (hit : s.names.get? key = some (.def_ target)) : target ≠ id := by
  rintro rfl
  obtain ⟨v,inside,x,src,abstractType,labels,pos⟩ := row
  obtain ⟨_,reserved,_⟩ := owners.named _ _ hit
  rw [pos] at reserved
  cases reserved
  have same := GetterOwner.sameItem distinct inside src lt mem (.head _) item
  exact writer x same.2 abstractType

theorem Row.later {s t : St} (row : Row st s.types id) (later : Pass.Tables s t) :
    Row st t.types id := by
  obtain ⟨u,lt,x,mem,form,labels,hit⟩ := row
  exact ⟨u,lt,x,mem,form,labels,later.slot hit⟩

private structure Protected (st base : St) (id u : Nat) (s : St) : Prop where
  units : s.units = st.units
  cur : s.cur = u
  names : s.names = base.names
  row : Row st s.types id

variable {base s t : St} {u : Nat}

private theorem Protected.after {v} (pre : Protected st base id u s) (safe : Pass.Safe f)
    (run : f.run s = .ok (v,t)) : Protected st base id u t := by
  have step := safe.progress (b := true) run
  have later := step.tables rfl
  exact ⟨later.units.trans pre.units,step.cur.trans pre.cur,later.names.trans pre.names,
    pre.row.later later⟩

private theorem Protected.fill {target kind} (pre : Protected st base id u s)
    (apart : target ≠ id) (write : (Check.setKind target kind).run s = .ok ((),t)) :
    Protected st base id u t := by
  cases write
  refine ⟨pre.units,pre.cur,pre.names,?_⟩
  obtain ⟨v,lt,x,mem,form,labels,hit⟩ := pre.row
  refine ⟨v,lt,x,mem,form,labels,?_⟩
  rw [Array.getElem?_modify,ite_eq_right apart]
  exact hit

/-- A variant publishes constructors while checking the payloads.
Only its type rows and names are protected across those insertions. -/
private theorem Protected.payloads {ds : List _root_.Surface.CtorDecl} {cs x target}
    (pre : Protected st base id u s)
    (run : (forIn (ds.zip (List.range ds.length)) [] (Pass.extendVariant x target)).run s =
      .ok (cs,t)) : Protected st base id u t := by
  refine forMembers run pre ?_
  rintro ⟨_,_⟩ _ _ _ _ _ before step
  unfold Pass.extendVariant at step
  dsimp only at step
  split at step
  · contradiction
  split at step
  all_goals
    obtain ⟨_,_,field,tail⟩ := bindRun step
    have later := before.after (by checker_effect) field
    obtain ⟨_,_,read,next⟩ := bindRun tail
    cases read
    obtain ⟨_,_,write,done⟩ := bindRun next
    cases write; cases done
    exact ⟨later.units,later.cur,later.names,later.row⟩

/-- The only kind updates during definition are at different ids.
This follows the actual items, including generic struct lookups. -/
theorem Row.defined (row : Row st base.types id) (owners : Pass.Owners base)
    (distinct : BodyLimits.Declaration.Distinct st) (units : base.units = st.units)
    (run : Check.defineTypes.run base = .ok ((),t)) : Row st t.types id := by
  unfold Check.defineTypes at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟩,_,outer,last⟩ := bindRun run
  cases last
  suffices Protected st base id base.cur t from this.row
  refine forMembers (P := Protected st base id base.cur) outer ⟨units,rfl,rfl,row⟩ ?_
  intro v lt _ b _ _ prev step
  rw [units] at lt
  obtain ⟨⟨⟩,_,body,done⟩ := bindRun step
  cases done
  obtain ⟨endState,inside,rfl⟩ := inUnitEffect body
  obtain ⟨_,_,read,inside⟩ := bindRun inside
  cases read
  obtain ⟨⟨⟩,_,items,done⟩ := bindRun inside
  cases done
  suffices Protected st base id v endState from ⟨this.units,prev.cur,this.names,this.row⟩
  refine forMembers (P := Protected st base id v) items
    ⟨prev.units,rfl,prev.names,prev.row⟩ ?_
  intro i mem _ c _ _ before one
  change i ∈ b.units[v]!.file.items at mem
  rw [prev.units] at mem
  cases i <;> dsimp only at one <;> try (cases one; exact before)
  case struct x =>
    obtain ⟨_,_,get,after⟩ := bindRun one
    cases get
    obtain ⟨_,_,read,after⟩ := bindRun after
    cases read
    split at after
    · rename_i target hit
      rw [before.names,before.units,before.cur] at hit
      have apart := row.apart owners distinct lt mem (.head _) (by intros; contradiction) hit
      obtain ⟨_,_,fields,after⟩ := bindRun after
      obtain ⟨⟨⟩,_,write,after⟩ := bindRun after
      have keep := (before.after (Safe.fields _) fields).fill apart write
      split at after
      · obtain ⟨⟨⟩,_,mark,done⟩ := bindRun after
        cases done
        exact keep.after (by checker_effect) mark
      · cases after; exact keep
    · cases after; exact before
  case type x =>
    split at one
    · cases one; exact before
    split at one
    · rename_i ds variant
      obtain ⟨_,_,get,after⟩ := bindRun one
      cases get
      obtain ⟨_,_,read,after⟩ := bindRun after
      cases read
      split at after
      · rename_i target hit
        rw [before.names,before.units,before.cur] at hit
        have apart := row.apart owners distinct lt mem (.head _) (by
          intro y eq; cases eq; simp [variant]) hit
        obtain ⟨_,_,loop,next⟩ := bindRun after
        obtain ⟨⟨⟩,_,write,done⟩ := bindRun next
        cases done
        exact (before.payloads (x := x.name) (ds := ds) (target := target) loop).fill apart write
      · cases after; exact before
    · obtain ⟨_,_,read,done⟩ := bindRun one
      cases done
      exact before.after (Safe.namedType _) read
    · cases one; exact before

/-- Recover the final atom kind from the checked candidate at the
assignment. The type definitions and the committed visit share one
declaration pass on the same input. -/
theorem finalRow {rs : BodyLimits.RequestRoots st} {g model key item x label entries}
    {h : History g model st} {p : Phases h}
    (visit : BodyLayout.ConstantRows.Visit st p.declared key item x)
    (selected : BodyLimits.roots st = .ok rs)
    (found : (entering visit.before item).atoms.get? label = some entries)
    (member : (id,idx) ∈ entries) :
    ∃ name labels, st.types[id]? = some ⟨name,.atoms labels⟩ := by
  obtain ⟨a,types,same⟩ := atVisit visit
  rw [same] at found
  have row := (allocation types).lookup found member
  have setup := p.setup
  rw [recordingStartOfStable (w := h) (resolvedInputStability h)] at setup
  unfold declarations at setup
  obtain ⟨_,_,again,next⟩ := bindRun setup
  rw [types] at again
  cases again
  obtain ⟨⟨⟩,b,consts,next⟩ := bindRun next
  obtain ⟨⟨⟩,c,givens,next⟩ := bindRun next
  obtain ⟨⟨⟩,d,defs,next⟩ := bindRun next
  obtain ⟨⟨⟩,_,calls,next⟩ := bindRun next
  obtain ⟨_,_,derived,next⟩ := bindRun next
  obtain ⟨_,_,specs,finish⟩ := bindRun next
  have initial : Pass.Owners (BodyEntry.recordingStart st) :=
    ⟨rfl,by intro k i hit; simp [BodyEntry.recordingStart] at hit⟩
  have owners := Pass.beforeDefinition initial types consts givens
  have pre := (Pass.installConstants consts).2.2.2.2.trans (Safe.checkGivens.tables givens)
  have post := (Pass.declare calls).tables.trans ((Safe.declareDerived.tables derived).trans
    ((Safe.declareSpecs.tables specs).trans ((Safe.defineConsts.tables finish).trans
      (Pass.intervals p).total.toTables)))
  have units : c.units = st.units := (post.units.trans
    (congrArg BodyLimits.Cache.Source.units (Safe.defineTypes _ (.refl _) defs).input)).symm
  have filled := (row.later pre).defined owners.1 (BodyLimits.roots_distinctDeclarations selected)
    units defs
  obtain ⟨_,_,_,_,_,labels,hit⟩ := filled.later post
  exact ⟨_,labels,hit⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.AtomTable
