import Pipeline.Surface.Tr.Whole.Records.BodyConstantFrame
import Pipeline.Surface.Tr.Whole.Records.CheckerIndexModel

/-! F0019, #440. Both passes in defineConsts collect errors and keep
going. An empty diagnostic list forces every type check to commit
and the same list of keys to reach the assignment checks. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
open _root_.Surface
open _root_.Surface.Check (M St Diag)
open BodyHistory BodyHistory.Pass

inductive Visits (check : St → String → M Unit) : St → List String → St → Prop where
  | nil : Visits check s [] s
  | cons (one : (check s k).run s = .ok ((),u)) (rest : Visits check u ks t) :
      Visits check s (k::ks) t

variable {s t : St}

def checkType (s : St) (k : String) : M Unit := do
  let d := s.consts.get! k
  let _ ← Check.inUnit d.unit (Check.constTy k d.item.name.span)

def checkValue (s : St) (k : String) : M Unit := do
  let d := s.consts.get! k
  if let some v := d.value then
    Check.inUnit d.valueUnit do
      let _ ← Check.withBody (Check.freshBody (.const d.fromModel))
        (Check.expr v (some (s.constTys.get! k)))

private abbrev TypePass := List Diag × List String

private def typeStep (k : String) (acc : TypePass) : M (ForInStep TypePass) := do
  let d := (← get).consts.get! k
  match ← Check.collect (do let _ ← Check.inUnit d.unit (Check.constTy k d.item.name.span)) with
  | some e => return .yield (acc.1 ++ [e],acc.2)
  | none => return .yield (acc.1,acc.2 ++ [k])

private def valueStep (k : String) (errors : List Diag) : M (ForInStep (List Diag)) := do
  let d := (← get).consts.get! k
  let t := (← get).constTys.get! k
  if let some v := d.value then
    if let some e ← Check.collect (Check.inUnit d.valueUnit do
        let _ ← Check.withBody (Check.freshBody (.const d.fromModel)) (Check.expr v (some t))) then
      return .yield (errors ++ [e])
  return .yield errors

private theorem loops (run : Check.defineConsts.run s = .ok ([],t)) :
    ∃ r u, (forIn s.constOrder ([],[]) typeStep).run s = .ok (r,u) ∧
      (forIn r.2 r.1 valueStep).run u = .ok ([],t) := by
  unfold Check.defineConsts at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨r,u,types,run⟩ := bindRun run
  obtain ⟨xs,z,vals,rest⟩ := bindRun run
  cases rest
  exact ⟨r,u,types,vals⟩

private theorem commit {f : M Unit} (run : (Check.collect f).run s = .ok (none,t)) :
    f.run s = .ok ((),t) := by
  rw [collected] at run
  cases h : f.run s with
  | error => rw [h] at run; cases run
  | ok p => obtain ⟨⟨⟩,z⟩ := p; rw [h] at run; cases run; rfl

private theorem cleanTypes {ks out es acc}
    (run : (forIn ks (es,acc) typeStep).run s = .ok (([],out),t)) :
    es = [] ∧ out = acc ++ ks ∧ Visits checkType s ks t := by
  induction ks generalizing s es acc with
  | nil => rw [List.forIn_nil] at run; cases run; exact ⟨rfl,by simp,.nil⟩
  | cons k ks ih =>
    rw [List.forIn_cons] at run
    obtain ⟨step,u,first,rest⟩ := bindRun run
    unfold typeStep at first
    rw [StateT.run_bind,StateT.run_get,pure_bind] at first
    obtain ⟨d,v,one,last⟩ := bindRun first
    cases d with
    | some err =>
      cases last
      have bad := (ih rest).1
      simp at bad
    | none =>
      cases last
      obtain ⟨clean,same,more⟩ := ih rest
      refine ⟨clean,by simpa using same,.cons ?_ more⟩
      change (Check.collect (checkType s k)).run s = _ at one
      exact commit one

private theorem cleanValues {ks es}
    (run : (forIn ks es valueStep).run s = .ok ([],t)) :
    es = [] ∧ Visits checkValue s ks t := by
  induction ks generalizing s es with
  | nil => rw [List.forIn_nil] at run; cases run; exact ⟨rfl,.nil⟩
  | cons k ks ih =>
    rw [List.forIn_cons] at run
    obtain ⟨step,u,first,rest⟩ := bindRun run
    simp only [valueStep,StateT.run_bind,StateT.run_get,pure_bind] at first
    split at first
    · rename_i v val
      obtain ⟨⟨d,w⟩,one,last⟩ := bindResult first
      cases d with
      | some err =>
        cases last
        have bad := (ih rest).1
        simp at bad
      | none =>
        cases last
        have next := ih rest
        refine ⟨next.1,.cons ?_ next.2⟩
        simp only [checkValue,val]
        exact commit one
    · cases first
      have next := ih rest
      refine ⟨next.1,.cons ?_ next.2⟩
      simp only [checkValue]
      rfl

theorem passes (run : Check.defineConsts.run s = .ok ([],t)) :
    ∃ u, Visits checkType s s.constOrder u ∧ Visits checkValue u s.constOrder t := by
  obtain ⟨⟨es,keys⟩,u,first,last⟩ := loops run
  obtain ⟨rfl,vals⟩ := cleanValues last
  obtain ⟨_,same,tys⟩ := cleanTypes first
  exact ⟨u,tys,by simpa [same] using vals⟩

theorem Visits.cut {f ks k} (visits : Visits f s ks t) (hit : k ∈ ks) :
    ∃ ls rs a b, ks = ls ++ k :: rs ∧ Visits f s ls a ∧
      (f a k).run a = .ok ((),b) ∧ Visits f b rs t := by
  induction visits with
  | nil => contradiction
  | @cons s x a xs t one rest ih =>
    rcases List.mem_cons.mp hit with rfl | later
    · exact ⟨[],xs,s,a,rfl,.nil,one,rest⟩
    obtain ⟨ls,rs,b,z,rfl,pre,check,post⟩ := ih later
    exact ⟨x::ls,rs,b,z,rfl,.cons one pre,check,post⟩

theorem Visits.progress {f ks} (visits : Visits f s ks t)
    (safe : ∀ a k, Pass.Safe (f a k)) : Progress true s t := by
  induction visits with
  | nil => exact .refl _
  | cons one _ ih => exact ((safe _ _).progress one).trans ih

theorem typeSafe (a : St) (k : String) : Pass.Safe (checkType a k) := by
  unfold checkType
  checker_effect

theorem valueSafe (a : St) (k : String) : Pass.Safe (checkValue a k) := by
  unfold checkValue
  checker_effect

def entering (s : St) (row : Check.ConstDef) : St :=
  {s with cur := row.valueUnit, body := Check.freshBody (.const row.fromModel)}

theorem expression {k row x}
    (found : s.consts.get? k = some row) (val : row.value = some x)
    (run : (checkValue s k).run s = .ok ((),t)) :
    ∃ v z, (Check.expr x (some (s.constTys.get! k))).run (entering s row) = .ok (v,z) ∧
      t = {z with cur := s.cur, body := s.body} := by
  have hit : s.consts.get! k = row := by
    rw [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_get!_getElem?,
      ← Std.HashMap.get?_eq_getElem?,found]
    rfl
  simp only [checkValue,hit,val] at run
  obtain ⟨u,inside,rfl⟩ := inUnitEffect run
  obtain ⟨v,z,body,done⟩ := bindRun inside
  cases done
  simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,StateT.run_pure] at body
  obtain ⟨⟨y,b⟩,good,last⟩ := bindResult body
  cases last
  change (tryCatch ((Check.expr x (some (s.constTys.get! k))).run (entering s row)) _) = .ok (y,b) at good
  cases eq : (Check.expr x (some (s.constTys.get! k))).run (entering s row) with
  | error _ => rw [eq] at good; contradiction
  | ok p => cases p; rw [eq] at good; cases good; exact ⟨_,_,rfl,rfl⟩

/-- The two lists run in the same order. Preserve both sides of the
value check for the later recording-slot and index arguments. -/
structure Visit (st declared : St) (k : String) (row : Check.ConstDef) (x : Expr) where
  start : St
  middle : St
  before : St
  after : St
  left : List String
  right : List String
  result : Check.V
  setup : headers.run (BodyEntry.recordingStart st) = .ok ((),start)
  order : start.constOrder = left ++ k :: right
  types : Visits checkType start start.constOrder middle
  prefixChecks : Visits checkValue middle left before
  lookup : before.consts.get? k = some row
  run : (Check.expr x (some (before.constTys.get! k))).run (entering before row) = .ok (result,after)
  suffixChecks : Visits checkValue {after with cur := before.cur, body := before.body} right declared

theorem committed {g m st k row x} {w : History g m st} (p : Phases w)
    (found : st.consts.get? k = some row) (val : row.value = some x) :
    Nonempty (Visit st p.declared k row x) := by
  obtain ⟨j,_,setup,run,mem,hit,_⟩ := assignment p found
  obtain ⟨mid,tys,vals⟩ := passes run
  obtain ⟨ls,rs,a,b,order,pre,check,post⟩ := vals.cut mem
  have before : a.consts.get? k = some row := by
    rw [(pre.progress valueSafe).constants,(tys.progress typeSafe).constants,hit]
  obtain ⟨v,z,inside,rfl⟩ := expression before val check
  exact ⟨⟨j,mid,a,z,ls,rs,v,setup,order,tys,pre,before,inside,post⟩⟩

open BodyHistory.Index

theorem Visits.index {f keys} (h : Visits f s keys t)
    (safe : ∀ a k, State (extent a) a → Index.Safe (extent a) (f a k))
    (valid : State (extent s) s) : State (extent t) t := by
  induction h with
  | nil => exact valid
  | cons one _ ih => exact ih ((safe _ _ valid) (Extent.refl _) valid one).2.1

/-- Type definitions fill reserved rows and registration uses the resulting
declaration environment. Both steps require the actual recording prefix. -/
theorem headersValid {st : St} (run : headers.run (BodyEntry.recordingStart st) = .ok ((),s)) :
    State (extent s) s := by
  unfold headers at run
  obtain ⟨⟨⟩,_,types,rest⟩ := bindRun run
  obtain ⟨⟨⟩,_,consts,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,_,givens,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,_,defs,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,_,calls,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,_,derived,specs⟩ := bindRun rest
  have valid := registrationInput types consts givens defs
  have env := registrationEnv types consts givens defs
  obtain ⟨_,registered⟩ := Index.Safe.declareCallables env valid calls
  obtain ⟨_,ready,_⟩ := Index.Safe.declareDerived (Extent.refl _) registered derived
  exact (Index.Safe.declareSpecs (Extent.refl _) ready specs).2.1

theorem Visit.prefixIndex {st declared k row x} (v : Visit st declared k row x) :
    State (extent v.before) v.before := by
  have start := headersValid v.setup
  apply v.prefixChecks.index
  · intro a key valid
    unfold checkValue
    checker_index
  apply v.types.index _ start
  intro a key valid
  unfold checkType
  checker_index

theorem Visit.indices {st declared k row x} (v : Visit st declared k row x) :
    State (extent (entering v.before row)) (entering v.before row) ∧
      Good (extent (entering v.before row)) (some (v.before.constTys.get! k)) := by
  have valid := v.prefixIndex
  generalize v.before = a at valid ⊢
  unfold entering
  constructor <;> checker_index

theorem Visit.later {g m st k row x} {w : History g m st} {p : Phases w}
    (v : Visit st p.declared k row x) : Pass.During v.after st := by
  have endChecks := (v.suffixChecks.progress valueSafe).during
  refine Pass.During.trans ?_ (endChecks.trans (Pass.intervals p).total)
  exact ⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl,.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
