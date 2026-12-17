import Pipeline.Surface.Tr.Whole.Paired.Frame
import Pipeline.Surface.Tr.Accept

/-! F0019 / #248. The lifting rule joins two translations on the very
same concrete typed model. Ordinary acceptance alone ignores refines. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Paired
open _root_.Surface TypedTLA
open Witness (ident path ty)

structure Target where
  S : Ty
  init : A
  next : A
  generated : X
  invariant : Option X
  deadlock : Bool
  T : Ty
  specInit : A
  specNext : A
  specTypes : X
  map : X

def Target.model (x : Target) : Pipeline.Model :=
  { init := x.init, next := x.next, invs := x.generated :: x.invariant.toList,
    deadlock := x.deadlock, cfg := elabCfg }

def Target.spec (x : Target) : Pipeline.Model :=
  { init := x.specInit, next := x.specNext, invs := [x.specTypes], cfg := elabCfg }

def Target.meaning (x : Target) : Meaning :=
  { model := x.model, state := "State",
    invNames := typesName :: (x.invariant.map fun _ => "inv").toList,
    ignored := ["refines"], stabs := [], inductiveInv := some [x.generated] }

def Admitted (p : Source) (g : Graph) (st : Check.St) (x : Target) : Prop :=
  ∃ t a, Front.run g p.name = .ok st ∧ accept g p.name = .ok t ∧
    trFull st = .ok t ∧ t.model.S = x.S ∧ t.meaning = x.meaning ∧
    trRefine st 0 = .ok a ∧ a.model = t.model ∧ a.S' = x.T ∧
    a.spec = x.spec ∧ a.map.e = x.map

variable {p : Source} {st : Check.St} {g : Graph} {x : Target}

/-- Intermediate conclusions. Each instance derives these from Lookup,
including the terms and names of all additional checks. -/
structure Bodies (p : Source) (st : Check.St) (x : Target) : Prop where
  owner : p.root.first.owner.text = "State"
  unit : p.root.first.unit = 0
  main : (p.flag.map (·.on)).getD true = x.deadlock
  layout : Front.lay st Front.layDepth (.def_ 1) = some x.S
  first : (stepActOf st x.S p.root.first.resolved (fun _ => none) false).map (·.a) = .ok x.init
  later : (stepActOf st x.S p.root.later.resolved (Model.selfTy x.S) true).map (·.a) = .ok x.next
  types : (typeOkOf st (.def_ 1) x.S 0).map (·.map (·.e)) = .ok (some x.generated)
  tests : (p.test.mapM (statePred st x.S)).map (·.map (·.e)) = .ok x.invariant.toList
  names : p.test.mapM (refName st) = .ok (x.invariant.map fun _ => "inv").toList
  imported : Front.lay st Front.layDepth (.def_ 3) = some x.T
  initSpec : (stepActOf st x.T p.imported.first.resolved (fun _ => none) false).map (·.a) =
    .ok x.specInit
  nextSpec : (stepActOf st x.T p.imported.later.resolved (Model.selfTy x.T) true).map (·.a) =
    .ok x.specNext
  importedTypes : (typeOkOf st (.def_ 3) x.T 1).map (·.map (·.e)) = .ok (some x.specTypes)
  image : (mapping st x.S x.T p.via.key p.via.decl).map (·.e) = .ok x.map

private theorem absent (p : Source) {k : String}
    (hk : k ∉ ["init","next","invariants","deadlock"]) :
    settingIn p.expanded k = none := by
  simp at hk
  unfold Source.expanded Source.requests Pair.entries
  cases p.inv <;> cases p.flag <;>
    simp [Whole2.flags,Whole2.Ref.entry,settingIn,Ne.symm hk.1,Ne.symm hk.2.1,
      Ne.symm hk.2.2.1,Ne.symm hk.2.2.2]

private theorem full (v : Valid p g st) (b : Bodies p st x) :
    ∃ t, trFull st = .ok t ∧ t.model.S = x.S ∧ t.meaning = x.meaning ∧ t.ignored = ["refines"] := by
  obtain ⟨i,hi,ei⟩ := read_ok b.first
  obtain ⟨n,hn,en⟩ := read_ok b.later
  obtain ⟨gen,hg,eg⟩ := read_ok b.types
  obtain ⟨is,hp,ep⟩ := read_ok b.tests
  have lay : stateOf st = .ok (.def_ 1,x.S) := by simp only [stateOf,v.tables.state,b.layout]; rfl
  have read (k : String) : setting st k = settingIn p.expanded k := by
    rw [setting,entriesOf,v.expansion.1]; rfl
  have dead : deadlockOf st = .ok x.deadlock := by
    rw [deadlockOf,read,← b.main]
    unfold Source.expanded Source.requests Pair.entries
    cases p.inv <;> cases p.flag <;> rfl
  have invs : ((setting st "invariants").map listOf).getD [] = p.test := by
    rw [read]
    unfold Source.expanded Source.requests Pair.entries Source.test
    cases p.inv <;> cases p.flag <;> rfl
  have ignored : ignoredOf st true [] = ["refines"] := by
    rw [ignoredOf,entriesOf,v.expansion.1]
    unfold Source.expanded Source.requests Pair.entries
    cases p.inv <;> cases p.flag <;> rfl
  have empty (k : String) (hk : k ∉ ["init","next","invariants","deadlock"]) :
      setting st k = none := (read k).trans (absent p hk)
  have fair : fairOf st x.S 0 = .ok [] := by rw [fairOf,empty "fairness" (by decide)]
  cases gen with
  | none => contradiction
  | some t =>
    have et : t.e = x.generated := Option.some.inj eg
    have unit : p.root.first.resolved.2.1 = 0 := b.unit
    simp only [trFull,trFullFrom,trModel,trModelWith,Bind.bind,Except.bind,pure,Except.pure,v.expansion.2,
      Bool.false_eq_true,↓reduceIte,lay,v.behavior,unit,dead,hi,hn,
      empty "assumptions" (by decide),empty "constraints" (by decide),
      empty "step_constraints" (by decide),empty "step_properties" (by decide),
      empty "terminal" (by decide),empty "fairness" (by decide),
      empty "properties" (by decide),empty "rankings" (by decide),empty "inductive" (by decide),
      invs,hg,hp,b.names,propsOf,trRankings,fair,Option.map_none,Option.getD_none,
      List.mapM_nil,Option.mapM_none]
    refine ⟨_,rfl,rfl,?_,?_⟩
    · simp only [TFull.meaning,Target.meaning,Target.model,b.owner,ei,en,et,Except.toOption,Option.map_some,
        Option.toList_some,List.cons_append,List.nil_append,List.map_cons,ep]
      erw [ignored]
      try rfl
    · exact ignored

private theorem spec (v : Valid p g st) (b : Bodies p st x) :
    ∃ ok, trSpec st p.recorded = .ok ⟨x.T,x.spec,ok⟩ := by
  obtain ⟨i,hi,ei⟩ := read_ok b.initSpec
  obtain ⟨n,hn,en⟩ := read_ok b.nextSpec
  obtain ⟨gen,hg,eg⟩ := read_ok b.importedTypes
  have fi : fnByKey st p.imported.first.key = .ok p.imported.first.resolved := by
    rw [fnByKey,v.specFirst.table]; rfl
  have fn : fnByKey st p.imported.later.key = .ok p.imported.later.resolved := by
    rw [fnByKey,v.specLater.table]; rfl
  cases gen with
  | none => contradiction
  | some t =>
    have et : t.e = x.specTypes := Option.some.inj eg
    have fair : p.imported.settings.lookup "fairness" = none := rfl
    simp only [trSpec,Source.recorded,b.imported,fi,fn,hi,hn,hg,fair,
      Bind.bind,Except.bind,pure,Except.pure]
    unfold Target.spec
    rw [← ei,← en,← et]
    refine ⟨⟨i.ok,n.ok,mem_map_e [t],?_,?_,?_,?_,?_,?_⟩,rfl⟩
    all_goals intro a h; cases h

theorem complete (v : Valid p g st) (b : Bodies p st x) : Admitted p g st x := by
  obtain ⟨t,ht,hs,hm,ignored⟩ := full v b
  obtain ⟨ok,s⟩ := spec v b
  obtain ⟨map,image,em⟩ := read_ok b.image
  obtain ⟨f,_,_,selected,_⟩ := v.source
  have front : Front.run g p.name = .ok st := by rw [Front.run,v.checked]; rfl
  have accept := accept_iff.mpr ⟨f,st,selected.entry,front,ht,by
    simp only [disciplineOf,boundOf,v.tables.fx]; rfl⟩
  have result : ∃ a, trRefine st 0 = .ok a ∧ a.model = t.model ∧ a.S' = x.T ∧
      a.spec = x.spec ∧ a.map.e = x.map := by
    have fn : fnByKey st p.recorded.map = .ok (p.via.decl,0,p.via.key) := by
      change fnByKey st p.via.key = _
      rw [fnByKey,v.mapping]; rfl
    have valid : (p.via.decl.selfParam.isNone || !p.via.decl.params.isEmpty) = false := by
      rw [v.receiver.2]
      have someSelf := v.receiver.1
      cases h : p.via.decl.selfParam <;> simp [h] at someSelf ⊢
    have hit : (#[p.recorded])[0]? = some p.recorded := rfl
    have okFair : ["refines"].contains "fairness" = false := rfl
    suffices all : ∀ (concrete : TModel), concrete.S = x.S →
        ∃ a, (do
          let result ← mapping st concrete.S x.T p.via.key p.via.decl
          pure (⟨concrete,x.T,x.spec,ok,result⟩ : TRefined) : E TRefined) = .ok a ∧
          a.model = concrete ∧ a.S' = x.T ∧ a.spec = x.spec ∧ a.map.e = x.map by
      simp only [trRefine,ht,ignored,okFair,v.refined,hit,s,fn,valid,Bind.bind,Except.bind,
        Bool.false_eq_true,↓reduceIte]
      cases h : p.via.decl.body
      simpa only [mapping,h,Bind.bind,Except.bind] using all t.model hs
    rintro ⟨m,S,typed⟩ rfl'
    change S = x.S at rfl'
    subst S
    simp only [image,Bind.bind,Except.bind,pure,Except.pure]
    exact ⟨_,rfl,rfl,rfl,rfl,em⟩
  obtain ⟨a,ha⟩ := result
  exact ⟨t,a,front,accept,ht,hs,hm,ha⟩

end Pipeline.Surface.Tr.Fragment.Whole.Paired
