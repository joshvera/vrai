import Pipeline.Surface.Tr.Whole2.Selection

/-! Preserve both selected actions, the actual deadlock bit, and the
absence of any additional requests. Independent of the body grammar. -/

namespace Pipeline.Surface.Tr.Fragment.Whole2
open _root_.Surface TypedTLA

def result (p : Plan) (t : TModel) : TFull :=
  { model := t, state := p.init.owner.text, invNames := [], stabs := [], props := [],
    propErrs := [], ignored := [], leads := [], constraintNames := [], stepConstraintNames := [],
    stepPropNames := [], terminalName := none, inductiveInv := some [] }

def Kept (p : Plan) (st : Check.St) (t : TFull) : Prop :=
  ∃ i n,
    stepActOf st t.model.S p.init.resolved (fun _ => none) false = .ok i ∧
    stepActOf st t.model.S p.next.resolved (Model.selfTy t.model.S) true = .ok n ∧
    t.model.M = { init := i.a, next := n.a, invs := [], deadlock := p.deadlock, cfg := elabCfg } ∧
    t = result p t.model

variable {j : Job Plan} {st : Check.St} {u : Nat}

theorem Selected.settings (v : Selected j st u) :
    (∀ k : String, k ∉ ["init","next","deadlock"] → setting st k = none) ∧
    deadlockOf st = .ok j.source.deadlock ∧ ignoredOf st true [] = [] := by
  have es : entriesOf st = j.source.entries := by
    rw [entriesOf,v.uses.expanded.1]; rfl
  refine ⟨?_,?_,?_⟩
  · intro k hk
    rw [setting,es]
    simp at hk
    unfold Plan.entries Plan.actions
    cases j.source.flag <;> simp [flags,Ref.entry,settingIn,Ne.symm hk.1,Ne.symm hk.2.1,Ne.symm hk.2.2]
  · rw [deadlockOf,setting,es]
    unfold Plan.entries Plan.actions Plan.deadlock
    cases j.source.flag <;> rfl
  · rw [ignoredOf,es]
    unfold Plan.entries Plan.actions
    cases j.source.flag <;> rfl

theorem Selected.assembleExact (v : Selected j st u) {id S i n}
    (state : stateOf st = .ok (.def_ id,S))
    (range : typeOkOf st (.def_ id) S j.source.init.unit = .ok none)
    (first : stepActOf st S j.source.init.resolved (fun _ => none) false = .ok i)
    (step : stepActOf st S j.source.next.resolved (Model.selfTy S) true = .ok n) :
    ∃ ok, Job.Exact Kept j (result j.source
      ⟨{ init := i.a, next := n.a, invs := [], deadlock := j.source.deadlock, cfg := elabCfg },S,ok⟩) := by
  obtain ⟨absent,dead,ignored⟩ := v.settings
  have empty := v.uses.expanded.2
  have behavior := v.behavior
  have main : (j.source.request u).init.2.1 = j.source.init.unit := rfl
  have tr : ∃ t, trModel st = .ok t ∧ t.S = S ∧
      t.M = { init := i.a, next := n.a, invs := [], deadlock := j.source.deadlock, cfg := elabCfg } := by
    simp only [trModel,empty,Bool.false_eq_true,↓reduceIte,state,behavior,Bind.bind,Except.bind,
      Plan.request,absent "assumptions" (by decide),Option.map_none,Option.getD_none,List.mapM_nil,
      pure,Except.pure,first,step,absent "constraints" (by decide),absent "invariants" (by decide),
      absent "step_constraints" (by decide),absent "step_properties" (by decide),
      absent "terminal" (by decide),Option.mapM_none,dead]
    erw [range]
    refine ⟨_,rfl,rfl,?_⟩
    simp only [fairOf,absent "fairness" (by decide)]
    rfl
  obtain ⟨t,tr,ty,target⟩ := tr
  have full : trFull st = .ok (result j.source t) := by
    have lay : stateOf st = .ok (.def_ id,t.S) := by rw [ty]; exact state
    have rng : typeOkOf st (.def_ id) t.S j.source.init.unit = .ok none := by rw [ty]; exact range
    simp only [trFull,tr,Bind.bind,Except.bind,empty,Bool.false_eq_true,↓reduceIte,
      behavior,lay,main,rng,absent "constraints" (by decide),absent "invariants" (by decide),
      absent "step_constraints" (by decide),absent "step_properties" (by decide),
      absent "terminal" (by decide),absent "fairness" (by decide),propsOf,trRankings,
      absent "properties" (by decide),absent "inductive" (by decide),absent "rankings" (by decide)]
    erw [ignored]
    rfl
  obtain ⟨file,_,head,_⟩ := v.entry
  have front : Front.run j.graph j.name = .ok st := by rw [Front.run,v.checked]; rfl
  have accepted := accept_iff.mpr ⟨file,st,head,front,full,by
    simp only [disciplineOf,boundOf,v.plain.effects]; rfl⟩
  obtain ⟨m,s,ok⟩ := t
  change s = S at ty
  subst s
  change m = _ at target
  subst m
  exact ⟨ok,st,front,full,accepted,ok,_,_,first,step,rfl,rfl⟩

theorem Selected.assemble (v : Selected j st u) {id S i n}
    (state : stateOf st = .ok (.def_ id,S))
    (range : typeOkOf st (.def_ id) S j.source.init.unit = .ok none)
    (first : stepActOf st S j.source.init.resolved (fun _ => none) false = .ok i)
    (step : stepActOf st S j.source.next.resolved (Model.selfTy S) true = .ok n) :
    ∃ t, Job.Exact Kept j t := by
  obtain ⟨_,hit⟩ := v.assembleExact state range first step
  exact ⟨_,hit⟩

end Pipeline.Surface.Tr.Fragment.Whole2
