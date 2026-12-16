import Pipeline.Surface.Tr.RecordChoice.Bodies
import Pipeline.Surface.Tr.Accept

/-! Experimental F0019 / #248. Direct init, next and a single invariant.
Retain the complete model, including the generated bounds and user check. -/
namespace Pipeline.Surface.Tr.RecordChoice
open _root_.Surface TypedTLA Fragment.Preservation.Extension

structure Plan where
  id : Nat
  a : RangeState.Bounds
  b : RangeState.Bounds
  first : Ref
  move : Ref
  safe : Ref
  initKey : Span
  initSite : Span
  nextKey : Span
  nextSite : Span
  invKey : Span
  invSite : Span
  seqSite : Span

def Plan.pair (p : Plan) := pairOf p.id p.a p.b

def Plan.entries (p : Plan) : List _root_.Surface.ModelEntry :=
  [.set ⟨"init",p.initKey⟩ p.first.expr p.initSite,
   .set ⟨"next",p.nextKey⟩ p.move.expr p.nextSite,
   .set ⟨"invariants",p.invKey⟩ (.mk (.seq [p.safe.expr]) p.seqSite) p.invSite]

structure Input (st : Check.St) where
  plan : Plan
  start : Initial S
  steps : List (Step S)
  pred : Pred S
  entries : st.model.entries = plan.entries
  effects : st.effects = []
  bounds : Ranges st plan.id plan.a plan.b
  first : Found st plan.first
  move : Found st plan.move
  safe : Found st plan.safe
  receiver : Receiver plan.move
  subject : Receiver plan.safe
  init : Initializer plan.pair (plan.first.cx st false) plan.first.fn.body start
  next : Successor plan.pair (plan.move.cx st true) plan.move.fn.body steps
  inv : Invariant plan.pair (plan.safe.cx st true) plan.safe.fn.body pred

variable {st : Check.St} (h : Input st)

def Input.checks : Checks S :=
  { assumes := [], typeOk := some (ranges h.plan.a h.plan.b), invs := [h.pred], fair := [],
    constraints := [], stepConstraints := [], stepProps := [], terminal := none, deadlock := true }

def Input.target := h.checks.model h.start (Ta.any h.steps)

def Input.result (owner : String) (ok : h.target.Typed S) : TFull :=
  { model := ⟨h.target,S,ok⟩, assumptionsOnly := false, state := owner,
    invNames := [typesName,h.plan.safe.fn.name.text], stabs := [], props := [], propErrs := [],
    ignored := [], leads := [], constraintNames := [], stepConstraintNames := [],
    stepPropNames := [], terminalName := none, rankings := .ok [],
    inductiveInv := some [ranges h.plan.a h.plan.b] }

theorem Input.expanded : entriesIn st = .ok (h.plan.entries,0) := by
  rw [entriesIn,h.entries]; rfl

theorem Input.reads : Readings st (settingIn h.plan.entries) 0 := by
  refine ⟨⟨_,h.expanded,fun _ => rfl⟩,fun _ => ?_⟩
  rw [stateless,h.entries]; rfl

theorem Input.built :
    Built st (settingIn h.plan.entries) 0 0 (.def_ h.plan.id) h.checks := by
  constructor
  case typeOk => exact h.bounds.generated
  case invs =>
    change [h.plan.safe.expr].mapM (statePred st S) = .ok [h.pred]
    rw [List.mapM_cons,h.inv.sound h.bounds.layout h.effects h.safe h.subject]; rfl
  all_goals rfl

theorem Input.firstRef : Points st (settingIn h.plan.entries) 0 "init" h.plan.first.target :=
  ⟨h.plan.first.path,h.plan.first.span,rfl,h.first.lookup,h.first.decl⟩

theorem Input.nextRef : Points st (settingIn h.plan.entries) 0 "next" h.plan.move.target :=
  ⟨h.plan.move.path,h.plan.move.span,rfl,h.move.lookup,h.move.decl⟩

theorem Input.model : ∃ ok, trModel st = .ok ⟨h.target,S,ok⟩ := by
  obtain ⟨⟨m,s,ok⟩,tr,ty,target⟩ := assemble h.reads h.effects h.firstRef h.nextRef
    h.bounds.layout.stateOf h.built (h.init.sound h.bounds.layout)
    (h.next.sound h.bounds.layout h.effects h.receiver)
  change m = h.target at target
  change s = S at ty
  subst s m
  exact ⟨ok,tr⟩

theorem Input.full : ∃ owner ok, trFull st = .ok (h.result owner ok) := by
  obtain ⟨ok,tr⟩ := h.model
  obtain ⟨active,owner,behavior⟩ := h.reads.actions h.effects h.firstRef h.nextRef
  have names : (((setting st "invariants").map listOf).getD []).mapM (refName st) =
      .ok [h.plan.safe.fn.name.text] := by
    rw [h.reads.setting]
    change [h.plan.safe.expr].mapM (refName st) = _
    rw [List.mapM_cons,refName,h.safe.ref]; rfl
  have absent : ∀ k : String, k ∉ ["init","next","invariants"] → setting st k = none := by
    intro k hk
    simp at hk
    rw [h.reads.setting]
    simp [Plan.entries,settingIn,Ne.symm hk.1,Ne.symm hk.2.1,Ne.symm hk.2.2]
  have ignored : ignoredOf st true [] = [] := by
    rw [ignoredOf,entriesOf,h.expanded]; rfl
  have state : stateOf st = .ok (.def_ h.plan.id,S) := h.bounds.layout.stateOf
  refine ⟨owner,ok,?_⟩
  simp only [trFull,tr,Bind.bind,Except.bind,active,Bool.false_eq_true,↓reduceIte,
    behavior,state,Ref.target,h.bounds.generated,names,
    absent "constraints" (by decide),absent "step_properties" (by decide),
    absent "step_constraints" (by decide),absent "terminal" (by decide),
    absent "fairness" (by decide),propsOf,trRankings,absent "properties" (by decide),
    absent "inductive" (by decide),absent "rankings" (by decide)]
  erw [ignored]
  simp only [Bool.not_false,↓reduceIte,ite_self]
  rfl

theorem complete {g : _root_.Surface.Graph} {name : String} {file}
    (head : g.files.head? = some file) (run : Front.run g name = .ok st) (input : Input st) :
    ∃ t, trFull st = .ok t ∧ accept g name = .ok t ∧ t.model.M.Typed t.model.S ∧
      ∃ owner ok, t = input.result owner ok := by
  obtain ⟨owner,ok,full⟩ := input.full
  have accepted := accept_iff.mpr ⟨file,st,head,run,full,by
    simp only [disciplineOf,boundOf,input.effects]; rfl⟩
  exact ⟨_,full,accepted,accept_typed accepted,owner,ok,rfl⟩

end Pipeline.Surface.Tr.RecordChoice
