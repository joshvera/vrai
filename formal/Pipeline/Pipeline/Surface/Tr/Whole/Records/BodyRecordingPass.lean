import Pipeline.Surface.Tr.Whole.Records.BodyRecordingVisit
import Pipeline.Surface.Tr.Whole.Records.BodyConstantOrigin

/-! F0019, #440. The two consumers share one set of checker rules.
Recover the source and declaration inputs without asking that every
method body in an arbitrary impl be apart from the ordinary slot. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St M)
open Slots (Focus Good Address quiet)

variable {s t st : St} {g : Graph} {m : String} {w : History g m st}
  {r : Address} {k : Focus} {policy : Policy} {α β : Type}

/-- As in the expression registry, project just the model entries.
The resolver sees the same models in the same order, including any
overrides and inherited settings. -/
private theorem modelProjection {f : File} {rm}
    (items : ∀ x ∈ f.items, EntryInputs (k.home 0) x)
    (run : Check.resolveModel f m = .ok rm) : Good k rm := by
  let pick : Item → Option ModelItem := fun | .model x => some x | _ => none
  let ms := f.items.filterMap pick
  let models : File := ⟨ms.map Item.model⟩
  have same : models.items.filterMap pick = f.items.filterMap pick := by
    change (ms.map Item.model).filterMap pick = ms
    simp [List.filterMap_map,Function.comp_def,pick]
  have only : Good (k.home 0) models := by
    intro x mem
    obtain ⟨model,listed,rfl⟩ := List.mem_map.mp mem
    obtain ⟨y,orig,hit⟩ := List.mem_filterMap.mp listed
    cases y <;> cases hit
    exact items _ orig
  apply Good.resolveModel (m := m) only
  unfold Check.resolveModel
  erw [same]
  exact run

/-- Read imported givens where they were written, even if the unit
carrying them is shared by several imports. -/
private theorem resolved (src : resolve g m = .ok s) (sig : Entries k s) :
    Good k s.model ∧ ∀ j, Good (k.home j) s.units[j]!.used := by
  unfold resolve at src
  split at src <;> try contradiction
  obtain ⟨_,_,a⟩ := bindResult src
  obtain ⟨_,_,b⟩ := bindResult a
  obtain ⟨⟨f,_⟩,_,c⟩ := bindResult b
  obtain ⟨_,model,d⟩ := bindResult c
  obtain ⟨us,units,last⟩ := bindResult d
  cases last
  have link := Slots.linked units
  constructor
  · apply modelProjection (f := f) _ model
    rw [← link.entry]; exact sig 0
  · intro j
    change Good (k.home j) us[j]!.used
    by_cases lt : j < us.size
    · rintro ⟨item,i⟩ hit
      obtain ⟨_,mem,_⟩ := link.origin j lt item i hit
      exact sig i (.use item) mem
    · rw [getElem!_neg us j lt]
      exact Good.none

theorem start (w : History g m st) (sig : Entries (quiet r) st) :
    Active (quiet r) w.source := by
  have src := w.input
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at src ⊢
  obtain ⟨model,used⟩ := resolved (k := quiet r) src sig
  refine ⟨⟨Good.emptyTable,Good.emptyTable,Good.emptyTable,Good.emptyTable,
    ?_,?_,model,Good.emptyTable,?_,sig,used⟩,rfl⟩
  · intro name xs hit
    simp [BodyEntry.recordingStart,Std.HashMap.get?_eq_getElem?] at hit
  · intro p mem
    cases mem
  · intro name f fair u hit
    simp [BodyEntry.recordingStart,Std.HashMap.get?_eq_getElem?] at hit

/-- For a charged guard, the original file proof gives signatures,
including for the visited impl. No new whole-file premise is needed. -/
theorem selectedEntries {rs : BodyLimits.RequestRoots st} (w : History g m st)
    (selected : BodyLimits.roots st = .ok rs)
    (fresh : r.expected = none)
    (spent : r.owner = none → 1 ≤ Slots.weight r.span (Slots.sourceFns st r.unit)) :
    Entries (quiet r) st := by
  have src := w.input
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at src
  have inj := BodyLimits.roots_spanInjective selected
  have all := Slots.startAt (k := quiet r) src fresh inj spent
  intro j x mem
  have safe : Good (quiet r j) x := (all.files j).1 x mem
  cases x <;> try exact safe
  case impl i =>
    have h := Good.Item_impl safe
    exact ⟨h.1,fun f member => ⟨(h.2 f member).1,(h.2 f member).2.1⟩⟩

/-- Rules for successful checker calls, without syntactic return
data or any assumption on the incoming value of the observation. -/
def Walks (policy : Policy) (k : Focus) (f : M α) : Prop :=
  ∀ ⦃s x t⦄, f.run s = .ok (x,t) → Carries policy (Active k) s t

theorem Walks.bind {f : M α} {next : α → M β} (a : Walks policy k f)
    (b : ∀ x, Walks policy k (next x)) : Walks policy k (f >>= next) := by
  intro s x t run
  obtain ⟨y,_,pre,post⟩ := bindRun run
  exact (a pre).trans (b y post)

/-- File support feeds the registration traversal. Keep the assignment
proof available separately for the scheduled value pass. -/
theorem Entries.ofRegistry (sig : BodyExpr.Registry.SignatureSupport k st) :
    Entries k st := by
  intro u item mem
  have input := sig u item mem
  cases item <;> first | exact input | exact input.1

open BodyLayout.ConstantRows (assignmentItem)

/-- Only the values actually found in the committed table are checked. -/
def AssignmentSources (r : Address) (st : St) : Prop :=
  ∀ key row x, st.consts.get? key = some row → row.value = some x →
    Good (quiet r row.valueUnit) x

/-- Signature support already carries an assignment at its supplying
site. Project it only when the constant pass needs that expression. -/
theorem AssignmentSources.ofRegistry (p : Phases w)
    (sig : BodyExpr.Registry.SignatureSupport (quiet r) st) :
    AssignmentSources r p.declared := by
  intro key row x found assigned
  rw [← (Pass.intervals p).total.constants] at found
  obtain ⟨_,item,mem,src⟩ := assignmentItem p found assigned
  exact (sig _ _ mem).assignment src

open Slots (child Paid weight sourceFns functions costItem sourceWeight fileRoom weight_nil Room)
open BodyLimits.Occurrence (itemSites)

/-- If a method pays for the unique occurrence, each assignment
has a zero budget at that span. A keyed observation is inactive in
the ordinary assignment pass. -/
theorem AssignmentSources.ofCharge (p : Phases w) (inj : BodyLimits.SpanInjective st)
    (spent : r.owner = none → 1 ≤ weight r.span (sourceFns st r.unit)) :
    AssignmentSources r p.declared := by
  intro key row x found assigned
  rw [← (Pass.intervals p).total.constants] at found
  obtain ⟨lt,item,mem,src⟩ := assignmentItem p found assigned
  apply child.expr (d := checkDepth)
  intro live
  have unit : row.valueUnit = r.unit := live.1
  have full : weight r.span (sourceFns st row.valueUnit) = 1 := by
    apply Nat.le_antisymm (sourceWeight inj lt)
    rw [unit]
    exact spent live.2.symm
  have paid : Paid (quiet r row.valueUnit) (itemSites item) (weight r.span (functions item)) := by
    refine Paid.each costItem ?_ _ mem
    intro _
    change Room r.span _ (weight r.span (sourceFns st row.valueUnit))
    rw [full]
    exact fileRoom inj lt _
  have zero := paid live
  rw [show functions item = [] by cases src <;> rfl,weight_nil] at zero
  exact (src.room zero).none Slots.growsVisit

/-- Checker induction goals shared by both consumers. Use headers
at registration and committed assignment sources at definition.
These rules are independent of the history and of the selected job. -/
structure Rules (policy : Policy) (r : Address) : Prop where
  passive : Passive policy
  initial : Walks policy (quiet r) registrationInput
  register : ∀ {s t}, Headers (quiet r) s → Check.declareCallables.run s = .ok ((),t) →
    Carries policy (Active (quiet r)) s t
  derived : Walks policy (quiet r) Check.declareDerived
  specs : Walks policy (quiet r) Check.declareSpecs
  define : ∀ {s t}, AssignmentSources r t → Check.defineConsts.run s = .ok ([],t) →
    Carries policy (Active (quiet r)) s t
  named : Named policy r
  blocks : Blocks policy r
  lower : Walks policy (quiet r) (Check.inUnit 0 (Check.lowerModel false))

theorem Rules.gaps (rules : Rules policy r) (p : Phases w) (sig : Entries (quiet r) st)
    (values : AssignmentSources r p.declared)
    (entries : AtRegistration (quiet r) w.source st) :
    Gaps policy (Active (quiet r)) p := by
  refine ⟨?_,fun b _ ms _ => rules.passive.pop b ms,rules.lower p.model⟩
  obtain ⟨a,b,pre,reg,_,headers⟩ := entries
  have setup := p.setup
  have phasesEq : declarations = (do
      registrationInput
      Check.declareCallables
      Check.declareDerived
      Check.declareSpecs
      Check.defineConsts) := by simp only [declarations,registrationInput,bind_assoc]
  rw [phasesEq,StateT.run_bind,pre,okBind,StateT.run_bind,reg,okBind] at setup
  obtain ⟨_,_,derived,rest⟩ := bindRun setup
  obtain ⟨_,_,specs,done⟩ := bindRun rest
  have post := (rules.derived derived).trans ((rules.specs specs).trans (rules.define values done))
  exact ((rules.initial pre).trans ((rules.register headers reg).trans post)) (start w sig)

/-- Compose the three registry inputs. In particular no source input
about a generated body's spans is used at any point in the schedule. -/
theorem Rules.ordinary {u sp} {p : Phases w}
    (rules : Rules policy ⟨u,none,sp,none,none⟩)
    (sig : BodyExpr.Registry.SignatureSupport (quiet ⟨u,none,sp,none,none⟩) st)
    (registered : ∀ j f, f ∈ (Pass.items st j).map (·.2.2) →
      Good (quiet ⟨u,none,sp,none,none⟩ j) f.body)
    (direct : ∀ v ∈ w.visits, ∀ q, blockAt v = some q → Slots.generated v.job = false →
      Slots.home v.job = u → Slots.Apart sp (Slots.bodySites q.item)) :
    CommittedInterval policy w.source p.drained :=
  ordinarySchedule (k := quiet ⟨u,none,sp,none,none⟩) rfl (.ofRegistry sig) registered direct
    (rules.gaps p (.ofRegistry sig) (.ofRegistry p sig))
    (visits rules.passive rules.named rules.blocks)

/-- On the charged route, selection supplies both declaration inputs.
It suffices to pay for an ordinary slot with one body occurrence. -/
theorem Rules.selected {rs : BodyLimits.RequestRoots st} (rules : Rules policy r)
    (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (fresh : r.expected = none)
    (spent : r.owner = none → 1 ≤ Slots.weight r.span (Slots.sourceFns st r.unit)) :
    Gaps policy (Active (quiet r)) p :=
  rules.gaps p (selectedEntries w selected fresh spent)
    (.ofCharge p (BodyLimits.roots_spanInjective selected) spent)
    (selectedHeaders (k := quiet r) p selected fresh spent)

/-- An intrinsic stamp without an expected check, or a nested if
stamp, can change the type table at a different address. For a call
treated as a whole, prove the projection at its actual input. -/
def typePolicy (u : Nat) (sp : Span) : Policy :=
  ordinaryPolicy u sp (fun f s =>
    ∀ ⦃x t⦄, f.run s = .ok (x,t) → ordinarySlot u sp t = ordinarySlot u sp s)

theorem typePassive (u : Nat) (sp : Span) : Passive (typePolicy u sp) := by
  intro f same s x t done
  cases done
  unfold ordinarySlot
  rw [(same s).1]

/-- Once the checker induction is supplied, the ordinary observer
requires exactly signature, registration and direct-write support. -/
theorem Rules.typeSlot {u sp} (rules : Rules (typePolicy u sp) ⟨u,none,sp,none,none⟩)
    (p : Phases w)
    (sig : BodyExpr.Registry.SignatureSupport (quiet ⟨u,none,sp,none,none⟩) st)
    (registered : ∀ j f, f ∈ (Pass.items st j).map (·.2.2) →
      Good (quiet ⟨u,none,sp,none,none⟩ j) f.body)
    (direct : ∀ v ∈ w.visits, ∀ q, blockAt v = some q → Slots.generated v.job = false →
      Slots.home v.job = u → Slots.Apart sp (Slots.bodySites q.item)) :
    ordinarySlot u sp p.drained = ordinarySlot u sp w.source := by
  have run := rules.ordinary (p := p) sig registered direct
  unfold typePolicy at run
  exact ordinaryFrame run (fun check allowed => allowed check)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
