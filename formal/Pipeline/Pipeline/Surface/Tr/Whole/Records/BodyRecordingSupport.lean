import Pipeline.Surface.Tr.Whole.Records.BodyRecordingFrame

/-! F0019, #440. Recover the syntax needed at declaration time from
signatures and the headers actually listed for registration. The same
method can be omitted here and instantiated later by the checker. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St)
open Slots (Focus Good)

variable {s t st : St} {k : Focus} {u : Nat} {f : FnItem} {g : Graph} {m : String}
  {w : History g m st}

/-- These are the expression registry's entry inputs. Only the
signature of an impl method is needed at an arbitrary file entry. -/
def EntryInputs (k : Focus) : Item → Prop
  | .impl i => SignatureSupport k i
  | item => Good k item

def Entries (k : Focus) (st : St) : Prop :=
  ∀ j x, x ∈ st.units[j]!.file.items → EntryInputs (k.home j) x

/-- At a protected guard the direct action itself may be listed.
Only formula registration can expose a body through a later lookup. -/
def FormulaHeaders (k : Focus) (st : St) : Prop :=
  ∀ j f, f ∈ (Pass.items st j).map (·.2.2) → Pass.formulaClass f ≠ none →
    Good (k.home j) f.body

def Headers (k : Focus) (s : St) : Prop :=
  ∀ j, Good (k.home j) (Pass.items s j)

private theorem headerSig (sig : Entries k st) (mem : f ∈ Slots.sourceFns st u) :
    Good (k.home u) f.params ∧ Good (k.home u) f.ret := by
  obtain ⟨x,atFile,inside⟩ := List.mem_flatMap.mp mem
  have ok := sig u x atFile
  cases x <;> simp only [Slots.functions,List.mem_singleton] at inside <;> try contradiction
  case impl i => exact (show SignatureSupport _ i from ok).2 f inside
  case fn a =>
    subst f
    have h : Good (k.home u) a := ok
    exact ⟨h.1,h.2.1⟩
  case struct a =>
    have h : Good (k.home u) a := ok
    have item := h.2 _ inside
    exact ⟨item.1,item.2.1⟩

/-- Recover the stronger FnItem support only after fnItems has
filtered out generic impls. This is the list declareCallables uses. -/
theorem headers (sig : Entries k st) (body : FormulaHeaders k st) : Headers k st := by
  intro j h listed
  have mem := List.mem_map_of_mem (f := fun (x : Header) => x.2.2) listed
  have args := headerSig sig ((Slots.fromFile st j).subset mem)
  exact ⟨fun _ _ => trivial,fun _ _ => trivial,args.1,args.2,body j _ mem⟩

theorem Headers.before (support : Headers k t) (env : Pass.Env s t) : Headers k s := by
  intro j
  rw [← env.itemsEq]
  exact support j

theorem Headers.read {hs : List Header} (support : Headers k s)
    (run : Check.fnItems.run s = .ok (hs,t)) : Good (k.home s.cur) hs ∧ t = s := by
  rw [Pass.itemsRun] at run
  cases run
  exact ⟨support _,rfl⟩

theorem Headers.after (support : Headers k s) (env : Pass.Env s t) : Headers k t := by
  intro j
  rw [env.itemsEq]
  exact support j

/-- The four calls in declarations before declareCallables. Keeping
this equation identifies the registration input even if another state
would have exactly the same list of headers. -/
def registrationInput : Check.M Unit := do
  Check.declareTypes
  Check.declareConsts false
  Check.checkGivens
  Check.defineTypes

def AtRegistration (k : Focus) (s st : St) : Prop :=
  ∃ a b, registrationInput.run s = .ok ((),a) ∧
    Check.declareCallables.run a = .ok ((),b) ∧ Pass.Env a st ∧ Headers k a

/-- The header environment is stable only after the type names
and generic structs have been installed. Cut at the actual call,
before any of the ordinary callables have been registered. -/
theorem registration (p : Phases w) (support : Headers k st) :
    AtRegistration k w.source st := by
  have setup := p.setup
  unfold declarations at setup
  obtain ⟨⟨⟩,_,types,h⟩ := bindRun setup
  obtain ⟨⟨⟩,_,consts,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,givens,h⟩ := bindRun h
  obtain ⟨⟨⟩,a,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,b,calls,h⟩ := bindRun h
  obtain ⟨_,_,derived,h⟩ := bindRun h
  obtain ⟨_,_,specs,last⟩ := bindRun h
  have post : Pass.Progress true b p.declared :=
    ((Pass.Safe.declareDerived.progress derived).trans
      (Pass.Safe.declareSpecs.progress specs)).trans (Pass.Safe.defineConsts.progress last)
  have links := (Pass.declare calls).after post
  have final := (Pass.direct p.calls).effect.toEffect.env.trans (Pass.logs p).1.env
  have env := links.trail.env.trans final
  refine ⟨a,b,?_,calls,env,support.before env⟩
  simp only [registrationInput,StateT.run_bind,types,okBind,consts,givens,defs]

/-- Consume the registry's three ordinary inputs at the registration
call and all committed blocks. In particular a generated lookup owes
no premise about the source spans in its own block. -/
theorem ordinarySources (p : Phases w) (owner : k.key.owner = none)
    (sig : Entries k st)
    (registered : ∀ j f, f ∈ (Pass.items st j).map (·.2.2) → Good (k.home j) f.body)
    (direct : ∀ v ∈ w.visits, ∀ q, blockAt v = some q → Slots.generated v.job = false →
      Slots.home v.job = k.key.unit → Slots.Apart k.key.span (Slots.bodySites q.item)) :
    AtRegistration k w.source st ∧
    ∀ v ∈ w.visits, ∀ q, blockAt v = some q →
      Good (⟨k.key,Slots.localMode v.job q.key⟩ : Focus) q.item.body := by
  exact ⟨registration p (headers sig (fun j f mem _ => registered j f mem)),
    fun v mem q hit => ordinaryBody owner (direct v mem q hit)⟩

/-- For slots already covered by the occurrence budget, derive the
same header result without any new source premise. In particular an
instance key is inactive during ordinary registration. -/
theorem selectedHeaders {rs : BodyLimits.RequestRoots st} (p : Phases w)
    (selected : BodyLimits.roots st = .ok rs)
    (fresh : k.key.expected = none)
    (spent : k.key.owner = none → 1 ≤ Slots.weight k.key.span (Slots.sourceFns st k.key.unit)) :
    AtRegistration k w.source st := by
  apply registration p
  have inj := BodyLimits.roots_spanInjective selected
  have start : Slots.State (k.home 0) w.source := by
    apply Slots.startAt (k := k) w.input fresh
    · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact inj
    · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact spent
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at start
  have file (u : Nat) : Good (k.home u) st.units[u]!.file := (start.files u).1
  intro j h listed
  have mem := List.mem_map_of_mem (f := fun (x : Header) => x.2.2) listed
  obtain ⟨x,atFile,inside⟩ := List.mem_flatMap.mp ((Slots.fromFile st j).subset mem)
  refine ⟨fun _ _ => trivial,fun _ _ => trivial,?_⟩
  have ok := file j _ atFile
  cases x <;> simp only [Slots.functions,List.mem_singleton] at inside <;> try contradiction
  case impl i => exact (Good.Item_impl ok).2 _ inside
  case fn f => rw [inside]; exact Good.Item_fn ok
  case struct s => exact (Good.Item_struct ok).2 _ inside

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
