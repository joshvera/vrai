import ModelBlocks
import ModelLower
import Pipeline.Typing

namespace F0029.Machine
open TypedTLA Pipeline

def Program.lookup (p : Program) (r : Frame.Ref) : Option Term :=
  if r.owner.text == p.owner then p.predicates.lookup r.member.text else none

def Program.requests (p : Program) : List Frame.Ref → Option (List Term)
  | [] => some []
  | r :: rs => do return (← p.lookup r) :: (← p.requests rs)

theorem Program.position {p : Program} (h : p.requests rs = some es) (i : Nat) :
    (es[i]? = rs[i]?.bind p.lookup) ∧
    ((es[i]?).isSome = (rs[i]?).isSome) := by
  induction rs generalizing es i with
  | nil =>
    cases Option.some.inj h
    simp
  | cons r rs ih =>
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,hs,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    cases i with
    | zero => simp [hx]
    | succ i => exact ih hs i

def Program.lookupClosed (p : Program) (r : Frame.Assumption) : Option Term := do
  let f ← p.functions.find? (·.key == r.id.text)
  guard (f.params.isEmpty && f.result == .bool)
  return f.body

def Program.assumptions (p : Program) : List Frame.Assumption → Option (List Term)
  | [] => some []
  | r :: rs => do return (← p.lookupClosed r) :: (← p.assumptions rs)

theorem Program.closedPosition {p : Program} (h : p.assumptions rs = some es) (i : Nat) :
    (es[i]? = rs[i]?.bind p.lookupClosed) ∧
    ((es[i]?).isSome = (rs[i]?).isSome) := by
  induction rs generalizing es i with
  | nil =>
    cases Option.some.inj h
    simp
  | cons r rs ih =>
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,hs,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    cases i with
    | zero => simp [hx]
    | succ i => exact ih hs i

/-- Source meaning is defined on selected and resolved declarations. No
success of the type checker is assumed to interpret a source. -/
structure Source (g : Surface.Graph) (name : String) where
  frame : Frame.Selected g name
  plan : Program
  invs : List Term
  assumes : List Term
  declarations : (resolveInput g name frame.header).toOption = some plan
  origins : plan.requests frame.header.invs = some invs
  closedOrigins : plan.assumptions frame.header.assumptions.refs = some assumes

variable {g : Surface.Graph} {name : String}

def readSource (g : Surface.Graph) (name : String) : Option (Source g name) :=
  match hf : Frame.selectInput g name with
  | none => none
  | some f =>
    match hd : (resolveInput g name f).toOption with
    | none => none
    | some p =>
      match hi : p.requests f.invs with
      | none => none
      | some es =>
        match ha : p.assumptions f.assumptions.refs with
        | none => none
        | some as => some ⟨⟨f,hf⟩,p,es,as,hd,hi,ha⟩

theorem read_complete (s : Source g name) : readSource g name = some s := by
  rcases s with ⟨⟨h,origin⟩,p,es,as,hd,hi,ha⟩
  dsimp only at hd hi ha
  unfold readSource
  split <;> rename_i e
  · rw [origin] at e; contradiction
  cases Option.some.inj (e.symm.trans origin)
  split <;> rename_i e
  · rw [hd] at e; contradiction
  cases Option.some.inj (e.symm.trans hd)
  split <;> rename_i e
  · rw [hi] at e; contradiction
  cases Option.some.inj (e.symm.trans hi)
  split <;> rename_i e
  · rw [ha] at e; contradiction
  cases Option.some.inj (e.symm.trans ha)
  rfl

/-- A dependent list carries one derivation at every source position. -/
inductive Evidence {α : Type} (P : α → Type) : List α → Type where
  | nil : Evidence P []
  | cons : P x → Evidence P xs → Evidence P (x :: xs)

def gather {P : α → Type} (f : (x : α) → Option (P x)) :
    (xs : List α) → Option (Evidence P xs)
  | [] => some .nil
  | x :: xs => do return .cons (← f x) (← gather f xs)

theorem Evidence.complete {P : α → Type} {f : (x : α) → Option (P x)}
    (all : ∀ x (d : P x), f x = some d) (ds : Evidence P xs) : gather f xs = some ds := by
  induction ds with
  | nil => rfl
  | @cons x _ d _ ih => simp [gather, all x d, ih]

def scope (base : Context) (ps : List (String × Shape)) : Context :=
  ps.foldl (fun Γ (x,t) => Context.extend Γ x t) base

def Helper.scope (h : Helper) (t : Shape) := Machine.scope (Context.receiver t) h.params

abbrev Global (f : Function) := Value (scope (fun _ => none) f.params) f.body f.result

def checkGlobal (f : Function) : Option (Global f) :=
  expect f.result (infer (scope (fun _ => none) f.params) f.body)

abbrev Helpers (t : Shape) (h : Helper) := Body (h.scope t) h.body t

def Source.checks (s : Source g name) := s.plan.generated.toList ++ s.invs

def Source.index (s : Source g name) (i : Nat) := s.plan.generated.toList.length + i

theorem Source.position (s : Source g name) (i : Nat) :
    s.checks[s.index i]? = s.invs[i]? := by
  unfold checks index
  cases s.plan.generated <;> simp [Nat.add_comm]

abbrev Predicate (t : Shape) (e : Term) := Value (Context.receiver t) e .bool

abbrev Closed (e : Term) := Value (fun _ => none) e .bool
def checkClosed (e : Term) : Option (Closed e) := expect .bool (infer (fun _ => none) e)

/-- Unused range aliases still require closed integer endpoints. -/
abbrev RangeRoot (r : String × Term) := Value (fun _ => none) r.2 (.set .int)
def checkRange (r : String × Term) : Option (RangeRoot r) :=
  expect (.set .int) (infer (fun _ => none) r.2)

abbrev Method (t : Shape) (f : Function) :=
  Value (scope (Context.receiver t) f.params) f.body f.result

def checkMethod (t : Shape) (f : Function) : Option (Method t f) :=
  expect f.result (infer (scope (Context.receiver t) f.params) f.body)

/-- Force even unused constant initializers before entering the action.
Internal names cannot be referenced by a surface identifier. -/
def Source.entry (s : Source g name) :=
  s.plan.constants.foldr (fun f b => Step.letVal ("#const." ++ f.key) (.ascribe f.result f.body) b)
    s.plan.init

structure Derivation (s : Source g name) where
  init : Body (fun _ => none) s.entry s.plan.state
  next : Body (Context.receiver s.plan.state) s.plan.next s.plan.state
  helpers : Evidence (Helpers s.plan.state) s.plan.helpers
  functions : Evidence Global s.plan.functions
  methods : Evidence (Method s.plan.state) s.plan.methods
  constants : Evidence Global s.plan.constants
  ranges : Evidence RangeRoot s.plan.ranges
  assumptions : Evidence Closed s.assumes
  predicates : Evidence (Predicate s.plan.state) (s.plan.predicates.map Prod.snd)
  invs : Evidence (Predicate s.plan.state) s.checks

def checkPred (t : Shape) (e : Term) : Option (Predicate t e) :=
  expect .bool (infer (Context.receiver t) e)

def derive (s : Source g name) : Option (Derivation s) := do
  let t := s.plan.state
  let i ← check (fun _ => none) t s.entry
  let n ← check (Context.receiver t) t s.plan.next
  let hs ← gather (P := Helpers t)
    (fun h => check (h.scope t) t h.body) s.plan.helpers
  let gs ← gather checkGlobal s.plan.functions
  let ms ← gather (checkMethod t) s.plan.methods
  let cs ← gather checkGlobal s.plan.constants
  let rs ← gather checkRange s.plan.ranges
  let as ← gather checkClosed s.assumes
  let ps ← gather (checkPred t) (s.plan.predicates.map Prod.snd)
  let invs ← gather (checkPred t) s.checks
  return ⟨i,n,hs,gs,ms,cs,rs,as,ps,invs⟩

theorem derive_complete {s : Source g name} (d : Derivation s) : derive s = some d := by
  have hc : ∀ e (v : Predicate s.plan.state e), checkPred s.plan.state e = some v := by
    intro e v
    simp [checkPred, v.complete, expect]
  have hh := Evidence.complete (P := Helpers s.plan.state)
    (f := fun h => check (h.scope s.plan.state) s.plan.state h.body)
    (fun _ d => d.complete) d.helpers
  have hg : ∀ f (v : Global f), checkGlobal f = some v := by
    intro f v
    simp [checkGlobal,v.complete,expect]
  have hm : ∀ f (v : Method s.plan.state f), checkMethod s.plan.state f = some v := by
    intro f v
    simp [checkMethod,v.complete,expect]
  have ha : ∀ e (v : Closed e), checkClosed e = some v := by
    intro e v
    simp [checkClosed,v.complete,expect]
  have hr : ∀ r (v : RangeRoot r), checkRange r = some v := by
    intro r v
    simp [checkRange,v.complete,expect]
  simp [derive, Evidence.complete hr d.ranges, Evidence.complete hm d.methods, Evidence.complete hg d.constants,
    Evidence.complete ha d.assumptions, Evidence.complete hg d.functions, d.init.complete, d.next.complete, hh, Evidence.complete hc d.predicates,
    Evidence.complete hc d.invs]

structure Checked (g : Surface.Graph) (name : String) where
  source : Source g name
  proof : Derivation source

def produce (g : Surface.Graph) (name : String) : Option (Checked g name) := do
  let s ← readSource g name
  return ⟨s, ← derive s⟩

theorem produce_complete (c : Checked g name) : produce g name = some c := by
  simp [produce, read_complete c.source, derive_complete c.proof]

theorem produce_iff (s : Source g name) :
    (∃ c, produce g name = some c ∧ c.source = s) ↔ Nonempty (Derivation s) := by
  constructor
  · rintro ⟨c,_,rfl⟩
    exact ⟨c.proof⟩
  · rintro ⟨d⟩
    exact ⟨⟨s,d⟩,produce_complete _,rfl⟩

end F0029.Machine
