import Pipeline.Surface.Tr.Whole.Records.BodySpans
import Surface.Check.Model

/-! F0019, #440. Count expression keys in the actual occurrence walk.
Scoping and checker writes are treated separately. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

abbrev Walk := StateT (List Key) Option
def pin (sp : Span) : Key := (.expression, sp.lo, sp.hi)

variable {sp : Span} {α : Type} {a b : Collect} {xs ys : List Key}

def Cost (sp : Span) (f : Collect) (n : Nat) : Prop :=
  ∀ x y, f.run x = some ((),y) → x.count (pin sp) + n ≤ y.count (pin sp)

def Apart (sp : Span) (f : Collect) : Prop :=
  ∃ x y, f.run x = some ((),y) ∧ y.count (pin sp) = x.count (pin sp)

abbrev Grows (sp : Span) (f : Collect) := Cost sp f 0

private theorem seqRun (h : (a >>= fun _ => b).run xs = some ((),ys)) :
    ∃ m, a.run xs = some ((),m) ∧ b.run m = some ((),ys) := by
  rw [StateT.run_bind] at h
  cases h1 : a.run xs with
  | none => rw [h1] at h; contradiction
  | some z => obtain ⟨⟨⟩,m⟩ := z; rw [h1] at h; exact ⟨m,rfl,h⟩

theorem Cost.seq {i j} (ha : Cost sp a i) (hb : Cost sp b j) :
    Cost sp (a >>= fun _ => b) (i+j) := by
  intro x y h
  obtain ⟨z,p,q⟩ := seqRun h
  specialize ha _ _ p
  specialize hb _ _ q
  omega

theorem Grows.seq (ha : Grows sp a) (hb : Grows sp b) :
    Grows sp (a >>= fun _ => b) := Cost.seq ha hb

theorem Apart.seq (h : Apart sp (a >>= fun _ => b)) (ha : Grows sp a) (hb : Grows sp b) :
    Apart sp a ∧ Apart sp b := by
  obtain ⟨x,y,h,eq⟩ := h
  obtain ⟨z,p,q⟩ := seqRun h
  exact ⟨⟨x,z,p,by have := ha x z p; have := hb z y q; omega⟩,
    ⟨z,y,q,by have := ha x z p; have := hb z y q; omega⟩⟩

theorem growsPure : Grows sp (pure ()) := by
  intro x y h; cases h; exact Nat.le_refl _

theorem growsAdd {r t} : Grows sp (add r t) := by
  intro x y h; cases h; simp [List.count_cons]

theorem growsList {l : List α} {f : α → Collect} (all : ∀ a, Grows sp (f a)) :
    Grows sp (l.forM f) := by
  induction l with
  | nil => exact growsPure
  | cons x xs ih => exact Grows.seq (all x) ih

theorem growsOpt {o : Option α} {f : α → Collect} (all : ∀ a, Grows sp (f a)) :
    Grows sp (o.forM f) := by cases o; exact growsPure; exact all _

theorem Apart.each {l : List α} {f : α → Collect} (h : Apart sp (l.forM f))
    (all : ∀ a, Grows sp (f a)) : ∀ a ∈ l, Apart sp (f a) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    change Apart sp (f x >>= fun _ => xs.forM f) at h
    have p := h.seq (all x) (growsList all)
    exact List.forall_mem_cons.mpr ⟨p.1,ih p.2⟩

theorem Apart.opt {o : Option α} {f : α → Collect} (h : Apart sp (o.forM f)) :
    ∀ a, o = some a → Apart sp (f a) := by rintro a rfl; exact h

theorem Apart.add {t} (h : Apart sp (add .expression t)) : t ≠ sp := by
  obtain ⟨x,y,h,eq⟩ := h
  rintro rfl
  cases h
  simp [pin] at eq

/-- A loop with no early exit collects exactly its list of sites. -/
theorem loop {l : List α} {f : α → Unit → Walk (ForInStep Unit)}
    {g : α → Collect}
    (body : ∀ x, f x () = (do g x; pure (.yield ()))) :
    (forIn l () f : Collect) = l.forM g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,body,bind_assoc,pure_bind]
    exact congrArg (fun t : Collect => g x >>= fun _ => t) ih

def statements (n : Nat) : Stmt → Collect
  | .let_ p t e _ => do visit n (.pat p); t.forM (fun a => visit n (.ty a)); visit n (.expr e)
  | .require e _ => visit n (.expr e)
  | .requireLet p e _ => do visit n (.pat p); visit n (.expr e)

theorem blockSites {ss e t n} :
    visit (n+1) (.block (.mk ss e t)) =
      (do ss.forM (statements n); visit n (.expr e)) := by
  rw [visit]
  dsimp only
  congr 1
  apply loop
  intro stmt
  cases stmt <;> simp only [statements,bind_assoc]

def Yields (sp : Span) (m : Walk (ForInStep Unit)) : Prop :=
  ∀ xs ys v, m.run xs = some (v,ys) →
    v = .yield () ∧ xs.count (pin sp) ≤ ys.count (pin sp)

theorem growsFor {l : List α} {f : α → Unit → Walk (ForInStep Unit)}
    (body : ∀ x, Yields sp (f x ())) : Grows sp (forIn l () f) := by
  induction l with
  | nil => exact growsPure
  | cons x xs ih =>
    rw [List.forIn_cons]
    intro p q h
    rw [StateT.run_bind] at h
    cases e : (f x ()).run p with
    | none => rw [e] at h; contradiction
    | some z =>
      obtain ⟨v,r⟩ := z
      obtain ⟨rfl,le⟩ := body x p r v e
      rw [e] at h
      exact Nat.le_trans le (ih r q h)

theorem yieldSeq {f : Walk (ForInStep Unit)} (u : Grows sp a) (v : Yields sp f) :
    Yields sp (a >>= fun _ => f) := by
  intro x y w h
  rw [StateT.run_bind] at h
  cases e : a.run x with
  | none => rw [e] at h; contradiction
  | some z =>
    obtain ⟨⟨⟩,r⟩ := z
    rw [e] at h
    obtain ⟨rfl,le⟩ := v r y w h
    exact ⟨rfl,Nat.le_trans (u x r e) le⟩

theorem yieldPure : Yields sp (pure (.yield ())) := by
  intro x y w h; cases h; exact ⟨rfl,Nat.le_refl _⟩

macro "count_sites" : tactic => `(tactic|
  repeat' first
    | exact growsAdd | exact growsPure | exact yieldPure
    | apply Grows.seq | apply yieldSeq
    | apply growsList | apply growsOpt | apply growsFor
    | apply_assumption
    | split | intro x)

set_option maxHeartbeats 1500000 in
theorem growsVisit {d : Nat} {node : Node} : Grows sp (visit d node) := by
  induction d generalizing node with
  | zero => intro x y h; rw [visit] at h; contradiction
  | succ d ih =>
    rw [visit.eq_def]
    dsimp only
    count_sites

theorem growsStmt {x d} : Grows sp (statements d x) := by
  cases x <;> simp only [statements] <;> (repeat' first | apply growsVisit | apply Grows.seq | apply growsOpt | intro)

theorem growsFunction {f} : Grows sp (functionSites f) := by
  have g : ∀ n node, Grows sp (visit n node) := fun _ _ => growsVisit
  unfold functionSites signature typeSites
  count_sites

theorem growsItem {i} : Grows sp (itemSites i) := by
  have g : ∀ n node, Grows sp (visit n node) := fun _ _ => growsVisit
  have f : ∀ a, Grows sp (functionSites a) := fun _ => growsFunction
  have entry : ∀ a, Grows sp (entrySites a) := by
    intro a; cases a <;> simp only [entrySites,exprSites,typeSites] <;> count_sites
  cases i <;> simp only [itemSites,signature,exprSites,typeSites] <;> count_sites

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots

