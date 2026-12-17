import Pipeline.Surface.Tr.Whole.Records.CheckerSchedule

/-! F0019, #440. Effects of a successful checker subcomputation. Read
the append-only instance log forwards for stability, and backwards for
freshness. Type declaration alone can change the header environment. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

structure Effect (locked : Bool) (s t : St) : Prop where
  input : Stable s t
  cur : t.cur = s.cur
  record : t.record = s.record
  names : locked = true → t.names = s.names ∧ t.genericStructs = s.genericStructs
  order : s.callableOrder <:+ t.callableOrder
  outside : ∀ k ∉ t.callableOrder, t.callables.get? k = s.callables.get? k ∧
    t.fnDefs.get? k = s.fnDefs.get? k
  growth : t.callableOrder.Nodup → Growth s t

variable {s t u : St} {b : Bool} {α β : Type}

theorem Effect.same (input : Stable s t) (cur : t.cur = s.cur) (record : t.record = s.record)
    (names : b = true → t.names = s.names ∧ t.genericStructs = s.genericStructs)
    (order : t.callableOrder = s.callableOrder) (calls : t.callables = s.callables)
    (defs : t.fnDefs = s.fnDefs) (queue : t.pending = s.pending) : Effect b s t :=
  ⟨input,cur,record,names,by rw [order]; exact List.suffix_refl _,fun _ _ => by rw [calls,defs]; exact ⟨rfl,rfl⟩,
    fun _ => Growth.unchanged defs calls queue⟩

theorem Effect.refl (s : St) : Effect b s s :=
  .same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl

theorem Effect.trans (x : Effect b s t) (y : Effect b t u) : Effect b s u := by
  refine ⟨Eq.trans y.input x.input,y.cur.trans x.cur,y.record.trans x.record,fun h =>
    ⟨(y.names h).1.trans (x.names h).1,(y.names h).2.trans (x.names h).2⟩,
    x.order.trans y.order,?_,fun nd => (x.growth (y.order.sublist.nodup nd)).trans (y.growth nd)⟩
  intro k hk
  have old := x.outside k (fun h => hk (y.order.subset h))
  have new := y.outside k hk
  exact ⟨new.1.trans old.1,new.2.trans old.2⟩

/-- Keeping an arbitrary earlier state allows a recording write to use
a snapshot obtained from get, including inside a conditional. -/
def From (b : Bool) (r : St) (f : M α) : Prop :=
  ∀ ⦃s⦄, Effect b r s → ∀ ⦃a t⦄, f.run s = .ok (a,t) → Effect b r t

def Safe (f : M α) := ∀ b r, From b r f

theorem Safe.run {f : M α} (h : Safe f) {a} (eq : f.run s = .ok (a,t)) :
    Effect b s t := h b s (.refl _) eq

variable {r : St} {f : M α} {k : α → M β}

theorem seq (x : From b r f) (y : ∀ a, From b r (k a)) : From b r (f >>= k) := by
  intro s pre a t ok
  obtain ⟨v,z,hx,hy⟩ := bindRun ok
  exact y v (x pre hx) hy

theorem read {k : St → M α} (y : ∀ s, Effect b r s → From b r (k s)) :
    From b r (get >>= k) := by
  intro s pre v t ok
  exact y s pre pre ok

theorem ret {a : α} : From b r (pure a) := by
  intro s pre a t h; cases h; exact pre

theorem query : From b r (get : M St) := by
  intro s pre a t h; cases h; exact pre

theorem failure {d : Diag} : From b r (throw d : M α) := by
  intro s pre a t h; contradiction

theorem changeState {m : St → St} (h : ∀ s, Effect b s (m s)) :
    From b r (modify m : M Unit) := by
  intro s pre a t eq; cases eq; exact pre.trans (h s)

theorem replaceState {u : St} (h : Effect b r u) : From b r (set u : M Unit) := by
  intro s pre a t eq; cases eq; exact h

theorem either {c : Prop} [Decidable c] {g : M α} (x : From b r f) (y : From b r g) :
    From b r (if c then f else g) := by split <;> assumption

theorem dependent {c : Prop} [Decidable c] {f : c → M α} {g : ¬c → M α}
    (x : ∀ h, From b r (f h)) (y : ∀ h, From b r (g h)) :
    From b r (if h : c then f h else g h) := by split <;> solve_by_elim

theorem attempt {g : Diag → M α} (x : From b r f) (y : ∀ d, From b r (g d)) :
    From b r (tryCatch f g) := by
  intro s pre a t ok
  change tryCatch (f.run s) (fun d => (g d).run s) = _ at ok
  cases eq : f.run s with
  | error d => rw [eq] at ok; exact y d pre ok
  | ok p => cases p; rw [eq] at ok; cases ok; exact x pre eq

theorem loop {xs : List α} {init : β} {step : α → β → M (ForInStep β)}
    (h : ∀ a c, From b r (step a c)) : From b r (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; apply ret
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply seq (h _ _)
    intro n; cases n
    · apply ret
    · apply ih

theorem rangeLoop {xs : Std.Legacy.Range} {init : β} {step : Nat → β → M (ForInStep β)}
    (h : ∀ a c, From b r (step a c)) : From b r (forIn xs init step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop h

theorem listMap {xs : List α} {step : α → M β}
    (h : ∀ a ∈ xs, From b r (step a)) : From b r (xs.mapM step) := by
  induction xs with
  | nil => rw [List.mapM_nil]; apply ret
  | cons a xs ih =>
    rw [List.mapM_cons]
    obtain ⟨ha,hs⟩ := List.forall_mem_cons.mp h
    exact seq ha fun _ => seq (ih hs) fun _ => ret

theorem optMap {x : Option α} {step : α → M β}
    (h : ∀ a, From b r (step a)) : From b r (x.mapM step) := by
  cases x with
  | none => apply ret
  | some a => exact seq (h a) fun _ => ret

theorem allM {xs : List α} {step : α → M Bool}
    (h : ∀ a, From b r (step a)) : From b r (xs.allM step) := by
  induction xs with
  | nil => apply ret
  | cons a xs ih =>
    rw [List.allM_cons]
    exact seq (h a) fun _ => either ih ret

theorem findM {xs : List α} {step : α → M Bool}
    (h : ∀ a, From b r (step a)) : From b r (xs.findM? step) := by
  induction xs with
  | nil => apply ret
  | cons a xs ih =>
    rw [List.findM?]
    apply seq (h a)
    intro c; cases c
    · exact ih
    · apply ret

theorem inUnitEffect {i} {a} (h : (Check.inUnit i f).run s = .ok (a,t)) :
    ∃ z, f.run {s with cur := i} = .ok (a,z) ∧ t = {z with cur := s.cur} := by
  unfold Check.inUnit at h
  simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,StateT.run_pure] at h
  obtain ⟨⟨x,z⟩,good,last⟩ := bindResult h
  cases last
  change (tryCatch (f.run {s with cur := i}) _) = .ok (x,z) at good
  cases eq : f.run {s with cur := i} with
  | error _ => rw [eq] at good; contradiction
  | ok p => cases p; rw [eq] at good; cases good; exact ⟨_,rfl,rfl⟩

theorem localUnit {i} (h : ∀ z : St, z.cur = i → From b z f) : From b r (Check.inUnit i f) := by
  intro s pre a t run
  obtain ⟨z,ok,rfl⟩ := inUnitEffect run
  have p := h {s with cur := i} rfl (.refl _) ok
  apply pre.trans
  refine ⟨p.input,rfl,p.record,p.names,p.order,p.outside,?_⟩
  intro nd
  have g := p.growth nd
  exact (Growth.unchanged (s := s) (t := {s with cur := i}) rfl rfl rfl).trans
    (g.trans (Growth.unchanged (t := {z with cur := s.cur}) rfl rfl rfl))

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
