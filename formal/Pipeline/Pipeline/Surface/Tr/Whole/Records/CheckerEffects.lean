import Pipeline.Surface.Tr.Whole.Records.BodyPatternTrail
import Pipeline.Surface.Tr.Whole.Records.CheckerResolution

/-! F0019, #440. Effects of a successful checker subcomputation. Read
the append-only instance log forwards for stability, and backwards for
freshness. Type declaration alone can change the header environment. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

/-- The checker chooses all modes at entry. A subcomputation may
change the current unit or receiver while retaining all three bits. -/
def modeBits (s : St) : Bool × Bool × Bool := (s.record, s.staticOnly, s.structLets)

structure Effect (locked : Bool) (s t : St) : Prop where
  input : Stable s t
  cur : t.cur = s.cur
  flags : modeBits t = modeBits s
  names : locked = true → t.names = s.names ∧ t.genericStructs = s.genericStructs
  order : s.callableOrder <:+ t.callableOrder
  outside : ∀ k ∉ t.callableOrder, t.callables.get? k = s.callables.get? k ∧
    t.fnDefs.get? k = s.fnDefs.get? k
  growth : t.callableOrder.Nodup → Growth s t

variable {s t u : St} {b : Bool} {α β : Type}

theorem Effect.record (h : Effect b s t) : t.record = s.record :=
  congrArg Prod.fst h.flags

theorem Effect.staticOnly (h : Effect b s t) : t.staticOnly = s.staticOnly :=
  congrArg (fun f => f.2.1) h.flags

theorem Effect.structLets (h : Effect b s t) : t.structLets = s.structLets :=
  congrArg (fun f => f.2.2) h.flags

theorem Effect.same (input : Stable s t) (cur : t.cur = s.cur) (flags : modeBits t = modeBits s)
    (names : b = true → t.names = s.names ∧ t.genericStructs = s.genericStructs)
    (order : t.callableOrder = s.callableOrder) (calls : t.callables = s.callables)
    (defs : t.fnDefs = s.fnDefs) (queue : t.pending = s.pending) : Effect b s t :=
  ⟨input,cur,flags,names,by rw [order]; exact List.suffix_refl _,fun _ _ => by rw [calls,defs]; exact ⟨rfl,rfl⟩,
    fun _ => Growth.unchanged defs calls queue⟩

theorem Effect.refl (s : St) : Effect b s s :=
  .same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl

theorem Effect.trans (x : Effect b s t) (y : Effect b t u) : Effect b s u := by
  refine ⟨Eq.trans y.input x.input,y.cur.trans x.cur,y.flags.trans x.flags,fun h =>
    ⟨(y.names h).1.trans (x.names h).1,(y.names h).2.trans (x.names h).2⟩,
    x.order.trans y.order,?_,fun nd => (x.growth (y.order.sublist.nodup nd)).trans (y.growth nd)⟩
  intro k hk
  have old := x.outside k (fun h => hk (y.order.subset h))
  have new := y.outside k hk
  exact ⟨new.1.trans old.1,new.2.trans old.2⟩

/-- After the declaration pass, the variant registry is fixed. A
specialization may still append a nominal type, and a first use of an
alias may still fill an empty cache entry. -/
structure Tables (s t : St) : Prop where
  units : t.units = s.units
  names : t.names = s.names
  generic : t.genericTypes = s.genericTypes
  globals : t.ctors = s.ctors
  size : s.types.size ≤ t.types.size
  rows : ∀ i, i < s.types.size → t.types[i]? = s.types[i]?
  origin : ∀ i, i < s.types.size → t.monoOrigin.get? i = s.monoOrigin.get? i
  cache : ∀ k a, s.aliasTys.get? k = some a → t.aliasTys.get? k = some a

theorem Tables.same (units : t.units = s.units) (names : t.names = s.names)
    (generic : t.genericTypes = s.genericTypes) (globals : t.ctors = s.ctors)
    (types : t.types = s.types) (origin : t.monoOrigin = s.monoOrigin)
    (cache : t.aliasTys = s.aliasTys) : Tables s t :=
  ⟨units,names,generic,globals,by simp [types],fun _ _ => by rw [types],
    fun _ _ => by rw [origin],fun _ _ h => by rwa [cache]⟩

theorem Tables.refl (s : St) : Tables s s := .same rfl rfl rfl rfl rfl rfl rfl

theorem Tables.trans (x : Tables s t) (y : Tables t u) : Tables s u :=
  ⟨y.units.trans x.units,y.names.trans x.names,y.generic.trans x.generic,y.globals.trans x.globals,
    Nat.le_trans x.size y.size,fun i h => (y.rows i (Nat.lt_of_lt_of_le h x.size)).trans (x.rows i h),
    fun i h => (y.origin i (Nat.lt_of_lt_of_le h x.size)).trans (x.origin i h),
    fun k a h => y.cache k a (x.cache k a h)⟩

/-- Every queued definition comes from an impl in the recorded unit. -/
def HasImpl (units : Array Check.SrcUnit) (u : Nat) (j : ImplItem) : Prop :=
  u < units.size ∧ Item.impl j ∈ units[u]!.file.items

def HasMethod (units : Array Check.SrcUnit) (u : Nat) (f : FnItem) : Prop :=
  u < units.size ∧ ∃ j, Item.impl j ∈ units[u]!.file.items ∧ f ∈ j.items

/-- The queue is the unconsumed suffix of the registration order. A
successful subcomputation preserves the already consumed prefix. -/
def Ledger (s t : St) : Prop :=
  ∀ xs, s.callableOrder.reverse = xs ++ s.pending.map (·.key) →
    t.callableOrder.reverse = xs ++ t.pending.map (·.key)

theorem Ledger.same (order : t.callableOrder = s.callableOrder)
    (queue : t.pending = s.pending) : Ledger s t := by
  unfold Ledger; rw [order,queue]; exact fun _ h => h

theorem Ledger.trans (x : Ledger s t) (y : Ledger t u) : Ledger s u :=
  fun xs => y xs ∘ x xs

/-- Pending jobs inherit their unit from a registered impl. No current
unit, receiver or block-local field appears in this predicate. -/
def Located (s : St) : Prop :=
  (∀ k is, s.genericImpls.get? k = some is → ∀ u j, (u,j) ∈ is → HasImpl s.units u j) ∧
  (∀ u j, (u,j) ∈ s.builtinImpls → HasImpl s.units u j) ∧
  (∀ mb ∈ s.pending, HasMethod s.units mb.unit mb.item)

/-- Once a range has a payload, both its value and its saved
declaration context survive later checks, including equal-key writes. -/
def BoundFrame (s t : St) : Prop :=
  ∀ k v, s.boundExprs.get? k = some v →
    t.boundExprs.get? k = some v ∧ t.boundNames.get? k = s.boundNames.get? k

theorem BoundFrame.same (values : t.boundExprs = s.boundExprs)
    (owners : t.boundNames = s.boundNames) : BoundFrame s t := by
  intro k v hit
  rw [values,owners]
  exact ⟨hit,rfl⟩

theorem BoundFrame.trans (x : BoundFrame s t) (y : BoundFrame t u) : BoundFrame s u := by
  intro k v hit
  obtain ⟨mid,old⟩ := x k v hit
  obtain ⟨last,owner⟩ := y k v mid
  exact ⟨last,owner.trans old⟩

/-- Constant lookup and the list traversed by defineConsts are installed
together. Subsequent declarations must preserve both. -/
def constantPlan (s : St) := (s.consts,s.constOrder)

/-- Committed checks may add conflicting instance writes. The owner and
unit in the key belong to the write, even after leaving its scope. -/
def ClashFrame (s t : St) : Prop :=
  ∀ p, s.monoClash.contains p = true → t.monoClash.contains p = true

theorem ClashFrame.same (h : t.monoClash = s.monoClash) : ClashFrame s t :=
  fun _ hit => h.symm ▸ hit

theorem ClashFrame.trans (x : ClashFrame s t) (y : ClashFrame t u) : ClashFrame s u :=
  fun p => y p ∘ x p

/-- Every installed derived field points to a function with the checked
result type. The table stores no parameter list. -/
def Getters (s : St) : Prop :=
  ∀ {owner name key ty}, (owner,name,key,ty) ∈ s.derived →
    ∃ ps, s.callables.get? key = some (.fn ps ty)

theorem Getters.transfer (h : Getters s) (rows : t.derived = s.derived)
    (read : ∀ {k c}, s.callables.get? k = some c → t.callables.get? k = some c) :
    Getters t := by
  intro o n k ty mem
  rw [rows] at mem
  obtain ⟨ps,hit⟩ := h mem
  exact ⟨ps,read hit⟩

/-- Retain reads from any intermediate state. For registration, use
the same no-duplicate hypothesis as the callable log. -/
structure GetterFrame (s t : St) : Prop where
  keep : s.derived ⊆ t.derived
  valid : t.callableOrder.Nodup → Getters s → Getters t

theorem GetterFrame.same (rows : t.derived = s.derived) (calls : t.callables = s.callables) :
    GetterFrame s t :=
  ⟨by rw [rows]; exact List.Subset.refl _,fun _ h => h.transfer rows (by intros; rwa [calls])⟩

theorem GetterFrame.trans (x : GetterFrame s t) (y : GetterFrame t u)
    (order : t.callableOrder <:+ u.callableOrder) : GetterFrame s u :=
  ⟨List.Subset.trans x.keep y.keep,fun nd => y.valid nd ∘ x.valid (order.sublist.nodup nd)⟩

/-- Keep the original effect projection available to callers which only
need the callable log. Its fields alone do not imply table stability. -/
structure Progress (locked : Bool) (s t : St) : Prop extends Effect locked s t where
  clear : t.opaqueTys = s.opaqueTys
  ledger : Ledger s t
  located : Located s → Located t
  tables : locked = true → Tables s t
  bounds : BoundFrame s t
  resolutions : ResFrame s t
  plan : constantPlan t = constantPlan s
  clashes : ClashFrame s t
  getters : GetterFrame s t
  patterns : BodyQuant.PatternTrail s t

theorem Progress.constants (h : Progress b s t) : t.consts = s.consts :=
  congrArg Prod.fst h.plan

theorem Progress.refl (s : St) : Progress b s s := ⟨.refl _,rfl,.same rfl rfl,id,(fun _ => .refl _),.same rfl rfl,.refl _,rfl,.same rfl,.same rfl rfl,.refl _⟩

theorem Progress.trans (x : Progress b s t) (y : Progress b t u) : Progress b s u :=
  ⟨x.toEffect.trans y.toEffect,y.clear.trans x.clear,x.ledger.trans y.ledger,
    y.located ∘ x.located,(fun h => (x.tables h).trans (y.tables h)),x.bounds.trans y.bounds,
    x.resolutions.trans y.resolutions,y.plan.trans x.plan,x.clashes.trans y.clashes,x.getters.trans y.getters y.order,
    x.patterns.trans y.patterns⟩

theorem Progress.mark (p : String × NameSite) :
    Progress b s {s with monoClash := s.monoClash.insert p} := by
  refine ⟨.same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl,rfl,
    .same rfl rfl,id,(fun _ => .same rfl rfl rfl rfl rfl rfl rfl),
    .same rfl rfl,.same rfl rfl rfl,rfl,?_,.same rfl rfl,.same rfl rfl rfl⟩
  intro q hit
  simp [Std.HashSet.contains_insert,hit]

/-- Keeping an arbitrary earlier state allows a recording write to use
a snapshot obtained from get, including inside a conditional. -/
def From (b : Bool) (r : St) (f : M α) : Prop :=
  ∀ ⦃s⦄, Progress b r s → ∀ ⦃a t⦄, f.run s = .ok (a,t) → Progress b r t

def Safe (f : M α) := ∀ b r, From b r f

theorem Safe.run {f : M α} (h : Safe f) {a} (eq : f.run s = .ok (a,t)) :
    Effect b s t := (h b s (.refl _) eq).toEffect

theorem Safe.progress {f : M α} (h : Safe f) {a} (eq : f.run s = .ok (a,t)) :
    Progress b s t := h b s (.refl _) eq

theorem Safe.tables {f : M α} (h : Safe f) {a} (eq : f.run s = .ok (a,t)) :
    Tables s t := (h true s (.refl _) eq).tables rfl

variable {r : St} {f : M α} {k : α → M β}

theorem seq (x : From b r f) (y : ∀ a, From b r (k a)) : From b r (f >>= k) := by
  intro s pre a t ok
  obtain ⟨v,z,hx,hy⟩ := bindRun ok
  exact y v (x pre hx) hy

theorem read {k : St → M α} (y : ∀ s, Progress b r s → From b r (k s)) :
    From b r (get >>= k) := by
  intro s pre v t ok
  exact y s pre pre ok

theorem ret {a : α} : From b r (pure a) := by
  intro s pre a t h; cases h; exact pre

theorem query : From b r (get : M St) := by
  intro s pre a t h; cases h; exact pre

theorem failure {d : Diag} : From b r (throw d : M α) := by
  intro s pre a t h; contradiction

theorem changeState {m : St → St} (h : ∀ s, Progress b s (m s)) :
    From b r (modify m : M Unit) := by
  intro s pre a t eq; cases eq; exact pre.trans (h s)

theorem replaceState {u : St} (h : Progress b r u) : From b r (set u : M Unit) := by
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

theorem forMembers {b r} {α β : Type} {xs : List α} {init : β}
    {f : α → β → M (ForInStep β)}
    (h : ∀ a ∈ xs, ∀ c, From b r (f a c)) : From b r (forIn xs init f) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact ret
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (h x (.head _) init)
    intro n; cases n
    · exact ret
    · exact ih (fun a ha => h a (.tail _ ha))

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

theorem Progress.atUnit (e : Progress b s t) (i : Nat) :
    Progress b {s with cur := i} {t with cur := i} := by
  refine ⟨⟨e.input,rfl,e.flags,e.names,e.order,e.outside,?_⟩,e.clear,e.ledger,e.located,?_,e.bounds,e.resolutions,e.plan,e.clashes,⟨e.getters.keep,e.getters.valid⟩,
    e.patterns.scope (.same rfl rfl rfl) (.same rfl rfl rfl)⟩
  · intro nd
    exact (Growth.unchanged (s := {s with cur := i}) (t := s) rfl rfl rfl).trans
      ((e.growth nd).trans (.unchanged rfl rfl rfl))
  · intro h
    exact (Tables.same (s := {s with cur := i}) (t := s) rfl rfl rfl rfl rfl rfl rfl).trans
      ((e.tables h).trans (.same rfl rfl rfl rfl rfl rfl rfl))

theorem underUnit {i} (h : From b {r with cur := i} f) : From b r (Check.inUnit i f) := by
  intro s pre a t run
  obtain ⟨z,ok,rfl⟩ := inUnitEffect run
  have p := h (pre.atUnit i) ok
  rw [pre.cur]
  exact p.atUnit r.cur

theorem localUnit {i} (h : ∀ z : St, z.cur = i → From b z f) : From b r (Check.inUnit i f) := by
  exact underUnit (h _ rfl)

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
