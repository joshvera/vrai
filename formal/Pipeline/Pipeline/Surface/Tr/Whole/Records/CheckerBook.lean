import Pipeline.Surface.Tr.Whole.Records.CheckerTrace

/-! During setup, account for ordinary headers before their visits
exist. A formula occupies its key even though it has no body signature. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

variable {s t z : St} {xs ys js : List Slot} {j : Slot}

def Valid (s : St) (j : Slot) :=
  j.1 ∈ List.range s.units.size ∧ j.2 ∈ items s j.1

theorem Env.valid (e : Env s t) : Valid t j ↔ Valid s j := by
  simp only [Valid,e.units,e.itemsEq]

theorem Unique.outside (d : Unique s) (v : Valid s j) :
    key s j.1 j.2 ∉ s.callableOrder := d.separate _ v.1 _ v.2

/-- The syntactic classification used in declareCallables. Only an
ordinary signature can schedule its block in the direct pass. -/
def formulaClass (f : FnItem) : Option Bool := match f.ret with
  | .mk (.path p []) _ => match p.segments with
    | [n] => if n.text == "Temporal" then some false else if n.text == "Fairness" then some true else none
    | _ => none
  | _ => none

structure Book (s : St) (xs : List Slot) : Prop where
  coverage : ∀ k a, signature (s.callables.get? k) = some a →
    (∃ j ∈ xs, key s j.1 j.2 = k) ∨ ∃ mb ∈ s.pending, mb.key = k
  listed : ∀ j ∈ xs, Valid s j ∧ s.callables.get? (key s j.1 j.2) ≠ none ∧
    ∀ a, signature (s.callables.get? (key s j.1 j.2)) = some a →
      Declaration s (key s j.1 j.2) j.2.2.2 j.1 a
  pending : ∀ mb ∈ s.pending, Queued s mb
  regular : ∀ j ∈ xs, ∀ a, signature (s.callables.get? (key s j.1 j.2)) = some a →
    formulaClass j.2.2.2 = none
  distinct : (xs.map fun j => key s j.1 j.2).Nodup

theorem Book.start (a : Account s []) : Book s [] := by
  refine ⟨?_,by simp,a.pending,by simp,by simp⟩
  intro k b sig
  exact .inr ((a.coverage k b sig).resolve_left (by simp))

theorem Book.grow (h : Book s xs) (e : Env s t) (g : Growth s t)
    (keep : ∀ j : Slot, Valid s j →
      t.callables.get? (key s j.1 j.2) = s.callables.get? (key s j.1 j.2)) :
    Book t xs := by
  obtain ⟨added,eq,news,covers⟩ := g.enqueue
  constructor
  · intro k a sig
    rw [eq]
    rcases covers k a sig with old | ⟨mb,member,hk⟩
    · rcases h.coverage k a old with ⟨j,mem,hj⟩ | ⟨mb,member,hk⟩
      · exact .inl ⟨j,mem,(e.keyEq _ _).trans hj⟩
      · exact .inr ⟨mb,List.mem_append_left _ member,hk⟩
    · exact .inr ⟨mb,List.mem_append_right _ member,hk⟩
  · intro j hj
    obtain ⟨valid,hit,decl⟩ := h.listed j hj
    rw [e.keyEq,keep _ valid]
    exact ⟨e.valid.mpr valid,hit,fun a sig => g.retain (decl a sig)⟩
  · intro mb member
    rw [eq] at member
    rcases List.mem_append.mp member with old | new
    · obtain ⟨a,d⟩ := h.pending mb old
      exact ⟨a,g.retain d⟩
    · exact news mb new
  · intro j hj a hit
    rw [e.keyEq,keep _ (h.listed j hj).1] at hit
    exact h.regular j hj a hit
  · simpa only [e.keyEq] using h.distinct

theorem Book.effect (h : Book s xs) (e : Effect true s t) (d : Unique t) : Book t xs := by
  apply h.grow e.env (e.growth d.order)
  intro j v
  exact (e.outside _ (by rw [← e.env.keyEq]; exact d.outside (e.env.valid.mpr v))).1

def putItem (s : St) (k : String) (j : Slot) : St :=
  {s with fnDefs := s.fnDefs.insert k (j.2.2.2,j.1)}

theorem Book.putItem {k} (h : Book s xs) (fresh : s.callables.get? k = none) :
    Book (Pass.putItem s k j) xs := by
  refine h.grow ⟨rfl,rfl,rfl⟩ ?_ (fun _ _ => rfl)
  refine ⟨?_,⟨[],by simp [Pass.putItem],by simp,fun _ _ hit => .inl hit⟩,fun hit => hit⟩
  intro k' f u a decl
  have ne : k ≠ k' := by
    intro eq
    have hit := decl.callable
    rw [← eq,fresh] at hit; contradiction
  refine ⟨?_,decl.callable,decl.kind,decl.arity⟩
  simp only [Pass.putItem,Std.HashMap.get?_insert,beq_iff_eq,ne,↓reduceIte,decl.item]

def putCall (s : St) (k : String) (c : Check.Callable) : St :=
  {s with callables := s.callables.insert k c}

def Shape (f : FnItem) (c : Check.Callable) : Prop :=
  ∀ a, signature (some c) = some a →
    f.kind = (if a.action then .action else .fn) ∧
    a.params.length = f.params.length + f.selfParam.toList.length ∧ formulaClass f = none

theorem Book.putCall {k c} (h : Book s xs) (v : Valid s j) (eq : key s j.1 j.2 = k)
    (fresh : s.callables.get? k = none) (item : s.fnDefs.get? k = some (j.2.2.2,j.1))
    (shape : Shape j.2.2.2 c) : Book (putCall s k c) (xs ++ [j]) := by
  let t := Pass.putCall s k c
  have env : Env s t := ⟨rfl,rfl,rfl⟩
  have keep : ∀ k', k ≠ k' → t.callables.get? k' = s.callables.get? k' := by
    intro k' ne; simp only [t,Pass.putCall,Std.HashMap.get?_insert,beq_iff_eq,ne,↓reduceIte]
  have new : t.callables.get? k = some c := by simp [t,Pass.putCall]
  change Book t _
  constructor
  · intro k' a sig
    by_cases e : k = k'
    · exact .inl ⟨j,by simp,(env.keyEq _ _).trans (eq.trans e)⟩
    rw [keep _ e] at sig
    rcases h.coverage k' a sig with ⟨i,mem,hi⟩ | pending
    · exact .inl ⟨i,List.mem_append_left _ mem,(env.keyEq _ _).trans hi⟩
    · exact .inr pending
  · intro i mem
    rw [env.keyEq]
    rcases List.mem_append.mp mem with old | last
    · obtain ⟨ok,hit,decl⟩ := h.listed i old
      have ne : k ≠ key s i.1 i.2 := by intro e; apply hit; rwa [← e]
      rw [keep _ ne]
      refine ⟨env.valid.mpr ok,hit,?_⟩
      intro a sig
      have d := decl a sig
      exact ⟨d.item,by rw [keep _ ne]; exact sig,d.kind,d.arity⟩
    · cases List.mem_singleton.mp last
      rw [eq,new]
      refine ⟨env.valid.mpr v,by simp,?_⟩
      intro a sig
      exact ⟨item,by rw [new]; exact sig,(shape a sig).1,(shape a sig).2.1⟩
  · intro mb mem
    obtain ⟨a,d⟩ := h.pending mb mem
    have ne : k ≠ mb.key := by
      intro e
      have hit := d.callable
      rw [← e,fresh] at hit; contradiction
    exact ⟨a,d.item,by rw [keep _ ne]; exact d.callable,d.kind,d.arity⟩
  · intro i mem a hit
    rw [env.keyEq] at hit
    rcases List.mem_append.mp mem with old | last
    · have ne : k ≠ key s i.1 i.2 := by
        intro same; apply (h.listed i old).2.1; rwa [← same]
      rw [keep _ ne] at hit
      exact h.regular i old a hit
    · cases List.mem_singleton.mp last
      rw [eq,new] at hit
      exact (shape a hit).2.2
  · simp only [List.map_append,List.map_singleton,env.keyEq,List.nodup_append]
    refine ⟨h.distinct,by simp,?_⟩
    intro x hx y hy same
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hx
    cases List.mem_singleton.mp hy
    apply (h.listed i mem).2.1
    rw [same,eq,fresh]

structure Stage (s t : St) (js : List Slot) : Prop where
  trail : Trail s t
  cur : t.cur = s.cur
  flags : modeBits t = modeBits s
  clear : t.opaqueTys = s.opaqueTys
  ledger : Ledger s t
  located : Located s → Located t
  tables : Tables s t
  bounds : BoundFrame s t
  resolutions : ResFrame s t
  writers : Unique t → NewBounds s t
  plan : constantPlan t = constantPlan s
  /-- The ordinary pass interleaves lazy specializations with ordinary
  header writes. Both must retain signatures read by range endpoints. -/
  calls : Unique t → ∀ {k c}, s.callables.get? k = some c → t.callables.get? k = some c
  getters : Unique t → Getters s → Getters t
  run : Unique t → ∀ {xs}, Book s xs → Book t (xs ++ js)

theorem Stage.append (a : Stage s t xs) (b : Stage t z ys) : Stage s z (xs ++ ys) := by
  refine ⟨a.trail.trans b.trail,b.cur.trans a.cur,b.flags.trans a.flags,
    b.clear.trans a.clear,a.ledger.trans b.ledger,b.located ∘ a.located,a.tables.trans b.tables,
    a.bounds.trans b.bounds,a.resolutions.trans b.resolutions,
    fun d => (a.writers (b.trail.unique d)).trans (b.writers d) b.bounds
      (congrArg Prod.fst b.flags) b.trail.order b.resolutions (b.calls d),b.plan.trans a.plan,
    fun d _ _ hit => b.calls d (a.calls (b.trail.unique d) hit),
    fun d => b.getters d ∘ a.getters (b.trail.unique d),?_⟩
  intro d prev h
  rw [← List.append_assoc]
  exact b.run d (a.run (b.trail.unique d) h)

theorem Progress.stage (e : Progress true s t) : Stage s t [] :=
  ⟨e.toEffect.trail,e.cur,e.flags,e.clear,e.ledger,e.located,e.tables rfl,e.bounds,
    e.resolutions,fun d => e.writers d.order,e.plan,
    fun d => (e.growth d.order).read,fun d => e.getters.valid d.order,
    fun d _ h => by rw [List.append_nil]; exact h.effect e.toEffect d⟩

theorem Stage.before (e : Progress true s t) (a : Stage t z xs) : Stage s z xs :=
  e.stage.append a

theorem Stage.after (a : Stage s t xs) (e : Progress true t z) : Stage s z xs := by
  simpa only [List.append_nil] using a.append e.stage

theorem Stage.localUnit {i} (a : Stage {s with cur := i} t xs) :
    Stage s {t with cur := s.cur} xs := by
  refine ⟨⟨⟨a.trail.env.input,a.trail.env.names,a.trail.env.generic⟩,a.trail.order⟩,rfl,a.flags,
    a.clear,a.ledger,a.located,?_,a.bounds,a.resolutions,fun d => a.writers ⟨d.order,d.separate⟩,a.plan,
    fun d => a.calls ⟨d.order,d.separate⟩,fun d => a.getters ⟨d.order,d.separate⟩,?_⟩
  · exact (Tables.same (s := s) (t := {s with cur := i}) rfl rfl rfl rfl rfl rfl rfl).trans
      (a.tables.trans (.same rfl rfl rfl rfl rfl rfl rfl))
  intro d prev h
  have start : Book {s with cur := i} prev :=
    h.grow ⟨rfl,rfl,rfl⟩ (.unchanged rfl rfl rfl) (fun _ _ => rfl)
  have endBook := a.run ⟨d.order,d.separate⟩ start
  exact endBook.grow ⟨rfl,rfl,rfl⟩ (.unchanged rfl rfl rfl) (fun _ _ => rfl)

/-- The ordinary item write precedes type checking. Distinctness at
the end protects *both* tables at that key throughout the gap. -/
theorem Stage.register {k c} (v : Valid s j) (eq : key s j.1 j.2 = k)
    (fresh : s.callables.get? k = none) (e : Progress true (putItem s k j) z)
    (shape : Shape j.2.2.2 c) : Stage s (putCall z k c) [j] := by
  have env : Env s z := ⟨e.input,(e.names rfl).1,(e.names rfl).2⟩
  have vz := env.valid.mpr v
  have kz := (env.keyEq _ _).trans eq
  have prior (d : Unique (putCall z k c)) : Unique z :=
    Trail.unique (t := putCall z k c) ⟨⟨rfl,rfl,rfl⟩,List.suffix_refl _⟩ d
  have holds (d : Unique (putCall z k c)) :=
    e.outside k (by rw [← kz]; exact (prior d).outside vz)
  have preserve (d : Unique (putCall z k c)) {key val}
      (hit : z.callables.get? key = some val) :
      (putCall z k c).callables.get? key = some val := by
    have ne : k ≠ key := by rintro rfl; rw [(holds d).1.trans fresh] at hit; contradiction
    change (z.callables.insert k c).get? key = some val
    rw [Std.HashMap.get?_insert,ite_eq_right (by simpa using ne),hit]
  refine ⟨⟨⟨e.input,env.names,env.generic⟩,e.order⟩,e.cur,e.flags,e.clear,e.ledger,e.located,
    ?_,e.bounds,e.resolutions,?_,e.plan,?_,?_,?_⟩
  · exact (Tables.same (s := s) (t := putItem s k j) rfl rfl rfl rfl rfl rfl rfl).trans
      ((e.tables rfl).trans (.same rfl rfl rfl rfl rfl rfl rfl))
  · intro d
    exact (e.writers (prior d).order).trans (u := putCall z k c) (.same rfl) (.same rfl rfl)
      rfl (List.suffix_refl _) (.same rfl rfl rfl) (preserve d)
  · intro d key val hit
    exact preserve d ((e.growth (prior d).order).read hit)
  · intro d h
    have known : Getters z := e.getters.valid (prior d).order h
    apply known.transfer (t := putCall z k c) rfl
    exact fun {_ _} => preserve d
  intro d prev h
  have ready := ((h.putItem (j := j) fresh).effect e.toEffect (prior d))
  exact ready.putCall vz kz ((holds d).1.trans fresh)
    ((holds d).2.trans (by simp [putItem])) shape

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
