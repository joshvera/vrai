import SpockIR.SymEval

/-!
# Renaming commutes with the operations on sets and maps

On well-formed values (`Val.WF`) renaming commutes with the operations that read the order:
`normSet` and `filter` on sets (`renSet_normSet`, `renSet_filter`, `memSorted_rename`), and
`lookup`, `put`, `erase` and the keys of maps (`lookup_rename`, `put_rename`, `erase_rename`,
`keys_renMap`), for a key compatible with the map's keys (`KeyOk`). Each is by `SortedK.ext`:
two sorted lists with the same members are equal.

The second half is the vocabulary of `SpockIR.Equivariant`: `RelM R r r'` relates two results
of the evaluator, values by `R` and errors by equality; `RV g` relates a well-formed value to
its renaming, `RV0 g` a canonical one (an operator's answer before `okVal`); with the
congruence rules for `bind`, `mapM`, `forIn` and `need`.
-/

namespace SpockIR

namespace Val

variable (g : Renaming)

/-! ### Sets -/

theorem renSet_normSet {l : List Val} (hw : ∀ x ∈ l, WF x) (hpc : PC l) :
    renSet g (normSet l) = normSet (l.map (rename g)) := by
  refine (normSet_eq_of (pc_map_rename g hpc) (sorted_renSet g
    (fun x hx => hw x ((mem_normSet hpc).1 hx))
    (hpc.sub fun a ha => (mem_normSet hpc).1 ha) (sorted_normSet hpc)) fun z => ?_).symm
  rw [mem_renSet, List.mem_map]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, (mem_normSet hpc).1 hx, e⟩,
    fun ⟨x, hx, e⟩ => ⟨x, (mem_normSet hpc).2 hx, e⟩⟩

theorem normSet_perm {l l' : List Val} (hpc : PC l) (p : l'.Perm l) : normSet l' = normSet l :=
  normSet_eq_of (hpc.perm p) (sorted_normSet hpc) fun _ => (mem_normSet hpc).trans p.mem_iff.symm

theorem renSet_filter {xs : List Val} {p p' : Val → Bool} (hw : ∀ x ∈ xs, WF x) (hpc : PC xs)
    (hs : Sorted xs) (h : ∀ x ∈ xs, p' (x.rename g) = p x) :
    (renSet g xs).filter p' = renSet g (xs.filter p) := by
  refine SortedK.ext (List.Pairwise.filter _ (sorted_renSet g hw hpc hs))
    (sorted_renSet g (fun x hx => hw x (List.mem_filter.1 hx).1)
      (hpc.sub fun a ha => (List.mem_filter.1 ha).1) (List.Pairwise.filter _ hs)) fun z => ?_
  simp only [List.mem_filter, mem_renSet]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hp⟩
    exact ⟨x, ⟨hx, (h x hx) ▸ hp⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hp⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (h x hx).symm ▸ hp⟩

theorem cmp_rename_beq {a b : Val} (ha : WF a) (hb : WF b) (h : compat a b = true) :
    (cmp (a.rename g) (b.rename g) == .eq) = (cmp a b == .eq) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact cmp_rename_eq g ha hb h

theorem memSorted_map_rename {x : Val} {xs : List Val} (hx : WF x) (hw : ∀ y ∈ xs, WF y)
    (hc : ∀ y ∈ xs, compat x y = true) :
    memSorted (x.rename g) (xs.map (rename g)) = memSorted x xs := by
  simp only [memSorted, List.any_map]
  exact any_congr_mem fun y hy => cmp_rename_beq g hx (hw y hy) (hc y hy)

theorem memSorted_rename {x : Val} {xs : List Val} (hx : WF x) (hw : ∀ y ∈ xs, WF y)
    (hc : ∀ y ∈ xs, compat x y = true) :
    memSorted (x.rename g) (renSet g xs) = memSorted x xs := by
  rw [← memSorted_map_rename g hx hw hc]
  exact (perm_renSet g xs).any_eq

theorem all_compat_map {x : Val} {xs : List Val} :
    (xs.map (rename g)).all (compat (x.rename g)) = xs.all (compat x) := by
  rw [List.all_map]
  exact List.all_congr rfl fun y => compat_rename g x y

theorem all_compat_renSet {x : Val} {xs : List Val} :
    (renSet g xs).all (compat (x.rename g)) = xs.all (compat x) := by
  rw [(perm_renSet g xs).all_eq]; exact all_compat_map g

theorem all_compat_renMap {x : Val} {es : List (Val × Val)} :
    ((renMap g es).all fun e => compat (x.rename g) e.1) = es.all fun e => compat x e.1 := by
  rw [(perm_renMap g es).all_eq, List.all_map]
  exact List.all_congr rfl fun y => compat_rename g x y.1

/-! ### Maps -/

/-- What the map operations need of a map's entries and a key. -/
structure KeyOk (k : Val) (es : List (Val × Val)) : Prop where
  wk : WF k
  wf : ∀ e ∈ es, WF e.1
  sorted : SortedM es
  pc : PCK Prod.fst es
  ck : ∀ e ∈ es, compat k e.1 = true

variable {g}

theorem KeyOk.pc_cons {k v : Val} {es : List (Val × Val)} (h : KeyOk k es) :
    PCK Prod.fst ((k, v) :: es) := by
  intro a ha b hb
  rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hb with rfl | hb
  · exact h.wk.2
  · exact h.ck b hb
  · rw [compat_comm]; exact h.ck a ha
  · exact h.pc a ha b hb

theorem KeyOk.ren {k : Val} {es : List (Val × Val)} (h : KeyOk k es) :
    ∀ e ∈ renMap g es, compat (k.rename g) e.1 = true := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := mem_renMap.1 he
  simp only [renE, compat_rename]; exact h.ck x hx

theorem KeyOk.sorted_ren {k : Val} {es : List (Val × Val)} (h : KeyOk k es) :
    SortedM (renMap g es) := sorted_renMap g h.wf h.pc h.sorted

variable (g)

theorem lookup_rename {k : Val} {es : List (Val × Val)} (h : KeyOk k es) :
    lookup (k.rename g) (renMap g es) = (lookup k es).map (rename g) := by
  cases e : lookup k es with
  | none =>
    refine (lookup_eq_none h.sorted_ren h.ren).2 fun v hv => ?_
    obtain ⟨x, hx, hxe⟩ := mem_renMap.1 hv
    simp only [renE, Prod.mk.injEq] at hxe
    have := rename_inj g (h.wf x hx) h.wk hxe.1
    exact (lookup_eq_none h.sorted h.ck).1 e x.2 (this ▸ hx)
  | some v =>
    refine (lookup_eq_some h.sorted_ren h.ren).2 ?_
    exact mem_renMap.2 ⟨(k, v), (lookup_eq_some h.sorted h.ck).1 e, rfl⟩

theorem put_rename {k v : Val} {es : List (Val × Val)} (h : KeyOk k es) :
    put (k.rename g) (v.rename g) (renMap g es) = renMap g (put k v es) := by
  have hmem := fun e => mem_put (k := k) (v := v) (e := e) h.sorted h.ck
  refine SortedK.ext (sorted_put h.sorted_ren ?_) (sorted_renMap g ?_ ?_ (sorted_put h.sorted h.pc_cons))
    fun z => ?_
  · have := (pck_map_renE g (h.pc_cons (v := v)))
    exact this.sub fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ ((perm_renMap g es).mem_iff.1 ha)
  · intro e he
    rcases (hmem e).1 he with rfl | ⟨he, _⟩
    · exact h.wk
    · exact h.wf e he
  · exact (h.pc_cons (v := v)).sub fun a ha => by
      rcases (hmem a).1 ha with rfl | ⟨ha, _⟩
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ ha
  · rw [mem_put h.sorted_ren h.ren]
    constructor
    · rintro (rfl | ⟨hz, hne⟩)
      · exact mem_renMap.2 ⟨(k, v), (hmem _).2 (Or.inl rfl), rfl⟩
      · obtain ⟨x, hx, rfl⟩ := mem_renMap.1 hz
        exact mem_renMap.2 ⟨x, (hmem _).2 (Or.inr ⟨hx, fun e => hne (by simp [renE, e])⟩), rfl⟩
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_renMap.1 hz
      rcases (hmem _).1 hx with rfl | ⟨hx, hne⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨mem_renMap.2 ⟨x, hx, rfl⟩, fun e => hne (rename_inj g (h.wf x hx) h.wk e)⟩

theorem erase_rename {k : Val} {es : List (Val × Val)} (h : KeyOk k es) :
    erase (k.rename g) (renMap g es) = renMap g (erase k es) := by
  refine SortedK.ext (sorted_erase h.sorted_ren) (sorted_renMap g
    (fun e he => h.wf e ((mem_erase h.ck).1 he).1)
    (h.pc.sub fun a ha => ((mem_erase h.ck).1 ha).1) (sorted_erase h.sorted)) fun z => ?_
  rw [mem_erase h.ren, mem_renMap, mem_renMap]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hne⟩
    exact ⟨x, (mem_erase h.ck).2 ⟨hx, fun e => hne (by simp [renE, e])⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx, hne⟩ := (mem_erase h.ck).1 hx
    exact ⟨⟨x, hx, rfl⟩, fun e => hne (rename_inj g (h.wf x hx) h.wk e)⟩

theorem keys_renMap {es : List (Val × Val)} (hw : ∀ e ∈ es, WF e.1) (hpc : PCK Prod.fst es)
    (hs : SortedM es) : (renMap g es).map Prod.fst = renSet g (es.map Prod.fst) := by
  have key : ∀ l : List (Val × Val), SortedM l → Sorted (l.map Prod.fst) := fun l h =>
    (List.pairwise_map (f := Prod.fst) (R := fun a b => cmp (id a) (id b) = .lt)).2 h
  refine SortedK.ext (key _ (sorted_renMap g hw hpc hs)) (sorted_renSet g ?_ ?_ (key _ hs))
    fun z => ?_
  · intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact hw e he
  · intro a ha b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hb
    exact hpc e he f hf
  · simp only [List.mem_map, mem_renMap, mem_renSet]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩; exact ⟨e.1, ⟨e, he, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩; exact ⟨renE g e, ⟨e, he, rfl⟩, rfl⟩

theorem wf_mkSet {l : List Val} (hw : ∀ x ∈ l, WF x) (hpc : PC l) : WF (mkSet l) :=
  wf_set.2 ⟨fun x hx => hw x ((mem_normSet hpc).1 hx),
    hpc.sub fun _ ha => (mem_normSet hpc).1 ha, sorted_normSet hpc⟩

theorem rename_mkSet {l : List Val} (hw : ∀ x ∈ l, WF x) (hpc : PC l) :
    (mkSet l).rename g = mkSet (l.map (rename g)) := by
  simp only [mkSet, rename_set, renSet_normSet g hw hpc]

theorem pc_append {xs ys : List Val} (hx : PC xs) (hy : PC ys)
    (hc : compatA xs ys = true) : PC (xs ++ ys) := by
  intro a ha b hb
  rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
  · exact hx a ha b hb
  · exact compatA_iff.1 hc a ha b hb
  · rw [compat_comm]; exact compatA_iff.1 hc b hb a ha
  · exact hy a ha b hb

end Val

/-! ### Related results -/

/-- Results related by `R`; errors equal. -/
def RelM {α β : Type} (R : α → β → Prop) (r : M α) (r' : M β) : Prop :=
  match r, r' with
  | .ok a, .ok b => R a b
  | .error e, .error e' => e = e'
  | _, _ => False

/-- `b` is `φ a`, and `a` satisfies `I`. -/
@[reducible] def Rel {α β : Type} (φ : α → β) (I : α → Prop) (a : α) (b : β) : Prop :=
  b = φ a ∧ I a

@[simp] theorem relM_ok {α β : Type} {R : α → β → Prop} {a : α} {b : β} :
    RelM R (.ok a) (.ok b) ↔ R a b := Iff.rfl
@[simp] theorem relM_pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} :
    RelM R (pure a) (pure b) ↔ R a b := Iff.rfl
@[simp] theorem relM_error {α β : Type} {R : α → β → Prop} {e e' : Err} :
    RelM R (.error e) (.error e') ↔ e = e' := Iff.rfl
@[simp] theorem relM_ok_error {α β : Type} {R : α → β → Prop} {a : α} {e : Err} :
    RelM R (.ok a) (.error e) ↔ False := Iff.rfl

/-- A value on the left of related results has a related value on the right. -/
theorem relM_of_ok {α β : Type} {R : α → β → Prop} {r : M α} {r' : M β} (h : RelM R r r') {a : α}
    (ha : r = .ok a) : ∃ b, r' = .ok b ∧ R a b := by
  subst ha
  cases r' with
  | error e => exact False.elim h
  | ok b => exact ⟨b, rfl, h⟩
@[simp] theorem relM_error_ok {α β : Type} {R : α → β → Prop} {b : β} {e : Err} :
    RelM R (.error e) (.ok b) ↔ False := Iff.rfl

theorem RelM.pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    RelM R (Pure.pure a) (Pure.pure b) := h

theorem RelM.err {α β : Type} {R : α → β → Prop} (e : Err) :
    RelM R (.error e) (.error e) := rfl

theorem RelM.unsup {α β : Type} {R : α → β → Prop} (m : String) :
    RelM R (SpockIR.unsup m) (SpockIR.unsup m) := rfl

theorem RelM.undef {α β : Type} {R : α → β → Prop} (m : String) :
    RelM R (SpockIR.undef m) (SpockIR.undef m) := rfl

theorem RelM.bind {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {m : M α} {m' : M β}
    {k : α → M γ} {k' : β → M δ} (h : RelM R m m') (hk : ∀ a b, R a b → RelM Q (k a) (k' b)) :
    RelM Q (m >>= k) (m' >>= k') := by
  cases m <;> cases m'
  · exact h
  · exact h.elim
  · exact h.elim
  · exact hk _ _ h

theorem RelM.mono {α β : Type} {R S : α → β → Prop} {r : M α} {r' : M β}
    (h : RelM R r r') (hrs : ∀ a b, R a b → S a b) : RelM S r r' := by
  cases r <;> cases r'
  · exact h
  · exact h
  · exact h
  · exact hrs _ _ h

/-- Unless `b`, both refuse. -/
theorem RelM.need {α β : Type} {R : α → β → Prop} {b b' : Bool} {m : String} {k : Unit → M α}
    {k' : Unit → M β} (hb : b' = b) (h : b = true → RelM R (k ()) (k' ())) :
    RelM R (SpockIR.need b m >>= k) (SpockIR.need b' m >>= k') := by
  subst hb
  cases b'
  · exact rfl
  · exact h rfl

theorem RelM.mapM {α β γ : Type} {φ : β → γ} {I : β → Prop} {f : α → M β} {f' : α → M γ}
    (h : ∀ a, RelM (Rel φ I) (f a) (f' a)) :
    ∀ l : List α, RelM (Rel (List.map φ) fun bs => ∀ b ∈ bs, I b) (l.mapM f) (l.mapM f')
  | [] => ⟨rfl, fun _ hb => by simp at hb⟩
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons]
    refine RelM.bind (h a) fun b c hbc => RelM.bind (RelM.mapM h l) fun bs cs hbs => ?_
    obtain ⟨rfl, hb⟩ := hbc
    obtain ⟨rfl, hbs⟩ := hbs
    exact ⟨rfl, fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · exact hbs x hx⟩

/-- Related loop steps. -/
def RStep {β β' : Type} (R : β → β' → Prop) : ForInStep β → ForInStep β' → Prop
  | .done b, .done b' => R b b'
  | .yield b, .yield b' => R b b'
  | _, _ => False

theorem RelM.forIn {α β β' : Type} {R : β → β' → Prop} {f : α → β → M (ForInStep β)}
    {f' : α → β' → M (ForInStep β')}
    (h : ∀ a b b', R b b' → RelM (RStep R) (f a b) (f' a b')) :
    ∀ (l : List α) (b : β) (b' : β'), R b b' → RelM R (forIn l b f) (forIn l b' f')
  | [], _, _, hb => hb
  | a :: l, b, b', hb => by
    rw [List.forIn_cons, List.forIn_cons]
    refine RelM.bind (h a b b' hb) fun r r' hr => ?_
    match r, r', hr with
    | .done _, .done _, hr => exact hr
    | .yield b, .yield b', hr => exact RelM.forIn h l b b' hr

namespace Val

variable (g : Renaming)

/-- Renamed, from a well-formed value. -/
abbrev RV : Val → Val → Prop := Rel (rename g) WF

/-- Renamed, from a canonical value: an operator's answer before its check. -/
abbrev RV0 : Val → Val → Prop := Rel (rename g) fun v => canon v = true

/-- Renamed values, each well-formed. -/
abbrev RL : List Val → List Val → Prop := Rel (List.map (rename g)) fun vs => ∀ v ∈ vs, WF v

end Val

open Val

variable (g : Renaming)

theorem RelM.check {r r' : M Val} (h : RelM (RV0 g) r r') :
    RelM (RV g) (r >>= okVal) (r' >>= okVal) := by
  refine RelM.bind h fun a b hab => ?_
  obtain ⟨rfl, hc⟩ := hab
  unfold okVal
  rw [compat_rename]
  split
  · rename_i h; exact ⟨rfl, hc, h⟩
  · exact rfl

theorem RelM.weaken {r r' : M Val} (h : RelM (RV g) r r') : RelM (RV0 g) r r' :=
  h.mono fun _ _ hab => ⟨hab.1, hab.2.1⟩

/-! ### Scalars, fields, constructors -/

theorem rel_chk (k : Int) : RelM (RV0 g) (chk k) (chk k) := by
  unfold chk; split
  · exact rfl
  · exact ⟨rfl, rfl⟩

theorem rel_asBool (v : Val) : RelM Eq v.asBool (v.rename g).asBool := by
  cases v <;> exact rfl

theorem rel_asInt (v : Val) : RelM Eq v.asInt (v.rename g).asInt := by
  cases v <;> exact rfl

theorem wf_getElem? {xs : List Val} (h : ∀ x ∈ xs, WF x) {i : Nat} {v : Val}
    (e : xs[i]? = some v) : WF v := h v (List.mem_of_getElem? e)

theorem rel_fieldVals {v : Val} (hv : WF v) (i : Nat) :
    RelM (RV0 g) (fieldVals v i) (fieldVals (v.rename g) i) := by
  cases v <;> try exact rfl
  rename_i t fs
  simp only [fieldVals, rename_struct, List.getElem?_map]
  cases e : fs[i]? with
  | none => exact rfl
  | some x => exact ⟨rfl, (wf_getElem? (wf_struct.1 hv) e).1⟩

theorem rel_componentVals {v : Val} (hv : WF v) (i : Nat) :
    RelM (RV0 g) (componentVals v i) (componentVals (v.rename g) i) := by
  cases v <;> try exact rfl
  rename_i fs
  simp only [componentVals, rename_tuple, List.getElem?_map]
  cases e : fs[i]? with
  | none => exact rfl
  | some x => exact ⟨rfl, (wf_getElem? (wf_tuple.1 hv) e).1⟩

theorem canonL_of_wf {vs : List Val} (h : ∀ v ∈ vs, WF v) : canonL vs = true :=
  canonL_iff.2 fun v hv => (h v hv).1

theorem rel_struct (t : TypeId) {vs : List Val} (h : ∀ v ∈ vs, WF v) :
    RV0 g (.struct t vs) (.struct t (vs.map (rename g))) :=
  ⟨by simp, by simp [canon, canonL_of_wf h]⟩

theorem rel_ctor (t : TypeId) (i : Nat) {vs : List Val} (h : ∀ v ∈ vs, WF v) :
    RV0 g (.ctor t i vs) (.ctor t i (vs.map (rename g))) :=
  ⟨by simp, by simp [canon, canonL_of_wf h]⟩

theorem rel_tuple {vs : List Val} (h : ∀ v ∈ vs, WF v) :
    RV0 g (.tuple vs) (.tuple (vs.map (rename g))) :=
  ⟨by simp, by simp [canon, canonL_of_wf h]⟩

theorem rel_seq {vs : List Val} (h : ∀ v ∈ vs, WF v) :
    RV0 g (.seq vs) (.seq (vs.map (rename g))) :=
  ⟨by simp, by simp [canon, canonL_of_wf h]⟩

theorem rel_setLitS {vs : List Val} (h : ∀ v ∈ vs, WF v) :
    RelM (RV0 g) (setLitS vs) (setLitS (vs.map (rename g))) := by
  unfold setLitS
  rw [compatA_congr (.refl _) (.refl _) fun x _ y => compat_rename g x y]
  split
  · rename_i hc
    have hpc : PC vs := compatA_iff.1 hc
    exact ⟨(rename_mkSet g h hpc).symm, (wf_mkSet h hpc).1⟩
  · exact rfl

end SpockIR
