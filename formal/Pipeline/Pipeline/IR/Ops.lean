import Pipeline.IR.Values
import SpockIR.Eval

/-!
# The IR's operations on encodings

Each lemma says that an operation of the IR on `enc`'s image is the image of Typed TLA's
operation, on canonical values: set normalisation, membership, map lookup, map update, keys,
ranges. With `cmp_enc` they carry `sim_e` through the set and map constructors.
-/

namespace Pipeline.IR

open TypedTLA

/-! ### Sets -/

theorem canonL_canonSet {l : List Val} (h : CanonL l) : CanonL (canonSet l) :=
  canonL_iff.2 fun x hx => canonL_iff.1 h x (mem_canonSet.1 hx)

theorem canon_set {l : List Val} (h : CanonL l) : Canon (.set (canonSet l)) :=
  ⟨canonL_canonSet h, inc_canonSet l⟩

theorem canonL_filter {l : List Val} (p : Val → Bool) (h : CanonL l) : CanonL (l.filter p) :=
  canonL_iff.2 fun x hx => canonL_iff.1 h x (List.mem_filter.1 hx).1

theorem canonL_append {l l' : List Val} (h : CanonL l) (h' : CanonL l') : CanonL (l ++ l') :=
  canonL_iff.2 fun x hx => (List.mem_append.1 hx).elim (canonL_iff.1 h x) (canonL_iff.1 h' x)

theorem memSorted_enc {v : Val} (hv : Canon v) : ∀ {xs : List Val}, CanonL xs →
    SpockIR.Val.memSorted (enc v) (encL xs) = decide (v ∈ xs)
  | [], _ => by simp [SpockIR.Val.memSorted, encL]
  | x :: xs, h => by
    have ih := memSorted_enc hv h.2
    simp only [SpockIR.Val.memSorted] at ih ⊢
    simp only [encL, List.any_cons, cmp_enc_eq hv h.1, ih, List.mem_cons, Bool.decide_or]

/-- Inserting into a sorted set is `canonSet` of the list with one more element. -/
theorem insertSorted_enc {x : Val} (hx : Canon x) : ∀ {acc : List Val}, CanonL acc → Inc acc →
    SpockIR.Val.insertSorted (enc x) (encL acc) = encL (canonSet (x :: acc))
  | [], _, _ => by
    rw [canonSet_inc (List.pairwise_singleton _ _)]; rfl
  | y :: ys, hc, hi => by
    have hi' := List.pairwise_cons.1 hi
    simp only [encL, SpockIR.Val.insertSorted, cmp_enc x y hx hc.1]
    cases hxy : Val.cmp x y with
    | lt =>
      have : Inc (x :: y :: ys) := List.pairwise_cons.2
        ⟨fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ hxy)
          (fun hz => Val.cmp_lt_trans hxy (hi'.1 z hz)), hi⟩
      simp only [canonSet_inc this, encL]
    | eq =>
      have e := (Val.cmp_eq_iff x y).1 hxy
      subst e
      have : canonSet (x :: x :: ys) = x :: ys := canonSet_eq_of hi fun z => by simp
      simp only [this, encL]
    | gt =>
      have hyx : Val.cmp y x = .lt := by
        have := Val.cmp_swap x y; rw [hxy] at this; exact this.symm
      have : canonSet (x :: y :: ys) = y :: canonSet (x :: ys) := by
        refine canonSet_eq_of (List.pairwise_cons.2 ⟨fun z hz => ?_, inc_canonSet _⟩) fun z => ?_
        · rcases List.mem_cons.1 (mem_canonSet.1 hz) with e | hz
          · exact e ▸ hyx
          · exact hi'.1 z hz
        · simp only [List.mem_cons, mem_canonSet]
          exact ⟨fun h => by rcases h with h | h | h <;> simp [h],
            fun h => by rcases h with h | h | h <;> simp [h]⟩
      simp only [this, encL, insertSorted_enc hx hc.2 hi'.2]

/-- The IR's set normalisation on encodings is `canonSet`. -/
theorem normSet_enc {l : List Val} (h : CanonL l) :
    SpockIR.Val.normSet (encL l) = encL (canonSet l) := by
  suffices key : ∀ (l acc : List Val), CanonL l → CanonL acc → Inc acc →
      (encL l).foldl (fun a x => SpockIR.Val.insertSorted x a) (encL acc) =
        encL (canonSet (acc ++ l)) by
    simpa [SpockIR.Val.normSet, encL] using key l [] h trivial List.Pairwise.nil
  intro l
  induction l with
  | nil => intro acc _ _ hi; simp [encL, canonSet_inc hi]
  | cons x xs ih =>
    intro acc hl hc hi
    simp only [encL, List.foldl_cons, insertSorted_enc hl.1 hc hi]
    rw [ih _ hl.2 (canonL_canonSet (l := x :: acc) ⟨hl.1, hc⟩) (inc_canonSet _)]
    congr 1
    refine canonSet_eq_of (inc_canonSet _) fun z => ?_
    simp only [mem_canonSet, List.mem_append, List.mem_cons]
    exact ⟨fun h => by rcases h with h | h | h <;> simp [h],
      fun h => by rcases h with (h | h) | h <;> simp [h]⟩

theorem encL_filter {p : Val → Bool} {q : SpockIR.Val → Bool} : ∀ {xs : List Val},
    (∀ x ∈ xs, q (enc x) = p x) → (encL xs).filter q = encL (xs.filter p)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := encL_filter (xs := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [encL, List.filter_cons, h x List.mem_cons_self, ih]
    cases p x <;> simp [encL]

theorem encL_append (xs ys : List Val) : encL (xs ++ ys) = encL xs ++ encL ys := by
  simp [encL_eq_map]

/-! ### Ranges -/

theorem cmp_int_lt {a b : Int} (h : a < b) : Val.cmp (.int a) (.int b) = .lt := by
  simp only [Val.cmp, compare, compareOfLessAndEq, h, ↓reduceIte]

/-- The integers `lo + 0, …, lo + (k - 1)`. -/
def ints (lo : Int) (k : Nat) : List Val := (List.range k).map fun (i : Nat) => Val.int (lo + (i : Int))

theorem inc_ints (lo : Int) (k : Nat) : Inc (ints lo k) :=
  List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => cmp_int_lt (by omega))

theorem canonL_ints (lo : Int) (k : Nat) : CanonL (ints lo k) :=
  canonL_iff.2 fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    trivial

theorem makeRangeSet_eq (lo hi : Int) :
    makeRangeSet lo hi = if hi < lo then [] else ints lo (hi - lo + 1).toNat := by
  unfold makeRangeSet
  split
  · rfl
  · exact canonSet_inc (inc_ints _ _)

theorem canon_rangeSet (lo hi : Int) : Canon (.set (makeRangeSet lo hi)) := by
  rw [makeRangeSet_eq]
  split
  · exact ⟨trivial, List.Pairwise.nil⟩
  · exact ⟨canonL_ints _ _, inc_ints _ _⟩

theorem rangeVals_enc {lo hi : Int} {l : List SpockIR.Val}
    (h : SpockIR.rangeVals lo hi = .ok l) : l = encL (makeRangeSet lo hi) := by
  rw [makeRangeSet_eq]
  unfold SpockIR.rangeVals at h
  split at h
  · next hlt => cases h; simp [hlt, encL]
  · next hlt =>
    split at h
    · cases h
    · cases h
      simp [hlt, encL_eq_map, ints, enc]

/-! ### Maps -/

theorem lookup_enc {k : Val} (hk : Canon k) : ∀ {es : List (Val × Val)}, CanonP es →
    SpockIR.Val.lookup (enc k) (encP es) = (mapLookup es k).map enc
  | [], _ => rfl
  | (k', v) :: es, h => by
    simp only [encP, SpockIR.Val.lookup, mapLookup, cmp_enc_eq hk h.1.1, lookup_enc hk h.2]
    by_cases e : k = k'
    · simp [e]
    · have : ¬ k' = k := fun e' => e e'.symm
      simp [e, this]

theorem insertSortedEntry_of_lt {p : Val × Val} : ∀ {es : List (Val × Val)},
    (∀ q ∈ es, Val.cmp p.1 q.1 = .lt) → insertSortedEntry p es = p :: es
  | [], _ => rfl
  | q :: es, h => by
    have : Val.lt p.1 q.1 := h q List.mem_cons_self
    simp [insertSortedEntry, this]

/-- `sortEntries` fixes a list strictly increasing by key. -/
theorem sortEntries_incK : ∀ {es : List (Val × Val)}, IncK es → sortEntries es = es
  | [], _ => rfl
  | p :: es, h => by
    have h := List.pairwise_cons.1 h
    rw [sortEntries, sortEntries_incK h.2, insertSortedEntry_of_lt h.1]

/-- Inserting an entry whose key is new keeps the keys strictly increasing. -/
theorem incK_insertSortedEntry {p : Val × Val} : ∀ {es : List (Val × Val)}, IncK es →
    (∀ q ∈ es, q.1 ≠ p.1) → IncK (insertSortedEntry p es)
  | [], _, _ => List.pairwise_singleton _ _
  | q :: es, h, hne => by
    have h' := List.pairwise_cons.1 h
    simp only [insertSortedEntry]
    split
    · next hlt =>
      exact List.pairwise_cons.2 ⟨fun r hr => (List.mem_cons.1 hr).elim (fun e => e ▸ hlt)
        (fun hr => Val.cmp_lt_trans hlt (h'.1 r hr)), h⟩
    · next hlt =>
      refine List.pairwise_cons.2 ⟨fun r hr => ?_,
        incK_insertSortedEntry h'.2 fun r hr => hne r (List.mem_cons_of_mem _ hr)⟩
      rcases mem_insertSortedEntry.1 hr with e | hr
      · rcases Val.lt_trichotomy q.1 p.1 with h1 | h1 | h1
        · exact e ▸ h1
        · exact absurd h1 (hne q List.mem_cons_self)
        · exact absurd h1 hlt
      · exact h'.1 r hr

theorem incK_updateMapEntries {es : List (Val × Val)} (k v : Val) (h : IncK es) :
    IncK (updateMapEntries es k v) := by
  have hf : IncK (es.filter fun p => decide (p.1 ≠ k)) := h.filter _
  simp only [updateMapEntries, sortEntries, sortEntries_incK hf]
  exact incK_insertSortedEntry hf fun q hq => by simpa using (List.mem_filter.1 hq).2

theorem canonP_updateMapEntries {es : List (Val × Val)} {k v : Val} (h : CanonP es)
    (hk : Canon k) (hv : Canon v) : CanonP (updateMapEntries es k v) :=
  canonP_iff.2 fun p hp => by
    rcases mem_updateMapEntries.1 hp with rfl | ⟨hp, _⟩
    · exact ⟨hk, hv⟩
    · exact canonP_iff.1 h p hp

theorem canon_updateMapEntries {es : List (Val × Val)} {k v : Val} (h : Canon (.map es))
    (hk : Canon k) (hv : Canon v) : Canon (.map (updateMapEntries es k v)) :=
  ⟨canonP_updateMapEntries h.1 hk hv, incK_updateMapEntries k v h.2⟩

theorem insertSortedEntry_last {p : Val × Val} : ∀ {es : List (Val × Val)},
    (∀ q ∈ es, Val.cmp q.1 p.1 = .lt) → insertSortedEntry p es = es ++ [p]
  | [], _ => rfl
  | q :: es, h => by
    have hq : Val.lt q.1 p.1 := h q List.mem_cons_self
    simp [insertSortedEntry, Val.lt_asymm hq,
      insertSortedEntry_last fun r hr => h r (List.mem_cons_of_mem _ hr)]

/-- Updating at a key above every key of the map appends the entry. -/
theorem updateMapEntries_last {es : List (Val × Val)} {k : Val} (v : Val) (h : IncK es)
    (hk : ∀ q ∈ es, Val.cmp q.1 k = .lt) : updateMapEntries es k v = es ++ [(k, v)] := by
  have hf : es.filter (fun p => decide (p.1 ≠ k)) = es :=
    List.filter_eq_self.2 fun q hq => by
      have hlt : Val.lt q.1 k := hk q hq
      simpa using fun e : q.1 = k => Val.lt_irrefl k (e ▸ hlt)
  rw [updateMapEntries, hf, sortEntries, sortEntries_incK h, insertSortedEntry_last hk]

/-- The IR's `put` on encodings is Typed TLA's map update. -/
theorem put_enc {k v : Val} (hk : Canon k) : ∀ {es : List (Val × Val)}, CanonP es → IncK es →
    SpockIR.Val.put (enc k) (enc v) (encP es) = encP (updateMapEntries es k v) := by
  have key : ∀ {es : List (Val × Val)}, CanonP es → IncK es →
      SpockIR.Val.put (enc k) (enc v) (encP es) =
        encP (insertSortedEntry (k, v) (es.filter fun p => decide (p.1 ≠ k))) := by
    intro es
    induction es with
    | nil => intro _ _; rfl
    | cons q es ih =>
      obtain ⟨k', v'⟩ := q
      intro hc hi
      have hi' := List.pairwise_cons.1 hi
      -- every later key is above `k'`
      have above : ∀ {a : Val}, (Val.cmp a k' = .lt ∨ a = k') →
          es.filter (fun p => decide (p.1 ≠ a)) = es := fun {a} ha =>
        List.filter_eq_self.2 fun r hr => by
          have hr' : Val.cmp k' r.1 = .lt := hi'.1 r hr
          have : r.1 ≠ a := fun e => by
            rcases ha with ha | ha
            · exact lt_irrefl' (Val.cmp_lt_trans (e ▸ hr') ha)
            · exact lt_irrefl' (ha ▸ e ▸ hr')
          simpa using this
      simp only [encP, SpockIR.Val.put, cmp_enc k k' hk hc.1.1]
      cases hkk : Val.cmp k k' with
      | lt =>
        have hne : k' ≠ k := fun e => lt_irrefl' (e ▸ hkk)
        simp only [List.filter_cons, hne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
          above (Or.inl hkk)]
        have : Val.lt k k' := hkk
        simp [insertSortedEntry, this, encP]
      | eq =>
        have e := (Val.cmp_eq_iff k k').1 hkk
        subst e
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, above (Or.inr rfl)]
        rw [insertSortedEntry_of_lt (p := (k, v)) fun r hr => hi'.1 r hr]
        simp [encP]
      | gt =>
        have hlt : Val.cmp k' k = .lt := by
          have := Val.cmp_swap k k'; rw [hkk] at this; exact this.symm
        have hne : k' ≠ k := fun e => lt_irrefl' (e ▸ hlt)
        have hnl : ¬ Val.lt k k' := fun h => by
          have h : Val.cmp k k' = .lt := h
          rw [hkk] at h; cases h
        simp only [List.filter_cons, hne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
          insertSortedEntry, hnl, encP, ih hc.2 hi'.2]
  intro es hc hi
  rw [key hc hi]
  simp only [updateMapEntries, sortEntries, sortEntries_incK (hi.filter _)]

theorem keys_enc (es : List (Val × Val)) : (encP es).map (·.1) = encL (mapDomain es) := by
  simp [encP_eq_map, encL_eq_map, mapDomain, encE]

theorem inc_mapDomain {es : List (Val × Val)} (h : IncK es) : Inc (mapDomain es) :=
  List.pairwise_map.2 h

theorem canonL_mapDomain {es : List (Val × Val)} (h : CanonP es) : CanonL (mapDomain es) :=
  canonL_iff.2 fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (canonP_iff.1 h p hp).1

/-- A value found in a canonical map is canonical. -/
theorem canon_mapLookup {es : List (Val × Val)} {k v : Val} (h : CanonP es)
    (hl : mapLookup es k = some v) : Canon v :=
  (canonP_iff.1 h _ (mapLookup_some_mem hl)).2

/-! ### Union of all, subsets, maps -/

theorem sublistsLen_enc : ∀ (k : Nat) (xs : List Val),
    SpockIR.sublistsLen k (encL xs) = (sublistsLen k xs).map encL
  | 0, _ => by simp [SpockIR.sublistsLen, sublistsLen, encL]
  | _ + 1, [] => by simp [SpockIR.sublistsLen, sublistsLen, encL]
  | k + 1, x :: xs => by
    simp [SpockIR.sublistsLen, sublistsLen, encL, sublistsLen_enc k xs, sublistsLen_enc (k + 1) xs,
      Function.comp_def]

/-- The IR's subsets of an encoded set are the encoded sublists, in the same order. -/
theorem subsets_enc (xs : List Val) :
    ((List.range ((encL xs).length + 1)).flatMap (SpockIR.sublistsLen · (encL xs))).map
      SpockIR.Val.set = encL ((sublistsBySize xs).map Val.set) := by
  simp only [length_encL, sublistsLen_enc]
  rw [encL_eq_map]
  simp [sublistsBySize, List.map_flatMap, enc, Function.comp_def]

/-- The sublists of one length of an increasing list are increasing, element by element. -/
theorem inc_sublistsLen : ∀ (k : Nat) {xs : List Val}, Inc xs →
    (sublistsLen k xs).Pairwise fun a b => Val.cmpList a b = .lt
  | 0, _, _ => by simp [sublistsLen]
  | _ + 1, [], _ => by simp [sublistsLen]
  | k + 1, x :: xs, h => by
    obtain ⟨hx, hi⟩ := List.pairwise_cons.1 h
    simp only [sublistsLen]
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 ((inc_sublistsLen k hi).imp ?_),
      inc_sublistsLen (k + 1) hi, ?_⟩
    · intro a b hab
      simp [Val.cmpList, (Val.cmp_eq_iff x x).2 rfl, hab]
    · intro a ha b hb
      obtain ⟨a', -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨hs, hl⟩ := mem_sublistsLen.1 hb
      cases b with
      | nil => simp at hl
      | cons y b' =>
        have hy : y ∈ xs := hs.subset List.mem_cons_self
        simp [Val.cmpList, hx y hy]

/-- The subsets of an increasing list, shorter first, are increasing. -/
theorem inc_sublistsBySize {xs : List Val} (h : Inc xs) :
    Inc ((sublistsBySize xs).map Val.set) := by
  refine List.pairwise_map.2 (List.pairwise_flatMap.2 ⟨fun k _ => ?_, ?_⟩)
  · refine (inc_sublistsLen k h).imp_of_mem ?_
    intro a b ha hb hab
    have hla := (mem_sublistsLen.1 ha).2
    have hlb := (mem_sublistsLen.1 hb).2
    simp [Val.cmp, hla, hlb, hab]
  · refine List.pairwise_lt_range.imp ?_
    intro i j hij a ha b hb
    have hla := (mem_sublistsLen.1 ha).2
    have hlb := (mem_sublistsLen.1 hb).2
    simp [Val.cmp, hla, hlb, Nat.compare_eq_lt.2 hij]

theorem canonL_sublistsBySize {xs : List Val} (hc : CanonL xs) (hi : Inc xs) :
    CanonL ((sublistsBySize xs).map Val.set) :=
  canonL_iff.2 fun s hs => by
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.1 hs
    have hsub := mem_sublistsBySize.1 hy
    exact ⟨canonL_iff.2 fun y hy' => canonL_iff.1 hc y (hsub.subset hy'), hi.sublist hsub⟩

/-- The powerset of a canonical set is the sublists, shorter first. -/
theorem powersetVals_inc {xs : List Val} (hi : Inc xs) :
    powersetVals xs = (sublistsBySize xs).map Val.set :=
  canonSet_inc (inc_sublistsBySize hi)

theorem flatMap_encL {β : Type} (f : SpockIR.Val → List β) (vs : List Val) :
    (encL vs).flatMap f = vs.flatMap fun v => f (enc v) := by
  simp [encL_eq_map, List.flatMap_map]

/-- The IR's rows of the maps between two encoded sets are the encoded rows. -/
theorem mapRows_enc (vs : List Val) : ∀ ks : List Val,
    (SpockIR.product ((encL ks).map fun _ => encL vs)).map (fun row => (encL ks).zip row) =
      (mapRows ks vs).map encP
  | [] => by simp [SpockIR.product, mapRows, encL, encP]
  | k :: ks => by
    have ih := mapRows_enc vs ks
    rw [show encL (k :: ks) = enc k :: encL ks from rfl]
    simp only [List.map_cons, SpockIR.product, mapRows, List.map_flatMap, List.map_map]
    rw [flatMap_encL]
    congr 1
    funext v
    rw [show ((fun row => (enc k :: encL ks).zip row) ∘ fun x => enc v :: x) =
      (fun r => (enc k, enc v) :: r) ∘ fun row => (encL ks).zip row from rfl,
      ← List.map_map, ih, List.map_map]
    exact List.map_congr_left fun r _ => by simp [encP]

theorem canonL_mapRows {ks vs : List Val} (hk : CanonL ks) (hi : Inc ks) (hv : CanonL vs) :
    CanonL ((mapRows ks vs).map Val.map) :=
  canonL_iff.2 fun m hm => by
    obtain ⟨es, he, rfl⟩ := List.mem_map.1 hm
    obtain ⟨hd, hr⟩ := mem_mapRows.1 he
    refine ⟨canonP_iff.2 fun p hp => ⟨canonL_iff.1 hk _ (hd ▸ List.mem_map.2 ⟨p, hp, rfl⟩),
      canonL_iff.1 hv _ (hr p hp)⟩, ?_⟩
    have : Inc (es.map Prod.fst) := hd ▸ hi
    exact List.pairwise_map.1 this

/-- The IR's set of the maps between two encoded sets is the encoded set of maps. -/
theorem maps_enc {ks vs : List Val} (hk : CanonL ks) (hi : Inc ks) (hv : CanonL vs) :
    SpockIR.Val.normSet ((SpockIR.product ((encL ks).map fun _ => encL vs)).map
      fun row => SpockIR.Val.map ((encL ks).zip row)) = encL (mapsVals ks vs) := by
  rw [mapsVals, ← normSet_enc (canonL_mapRows hk hi hv)]
  congr 1
  have := congrArg (List.map SpockIR.Val.map) (mapRows_enc vs ks)
  simpa [encL_eq_map, enc, Function.comp_def] using this

end Pipeline.IR
