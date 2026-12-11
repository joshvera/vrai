import SpockIR.RenameOps

/-!
# The operators of the evaluator under a symmetry commute with a renaming

One lemma per operator of `SpockIR.SymEval`, in the vocabulary of `SpockIR.RenameOps`: on
well-formed operands the operator on the renamed operands answers the renamed answer, or the
same error (`rel_indexS`, `rel_binaryS`, `rel_builtinS`, `rel_updateS`). The checks of the
operators (`compat`, `keyOk`, `elemOk`, `pathOk`) are invariant under renaming, and where they
hold the lemmas of `SpockIR.RenameOps` apply.

Environments (`RE`) are renamed value by value. Patterns without atom patterns match the
renamed value exactly when they match the value, binding the renamed values (`matchPat_rel`,
`findArm_rel`).
-/

namespace SpockIR

open Val

variable (g : Renaming)

/-! ### Canonical answers -/

theorem canon_set {l : List Val} (hc : ∀ x ∈ l, canon x = true) (hs : Sorted l) :
    canon (.set l) = true := by
  simp only [canon, Bool.and_eq_true]; exact ⟨canonL_iff.2 hc, sortedB_iff.2 hs⟩

theorem canon_seq {l : List Val} (hc : ∀ x ∈ l, canon x = true) : canon (.seq l) = true := by
  simp only [canon]; exact canonL_iff.2 hc

theorem canon_map {es : List (Val × Val)} (hc : ∀ e ∈ es, canon e.1 = true ∧ canon e.2 = true)
    (hs : SortedM es) : canon (.map es) = true := by
  have h := sortedB_iff.2 ((List.pairwise_map (f := Prod.fst)
    (R := fun a b => cmp (id a) (id b) = .lt)).2 hs)
  simp only [canon, Bool.and_eq_true]; exact ⟨canonP_iff.2 hc, h⟩

theorem KeyOk.of_wf {k : Val} {es : List (Val × Val)} (hk : WF k) (hm : WF (.map es))
    (hc : (es.all fun e => compat k e.1) = true) : KeyOk k es :=
  have h := wf_map.1 hm
  ⟨hk, fun e he => (h.1 e he).1, h.2.2.2, h.2.1, fun e he => List.all_eq_true.1 hc e he⟩

theorem rel_refl {r : M Val} (h : ∀ v, r = .ok v → canon v = true ∧ v.rename g = v) :
    RelM (RV0 g) r r := by
  cases r with
  | error e => exact rfl
  | ok v => exact ⟨(h v rfl).2.symm, (h v rfl).1⟩

theorem rel_bool (b : Bool) : RelM (RV0 g) (pure (.bool b)) (pure (.bool b)) := ⟨rfl, rfl⟩

theorem rel_ite_chk (c : Bool) (m : String) (k : Int) :
    RelM (RV0 g) (if c then undef m else chk k) (if c then undef m else chk k) := by
  cases c
  · exact rel_chk g k
  · exact rfl

theorem all_congr_mem {α : Type} {p q : α → Bool} : ∀ {l : List α},
    (∀ x ∈ l, p x = q x) → l.all p = l.all q
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.all_cons, h x (List.mem_cons_self ..),
      all_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-! ### Indexing -/

theorem keyOk_rename (k m : Val) : keyOk (k.rename g) (m.rename g) = keyOk k m := by
  cases m <;> try rfl
  simp only [keyOk, rename_map]; exact all_compat_renMap g

theorem seqPos_rename (xs : List Val) (k : Val) :
    seqPos (xs.map (rename g)) (k.rename g) = seqPos xs k := by
  cases k <;> simp [seqPos, Val.asInt]

theorem rel_indexS {bv kv : Val} (hb : WF bv) (hk : WF kv) :
    RelM (RV0 g) (indexS bv kv) (indexS (bv.rename g) (kv.rename g)) := by
  unfold indexS
  rw [keyOk_rename]
  split
  · rename_i hc
    cases bv <;> try exact rfl
    · rename_i xs
      simp only [indexVals, rename_seq, seqPos_rename]
      cases seqPos xs kv with
      | error e => exact rfl
      | ok i =>
        show RV0 g (xs[i]?.getD default) ((xs.map (rename g))[i]?.getD default)
        rw [List.getElem?_map]
        cases e : xs[i]? with
        | none => exact ⟨rfl, rfl⟩
        | some x => exact ⟨rfl, (wf_getElem? (wf_seq.1 hb).1 e).1⟩
    · rename_i es
      have hK := KeyOk.of_wf hk hb hc
      simp only [indexVals, rename_map, lookup_rename g hK]
      cases e : lookup kv es with
      | none => exact rfl
      | some v =>
        exact ⟨rfl, ((wf_map.1 hb).1 _ ((lookup_eq_some hK.sorted hK.ck).1 e)).2.1⟩
  · exact rfl

/-! ### Binary operators -/

theorem elemOk_rename (x c : Val) : elemOk (x.rename g) (c.rename g) = elemOk x c := by
  cases c <;> try rfl
  · simp only [elemOk, rename_set]; exact all_compat_renSet g
  · simp only [elemOk, rename_seq]; exact all_compat_map g
  · simp only [elemOk, rename_map]; exact all_compat_renMap g

theorem wf_filter {xs : List Val} (h : WF (.set xs)) (p : Val → Bool) : WF (.set (xs.filter p)) := by
  obtain ⟨hw, hpc, hs⟩ := wf_set.1 h
  exact wf_set.2 ⟨fun x hx => hw x (List.mem_filter.1 hx).1,
    hpc.sub fun a ha => (List.mem_filter.1 ha).1, List.Pairwise.filter _ hs⟩

theorem rel_setOp {op : BinOp} {x y : Val} (hx : WF x) (hy : WF y) (hc : compat x y = true)
    (hop : op = .union ∨ op = .intersect ∨ op = .diff ∨ op = .subset) :
    RelM (RV0 g) (binaryVals op x y) (binaryVals op (x.rename g) (y.rename g)) := by
  cases x <;> cases y <;> try (rcases hop with rfl | rfl | rfl | rfl <;> exact rfl)
  rename_i xs ys
  obtain ⟨hwx, hpx, hsx⟩ := wf_set.1 hx
  obtain ⟨hwy, hpy, hsy⟩ := wf_set.1 hy
  have hcc : ∀ a ∈ xs, ∀ b ∈ ys, compat a b = true := compatA_iff.1 hc
  have hmem : ∀ a ∈ xs, memSorted (a.rename g) (renSet g ys) = memSorted a ys :=
    fun a ha => memSorted_rename g (hwx a ha) hwy (hcc a ha)
  simp only [rename_set]
  rcases hop with rfl | rfl | rfl | rfl
  · have hpc : PC (xs ++ ys) := pc_append hpx hpy hc
    show RV0 g (mkSet (xs ++ ys)) (mkSet (renSet g xs ++ renSet g ys))
    refine ⟨?_, (wf_mkSet (fun a ha => ?_) hpc).1⟩
    · rw [rename_mkSet g (fun a ha => ?_) hpc, List.map_append]
      · exact congrArg Val.set (normSet_perm (by rw [← List.map_append]; exact pc_map_rename g hpc)
          ((perm_renSet g xs).append (perm_renSet g ys)))
      · rcases List.mem_append.1 ha with h | h
        · exact hwx a h
        · exact hwy a h
    · rcases List.mem_append.1 ha with h | h
      · exact hwx a h
      · exact hwy a h
  · show RV0 g (.set (xs.filter (memSorted · ys)))
      (.set ((renSet g xs).filter (memSorted · (renSet g ys))))
    exact ⟨by rw [rename_set, renSet_filter g hwx hpx hsx hmem], (wf_filter hx _).1⟩
  · show RV0 g (.set (xs.filter fun v => !memSorted v ys))
      (.set ((renSet g xs).filter fun v => !memSorted v (renSet g ys)))
    exact ⟨by rw [rename_set, renSet_filter g hwx hpx hsx fun a ha => by rw [hmem a ha]],
      (wf_filter hx _).1⟩
  · show RV0 g (.bool (xs.all (memSorted · ys)))
      (.bool ((renSet g xs).all (memSorted · (renSet g ys))))
    refine ⟨?_, rfl⟩
    rw [(perm_renSet g xs).all_eq, List.all_map, rename_bool]
    exact congrArg Val.bool (all_congr_mem hmem)

theorem rel_mem {x y : Val} (hx : WF x) (hy : WF y) (hc : elemOk x y = true) :
    RelM (RV0 g) (binaryVals .mem x y) (binaryVals .mem (x.rename g) (y.rename g)) := by
  cases y <;> try exact rfl
  · rename_i ys
    rw [rename_set]
    exact ⟨congrArg Val.bool (memSorted_rename g hx (wf_set.1 hy).1 fun b hb =>
      List.all_eq_true.1 hc b hb), rfl⟩
  · rename_i ys
    rw [rename_seq]
    exact ⟨congrArg Val.bool (memSorted_map_rename g hx (wf_seq.1 hy).1 fun b hb =>
      List.all_eq_true.1 hc b hb), rfl⟩
  · rename_i es
    rw [rename_map]
    refine ⟨congrArg Val.bool ?_, rfl⟩
    rw [lookup_rename g (KeyOk.of_wf hx hy hc)]
    cases lookup x es <;> rfl

theorem rel_concat {x y : Val} (hx : WF x) (hy : WF y) :
    RelM (RV0 g) (binaryVals .concat x y) (binaryVals .concat (x.rename g) (y.rename g)) := by
  cases x <;> cases y <;> try exact rfl
  rename_i xs ys
  rw [rename_seq, rename_seq]
  refine ⟨by rw [rename_seq, List.map_append], canon_seq fun a ha => ?_⟩
  rcases List.mem_append.1 ha with h | h
  · exact ((wf_seq.1 hx).1 a h).1
  · exact ((wf_seq.1 hy).1 a h).1

theorem rel_ite_u {r r' : M Val} (c : Bool) (m : String) (h : RelM (RV0 g) r r') :
    RelM (RV0 g) (if c then undef m else r) (if c then undef m else r') := by
  cases c
  · exact h
  · exact rfl

theorem rel_arith {op : BinOp} (x y : Val)
    (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge ∨ op = .add ∨ op = .sub ∨ op = .mul ∨
      op = .div ∨ op = .rem ∨ op = .and ∨ op = .or ∨ op = .implies) :
    RelM (RV0 g) (binaryVals op x y) (binaryVals op (x.rename g) (y.rename g)) := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases x <;> cases y <;>
    first
      | exact rfl
      | exact rel_bool g _
      | exact rel_chk g _
      | (refine rel_ite_u g _ _ ?_; first | exact rfl | exact rel_chk g _)

theorem rel_binaryS (op : BinOp) {x y : Val} (hx : WF x) (hy : WF y) :
    RelM (RV0 g) (binaryS op x y) (binaryS op (x.rename g) (y.rename g)) := by
  have heq : (cmp (x.rename g) (y.rename g) == .eq) = (cmp x y == .eq) ∨ compat x y = false := by
    cases h : compat x y
    · exact Or.inr rfl
    · exact Or.inl (cmp_rename_beq g hx hy h)
  cases op
  case eq =>
    simp only [binaryS, compat_rename]
    split
    · rename_i h
      exact ⟨by show _ = Val.rename g (.bool _); rw [rename_bool, cmp_rename_beq g hx hy h], rfl⟩
    · exact rfl
  case ne =>
    simp only [binaryS, compat_rename]
    split
    · rename_i h
      refine ⟨?_, rfl⟩
      show Val.bool (cmp (x.rename g) (y.rename g) != .eq) = Val.rename g (.bool (cmp x y != .eq))
      simp only [rename_bool, bne, cmp_rename_beq g hx hy h]
    · exact rfl
  case mem =>
    simp only [binaryS, elemOk_rename]
    split
    · exact rel_mem g hx hy (by assumption)
    · exact rfl
  case concat => exact rel_concat g hx hy
  case union | intersect | diff | subset =>
    simp only [binaryS, compat_rename]
    split
    · exact rel_setOp g hx hy (by assumption) (by simp)
    · exact rfl
  all_goals
    simp only [binaryS]
    refine rel_arith g x y ?_
    simp

/-! ### Built-ins -/

theorem any_mentions_map (P : TypeId → Bool) (vs : List Val) :
    (vs.map (rename g)).any (mentions P) = vs.any (mentions P) := by
  rw [List.any_map]; exact any_congr_mem fun x _ => mentions_rename g P x

theorem sorted_keys {es : List (Val × Val)} (h : SortedM es) : Sorted (es.map Prod.fst) :=
  (List.pairwise_map (f := Prod.fst) (R := fun a b => cmp (id a) (id b) = .lt)).2 h

theorem rel_len {x : Val} :
    RelM (RV0 g) (builtinVals .len [x]) (builtinVals .len [x.rename g]) := by
  cases x <;> try exact rfl
  · rw [rename_set]; exact ⟨by rw [length_renSet]; rfl, rfl⟩
  · rw [rename_seq]; exact ⟨by rw [List.length_map]; rfl, rfl⟩
  · rw [rename_map]; exact ⟨by rw [length_renMap]; rfl, rfl⟩

theorem rel_keys {x : Val} (hx : WF x) :
    RelM (RV0 g) (builtinVals .keys [x]) (builtinVals .keys [x.rename g]) := by
  cases x <;> try exact rfl
  rename_i es
  obtain ⟨hw, hpc, -, hs⟩ := wf_map.1 hx
  rw [rename_map]
  show RV0 g (.set (es.map Prod.fst)) (.set ((renMap g es).map Prod.fst))
  refine ⟨by rw [rename_set, keys_renMap g (fun e he => (hw e he).1) hpc hs],
    canon_set (fun a ha => ?_) (sorted_keys hs)⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  exact (hw e he).1.1

theorem rel_head {x : Val} (hx : WF x) :
    RelM (RV0 g) (builtinVals .head [x]) (builtinVals .head [x.rename g]) := by
  cases x <;> try exact rfl
  rename_i xs
  rw [rename_seq]
  cases xs with
  | nil => exact rfl
  | cons a t => exact ⟨rfl, ((wf_seq.1 hx).1 a (List.mem_cons_self ..)).1⟩

theorem rel_tail {x : Val} (hx : WF x) :
    RelM (RV0 g) (builtinVals .tail [x]) (builtinVals .tail [x.rename g]) := by
  cases x <;> try exact rfl
  rename_i xs
  rw [rename_seq]
  cases xs with
  | nil => exact rfl
  | cons a t => exact rel_seq g fun v hv => (wf_seq.1 hx).1 v (List.mem_cons_of_mem _ hv)

theorem rel_elements {x : Val} (hx : WF x) :
    RelM (RV0 g) (builtinVals .elements [x]) (builtinVals .elements [x.rename g]) := by
  cases x <;> try exact rfl
  rename_i xs
  obtain ⟨hw, hpc⟩ := wf_seq.1 hx
  rw [rename_seq]
  exact ⟨(rename_mkSet g hw hpc).symm, (wf_mkSet hw hpc).1⟩

theorem rel_push {x y : Val} (hx : WF x) (hy : WF y) :
    RelM (RV0 g) (builtinVals .push [x, y]) (builtinVals .push [x.rename g, y.rename g]) := by
  cases x <;> try exact rfl
  rename_i xs
  rw [rename_seq]
  show RV0 g (.seq (xs ++ [y])) (.seq (xs.map (rename g) ++ [y.rename g]))
  refine ⟨by rw [rename_seq, List.map_append]; rfl, canon_seq fun a ha => ?_⟩
  rcases List.mem_append.1 ha with h | h
  · exact ((wf_seq.1 hx).1 a h).1
  · rw [List.mem_singleton.1 h]; exact hy.1

theorem rel_hasKey {m k : Val} (hm : WF m) (hk : WF k) (hc : keyOk k m = true) :
    RelM (RV0 g) (builtinVals .hasKey [m, k]) (builtinVals .hasKey [m.rename g, k.rename g]) := by
  cases m <;> try exact rfl
  rename_i es
  rw [rename_map]
  show RV0 g (.bool (lookup k es).isSome) (.bool (lookup (k.rename g) (renMap g es)).isSome)
  rw [lookup_rename g (KeyOk.of_wf hk hm hc)]
  cases lookup k es <;> exact ⟨rfl, rfl⟩

theorem rel_remove {m k : Val} (hm : WF m) (hk : WF k) (hc : keyOk k m = true) :
    RelM (RV0 g) (builtinVals .remove [m, k]) (builtinVals .remove [m.rename g, k.rename g]) := by
  cases m <;> try exact rfl
  rename_i es
  have hK := KeyOk.of_wf hk hm hc
  rw [rename_map]
  show RV0 g (.map (erase k es)) (.map (erase (k.rename g) (renMap g es)))
  refine ⟨by rw [rename_map, erase_rename g hK], canon_map (fun e he => ?_) (sorted_erase hK.sorted)⟩
  have := (wf_map.1 hm).1 e ((mem_erase hK.ck).1 he).1
  exact ⟨this.1.1, this.2.1⟩

theorem rel_slice {x lo hi : Val} (hx : WF x) :
    RelM (RV0 g) (builtinVals .slice [x, lo, hi])
      (builtinVals .slice [x.rename g, lo.rename g, hi.rename g]) := by
  cases x <;> try exact rfl
  rename_i xs
  cases lo <;> try exact rfl
  cases hi <;> try exact rfl
  rename_i a b
  rw [rename_seq, rename_int, rename_int]
  show RelM (RV0 g) (if _ then _ else _) (if _ then _ else _)
  rw [List.length_map]
  split
  · exact rfl
  · show RV0 g (.seq ((xs.drop a.toNat).take (b - a).toNat))
      (.seq (((xs.map (rename g)).drop a.toNat).take (b - a).toNat))
    rw [← List.map_drop, ← List.map_take]
    exact rel_seq g fun v hv =>
      (wf_seq.1 hx).1 v (List.mem_of_mem_drop (List.mem_of_mem_take hv))

/-! ### Set-valued built-ins on sets with atoms -/

/-- A set made of the renamed members of another is the renamed set. -/
theorem rel_mkSet_of_mem {A A' : List Val} (hw : ∀ a ∈ A, WF a) (hpc : PC A)
    (hm : ∀ z, z ∈ A' ↔ ∃ a ∈ A, a.rename g = z) : RV0 g (mkSet A) (mkSet A') := by
  have hpcm := pc_map_rename g hpc
  have hpc' : PC A' := hpcm.sub fun z hz => by
    obtain ⟨a, ha, rfl⟩ := (hm z).1 hz; exact List.mem_map.2 ⟨a, ha, rfl⟩
  refine ⟨?_, (wf_mkSet hw hpc).1⟩
  rw [rename_mkSet g hw hpc]
  show Val.set (normSet A') = Val.set (normSet (A.map (rename g)))
  rw [normSet_eq_of hpc' (sorted_normSet hpcm) fun z => ?_]
  rw [mem_normSet hpcm, List.mem_map, hm]

/-- `asSet` over a list: the elements of each, if all are sets. -/
theorem mapM_asSet : ∀ l : List Val,
    (∃ parts, l.mapM asSet = .ok parts ∧ l = parts.map Val.set) ∨
    (l.mapM asSet = unsup "expected a Set" ∧ ∃ x ∈ l, ∀ p, x ≠ .set p)
  | [] => .inl ⟨[], rfl, rfl⟩
  | x :: l => by
    rcases mapM_asSet l with ⟨parts, h, rfl⟩ | ⟨h, y, hy, hn⟩
    · cases x with
      | set p => exact .inl ⟨p :: parts, by simp [List.mapM_cons, asSet, h]; rfl, rfl⟩
      | _ => exact .inr ⟨by simp [List.mapM_cons, asSet]; rfl, _, List.mem_cons_self .., fun p e => by cases e⟩
    · cases x with
      | set p => exact .inr ⟨by simp [List.mapM_cons, asSet, h]; rfl, y, List.mem_cons_of_mem _ hy, hn⟩
      | _ => exact .inr ⟨by simp [List.mapM_cons, asSet]; rfl, _, List.mem_cons_self .., fun p e => by cases e⟩


theorem rel_unionAll {x : Val} (hx : WF x) :
    RelM (RV0 g) (builtinVals .unionAll [x]) (builtinVals .unionAll [x.rename g]) := by
  cases x <;> try exact rfl
  rename_i xss
  obtain ⟨hw, hpc, -⟩ := wf_set.1 hx
  rw [rename_set]
  show RelM (RV0 g) (do let parts ← xss.mapM asSet; return mkSet parts.flatten)
    (do let parts ← (renSet g xss).mapM asSet; return mkSet parts.flatten)
  rcases mapM_asSet xss with ⟨parts, h, rfl⟩ | ⟨h, y, hy, hn⟩
  · have hset : ∀ z ∈ renSet g (parts.map Val.set), ∃ p, z = .set p := by
      intro z hz
      obtain ⟨_, hp, rfl⟩ := mem_renSet.1 hz
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hp
      exact ⟨_, rename_set g p⟩
    rcases mapM_asSet (renSet g (parts.map Val.set)) with ⟨parts', h', e'⟩ | ⟨-, y, hy, hn⟩
    · rw [h, h']
      have hwp : ∀ p ∈ parts, WF (.set p) := fun p hp => hw _ (List.mem_map.2 ⟨p, hp, rfl⟩)
      refine rel_mkSet_of_mem g (fun a ha => ?_) (fun a ha b hb => ?_) fun z => ?_
      · obtain ⟨p, hp, ha⟩ := List.mem_flatten.1 ha
        exact (wf_set.1 (hwp p hp)).1 a ha
      · obtain ⟨p, hp, ha⟩ := List.mem_flatten.1 ha
        obtain ⟨q, hq, hb⟩ := List.mem_flatten.1 hb
        have := hpc _ (List.mem_map.2 ⟨p, hp, rfl⟩) _ (List.mem_map.2 ⟨q, hq, rfl⟩)
        simp only [id, compat] at this
        exact compatA_iff.1 this a ha b hb
      · rw [List.mem_flatten]
        constructor
        · rintro ⟨p', hp', hz⟩
          have : Val.set p' ∈ renSet g (parts.map Val.set) := e' ▸ List.mem_map.2 ⟨p', hp', rfl⟩
          obtain ⟨_, hp, he⟩ := mem_renSet.1 this
          obtain ⟨p, hp2, rfl⟩ := List.mem_map.1 hp
          rw [rename_set] at he
          cases he
          obtain ⟨a, ha, rfl⟩ := mem_renSet.1 hz
          exact ⟨a, List.mem_flatten.2 ⟨p, hp2, ha⟩, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨p, hp, ha⟩ := List.mem_flatten.1 ha
          have : Val.set (renSet g p) ∈ parts'.map Val.set := by
            rw [← e']; exact mem_renSet.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, rename_set g p⟩
          obtain ⟨p', hp', e⟩ := List.mem_map.1 this
          cases e
          exact ⟨_, hp', mem_renSet.2 ⟨a, ha, rfl⟩⟩
    · obtain ⟨p, rfl⟩ := hset y hy
      exact absurd rfl (hn p)
  · rw [h]
    obtain ⟨y', hy', e⟩ : ∃ y' ∈ renSet g xss, y' = y.rename g := ⟨_, mem_renSet.2 ⟨y, hy, rfl⟩, rfl⟩
    rcases mapM_asSet (renSet g xss) with ⟨parts', -, e'⟩ | ⟨h', -⟩
    · rw [e'] at hy'
      obtain ⟨p', -, rfl⟩ := List.mem_map.1 hy'
      cases y <;> first | exact absurd rfl (hn _) | cases e
    · rw [h']; rfl


theorem mem_product_rep {vs r : List Val} : ∀ {ks : List Val},
    r ∈ product (ks.map fun _ => vs) ↔ r.length = ks.length ∧ ∀ y ∈ r, y ∈ vs
  | [] => by cases r <;> simp [product]
  | k :: ks => by
    cases r with
    | nil => simp [product]
    | cons y r =>
      simp only [List.map_cons, product, List.mem_flatMap, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨x, hx, t, ht, rfl, rfl⟩; exact ⟨(mem_product_rep.1 ht).1, hx, (mem_product_rep.1 ht).2⟩
      · rintro ⟨hl, hy, hr⟩; exact ⟨y, hy, r, mem_product_rep.2 ⟨hl, hr⟩, rfl, rfl⟩

/-- The map of keys `ks` to `r`, when the keys are a set and `r` takes values in a set. -/
theorem wf_zipMap {ks vs r : List Val} (hk : WF (.set ks)) (hv : WF (.set vs))
    (hl : r.length = ks.length) (hr : ∀ y ∈ r, y ∈ vs) : WF (.map (ks.zip r)) := by
  obtain ⟨hwk, hpk, hsk⟩ := wf_set.1 hk
  obtain ⟨hwv, hpv, -⟩ := wf_set.1 hv
  have hf : (ks.zip r).map Prod.fst = ks := List.map_fst_zip (by omega)
  refine wf_map.2 ⟨fun e he => ⟨hwk _ (List.of_mem_zip he).1, hwv _ (hr _ (List.of_mem_zip he).2)⟩,
    fun a ha b hb => hpk _ (List.of_mem_zip ha).1 _ (List.of_mem_zip hb).1,
    fun a ha b hb => hpv _ (hr _ (List.of_mem_zip ha).2) _ (hr _ (List.of_mem_zip hb).2), ?_⟩
  have : Sorted ((ks.zip r).map Prod.fst) := by rw [hf]; exact hsk
  exact List.pairwise_map.1 this

theorem rename_zipMap (h : Renaming) {ks vs r : List Val} (hk : WF (.set ks)) (hv : WF (.set vs))
    (hl : r.length = ks.length) (hr : ∀ y ∈ r, y ∈ vs) :
    ∃ r', r' ∈ product ((renSet h ks).map fun _ => renSet h vs) ∧
      (Val.map (ks.zip r)).rename h = .map ((renSet h ks).zip r') := by
  obtain ⟨hw, hpk, hps, hs⟩ := wf_map.1 (wf_zipMap hk hv hl hr)
  have hf : (ks.zip r).map Prod.fst = ks := List.map_fst_zip (by omega)
  have keys := keys_renMap h (fun e he => (hw e he).1) hpk hs
  rw [hf] at keys
  refine ⟨(renMap h (ks.zip r)).map Prod.snd, mem_product_rep.2 ⟨?_, fun y hy => ?_⟩, ?_⟩
  · simp [List.length_zip, hl]
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    obtain ⟨e0, he0, rfl⟩ := mem_renMap.1 he
    exact mem_renSet.2 ⟨_, hr _ (List.of_mem_zip he0).2, rfl⟩
  · rw [rename_map, ← keys, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]

theorem rel_maps {x y : Val} (hx : WF x) (hy : WF y) :
    RelM (RV0 g) (builtinVals .maps [x, y]) (builtinVals .maps [x.rename g, y.rename g]) := by
  cases x <;> try exact rfl
  cases y <;> try exact rfl
  rename_i ks vs
  rw [rename_set, rename_set]
  show RelM (RV0 g)
    (do if vs.length ^ ks.length > maxElements then throw (.limit "the maps between two sets")
        return mkSet ((product (ks.map fun _ => vs)).map fun row => Val.map (ks.zip row)))
    (do if (renSet g vs).length ^ (renSet g ks).length > maxElements then
          throw (.limit "the maps between two sets")
        return mkSet ((product ((renSet g ks).map fun _ => renSet g vs)).map
          fun row => Val.map ((renSet g ks).zip row)))
  simp only [length_renSet]
  split
  · rfl
  · have hx' := wf_rename g _ hx
    have hy' := wf_rename g _ hy
    rw [rename_set] at hx' hy'
    refine rel_mkSet_of_mem g (fun a ha => ?_) (fun a ha b hb => ?_) fun z => ?_
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
      exact wf_zipMap hx hy (mem_product_rep.1 hr).1 (mem_product_rep.1 hr).2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb
      obtain ⟨-, hpk, -⟩ := wf_set.1 hx
      obtain ⟨-, hpv, -⟩ := wf_set.1 hy
      have hr := mem_product_rep.1 hr
      have hs := mem_product_rep.1 hs
      simp only [id, compat]
      refine compatP_iff.2 fun e he f hf => ⟨hpk _ (List.of_mem_zip he).1 _ (List.of_mem_zip hf).1,
        hpv _ (hr.2 _ (List.of_mem_zip he).2) _ (hs.2 _ (List.of_mem_zip hf).2)⟩
    · simp only [List.mem_map]
      constructor
      · rintro ⟨r', hr', rfl⟩
        have hr' := mem_product_rep.1 hr'
        obtain ⟨r, hr, e⟩ := rename_zipMap g.inv hx' hy' hr'.1 hr'.2
        have ik : renSet g.inv (renSet g ks) = ks := by
          have := rename_inv g _ hx; simp only [rename_set] at this; exact Val.set.inj this
        have iv : renSet g.inv (renSet g vs) = vs := by
          have := rename_inv g _ hy; simp only [rename_set] at this; exact Val.set.inj this
        rw [ik, iv] at hr
        rw [ik] at e
        refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
        rw [← e]
        have := rename_inv g.inv _ (wf_zipMap hx' hy' hr'.1 hr'.2)
        simpa using this
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        have hr := mem_product_rep.1 hr
        obtain ⟨r', hr', e⟩ := rename_zipMap g hx hy hr.1 hr.2
        exact ⟨r', hr', e.symm⟩


theorem rel_builtinS {P : TypeId → Bool} (hg : g.Within P) (b : Builtin) {vs : List Val}
    (h : ∀ v ∈ vs, WF v) :
    RelM (RV0 g) (builtinS P b vs) (builtinS P b (vs.map (rename g))) := by
  unfold builtinS
  rw [any_mentions_map]
  split
  · match vs, h with
    | [], _ => cases b <;> exact rfl
    | [x], h =>
      have hx := h x (List.mem_cons_self ..)
      cases b <;> first
        | exact rfl
        | exact rel_len g
        | exact rel_keys g hx
        | exact rel_head g hx
        | exact rel_tail g hx
        | exact rel_elements g hx
        | exact rel_unionAll g hx
    | [m, k], h =>
      have hm := h m (List.mem_cons_self ..)
      have hk := h k (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      cases b <;> first
        | exact rfl
        | exact rel_push g hm hk
        | exact rel_maps g hm hk
        | (show RelM (RV0 g) (if keyOk k m then _ else _)
              (if keyOk (k.rename g) (m.rename g) then _ else _)
           rw [keyOk_rename]
           split
           · first | exact rel_hasKey g hm hk (by assumption) | exact rel_remove g hm hk (by assumption)
           · exact rfl)
    | [x, lo, hi], h =>
      have hx := h x (List.mem_cons_self ..)
      cases b <;> first
        | exact rfl
        | exact rel_slice g hx
    | _ :: _ :: _ :: _ :: _, _ => cases b <;> exact rfl
  · rename_i hm
    have e : vs.map (rename g) = vs := map_eq_self fun v hv =>
      rename_of_not_mentions hg v (by
        cases hv' : mentions P v
        · rfl
        · exact absurd (List.any_eq_true.2 ⟨v, hv, hv'⟩) hm) (h v hv)
    rw [e]
    cases builtinVals b vs with
    | error e => exact rfl
    | ok r =>
      show RelM (RV0 g) (if _ then _ else _) (if _ then _ else _)
      split
      · rename_i hr
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
        exact ⟨(rename_of_not_mentions hg r hr.2 ⟨hr.1.1, hr.1.2⟩).symm, hr.1.1⟩
      · exact rfl

/-! ### Updates -/

/-- Rename the key of a path step. -/
def PathV.ren (g : Renaming) : PathV → PathV
  | .field i => .field i
  | .component i => .component i
  | .index k => .index (k.rename g)

/-- The key of a path step is well-formed. -/
def PathV.WF : PathV → Prop
  | .index k => Val.WF k
  | _ => True

/-- Lists of canonical values, renamed. -/
abbrev RL0 : List Val → List Val → Prop :=
  Rel (List.map (rename g)) fun vs => ∀ v ∈ vs, canon v = true

theorem rel_setAt {xs : List Val} {i : Nat} {f f' : Val → M Val} (hc : ∀ x ∈ xs, canon x = true)
    (h : ∀ x, xs[i]? = some x → RelM (RV0 g) (f x) (f' (x.rename g))) :
    RelM (RL0 g) (setAt xs i f) (setAt (xs.map (rename g)) i f') := by
  unfold setAt
  rw [List.getElem?_map]
  cases e : xs[i]? with
  | none => exact rfl
  | some x =>
    refine RelM.bind (h x e) fun a b hab => ?_
    obtain ⟨rfl, ha⟩ := hab
    refine ⟨List.map_set.symm, fun v hv => ?_⟩
    rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact hc v hv
    · exact ha

theorem canon_put {k v : Val} {es : List (Val × Val)} (hK : KeyOk k es) (hm : WF (.map es))
    (hv : canon v = true) : canon (.map (put k v es)) = true := by
  refine canon_map (fun e he => ?_) (sorted_put hK.sorted hK.pc_cons)
  rcases (mem_put hK.sorted hK.ck).1 he with rfl | ⟨he, -⟩
  · exact ⟨hK.wk.1, hv⟩
  · have := (wf_map.1 hm).1 e he
    exact ⟨this.1.1, this.2.1⟩

theorem pathOk_index_map (k : Val) (rest : List PathV) (es : List (Val × Val)) :
    pathOk (.index k :: rest) (.map es) = ((es.all fun e => compat k e.1) &&
      match lookup k es with
      | some old => pathOk rest old
      | none => true) := rfl

theorem updatePath_index_map (k : Val) (rest : List PathV) (es : List (Val × Val)) (new : Val) :
    updatePath (.index k :: rest) (.map es) new = (match rest, lookup k es with
      | [], _ => pure (.map (put k new es))
      | _, some old => updatePath rest old new >>= fun y => pure (.map (put k y es))
      | _, none => undef "the key isn't in the map") := rfl

theorem update_rename {new : Val} (hn : WF new) : ∀ (pv : List PathV) (cur : Val), WF cur →
    (∀ p ∈ pv, p.WF) →
    pathOk (pv.map (PathV.ren g)) (cur.rename g) = pathOk pv cur ∧
    (pathOk pv cur = true → RelM (RV0 g) (updatePath pv cur new)
      (updatePath (pv.map (PathV.ren g)) (cur.rename g) (new.rename g)))
  | [], cur, _, _ => ⟨rfl, fun _ => ⟨rfl, hn.1⟩⟩
  | .field i :: rest, cur, hc, hp => by
    cases cur <;> try exact ⟨rfl, fun _ => rfl⟩
    rename_i t fs
    have hw := wf_struct.1 hc
    have ih := fun x (e : fs[i]? = some x) =>
      update_rename hn rest x (wf_getElem? hw e) fun p hp' => hp p (List.mem_cons_of_mem _ hp')
    rw [rename_struct]
    constructor
    · show (match (fs.map (rename g))[i]? with
        | some x => pathOk (rest.map (PathV.ren g)) x | none => true) =
        (match fs[i]? with | some x => pathOk rest x | none => true)
      rw [List.getElem?_map]
      cases e : fs[i]? with
      | none => rfl
      | some x => exact (ih x e).1
    · intro hok
      refine RelM.bind (rel_setAt g (fun x hx => (hw x hx).1) fun x e => (ih x e).2 ?_)
        fun a b hab => ?_
      · have : (match fs[i]? with | some x => pathOk rest x | none => true) = true := hok
        rw [e] at this; exact this
      · obtain ⟨rfl, ha⟩ := hab
        exact ⟨by rw [rename_struct], by simp only [canon]; exact canonL_iff.2 ha⟩
  | .component i :: rest, cur, hc, hp => by
    cases cur <;> try exact ⟨rfl, fun _ => rfl⟩
    rename_i fs
    have hw := wf_tuple.1 hc
    have ih := fun x (e : fs[i]? = some x) =>
      update_rename hn rest x (wf_getElem? hw e) fun p hp' => hp p (List.mem_cons_of_mem _ hp')
    rw [rename_tuple]
    constructor
    · show (match (fs.map (rename g))[i]? with
        | some x => pathOk (rest.map (PathV.ren g)) x | none => true) =
        (match fs[i]? with | some x => pathOk rest x | none => true)
      rw [List.getElem?_map]
      cases e : fs[i]? with
      | none => rfl
      | some x => exact (ih x e).1
    · intro hok
      refine RelM.bind (rel_setAt g (fun x hx => (hw x hx).1) fun x e => (ih x e).2 ?_)
        fun a b hab => ?_
      · have : (match fs[i]? with | some x => pathOk rest x | none => true) = true := hok
        rw [e] at this; exact this
      · obtain ⟨rfl, ha⟩ := hab
        exact ⟨by rw [rename_tuple], by simp only [canon]; exact canonL_iff.2 ha⟩
  | .index k :: rest, cur, hc, hp => by
    have hk : WF k := hp (.index k) (List.mem_cons_self ..)
    have hp' : ∀ p ∈ rest, p.WF := fun p h => hp p (List.mem_cons_of_mem _ h)
    cases cur <;> try exact ⟨rfl, fun _ => rfl⟩
    · rename_i xs
      have hw := (wf_seq.1 hc).1
      have ih := fun i x (e : xs[i]? = some x) => update_rename hn rest x (wf_getElem? hw e) hp'
      rw [rename_seq]
      show (match seqPos (xs.map (rename g)) (k.rename g) with
          | .ok i => (match (xs.map (rename g))[i]? with
            | some x => pathOk (rest.map (PathV.ren g)) x | none => true)
          | .error _ => true) =
          (match seqPos xs k with
          | .ok i => (match xs[i]? with | some x => pathOk rest x | none => true)
          | .error _ => true) ∧
        ((match seqPos xs k with
          | .ok i => (match xs[i]? with | some x => pathOk rest x | none => true)
          | .error _ => true) = true →
        RelM (RV0 g) (seqPos xs k >>= fun i =>
            setAt xs i (updatePath rest · new) >>= fun l => pure (.seq l))
          (seqPos (xs.map (rename g)) (k.rename g) >>= fun i =>
            setAt (xs.map (rename g)) i (updatePath (rest.map (PathV.ren g)) · (new.rename g))
              >>= fun l => pure (.seq l)))
      rw [seqPos_rename]
      cases seqPos xs k with
      | error e => exact ⟨rfl, fun _ => rfl⟩
      | ok i =>
        constructor
        · show (match (xs.map (rename g))[i]? with
            | some x => pathOk (rest.map (PathV.ren g)) x | none => true) =
            (match xs[i]? with | some x => pathOk rest x | none => true)
          rw [List.getElem?_map]
          cases e : xs[i]? with
          | none => rfl
          | some x => exact (ih i x e).1
        · intro hok
          show RelM (RV0 g) (setAt xs i (updatePath rest · new) >>= fun l => pure (.seq l))
            (setAt (xs.map (rename g)) i (updatePath (rest.map (PathV.ren g)) · (new.rename g))
              >>= fun l => pure (.seq l))
          refine RelM.bind (rel_setAt g (fun x hx => (hw x hx).1) fun x e => (ih i x e).2 ?_)
            fun a b hab => ?_
          · have : (match xs[i]? with | some x => pathOk rest x | none => true) = true := hok
            rw [e] at this; exact this
          · obtain ⟨rfl, ha⟩ := hab
            exact ⟨by rw [rename_seq], canon_seq ha⟩
    · rename_i es
      rw [rename_map]
      rw [show List.map (PathV.ren g) (PathV.index k :: rest) =
        PathV.index (k.rename g) :: rest.map (PathV.ren g) from rfl,
        pathOk_index_map, pathOk_index_map, updatePath_index_map, updatePath_index_map]
      rw [all_compat_renMap]
      cases hall : es.all (fun e => compat k e.1) with
      | false => exact ⟨rfl, fun h => by cases h⟩
      | true =>
        have hK := KeyOk.of_wf hk hc hall
        rw [lookup_rename g hK]
        have hput : ∀ v, canon v = true →
            RV0 g (.map (put k v es)) (.map (put (k.rename g) (v.rename g) (renMap g es))) :=
          fun v hv => ⟨by rw [rename_map, put_rename g hK], canon_put hK hc hv⟩
        cases e : lookup k es with
        | none =>
          refine ⟨rfl, fun _ => ?_⟩
          cases rest with
          | nil => exact hput new hn.1
          | cons p r => exact rfl
        | some old =>
          have hold : WF old := ((wf_map.1 hc).1 _ ((lookup_eq_some hK.sorted hK.ck).1 e)).2
          have ih := update_rename hn rest old hold hp'
          refine ⟨ih.1, fun hok => ?_⟩
          cases rest with
          | nil => exact hput new hn.1
          | cons p r =>
            refine RelM.bind (ih.2 hok) fun a b hab => ?_
            obtain ⟨rfl, ha⟩ := hab
            exact hput a ha

theorem rel_updateS {pv : List PathV} {cur new : Val} (hp : ∀ p ∈ pv, p.WF) (hc : WF cur)
    (hn : WF new) :
    RelM (RV g) (updateS pv cur new)
      (updateS (pv.map (PathV.ren g)) (cur.rename g) (new.rename g)) := by
  have h := update_rename g hn pv cur hc hp
  unfold updateS
  rw [h.1]
  split
  · exact RelM.check g (h.2 (by assumption))
  · exact rfl

/-! ### Environments -/

/-- Environments of well-formed values, renamed. -/
abbrev RE : Env → Env → Prop := Rel (Array.map (rename g)) fun env => ∀ v ∈ env, WF v

variable {g}

theorem RE.put {env env' : Env} {v v' : Val} (h : RE g env env') (hv : RV g v v') (l : LocalId) :
    RE g (env.put l v) (env'.put l v') := by
  obtain ⟨rfl, he⟩ := h
  obtain ⟨rfl, hv⟩ := hv
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [Env.put, Array.set!_eq_setIfInBounds, Array.map_setIfInBounds]
  · simp only [Env.put, Array.set!_eq_setIfInBounds] at hx
    rcases Array.mem_or_eq_of_mem_setIfInBounds hx with hx | rfl
    · exact he x hx
    · exact hv

theorem RE.new (n : Nat) : RE g (Env.new n) (Env.new n) := by
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [Env.new, Array.map_replicate, rename_default]
  · rw [(Array.mem_replicate.1 hx).2]; exact wf_default

theorem RE.ofArgs {vals vals' : List Val} (h : RL g vals vals') (n : Nat) :
    RE g (Env.ofArgs vals n) (Env.ofArgs vals' n) := by
  obtain ⟨rfl, hw⟩ := h
  have key : ∀ (vals : List Val) (k : Nat) (en en' : Env), RE g en en' → (∀ v ∈ vals, WF v) →
      RE g (vals.zipIdx k |>.foldl (fun en (v, i) => en.put i v) en)
        ((vals.map (rename g)).zipIdx k |>.foldl (fun en (v, i) => en.put i v) en') := by
    intro vals
    induction vals with
    | nil => intro k en en' h _; exact h
    | cons v vs ih =>
      intro k en en' h hw
      simp only [List.map_cons, List.zipIdx_cons, List.foldl_cons]
      exact ih _ _ _ (h.put ⟨rfl, hw v (List.mem_cons_self ..)⟩ k)
        fun x hx => hw x (List.mem_cons_of_mem _ hx)
  exact key vals 0 _ _ (RE.new n) hw

theorem RE.get {env env' : Env} (h : RE g env env') (l : Nat) :
    (env[l]? = none ∧ env'[l]? = none) ∨ ∃ v, env[l]? = some v ∧ env'[l]? = some (v.rename g) ∧ WF v := by
  obtain ⟨rfl, he⟩ := h
  rw [Array.getElem?_map]
  cases e : env[l]? with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some v => exact Or.inr ⟨v, rfl, rfl, he v (Array.mem_of_getElem? e)⟩

variable (g)

/-! ### Patterns -/

mutual
theorem matchPat_rel : ∀ (p : Pattern) {v : Val} {env env' : Env}, p.noAtom = true → WF v →
    RE g env env' →
    (matchPat p v env = none ∧ matchPat p (v.rename g) env' = none) ∨
      ∃ e e', matchPat p v env = some e ∧ matchPat p (v.rename g) env' = some e' ∧ RE g e e'
  | .wild, _, _, _, _, _, he => Or.inr ⟨_, _, rfl, rfl, he⟩
  | .bind l, _, _, _, _, hv, he => Or.inr ⟨_, _, rfl, rfl, he.put ⟨rfl, hv⟩ l⟩
  | .bool b, v, _, _, _, _, he => by
    cases v <;> try exact Or.inl ⟨rfl, rfl⟩
    rename_i b'
    show (ite _ _ _ = none ∧ ite _ _ _ = none) ∨ ∃ e e', ite _ _ _ = some e ∧ ite _ _ _ = some e' ∧ _
    split
    · exact Or.inr ⟨_, _, rfl, rfl, he⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | .int n, v, _, _, _, _, he => by
    cases v <;> try exact Or.inl ⟨rfl, rfl⟩
    rename_i n'
    show (ite _ _ _ = none ∧ ite _ _ _ = none) ∨ ∃ e e', ite _ _ _ = some e ∧ ite _ _ _ = some e' ∧ _
    split
    · exact Or.inr ⟨_, _, rfl, rfl, he⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | .atom _ _, _, _, _, hp, _, _ => by cases hp
  | .bitvec _, v, _, _, _, _, he => by
    cases v <;> try exact Or.inl ⟨rfl, rfl⟩
    show (ite _ _ _ = none ∧ ite _ _ _ = none) ∨ ∃ e e', ite _ _ _ = some e ∧ ite _ _ _ = some e' ∧ _
    split
    · exact Or.inr ⟨_, _, rfl, rfl, he⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | .ctor t i ps, v, env, env', hp, hv, he => by
    cases v <;> try exact Or.inl ⟨rfl, rfl⟩
    rename_i t' j vs
    rw [rename_ctor]
    show ((if (i == j && ps.length == vs.length) = true then matchAll ps vs env else none) = none ∧
        (if (i == j && ps.length == (vs.map (rename g)).length) = true
          then matchAll ps (vs.map (rename g)) env' else none) = none) ∨
      ∃ e e', (if (i == j && ps.length == vs.length) = true then matchAll ps vs env else none) = some e ∧
        (if (i == j && ps.length == (vs.map (rename g)).length) = true
          then matchAll ps (vs.map (rename g)) env' else none) = some e' ∧ RE g e e'
    rw [List.length_map]
    split
    · exact matchAll_rel ps hp (wf_ctor.1 hv) he
    · exact Or.inl ⟨rfl, rfl⟩
  | .tuple ps, v, env, env', hp, hv, he => by
    cases v <;> try exact Or.inl ⟨rfl, rfl⟩
    rename_i vs
    rw [rename_tuple]
    show ((if (ps.length == vs.length) = true then matchAll ps vs env else none) = none ∧
        (if (ps.length == (vs.map (rename g)).length) = true
          then matchAll ps (vs.map (rename g)) env' else none) = none) ∨
      ∃ e e', (if (ps.length == vs.length) = true then matchAll ps vs env else none) = some e ∧
        (if (ps.length == (vs.map (rename g)).length) = true
          then matchAll ps (vs.map (rename g)) env' else none) = some e' ∧ RE g e e'
    rw [List.length_map]
    split
    · exact matchAll_rel ps hp (wf_tuple.1 hv) he
    · exact Or.inl ⟨rfl, rfl⟩
  | .or alts, _, _, _, hp, hv, he => matchAny_rel alts hp hv he

theorem matchAll_rel : ∀ (ps : List Pattern) {vs : List Val} {env env' : Env},
    Pattern.noAtomL ps = true → (∀ v ∈ vs, WF v) → RE g env env' →
    (matchAll ps vs env = none ∧ matchAll ps (vs.map (rename g)) env' = none) ∨
      ∃ e e', matchAll ps vs env = some e ∧ matchAll ps (vs.map (rename g)) env' = some e' ∧
        RE g e e'
  | [], [], _, _, _, _, he => Or.inr ⟨_, _, rfl, rfl, he⟩
  | [], _ :: _, _, _, _, _, _ => Or.inl ⟨rfl, rfl⟩
  | _ :: _, [], _, _, _, _, _ => Or.inl ⟨rfl, rfl⟩
  | p :: ps, v :: vs, env, env', hp, hv, he => by
    simp only [Pattern.noAtomL, Bool.and_eq_true] at hp
    show ((matchPat p v env).bind (matchAll ps vs) = none ∧
        (matchPat p (v.rename g) env').bind (matchAll ps (vs.map (rename g))) = none) ∨
      ∃ e e', (matchPat p v env).bind (matchAll ps vs) = some e ∧
        (matchPat p (v.rename g) env').bind (matchAll ps (vs.map (rename g))) = some e' ∧ RE g e e'
    rcases matchPat_rel p hp.1 (hv v (List.mem_cons_self ..)) he with ⟨h1, h2⟩ | ⟨e, e', h1, h2, h3⟩
    · rw [h1, h2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [h1, h2]
      exact matchAll_rel ps hp.2 (fun x hx => hv x (List.mem_cons_of_mem _ hx)) h3

theorem matchAny_rel : ∀ (ps : List Pattern) {v : Val} {env env' : Env},
    Pattern.noAtomL ps = true → WF v → RE g env env' →
    (matchAny ps v env = none ∧ matchAny ps (v.rename g) env' = none) ∨
      ∃ e e', matchAny ps v env = some e ∧ matchAny ps (v.rename g) env' = some e' ∧ RE g e e'
  | [], _, _, _, _, _, _ => Or.inl ⟨rfl, rfl⟩
  | p :: ps, v, env, env', hp, hv, he => by
    simp only [Pattern.noAtomL, Bool.and_eq_true] at hp
    show ((match matchPat p v env with | some e => some e | none => matchAny ps v env) = none ∧
        (match matchPat p (v.rename g) env' with
          | some e => some e | none => matchAny ps (v.rename g) env') = none) ∨
      ∃ e e', (match matchPat p v env with | some e => some e | none => matchAny ps v env) = some e ∧
        (match matchPat p (v.rename g) env' with
          | some e => some e | none => matchAny ps (v.rename g) env') = some e' ∧ RE g e e'
    rcases matchPat_rel p hp.1 hv he with ⟨h1, h2⟩ | ⟨e, e', h1, h2, h3⟩
    · rw [h1, h2]; exact matchAny_rel ps hp.2 hv he
    · rw [h1, h2]; exact Or.inr ⟨e, e', rfl, rfl, h3⟩
end

theorem findArm_rel {β : Type} {v : Val} {env env' : Env} (hv : WF v) (he : RE g env env') :
    ∀ arms : List (Pattern × β), (arms.all fun a => a.1.noAtom) = true →
    (findArm v env arms = none ∧ findArm (v.rename g) env' arms = none) ∨
      ∃ e e' b, findArm v env arms = some (e, b) ∧ findArm (v.rename g) env' arms = some (e', b) ∧
        RE g e e'
  | [], _ => Or.inl ⟨rfl, rfl⟩
  | (p, b) :: arms, hp => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    show ((match matchPat p v env with
          | some e => some (e, b) | none => findArm v env arms) = none ∧
        (match matchPat p (v.rename g) env' with
          | some e => some (e, b) | none => findArm (v.rename g) env' arms) = none) ∨
      ∃ e e' b', (match matchPat p v env with
          | some e => some (e, b) | none => findArm v env arms) = some (e, b') ∧
        (match matchPat p (v.rename g) env' with
          | some e => some (e, b) | none => findArm (v.rename g) env' arms) = some (e', b') ∧
        RE g e e'
    rcases matchPat_rel g p hp.1 hv he with ⟨h1, h2⟩ | ⟨e, e', h1, h2, h3⟩
    · rw [h1, h2]; exact findArm_rel hv he arms hp.2
    · rw [h1, h2]; exact Or.inr ⟨e, e', b, rfl, rfl, h3⟩

end SpockIR
