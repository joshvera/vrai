import SpockIR.OpsEquiv
import SpockIR.SymAgree

/-!
# Loops under a symmetry commute with a renaming

A set's elements are sorted, so the renamed set lists the renamed elements in another order.
`rel_allS` is the one lemma about that: over a permutation of the renamed elements, with
related bodies, `allS` answers a permutation of the related answers (the same list, if the
elements are in the same order), and fails if and only if it fails on the elements. It is by
`optAll`, the option-valued loop, which respects maps and permutations of its list.

The rest reads each loop's answer off a permutation: `RC g ord` relates a list to a
permutation of its renaming (the renaming itself if `ord`) and `RD g` two domains;
`rel_chooseS`, `rel_setOfS`, `rel_sumS`, `rel_mkMap` (with `mkMap_spec`: the map of entries
with different compatible keys) and `RMS` (a map literal's entries so far).
-/

namespace SpockIR

open Val

/-! ### Every element's answer, in any order -/

/-- Options related by `R`. -/
def RelO {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | some a, some b => R a b
  | none, none => True
  | _, _ => False

/-- Every element's answer, if each has one. -/
def optAll {α β : Type} (F : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => match F x, optAll F xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

theorem optAll_map {α α' β β' : Type} {R : β → β' → Prop} {F : α → Option β} {F' : α' → Option β'}
    {φ : α → α'} : ∀ {l : List α}, (∀ x ∈ l, RelO R (F x) (F' (φ x))) →
    RelO (All₂ R) (optAll F l) (optAll F' (l.map φ))
  | [], _ => All₂.nil
  | x :: l, h => by
    have h1 := h x (List.mem_cons_self ..)
    have h2 := optAll_map (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, optAll]
    revert h1 h2
    cases F x <;> cases F' (φ x) <;> cases optAll F l <;> cases optAll F' (l.map φ) <;>
      intro h1 h2 <;> first
        | exact All₂.cons h1 h2
        | exact False.elim h1
        | exact False.elim h2
        | exact trivial

theorem optAll_perm {α β : Type} {F : α → Option β} {l₁ l₂ : List α} (p : l₁.Perm l₂) :
    RelO List.Perm (optAll F l₁) (optAll F l₂) := by
  induction p with
  | nil => exact List.Perm.nil
  | @cons x l₁ l₂ _ ih =>
    simp only [optAll]
    revert ih
    cases F x <;> cases optAll F l₁ <;> cases optAll F l₂ <;> intro ih <;> first
      | exact List.Perm.cons _ ih
      | exact False.elim ih
      | exact trivial
  | swap x y l =>
    simp only [optAll]
    cases F x <;> cases F y <;> cases optAll F l <;> first
      | exact List.Perm.swap ..
      | exact trivial
  | @trans l₁ l₂ l₃ _ _ ih1 ih2 =>
    revert ih1 ih2
    cases optAll F l₁ <;> cases optAll F l₂ <;> cases optAll F l₃ <;> intro ih1 ih2 <;> first
      | exact List.Perm.trans ih1 ih2
      | exact False.elim ih1
      | exact False.elim ih2
      | exact trivial

theorem allS_eq {α β : Type} (f : α → M β) : ∀ l : List α,
    allS f l = match optAll (fun x => (f x).toOption) l with
      | some ys => pure ys
      | none => throw symErr
  | [] => rfl
  | x :: l => by
    unfold allS optAll
    rw [allS_eq f l]
    cases f x <;> cases optAll (fun x => (f x).toOption) l <;> rfl

theorem allS_ok {α β : Type} {f : α → M β} {l : List α} {ys : List β} (h : allS f l = .ok ys) :
    All₂ (fun x y => f x = .ok y) l ys := by
  rcases allS_spec f l with ⟨ys', h', h2⟩ | h'
  · rw [h'] at h; cases h; exact h2
  · rw [h'] at h; cases h

/-- **Loops in any order.** Over a permutation of the renamed elements, with related bodies,
`allS` answers a permutation of the related answers; the same list if the elements are in
the same order. -/
theorem rel_allS {α α' β β' : Type} {R : β → β' → Prop} {f : α → M β} {f' : α' → M β'}
    {φ : α → α'} {l : List α} {l' : List α'} (hp : l'.Perm (l.map φ))
    (h : ∀ x ∈ l, RelM R (f x) (f' (φ x))) :
    RelM (fun ys ys' => ∃ zs, All₂ R ys zs ∧ ys'.Perm zs ∧ (l' = l.map φ → ys' = zs) ∧
        All₂ (fun x y => f x = .ok y) l ys ∧ All₂ (fun x y => f' x = .ok y) l' ys')
      (allS f l) (allS f' l') := by
  have A := optAll_map (R := R) (F := fun x => (f x).toOption) (F' := fun x => (f' x).toOption)
    (φ := φ) (l := l) fun x hx => by
      have := h x hx
      revert this
      cases f x <;> cases f' (φ x) <;> intro this <;> first
        | exact this
        | exact trivial
  have B := optAll_perm (F := fun x => (f' x).toOption) hp
  have s1 := fun ys => allS_ok (f := f) (l := l) (ys := ys)
  have s2 := fun ys => allS_ok (f := f') (l := l') (ys := ys)
  rw [allS_eq f l] at s1 ⊢
  rw [allS_eq f' l'] at s2 ⊢
  cases e1 : optAll (fun x => (f x).toOption) l <;>
    cases e2 : optAll (fun x => (f' x).toOption) (l.map φ) <;>
    cases e3 : optAll (fun x => (f' x).toOption) l' <;> rw [e1, e2] at A <;> rw [e3, e2] at B
  all_goals first
    | exact False.elim A
    | exact False.elim B
    | exact rfl
    | skip
  rename_i ys zs ys'
  rw [e1] at s1; rw [e3] at s2
  exact ⟨zs, A, B, fun e => by rw [e, e2] at e3; exact (Option.some.inj e3).symm,
    s1 ys rfl, s2 ys' rfl⟩

theorem All₂.rel {α β : Type} {φ : α → β} {I : α → Prop} : ∀ {ys : List α} {zs : List β},
    All₂ (Rel φ I) ys zs → zs = ys.map φ ∧ ∀ y ∈ ys, I y
  | _, _, .nil => ⟨rfl, fun _ h => by cases h⟩
  | _, _, .cons r t => by
    obtain ⟨rfl, hi⟩ := r
    obtain ⟨rfl, ht⟩ := All₂.rel t
    exact ⟨rfl, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hi
      · exact ht y hy⟩

theorem All₂.eq {α : Type} : ∀ {ys zs : List α}, All₂ Eq ys zs → ys = zs
  | _, _, .nil => rfl
  | _, _, .cons r t => by rw [r, All₂.eq t]

variable (g : Renaming)

/-! ### Domains and lists, renamed up to order -/

/-- A renamed list: a permutation of the renamed values; the same list if `ord`. -/
def RC (ord : Bool) (vs vs' : List Val) : Prop :=
  vs'.Perm (vs.map (rename g)) ∧ (ord = true → vs' = vs.map (rename g)) ∧ ∀ v ∈ vs, WF v

/-- A renamed domain. -/
def RD (d d' : Dom) : Prop := d'.ord = d.ord ∧ RC g d.ord d.xs d'.xs

variable {g}

theorem RC.flatten {ord dord : Bool} {parts zs parts' : List (List Val)}
    (hz : All₂ (RC g ord) parts zs) (hp : parts'.Perm zs) (he : dord = true → parts' = zs)
    (ho : ord = true → dord = true) : RC g ord parts.flatten parts'.flatten := by
  have key : RC g ord parts.flatten zs.flatten := by
    clear hp he
    induction hz with
    | nil => exact ⟨List.Perm.nil, fun _ => rfl, fun _ h => by cases h⟩
    | cons r _ ih =>
      simp only [List.flatten_cons]
      unfold RC
      rw [List.map_append]
      refine ⟨r.1.append ih.1, fun h => by rw [r.2.1 h, ih.2.1 h], fun v hv => ?_⟩
      rcases List.mem_append.1 hv with hv | hv
      · exact r.2.2 v hv
      · exact ih.2.2 v hv
  refine ⟨hp.flatten.trans key.1, fun h => ?_, key.2.2⟩
  rw [he (ho h)]; exact key.2.1 h

/-! ### `choose` -/

theorem rel_chooseS {ord : Bool} {xs xs' : List Val} (h : RC g ord xs xs') :
    RelM (RV g) (chooseS ord xs) (chooseS ord xs') := by
  obtain ⟨hp, he, hw⟩ := h
  match xs, hp, he, hw with
  | [], hp, _, _ => rw [List.Perm.eq_nil hp]; exact rfl
  | [x], hp, _, hw =>
    rw [List.perm_singleton.1 hp]; exact ⟨rfl, hw x (List.mem_cons_self ..)⟩
  | x :: y :: t, hp, he, hw =>
    match xs', hp, he with
    | [], hp, _ => exact absurd hp.length_eq (by simp)
    | [_], hp, _ => exact absurd hp.length_eq (by simp)
    | a :: b :: t', hp, he =>
      unfold chooseS
      cases ord with
      | false => exact rfl
      | true =>
        have := he rfl
        simp only [List.map_cons, List.cons.injEq] at this
        exact ⟨this.1, hw x (List.mem_cons_self ..)⟩

/-- The matching elements of `choose`, from the loop's answers. -/
theorem RC.matches {ord : Bool} {ms ms' zs : List (Val × Bool)}
    (hz : All₂ (Rel (fun p : Val × Bool => (p.1.rename g, p.2)) fun p => WF p.1) ms zs)
    (hp : ms'.Perm zs) (he : ord = true → ms' = zs) :
    RC g ord ((ms.filter (·.2)).map (·.1)) ((ms'.filter (·.2)).map (·.1)) := by
  obtain ⟨rfl, hw⟩ := All₂.rel hz
  have e : ((ms.map fun p : Val × Bool => (p.1.rename g, p.2)).filter (·.2)).map (·.1) =
      ((ms.filter (·.2)).map (·.1)).map (rename g) := by
    rw [List.filter_map, List.map_map, List.map_map]; rfl
  refine ⟨?_, fun h => by rw [he h, e], fun v hv => ?_⟩
  · rw [← e]; exact (hp.filter _).map _
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hv
    exact hw p (List.mem_filter.1 hp').1

/-! ### Sets and sums of the combinations -/

theorem rel_setOfS {vals vals' : List Val} (h : RC g false vals vals') :
    RelM (RV0 g) (setOfS vals) (setOfS vals') := by
  obtain ⟨hp, -, hw⟩ := h
  unfold setOfS
  rw [compatA_congr hp hp fun x _ y => compat_rename g x y]
  split
  · rename_i hc
    have hpc : PC vals := compatA_iff.1 hc
    have e : normSet vals' = renSet g (normSet vals) := by
      rw [renSet_normSet g hw hpc]; exact normSet_perm (pc_map_rename g hpc) hp
    dsimp only
    rw [e, length_renSet]
    split
    · exact rfl
    · exact ⟨by rw [rename_set], (wf_mkSet hw hpc).1⟩
  · exact rfl

theorem sum_perm {l l' : List Int} (p : l.Perm l') : l.sum = l'.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem rel_sumS {vals vals' : List Val} (h : RC g false vals vals') :
    RelM (RV0 g) (sumS vals) (sumS vals') := by
  obtain ⟨hp, -, hw⟩ := h
  have hi : ∀ v : Val, (v.rename g).isInt = v.isInt := fun v => by cases v <;> rfl
  have ha : vals'.all Val.isInt = vals.all Val.isInt := by
    rw [hp.all_eq, List.all_map]; exact all_congr_mem fun v _ => hi v
  unfold sumS
  rw [ha]
  split
  · rename_i hall
    have e : vals.map (rename g) = vals := map_eq_self fun v hv => by
      have := List.all_eq_true.1 hall v hv
      cases v <;> first | rfl | cases this
    rw [e] at hp
    have hq := hp.map Val.toInt
    dsimp only
    rw [sum_perm hq, sum_perm (hq.map (max · 0)), sum_perm (hq.map (min · 0))]
    split
    · exact rfl
    · exact ⟨rfl, rfl⟩
  · exact rfl

/-! ### Maps over a domain -/

theorem strictL_iff : ∀ {xs : List Val},
    strictL xs = true ↔ xs.Pairwise fun x y => compat x y = true ∧ cmp x y ≠ .eq
  | [] => by simp [strictL]
  | x :: xs => by
    simp only [strictL, Bool.and_eq_true, List.all_eq_true, List.pairwise_cons,
      strictL_iff (xs := xs), bne_iff_ne, ne_eq]

theorem pairwise_all {α : Type} {R : α → α → Prop} (hs : ∀ {x y}, R x y → R y x) :
    ∀ {l : List α}, l.Pairwise R → ∀ x ∈ l, ∀ y ∈ l, x = y ∨ R x y
  | [], _, _, h, _, _ => by cases h
  | a :: l, hp, x, hx, y, hy => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 hx with ex | hx' <;> rcases List.mem_cons.1 hy with ey | hy'
    · exact Or.inl (ex.trans ey.symm)
    · exact Or.inr (ex ▸ h1 y hy')
    · exact Or.inr (hs (ey ▸ h1 x hx'))
    · exact pairwise_all hs h2 x hx' y hy'

theorem strict_symm {x y : Val} (h : compat x y = true ∧ cmp x y ≠ .eq) :
    compat y x = true ∧ cmp y x ≠ .eq :=
  ⟨by rw [compat_comm]; exact h.1, fun e => h.2 (cmp_eq_comm.1 e)⟩

theorem strictL_rel {ord : Bool} {xs xs' : List Val} (h : RC g ord xs xs') :
    strictL xs' = strictL xs := by
  obtain ⟨hp, -, hw⟩ := h
  rw [Bool.eq_iff_iff, strictL_iff, strictL_iff, hp.pairwise_iff strict_symm, List.pairwise_map]
  constructor
  · exact List.Pairwise.imp_of_mem fun ha hb ⟨h1, h2⟩ =>
      ⟨by rw [← compat_rename g]; exact h1, fun e => h2
        ((cmp_rename_eq g (hw _ ha) (hw _ hb) (by rw [← compat_rename g]; exact h1)).2 e)⟩
  · exact List.Pairwise.imp_of_mem fun ha hb ⟨h1, h2⟩ =>
      ⟨by rw [compat_rename g]; exact h1, fun e => h2
        ((cmp_rename_eq g (hw _ ha) (hw _ hb) h1).1 e)⟩

theorem mkMap_aux : ∀ (es acc : List (Val × Val)), SortedM acc → PCK Prod.fst (acc ++ es) →
    (∀ a ∈ acc, ∀ b ∈ es, a.1 ≠ b.1) → es.Pairwise (fun a b => a.1 ≠ b.1) →
    SortedM (es.foldl (fun acc e => put e.1 e.2 acc) acc) ∧
      ∀ e, e ∈ es.foldl (fun acc e => put e.1 e.2 acc) acc ↔ e ∈ acc ∨ e ∈ es
  | [], acc, hs, _, _, _ => ⟨hs, fun e => by simp⟩
  | (k, v) :: es, acc, hs, hpc, hd, hp => by
    have hck : ∀ e ∈ acc, compat k e.1 = true := fun e he =>
      hpc (k, v) (by simp) e (List.mem_append_left _ he)
    have hmem : ∀ e, e ∈ put k v acc ↔ e = (k, v) ∨ e ∈ acc := fun e => by
      rw [mem_put hs hck]
      exact ⟨fun h => h.imp id And.left, fun h => h.imp id fun he =>
        ⟨he, hd e he (k, v) (List.mem_cons_self ..)⟩⟩
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 hp
    have ih := mkMap_aux es (put k v acc)
      (sorted_put hs (hpc.sub fun a ha => by
        rcases List.mem_cons.1 ha with rfl | ha
        · simp
        · exact List.mem_append_left _ ha))
      (hpc.sub fun a ha => by
        rcases List.mem_append.1 ha with ha | ha
        · rcases (hmem a).1 ha with rfl | ha
          · simp
          · exact List.mem_append_left _ ha
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha))
      (fun a ha b hb => by
        rcases (hmem a).1 ha with rfl | ha
        · exact hp1 b hb
        · exact hd a ha b (List.mem_cons_of_mem _ hb))
      hp2
    refine ⟨ih.1, fun e => ?_⟩
    rw [List.foldl_cons, ih.2, hmem, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

/-- The map of entries with different, compatible keys: sorted, with the entries. -/
theorem mkMap_spec {es : List (Val × Val)} (hw : ∀ e ∈ es, WF e.1)
    (h : strictL (es.map Prod.fst) = true) :
    SortedM (mkMap es) ∧ (∀ e, e ∈ mkMap es ↔ e ∈ es) ∧ PCK Prod.fst es := by
  have hp := List.pairwise_map.1 (strictL_iff.1 h)
  have hpc : PCK Prod.fst es := fun a ha b hb => by
    rcases pairwise_all (R := fun a b : Val × Val => compat a.1 b.1 = true ∧ cmp a.1 b.1 ≠ .eq)
      strict_symm hp a ha b hb with rfl | h
    · exact (hw a ha).2
    · exact h.1
  have := mkMap_aux es [] List.Pairwise.nil (by simpa using hpc) (fun a ha => by cases ha)
    (hp.imp fun ⟨_, h2⟩ e => h2 (e ▸ cmp_refl _))
  exact ⟨this.1, fun e => by rw [mkMap, this.2]; simp, hpc⟩

theorem rel_mkMap {es es' zs : List (Val × Val)}
    (hz : All₂ (Rel (renE g) fun e => WF e.1 ∧ WF e.2) es zs) (hp : es'.Perm zs)
    (h : strictL (es.map Prod.fst) = true) (h' : strictL (es'.map Prod.fst) = true) :
    RV0 g (.map (mkMap es)) (.map (mkMap es')) := by
  obtain ⟨rfl, hw⟩ := All₂.rel hz
  have hw' : ∀ e ∈ es', WF e.1 := fun e he => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 he)
    exact wf_rename g _ (hw x hx).1
  obtain ⟨s1, m1, pc1⟩ := mkMap_spec (fun e he => (hw e he).1) h
  obtain ⟨s2, m2, -⟩ := mkMap_spec hw' h'
  refine ⟨?_, canon_map (fun e he => ?_) s1⟩
  · rw [rename_map]
    refine congrArg Val.map (SortedK.ext s2 (sorted_renMap g (fun e he => (hw e ((m1 e).1 he)).1)
      (pc1.sub fun a ha => (m1 a).1 ha) s1) fun z => ?_)
    rw [m2, hp.mem_iff, mem_renMap, List.mem_map]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, (m1 x).2 hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x, (m1 x).1 hx, e⟩⟩
  · have := hw e ((m1 e).1 he)
    exact ⟨this.1.1, this.2.1⟩

/-- The keys of a loop that pairs each element with its answer. -/
theorem keys_of_all {f : Val → M Val} : ∀ {xs : List Val} {es : List (Val × Val)},
    All₂ (fun x y => (f x >>= fun v => pure (x, v)) = .ok y) xs es → es.map Prod.fst = xs
  | _, _, .nil => rfl
  | _, _, @All₂.cons _ _ _ x y _ _ r t => by
    rw [List.map_cons, keys_of_all t]
    dsimp only at r
    cases hf : f x with
    | error e => rw [hf] at r; cases r
    | ok v => rw [hf] at r; cases r; rfl

/-! ### Map literals -/

/-- The entries of a map literal so far, renamed. -/
def RMS (out out' : List (Val × Val)) : Prop :=
  out' = renMap g out ∧ (∀ e ∈ out, WF e.1 ∧ WF e.2) ∧ PCK Prod.fst out ∧ SortedM out

theorem RMS.keyOk {out out' : List (Val × Val)} (h : RMS (g := g) out out') {k : Val} (hk : WF k)
    (hc : (out.all fun e => compat k e.1) = true) : KeyOk k out :=
  ⟨hk, fun e he => (h.2.1 e he).1, h.2.2.2, h.2.2.1, fun e he => List.all_eq_true.1 hc e he⟩

theorem RMS.put {out out' : List (Val × Val)} (h : RMS (g := g) out out') {k v : Val} (hk : WF k)
    (hv : WF v) (hc : (out.all fun e => compat k e.1) = true) :
    RMS (g := g) (put k v out) (put (k.rename g) (v.rename g) out') := by
  have hK := h.keyOk hk hc
  have hm := fun e => mem_put (k := k) (v := v) (e := e) hK.sorted hK.ck
  refine ⟨by rw [h.1, put_rename g hK], fun e he => ?_, fun a ha b hb => ?_,
    sorted_put hK.sorted hK.pc_cons⟩
  · rcases (hm e).1 he with rfl | ⟨he, -⟩
    · exact ⟨hk, hv⟩
    · exact h.2.1 e he
  · refine hK.pc_cons (v := v) a ?_ b ?_
    · rcases (hm a).1 ha with rfl | ⟨ha, -⟩
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ ha
    · rcases (hm b).1 hb with rfl | ⟨hb, -⟩
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ hb

theorem RMS.done {out out' : List (Val × Val)} (h : RMS (g := g) out out') :
    RV0 g (.map out) (.map out') :=
  ⟨by rw [h.1, rename_map], canon_map (fun e he => ⟨(h.2.1 e he).1.1, (h.2.1 e he).2.1⟩) h.2.2.2⟩

/-! ### Domains -/

theorem RD.ofSet {P : TypeId → Bool} (hg : g.Within P) {xs : List Val} (h : WF (.set xs)) :
    RD g (Dom.of P xs) (Dom.of P (renSet g xs)) := by
  obtain ⟨hw, hpc, hs⟩ := wf_set.1 h
  have ha : (renSet g xs).any (mentions P) = xs.any (mentions P) := by
    rw [(perm_renSet g xs).any_eq]; exact any_mentions_map g P xs
  refine ⟨by simp only [Dom.of, ha], perm_renSet g xs, fun ho => ?_, hw⟩
  have e : xs.map (rename g) = xs := map_eq_self fun v hv =>
    rename_of_not_mentions hg v (by
      cases hv' : mentions P v
      · rfl
      · have : xs.any (mentions P) = true := List.any_eq_true.2 ⟨v, hv, hv'⟩
        simp [Dom.of, this] at ho) (hw v hv)
  show renSet g xs = xs.map (rename g)
  rw [renSet, e]
  exact sortBy_of_sorted hs hpc

theorem RD.ofSeq {xs : List Val} (h : WF (.seq xs)) : RD g ⟨true, xs⟩ ⟨true, xs.map (rename g)⟩ :=
  ⟨rfl, List.Perm.refl _, fun _ => rfl, (wf_seq.1 h).1⟩

end SpockIR
