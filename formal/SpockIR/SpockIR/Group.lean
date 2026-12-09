import SpockIR.Equivariant

/-!
# The renamings of a model: group laws, a check, and reachability by representatives

What a checker that explores one state of each orbit needs from `SpockIR.Equivariant`.

* **Group laws** of `Val.rename` on well-formed values: `rename_id`, `rename_comp`
  (`(v.rename h).rename g = v.rename (g.comp h)`), with `rename_inv` (`SpockIR.Rename`).
  `Renaming.Ok` is closed under them: `Renaming.Ok.id`, `Renaming.Ok.comp`, `Renaming.Ok.inv`.
* **A check for `Renaming.Ok`.** `Renaming.ofTable tbl` is the renaming a table gives: for
  each listed type the images of its atoms `0..n-1`. `Ctx.renamingOk c tbl` checks that the
  table lists permuted types only, within their atoms, and that the renaming fixes every
  constant, which may hold permuted atoms (a set of quorums); `Renaming.Ok.of_table` is its
  soundness. `Ctx.constsOk` is the special case of constants without permuted atoms.
* **Reachability by representatives.** `Ctx.Reps c G Rep`: the initial states and the
  successors under a symmetry of every representative are renamings (by `G`) of
  representatives. Then every state the plain evaluator reaches is a renaming of a
  representative (`Ctx.Reps.reach`), and a predicate that answers `true` under a symmetry on
  the representatives is `true` in the plain evaluator on every reachable state
  (`Ctx.Reps.invariant`).
-/

namespace SpockIR

open Val

/-! ### Identity and composition -/

/-- The renaming that moves nothing. -/
def Renaming.id : Renaming := ⟨fun _ i => i, fun _ i => i, fun _ _ => rfl, fun _ _ => rfl⟩

/-- `h`, then `g`. -/
def Renaming.comp (g h : Renaming) : Renaming where
  f t i := g.f t (h.f t i)
  fi t i := h.fi t (g.fi t i)
  left t i := by rw [g.left, h.left]
  right t i := by rw [h.right, g.right]

namespace Val

mutual
/-- The identity renames a well-formed value to itself. -/
theorem rename_id : ∀ v : Val, WF v → v.rename Renaming.id = v
  | .bool _, _ => by simp
  | .int _, _ => by simp
  | .atom t i, _ => by simp [Renaming.id]
  | .struct t xs, h => by
    rw [rename_struct, map_eq_self (rename_idL xs (wf_struct.1 h))]
  | .ctor t i xs, h => by
    rw [rename_ctor, map_eq_self (rename_idL xs (wf_ctor.1 h))]
  | .tuple xs, h => by
    rw [rename_tuple, map_eq_self (rename_idL xs (wf_tuple.1 h))]
  | .seq xs, h => by
    rw [rename_seq, map_eq_self (rename_idL xs (wf_seq.1 h).1)]
  | .set xs, h => by
    obtain ⟨hw, hpc, hs⟩ := wf_set.1 h
    rw [rename_set]
    congr 1
    refine sortBy_eq_of_perm ?_ hs hpc
    rw [map_eq_self (rename_idL xs hw)]
  | .map es, h => by
    obtain ⟨hw, hpc, _, hs⟩ := wf_map.1 h
    rw [rename_map]
    congr 1
    refine sortBy_eq_of_perm ?_ hs hpc
    rw [map_eq_self (rename_idP es hw)]

theorem rename_idL : ∀ xs : List Val, (∀ x ∈ xs, WF x) →
    ∀ x ∈ xs, rename Renaming.id x = x
  | [], _, _, h => by simp at h
  | x :: xs, hw, z, hz => by
    rcases List.mem_cons.1 hz with e | hz
    · rw [e]; exact rename_id x (hw x (List.mem_cons_self ..))
    · exact rename_idL xs (fun y hy => hw y (List.mem_cons_of_mem _ hy)) z hz

theorem rename_idP : ∀ es : List (Val × Val), (∀ e ∈ es, WF e.1 ∧ WF e.2) →
    ∀ e ∈ es, renE Renaming.id e = e
  | [], _, _, h => by simp at h
  | (k, v) :: es, hw, z, hz => by
    rcases List.mem_cons.1 hz with e | hz
    · have := hw (k, v) (List.mem_cons_self ..)
      rw [e]
      simp only [renE, rename_id k this.1, rename_id v this.2]
    · exact rename_idP es (fun y hy => hw y (List.mem_cons_of_mem _ hy)) z hz
end

mutual
/-- Renaming by `h` and then by `g` is renaming by `g.comp h`, on well-formed values. -/
theorem rename_comp (g h : Renaming) : ∀ v : Val, WF v →
    (v.rename h).rename g = v.rename (g.comp h)
  | .bool _, _ => by simp
  | .int _, _ => by simp
  | .atom t i, _ => by simp [Renaming.comp]
  | .struct t xs, hv => by
    simp only [rename_struct, List.map_map]
    rw [List.map_congr_left (rename_compL g h xs (wf_struct.1 hv))]
  | .ctor t i xs, hv => by
    simp only [rename_ctor, List.map_map]
    rw [List.map_congr_left (rename_compL g h xs (wf_ctor.1 hv))]
  | .tuple xs, hv => by
    simp only [rename_tuple, List.map_map]
    rw [List.map_congr_left (rename_compL g h xs (wf_tuple.1 hv))]
  | .seq xs, hv => by
    simp only [rename_seq, List.map_map]
    rw [List.map_congr_left (rename_compL g h xs (wf_seq.1 hv).1)]
  | .set xs, hv => by
    obtain ⟨hw, hpc, hs⟩ := wf_set.1 hv
    simp only [rename_set]
    congr 1
    refine sortBy_eq_of_perm ?_ (sorted_renSet (g.comp h) hw hpc hs) (pc_renSet (g.comp h) hpc)
    have p := (perm_renSet h xs).map (rename g)
    rw [List.map_map, List.map_congr_left (rename_compL g h xs hw)] at p
    exact p.trans (perm_renSet (g.comp h) xs).symm
  | .map es, hv => by
    obtain ⟨hw, hpc, _, hs⟩ := wf_map.1 hv
    simp only [rename_map]
    congr 1
    refine sortBy_eq_of_perm ?_ (sorted_renMap (g.comp h) (fun e he => (hw e he).1) hpc hs)
      ((pck_map_renE (g.comp h) hpc).perm (perm_renMap (g.comp h) es))
    have p := (perm_renMap h es).map (renE g)
    rw [List.map_map, List.map_congr_left (rename_compP g h es hw)] at p
    exact p.trans (perm_renMap (g.comp h) es).symm

theorem rename_compL (g h : Renaming) : ∀ xs : List Val, (∀ x ∈ xs, WF x) →
    ∀ x ∈ xs, (rename g ∘ rename h) x = rename (g.comp h) x
  | [], _, _, hz => by simp at hz
  | x :: xs, hw, z, hz => by
    rcases List.mem_cons.1 hz with e | hz
    · rw [e]; exact rename_comp g h x (hw x (List.mem_cons_self ..))
    · exact rename_compL g h xs (fun y hy => hw y (List.mem_cons_of_mem _ hy)) z hz

theorem rename_compP (g h : Renaming) : ∀ es : List (Val × Val), (∀ e ∈ es, WF e.1 ∧ WF e.2) →
    ∀ e ∈ es, (renE g ∘ renE h) e = renE (g.comp h) e
  | [], _, _, hz => by simp at hz
  | (k, v) :: es, hw, z, hz => by
    rcases List.mem_cons.1 hz with e | hz
    · have := hw (k, v) (List.mem_cons_self ..)
      rw [e]
      simp only [Function.comp, renE, rename_comp g h k this.1, rename_comp g h v this.2]
    · exact rename_compP g h es (fun y hy => hw y (List.mem_cons_of_mem _ hy)) z hz
end

end Val

/-! ### `Renaming.Ok` is closed under the group operations -/

theorem Renaming.Within.id (P : TypeId → Bool) : Renaming.id.Within P := fun _ _ _ => rfl

theorem Renaming.Within.comp {g h : Renaming} {P : TypeId → Bool} (hg : g.Within P)
    (hh : h.Within P) : (g.comp h).Within P := fun t ht i => by
  show g.f t (h.f t i) = i
  rw [hh t ht i, hg t ht i]

/-- The identity is allowed when the constants are well-formed. -/
theorem Renaming.Ok.id {c : Ctx} (hc : ∀ (k : Nat) (v : Val), c.consts[k]? = some v → WF v) :
    Renaming.id.Ok c :=
  ⟨Renaming.Within.id _, fun k v e => ⟨hc k v e, rename_id v (hc k v e)⟩, fun _ _ _ _ _ => Iff.rfl⟩

theorem Renaming.Ok.inv {g : Renaming} {c : Ctx} (h : g.Ok c) : g.inv.Ok c := by
  refine ⟨h.within.inv, fun k v e => ?_, fun d nm names e i => ?_⟩
  · obtain ⟨hw, hv⟩ := h.consts k v e
    have := rename_inv g v hw
    rw [hv] at this
    exact ⟨hw, this⟩
  · have := h.atoms d nm names e (g.fi d i)
    rw [g.right] at this
    exact this.symm

theorem Renaming.Ok.comp {g h : Renaming} {c : Ctx} (hg : g.Ok c) (hh : h.Ok c) :
    (g.comp h).Ok c := by
  refine ⟨hg.within.comp hh.within, fun k v e => ?_, fun d nm names e i => ?_⟩
  · obtain ⟨hw, hv⟩ := hg.consts k v e
    refine ⟨hw, ?_⟩
    rw [← rename_comp g h v hw, (hh.consts k v e).2, hv]
  · exact (hg.atoms d nm names e (h.f d i)).trans (hh.atoms d nm names e i)

/-! ### A renaming from a table, and the check that the model allows it -/

/-- The image of `i` in a table of images; `i` past the table. -/
def tblAt (img : List Nat) (i : Nat) : Nat := img[i]?.getD i

/-- The table of the positions of `0..n-1` in `img`. -/
def tblInv (img : List Nat) : List Nat := (List.range img.length).map img.idxOf

/-- `img` and `inv` are inverse permutations of `0..n-1`. -/
def tblGood (img inv : List Nat) : Bool :=
  inv.length == img.length &&
    (List.range img.length).all fun i =>
      decide (tblAt img i < img.length) && tblAt inv (tblAt img i) == i &&
      decide (tblAt inv i < img.length) && tblAt img (tblAt inv i) == i

theorem tblAt_ge {img : List Nat} {i : Nat} (h : img.length ≤ i) : tblAt img i = i := by
  simp [tblAt, List.getElem?_eq_none h]

theorem tblGood_spec {img inv : List Nat} (h : tblGood img inv = true) (i : Nat) :
    tblAt inv (tblAt img i) = i ∧ tblAt img (tblAt inv i) = i ∧
      (tblAt img i < img.length ↔ i < img.length) := by
  simp only [tblGood, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨hl, h⟩ := h
  by_cases hi : i < img.length
  · obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h i hi
    exact ⟨h2, h4, fun _ => hi, fun _ => h1⟩
  · have e1 := tblAt_ge (Nat.le_of_not_lt hi)
    have e2 : tblAt inv i = i := tblAt_ge (by omega)
    rw [e1, e2, e1]
    exact ⟨rfl, rfl, Iff.rfl⟩

/-- A table's permutation, the identity if the table is not a permutation of `0..n-1`. -/
def permF (img : List Nat) (i : Nat) : Nat :=
  if tblGood img (tblInv img) then tblAt img i else i

def permFi (img : List Nat) (i : Nat) : Nat :=
  if tblGood img (tblInv img) then tblAt (tblInv img) i else i

theorem permF_ge {img : List Nat} {i : Nat} (h : img.length ≤ i) : permF img i = i := by
  unfold permF
  split
  · exact tblAt_ge h
  · rfl

theorem permFi_permF (img : List Nat) (i : Nat) : permFi img (permF img i) = i := by
  unfold permFi permF
  split
  · rename_i h; exact (tblGood_spec h i).1
  · rfl

theorem permF_permFi (img : List Nat) (i : Nat) : permF img (permFi img i) = i := by
  unfold permFi permF
  split
  · rename_i h; exact (tblGood_spec h i).2.1
  · rfl

theorem permF_lt {img : List Nat} {n : Nat} (hn : img.length ≤ n) (i : Nat) :
    permF img i < n ↔ i < n := by
  unfold permF
  split
  · rename_i h
    have := (tblGood_spec h i).2.2
    by_cases hi : i < img.length
    · have := this.2 hi
      constructor <;> intro <;> omega
    · rw [tblAt_ge (Nat.le_of_not_lt hi)]
  · exact Iff.rfl

/-- The renaming of a table: for each listed type, the images of its atoms `0..n-1`. Types
not listed, atoms past a table and tables that are not permutations are not moved. -/
def Renaming.ofTable (tbl : List (TypeId × List Nat)) : Renaming where
  f t i := match tbl.lookup t with
    | some img => permF img i
    | none => i
  fi t i := match tbl.lookup t with
    | some img => permFi img i
    | none => i
  left t i := by cases tbl.lookup t <;> simp [permFi_permF]
  right t i := by cases tbl.lookup t <;> simp [permF_permFi]

/-- The number of atoms of an atoms type; `0` for another type. -/
def Ctx.atomCount (c : Ctx) (t : TypeId) : Nat :=
  match c.prog.types[t]? with
  | some ⟨_, .atoms names⟩ => names.length
  | _ => 0

/-- Every constant is well-formed and fixed by `g`: a check. The constants may hold permuted
atoms. -/
def Ctx.constsFixed (c : Ctx) (g : Renaming) : Bool :=
  c.consts.toList.all fun v =>
    canon v && compat v v && compat (v.rename g) v && cmp (v.rename g) v == .eq

theorem Ctx.constsFixed_sound {c : Ctx} {g : Renaming} (h : c.constsFixed g = true) (k : Nat)
    (v : Val) (e : c.consts[k]? = some v) : WF v ∧ v.rename g = v := by
  simp only [Ctx.constsFixed, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  have := h v (Array.mem_toList_iff.2 (Array.mem_of_getElem? e))
  exact ⟨⟨this.1.1.1, this.1.1.2⟩, eq_of_cmp_eq _ _ this.1.2 this.2⟩

/-- **The check for `Renaming.Ok`**: the table lists permuted types only, within their atoms,
and its renaming fixes every constant (`Ctx.constsFixed`). -/
def Ctx.renamingOk (c : Ctx) (tbl : List (TypeId × List Nat)) : Bool :=
  (tbl.all fun e => c.perm e.1 && decide (e.2.length ≤ c.atomCount e.1)) &&
    c.constsFixed (.ofTable tbl)

theorem mem_of_lookup {α : Type} {t : TypeId} {x : α} :
    ∀ {l : List (TypeId × α)}, l.lookup t = some x → (t, x) ∈ l
  | [], h => by cases h
  | (t', y) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      cases h
      rw [beq_iff_eq.1 e]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- A table that lists types of `P` only moves atoms of `P` only. -/
theorem Renaming.Within.of_table {P : TypeId → Bool} {tbl : List (TypeId × List Nat)}
    (h : ∀ e ∈ tbl, P e.1 = true) : (Renaming.ofTable tbl).Within P := fun t hp i => by
  show (match tbl.lookup t with | some img => permF img i | none => i) = i
  cases hl : tbl.lookup t with
  | none => rfl
  | some img =>
    have := h _ (mem_of_lookup hl)
    rw [hp] at this; cases this

theorem Renaming.Ok.of_table {c : Ctx} {tbl : List (TypeId × List Nat)}
    (h : c.renamingOk tbl = true) : (Renaming.ofTable tbl).Ok c := by
  simp only [Ctx.renamingOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨ht, hc⟩ := h
  refine ⟨.of_table fun e he => (ht e he).1, fun k v e => ?_, fun d nm names e i => ?_⟩
  · exact c.constsFixed_sound hc k v e
  · show (match tbl.lookup d with | some img => permF img i | none => i) < names.length ↔ _
    cases hl : tbl.lookup d with
    | none => exact Iff.rfl
    | some img =>
      have := (ht _ (mem_of_lookup hl)).2
      simp only [Ctx.atomCount, e] at this
      exact permF_lt this i

/-! ### Reachability by representatives -/

/-- The states the plain evaluator reaches. -/
inductive Ctx.Reach (c : Ctx) : Val → Prop
  | init {l : List Val} {s : Val} : c.initStates = .ok l → s ∈ l → Ctx.Reach c s
  | step {s t : Val} {l : List Val} : Ctx.Reach c s → c.successors s = .ok l → t ∈ l →
      Ctx.Reach c t

/-- An exploration by representatives: `Rep` holds of the states kept, `G` of the renamings
used. Every initial state, and every successor under a symmetry of a representative, is a
renaming of a representative (the renaming is the hint a checker records). -/
structure Ctx.Reps (c : Ctx) (G : Renaming → Prop) (Rep : Val → Prop) : Prop where
  ok : ∀ g, G g → g.Ok c
  comp : ∀ g h, G g → G h → G (g.comp h)
  wf : ∀ r, Rep r → WF r
  init : ∀ l, c.initStates = .ok l → ∀ s ∈ l, ∃ r g, Rep r ∧ G g ∧ s = r.rename g
  step : ∀ r, Rep r → ∃ l, c.successorsS r = .ok l ∧
    ∀ t ∈ l, ∃ r' g, Rep r' ∧ G g ∧ t = r'.rename g

/-- **Every reachable state is a renaming of a representative.** -/
theorem Ctx.Reps.reach {c : Ctx} {G : Renaming → Prop} {Rep : Val → Prop} (H : c.Reps G Rep)
    {s : Val} (hs : c.Reach s) : ∃ r g, Rep r ∧ G g ∧ s = r.rename g := by
  induction hs with
  | init hi hm => exact H.init _ hi _ hm
  | step _ hsucc hm ih =>
    obtain ⟨r, g, hr, hg, rfl⟩ := ih
    obtain ⟨lr, hlr, hstep⟩ := H.step r hr
    obtain ⟨l', h', hmem⟩ := successors_rename_mem (H.ok g hg) (H.wf r hr) hlr
    rw [h'] at hsucc
    cases hsucc
    obtain ⟨x, hx, rfl⟩ := (hmem _).1 hm
    obtain ⟨r', k, hr', hk, rfl⟩ := hstep x hx
    exact ⟨r', g.comp k, hr', H.comp g k hg hk, rename_comp g k r' (H.wf r' hr')⟩

/-- A predicate that is `true` under a symmetry on every representative is `true` in the plain
evaluator on every reachable state. -/
theorem Ctx.Reps.invariant {c : Ctx} {G : Renaming → Prop} {Rep : Val → Prop}
    (H : c.Reps G Rep) (f : FnId) (hp : ∀ r, Rep r → c.predicateS f r = .ok true)
    {s : Val} (hs : c.Reach s) : c.predicate f s = .ok true := by
  obtain ⟨r, g, hr, hg, rfl⟩ := H.reach hs
  exact predicate_rename (H.ok g hg) f (H.wf r hr) (hp r hr)

end SpockIR
