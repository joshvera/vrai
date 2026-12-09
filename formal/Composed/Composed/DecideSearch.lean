import Composed.DecideGraph

/-!
# The search of a loop's configuration graph

`DecideGraph.lean` reads the outcomes and the halting of a loop off its configuration graph.
This file computes both when the configurations reachable from the start number at most a
given bound, and proves the result exact. All statements are proved.

| | |
|---|---|
| `Act.explore` | the reachable configurations, by a worklist with a visited set; one evaluation of the body for each |
| `Act.pass`, `Act.sat` | the least set closed under "all successors are in the set", in passes to a fixpoint |
| `Act.evalGraph` | the search of a loop: the exits of every reachable configuration, and `none` unless the loop halts |
| `Act.evalGraph_exact` | it is `Act.Exact`, given a search of the body that is exact at the reachable configurations, and a list of them |

The algorithm. `explore` keeps a row for each configuration seen: the configuration and the
listed results of the body there. A step drops from the front of the worklist what has been
seen, evaluates the body once at the first configuration left, and pushes its successors. The
fuel bounds the number of rows and is consumed only by a new row. `sat` is Kahn's peeling read
from the sinks: a pass adds each configuration whose successors are all in the set, and `sat`
repeats the pass until one adds nothing. The loop halts iff no row holds a `none` (the body
halts at every reachable configuration) and the start is peeled (no cycle is reachable). A
cycle is not found by depth: the configurations never peeled form a recurrent set
(`diverges_loop`).

Cost. Let `N` be the number of reachable configurations and `d` the largest number of results
the body lists. The search makes `N` evaluations of the body, `O(N² · d)` comparisons of
configurations to explore, and `O(N² · d)` for each pass. There are at most `N + 1` passes,
so the worst case is cubic; a pass goes over the rows in reverse order of discovery and then
in order of discovery, which peels a chain at once. The search
that this one replaces unfolded the loop to depth `|α × σ|` and visited every path: `2 ^ 16`
leaves for 17 configurations with two branches a round. Sets are lists here, so membership is
linear; `DecideScale.lean` has measurements.

The outcome list has one entry for each exit of each reachable configuration. Two
configurations may exit in the same outcome, so the list may repeat an outcome: it is exact as
a set, and it does not count runs.

Prior art. Verified graph search is not new. Lasso (verse-lab) verifies SCC-based and nested
DFS emptiness checks for finite-reach transition systems in Lean 4, and CAVA verifies LTL model
checking, with its graph algorithms, in Isabelle/HOL. Both use linear-time algorithms, and
this file does not. What is added here is the proof of a search against `Run` and `Halts` of
the step language.
-/

namespace Composed

namespace Act

variable {σ ε α β : Type}

/-! ## The search -/

section search
variable [DecidableEq α] [DecidableEq σ]

/-- A row of the graph: a configuration and the listed results of the body there. -/
abbrev Row (σ ε α β : Type) : Type := (α × σ) × List (Option (Out σ ε (α ⊕ β)))

/-- The worklist from its first configuration that `G` has not seen. -/
def unseen (G : List (Row σ ε α β)) : List (α × σ) → List (α × σ)
  | [] => []
  | c :: work => if c ∈ G.map Prod.fst then unseen G work else c :: work

/-- The reachable configurations, by a worklist with a visited set. `G` holds a row for each
configuration seen and `work` the configurations still to visit. A step drops from the front
of `work` what `G` has seen, evaluates the body once at the first configuration left, and adds
its row and its successors. The fuel counts new configurations only; `none` means that it ran
out. -/
def explore (body : α → σ → List (Option (Out σ ε (α ⊕ β)))) :
    Nat → List (Row σ ε α β) → List (α × σ) → Option (List (Row σ ε α β))
  | 0, G, work =>
    match unseen G work with
    | [] => some G
    | _ :: _ => none
  | n + 1, G, work =>
    match unseen G work with
    | [] => some G
    | c :: rest =>
      let l := body c.1 c.2
      explore body n ((c, l) :: G) (succs l ++ rest)

/-- One pass of the peeling: add each configuration, not yet in `g`, whose successors are all
in `g`. A configuration added early in the pass counts for the rows after it. -/
def pass (G : List (Row σ ε α β)) (g : List (α × σ)) : List (α × σ) :=
  G.foldl (fun g e => if e.1 ∉ g ∧ ∀ c, c ∈ succs e.2 → c ∈ g then e.1 :: g else g) g

/-- Passes until one adds nothing, at most `n` of them: the least set of configurations closed
under "all successors are in the set". -/
def sat (G : List (Row σ ε α β)) : Nat → List (α × σ) → List (α × σ)
  | 0, g => g
  | n + 1, g => (fun g' => if g'.length ≤ g.length then g else sat G n g') (pass G g)

/-- The search through a loop whose reachable configurations number at most `n`: explore,
collect the exits of every row, and give up (`none`) unless every body evaluation finished and
the start is peeled. The peeling passes over the rows in reverse order of discovery and then
in order of discovery. If the bound `n` is too small, the search gives up and lists nothing. -/
def evalGraph (body : α → σ → List (Option (Out σ ε (α ⊕ β)))) (n : Nat) (a : α) (s : σ) :
    List (Option (Out σ ε β)) :=
  match explore body n [] [(a, s)] with
  | none => [none]
  | some G =>
    if G.all (fun e => e.2.all Option.isSome) && decide ((a, s) ∈ sat (G ++ G.reverse) G.length []) then
      G.flatMap fun e => exits e.2
    else none :: G.flatMap fun e => exits e.2

/-! ### The exploration -/

variable {k : α → Act σ ε (α ⊕ β)} {body : α → σ → List (Option (Out σ ε (α ⊕ β)))}

theorem explore_nil {n : Nat} {G : List (Row σ ε α β)} {work : List (α × σ)}
    (h : unseen G work = []) :
    explore body n G work = some G := by
  cases n <;> simp only [explore, h]

theorem explore_zero_cons {G : List (Row σ ε α β)} {work rest : List (α × σ)} {c : α × σ}
    (h : unseen G work = c :: rest) :
    explore body 0 G work = none := by
  simp only [explore, h]

theorem explore_succ_cons {n : Nat} {G : List (Row σ ε α β)} {work rest : List (α × σ)}
    {c : α × σ} (h : unseen G work = c :: rest) :
    explore body (n + 1) G work =
      explore body n ((c, body c.1 c.2) :: G) (succs (body c.1 c.2) ++ rest) := by
  simp only [explore, h]

/-- The invariant of `explore` from the start `c0`: the rows are body results at reachable
configurations, without a repeated configuration; the start and every successor of a row are
seen or still to visit. -/
structure Inv (k : α → Act σ ε (α ⊕ β)) (body : α → σ → List (Option (Out σ ε (α ⊕ β))))
    (c0 : α × σ) (G : List (Row σ ε α β)) (work : List (α × σ)) : Prop where
  row : ∀ e, e ∈ G → e.2 = body e.1.1 e.1.2
  reach : ∀ c, c ∈ G.map Prod.fst → Reach k c0 c
  todo : ∀ c, c ∈ work → Reach k c0 c
  closed : ∀ e, e ∈ G → ∀ c', c' ∈ succs e.2 → c' ∈ G.map Prod.fst ∨ c' ∈ work
  nodup : (G.map Prod.fst).Nodup
  start : c0 ∈ G.map Prod.fst ∨ c0 ∈ work

theorem unseen_nil {G : List (Row σ ε α β)} : ∀ {work : List (α × σ)}, unseen G work = [] →
    ∀ x, x ∈ work → x ∈ G.map Prod.fst := by
  intro work
  induction work with
  | nil => exact fun _ _ hx => nomatch hx
  | cons c work ih =>
    intro hf x hx
    by_cases hc : c ∈ G.map Prod.fst
    · simp only [unseen, hc, ↓reduceIte] at hf
      rcases List.mem_cons.1 hx with e | e
      · exact e ▸ hc
      · exact ih hf x e
    · simp only [unseen, hc, ↓reduceIte] at hf
      cases hf

/-- The first unseen configuration is new, and nothing else is lost from the worklist. -/
theorem unseen_cons {G : List (Row σ ε α β)} {c : α × σ} {rest : List (α × σ)} :
    ∀ {work : List (α × σ)}, unseen G work = c :: rest →
      (c ∈ work ∧ c ∉ G.map Prod.fst) ∧ (∀ x, x ∈ rest → x ∈ work) ∧
        ∀ x, x ∈ work → x ∈ G.map Prod.fst ∨ x ∈ c :: rest := by
  intro work
  induction work with
  | nil => exact fun hf => nomatch hf
  | cons c' work ih =>
    intro hf
    by_cases hc : c' ∈ G.map Prod.fst
    · simp only [unseen, hc, ↓reduceIte] at hf
      obtain ⟨h1, h2, h3⟩ := ih hf
      refine ⟨⟨List.mem_cons_of_mem _ h1.1, h1.2⟩, fun x hx => List.mem_cons_of_mem _ (h2 x hx),
        fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with e | e
      · exact Or.inl (e ▸ hc)
      · exact h3 x e
    · simp only [unseen, hc, ↓reduceIte] at hf
      cases hf
      exact ⟨⟨List.mem_cons_self .., hc⟩, fun x hx => List.mem_cons_of_mem _ hx,
        fun x hx => Or.inr hx⟩

theorem Inv.done {c0 : α × σ} {G : List (Row σ ε α β)} {work : List (α × σ)}
    (h : Inv k body c0 G work) (hf : unseen G work = []) :
    Inv k body c0 G [] := by
  have hw := unseen_nil hf
  exact ⟨h.row, h.reach, fun _ hc => (nomatch hc),
    fun e he c' hc' => Or.inl ((h.closed e he c' hc').elim id (hw c')), h.nodup,
    Or.inl (h.start.elim id (hw c0))⟩

theorem Inv.step {c0 c : α × σ} (hb : ∀ c, Reach k c0 c → Exact (k c.1) c.2 (body c.1 c.2))
    {G : List (Row σ ε α β)} {work rest : List (α × σ)} (h : Inv k body c0 G work)
    (hf : unseen G work = c :: rest) :
    Inv k body c0 ((c, body c.1 c.2) :: G) (succs (body c.1 c.2) ++ rest) := by
  obtain ⟨hc, hrest, hall⟩ := unseen_cons hf
  have hw : ∀ x, x ∈ work → x ∈ c :: G.map Prod.fst ∨ x ∈ succs (body c.1 c.2) ++ rest := by
    intro x hx
    rcases hall x hx with hk | hk
    · exact Or.inl (List.mem_cons_of_mem _ hk)
    · rcases List.mem_cons.1 hk with e | e
      · exact Or.inl (e ▸ List.mem_cons_self ..)
      · exact Or.inr (List.mem_append_right _ e)
  have hG : ∀ x, x ∈ G.map Prod.fst → x ∈ c :: G.map Prod.fst ∨
      x ∈ succs (body c.1 c.2) ++ rest := fun x hx => Or.inl (List.mem_cons_of_mem _ hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.1 he with e' | e'
    · subst e'
      rfl
    · exact h.row e e'
  · intro x hx
    rcases List.mem_cons.1 hx with e | e
    · exact e ▸ h.todo c hc.1
    · exact h.reach x e
  · intro x hx
    rcases List.mem_append.1 hx with e | e
    · exact (h.todo c hc.1).tail ((mem_succs_body (hb c (h.todo c hc.1))).1 e)
    · exact h.todo x (hrest x e)
  · intro e he c' hc'
    rcases List.mem_cons.1 he with e' | e'
    · subst e'
      exact Or.inr (List.mem_append_left _ hc')
    · exact (h.closed e e' c' hc').elim (hG c') (hw c')
  · exact List.nodup_cons.2 ⟨hc.2, h.nodup⟩
  · exact h.start.elim (hG c0) (hw c0)

/-- What `explore` returns satisfies the invariant with nothing left to visit. -/
theorem explore_inv {c0 : α × σ} (hb : ∀ c, Reach k c0 c → Exact (k c.1) c.2 (body c.1 c.2)) :
    ∀ (n : Nat) (G : List (Row σ ε α β)) (work : List (α × σ)), Inv k body c0 G work →
      ∀ G', explore body n G work = some G' → Inv k body c0 G' [] := by
  intro n
  induction n with
  | zero =>
    intro G work h G' he
    cases hf : unseen G work with
    | nil =>
      rw [explore_nil hf] at he
      cases he
      exact h.done hf
    | cons c rest =>
      rw [explore_zero_cons hf] at he
      cases he
  | succ n ih =>
    intro G work h G' he
    cases hf : unseen G work with
    | nil =>
      rw [explore_nil hf] at he
      cases he
      exact h.done hf
    | cons c rest =>
      rw [explore_succ_cons hf] at he
      exact ih _ _ (h.step hb hf) G' he

/-- **The fuel suffices** when it bounds a list of the reachable configurations: each step
adds a new reachable configuration. -/
theorem explore_ne_none {c0 : α × σ} (hb : ∀ c, Reach k c0 c → Exact (k c.1) c.2 (body c.1 c.2))
    (cs : List (α × σ)) (hcs : ∀ c, Reach k c0 c → c ∈ cs) :
    ∀ (n : Nat) (G : List (Row σ ε α β)) (work : List (α × σ)), Inv k body c0 G work →
      cs.length ≤ G.length + n → explore body n G work ≠ none := by
  intro n
  induction n with
  | zero =>
    intro G work h hlen he
    cases hf : unseen G work with
    | nil =>
      rw [explore_nil hf] at he
      cases he
    | cons c rest =>
      have hc := (unseen_cons hf).1
      have h1 := length_le_of_nodup (c :: G.map Prod.fst) cs
        (List.nodup_cons.2 ⟨hc.2, h.nodup⟩) (by
          intro x hx
          rcases List.mem_cons.1 hx with e | e
          · exact e ▸ hcs c (h.todo c hc.1)
          · exact hcs x (h.reach x e))
      simp only [List.length_cons, List.length_map] at h1
      omega
  | succ n ih =>
    intro G work h hlen he
    cases hf : unseen G work with
    | nil =>
      rw [explore_nil hf] at he
      cases he
    | cons c rest =>
      rw [explore_succ_cons hf] at he
      refine ih _ _ (h.step hb hf) ?_ he
      simp only [List.length_cons]
      omega

/-! ### The peeling -/

/-- A property of the peeled set that each addition keeps is kept by a pass. -/
theorem pass_inv (I : List (α × σ) → Prop) : ∀ (G : List (Row σ ε α β)) (g : List (α × σ)),
    (∀ g e, e ∈ G → I g → e.1 ∉ g → (∀ c, c ∈ succs e.2 → c ∈ g) → I (e.1 :: g)) → I g →
    I (pass G g) := by
  intro G
  induction G with
  | nil => exact fun _ _ h => h
  | cons e G ih =>
    intro g hI hg
    show I (pass G (if e.1 ∉ g ∧ ∀ c, c ∈ succs e.2 → c ∈ g then e.1 :: g else g))
    refine ih _ (fun g e he => hI g e (List.mem_cons_of_mem _ he)) ?_
    split
    · rename_i hc
      exact hI g e (List.mem_cons_self ..) hg hc.1 hc.2
    · exact hg

/-- A pass only adds. -/
theorem pass_grow (G : List (Row σ ε α β)) (g : List (α × σ)) : ∃ l, pass G g = l ++ g :=
  pass_inv (fun g' => ∃ l, g' = l ++ g) G g
    (fun _ e _ h _ _ => h.elim fun l hl => ⟨e.1 :: l, by rw [hl]; rfl⟩) ⟨[], rfl⟩

/-- A pass adds every configuration whose successors are all in the set. -/
theorem pass_complete : ∀ (G : List (Row σ ε α β)) (g : List (α × σ)) (e : Row σ ε α β),
    e ∈ G → (∀ c, c ∈ succs e.2 → c ∈ g) → e.1 ∈ pass G g := by
  intro G
  induction G with
  | nil => exact fun _ _ he => nomatch he
  | cons e0 G ih =>
    intro g e he hs
    show e.1 ∈ pass G (if e0.1 ∉ g ∧ ∀ c, c ∈ succs e0.2 → c ∈ g then e0.1 :: g else g)
    have hsub : ∀ x, x ∈ g →
        x ∈ (if e0.1 ∉ g ∧ ∀ c, c ∈ succs e0.2 → c ∈ g then e0.1 :: g else g) := by
      intro x hx
      split
      · exact List.mem_cons_of_mem _ hx
      · exact hx
    rcases List.mem_cons.1 he with e' | e'
    · subst e'
      obtain ⟨l, hl⟩ := pass_grow G (if e.1 ∉ g ∧ ∀ c, c ∈ succs e.2 → c ∈ g then e.1 :: g else g)
      rw [hl]
      refine List.mem_append_right _ ?_
      by_cases hm : e.1 ∈ g
      · exact hsub _ hm
      · split
        · exact List.mem_cons_self ..
        · rename_i hc
          exact absurd ⟨hm, hs⟩ hc
    · exact ih _ e e' fun c hc => hsub c (hs c hc)

theorem sat_inv (I : List (α × σ) → Prop) (G : List (Row σ ε α β))
    (hI : ∀ g e, e ∈ G → I g → e.1 ∉ g → (∀ c, c ∈ succs e.2 → c ∈ g) → I (e.1 :: g)) :
    ∀ (n : Nat) (g : List (α × σ)), I g → I (sat G n g) := by
  intro n
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro g hg
    show I (if (pass G g).length ≤ g.length then g else sat G n (pass G g))
    split
    · exact hg
    · exact ih _ (pass_inv I G g hI hg)

/-- `sat` stops at a set that a pass does not change, or it has added `n` configurations. -/
theorem sat_fix (G : List (Row σ ε α β)) : ∀ (n : Nat) (g : List (α × σ)),
    pass G (sat G n g) = sat G n g ∨ g.length + n ≤ (sat G n g).length := by
  intro n
  induction n with
  | zero => exact fun g => Or.inr (Nat.le_refl _)
  | succ n ih =>
    intro g
    show pass G (if (pass G g).length ≤ g.length then g else sat G n (pass G g)) =
        (if (pass G g).length ≤ g.length then g else sat G n (pass G g)) ∨
      g.length + (n + 1) ≤
        (if (pass G g).length ≤ g.length then g else sat G n (pass G g)).length
    split
    · rename_i hle
      obtain ⟨l, hl⟩ := pass_grow G g
      rw [hl, List.length_append] at hle
      have h0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [h0] at hl
      exact Or.inl hl
    · rename_i hlt
      rcases ih (pass G g) with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)

/-! ### The search is exact -/

/-- Reading the halting check off a finished exploration `G`. The peeling may pass over the
rows in any order and any number of times: `R` is a list with the rows of `G`. -/
theorem halts_iff_sat {c0 : α × σ} (hb : ∀ c, Reach k c0 c → Exact (k c.1) c.2 (body c.1 c.2))
    {G R : List (Row σ ε α β)} (h : Inv k body c0 G []) (hR : ∀ e, e ∈ R ↔ e ∈ G) :
    (G.all (fun e => e.2.all Option.isSome) && decide (c0 ∈ sat R G.length [])) = true ↔
      (Act.loop k c0.1).Halts c0.2 := by
  have hclosed : ∀ e, e ∈ G → ∀ c', c' ∈ succs e.2 → c' ∈ G.map Prod.fst := fun e he c' hc' =>
    (h.closed e he c' hc').elim id fun hn => nomatch hn
  have hstart : c0 ∈ G.map Prod.fst := h.start.elim id fun hn => nomatch hn
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  constructor
  · intro hc
    obtain ⟨hall, hin⟩ := hc
    refine sat_inv (fun g => ∀ c, c ∈ g → (Act.loop k c.1).Halts c.2) R ?_ G.length []
      (fun _ hc => nomatch hc) c0 hin
    intro g e he hg _ hs c hc
    have he := (hR e).1 he
    have hbe := hb e.1 (h.reach e.1 (List.mem_map.2 ⟨e, he, rfl⟩))
    rcases List.mem_cons.1 hc with e' | e'
    · subst e'
      have hrow := h.row e he
      refine halts_of_next (hbe.halts.1 ?_) fun c' hn => hg c' (hs c' ?_)
      · rw [← hrow]
        exact all_isSome_iff.1 (hall e he)
      · rw [hrow]
        exact (mem_succs_body hbe).2 hn
    · exact hg c e'
  · intro hh
    refine ⟨fun e he => all_isSome_iff.2 ?_, ?_⟩
    · rw [h.row e he]
      exact (hb e.1 (h.reach e.1 (List.mem_map.2 ⟨e, he, rfl⟩))).halts.2
        (halts_body (halts_reach hh (h.reach e.1 (List.mem_map.2 ⟨e, he, rfl⟩))))
    · apply Classical.byContradiction
      intro hnot
      rcases sat_fix R G.length [] with hfix | hcount
      · refine diverges_loop (k := k)
          (R := fun a s => (a, s) ∈ G.map Prod.fst ∧ (a, s) ∉ sat R G.length []) ?_
          (a := c0.1) (s := c0.2) ⟨hstart, hnot⟩ hh
        intro a s hr
        obtain ⟨e, he, hea⟩ := List.mem_map.1 hr.1
        apply Classical.byContradiction
        intro hno
        refine hr.2 ?_
        rw [← hfix, ← hea]
        refine pass_complete R _ e ((hR e).2 he) fun c' hc' => Classical.byContradiction fun hn => ?_
        refine hno ⟨c'.1, c'.2, ?_, hclosed e he c' hc', hn⟩
        have hn' : Next k e.1 c' :=
          (mem_succs_body (hb e.1 (h.reach e.1 (List.mem_map.2 ⟨e, he, rfl⟩)))).1 (h.row e he ▸ hc')
        rw [hea] at hn'
        exact hn'
      · have hnd : (sat R G.length []).Nodup :=
          sat_inv List.Nodup R (fun g e _ hg hn _ => List.nodup_cons.2 ⟨hn, hg⟩) _ _
            List.nodup_nil
        have hsub : ∀ c, c ∈ sat R G.length [] → c ∈ G.map Prod.fst :=
          sat_inv (fun g => ∀ c, c ∈ g → c ∈ G.map Prod.fst) R (by
            intro g e he hg _ _ c hc
            rcases List.mem_cons.1 hc with e' | e'
            · exact e' ▸ List.mem_map.2 ⟨e, (hR e).1 he, rfl⟩
            · exact hg c e') _ _ (fun _ hc => nomatch hc)
        have h1 := length_le_of_nodup (c0 :: sat R G.length []) (G.map Prod.fst)
          (List.nodup_cons.2 ⟨hnot, hnd⟩) (by
            intro x hx
            rcases List.mem_cons.1 hx with e | e
            · exact e ▸ hstart
            · exact hsub x e)
        simp only [List.length_cons, List.length_map, List.length_nil] at h1 hcount
        omega

omit [DecidableEq α] [DecidableEq σ] in
/-- The rows of a finished exploration are the reachable configurations. -/
theorem mem_of_reach {c0 c : α × σ} (hb : ∀ c, Reach k c0 c → Exact (k c.1) c.2 (body c.1 c.2))
    {G : List (Row σ ε α β)} (h : Inv k body c0 G []) (hr : Reach k c0 c) :
    (c, body c.1 c.2) ∈ G := by
  have hkey : ∀ x, x ∈ G.map Prod.fst → (x, body x.1 x.2) ∈ G := by
    intro x hx
    obtain ⟨e, he, hex⟩ := List.mem_map.1 hx
    have hrow := h.row e he
    subst hex
    rw [← hrow]
    exact he
  induction hr with
  | refl => exact hkey _ (h.start.elim id fun hn => nomatch hn)
  | tail hr' hn ih =>
    exact hkey _ ((h.closed _ ih _ ((mem_succs_body (hb _ hr')).2 hn)).elim id fun hn => nomatch hn)

/-- **The search of a loop is exact**, given a search of its body that is exact at the
configurations reachable from the start (nothing is asked of the body elsewhere) and a list `cs` of
the configurations reachable from the start: it lists exactly the outcomes of the loop, and it
gives up iff the loop diverges. -/
theorem evalGraph_exact {a : α} {s : σ}
    (hb : ∀ c, Reach k (a, s) c → Exact (k c.1) c.2 (body c.1 c.2))
    (cs : List (α × σ)) (hcs : ∀ c, Reach k (a, s) c → c ∈ cs) :
    Exact (Act.loop k a) s (evalGraph body cs.length a s) := by
  have h0 : Inv k body (a, s) [] [(a, s)] :=
    ⟨fun _ he => (nomatch he), fun _ hc => (nomatch hc),
      fun c hc => List.mem_singleton.1 hc ▸ Reach.refl, fun _ he => (nomatch he), List.nodup_nil,
      Or.inr (List.mem_singleton.2 rfl)⟩
  unfold evalGraph
  cases he : explore body cs.length [] [(a, s)] with
  | none => exact absurd he (explore_ne_none hb cs hcs _ _ _ h0 (Nat.le_add_left _ _))
  | some G =>
    have hI := explore_inv hb _ _ _ h0 G he
    have hsat := halts_iff_sat (R := G ++ G.reverse) hb hI fun e => by
      rw [List.mem_append, List.mem_reverse, or_self]
    have hout : ∀ o : Out σ ε β, some o ∈ G.flatMap (fun e => exits e.2) ↔
        (Act.loop k a).Run s o := by
      intro o
      rw [run_loop_iff_reach, List.mem_flatMap]
      constructor
      · intro h
        obtain ⟨e, he, ho⟩ := h
        rw [hI.row e he] at ho
        exact ⟨e.1, hI.reach e.1 (List.mem_map.2 ⟨e, he, rfl⟩),
          (mem_exits_body (hb e.1 (hI.reach e.1 (List.mem_map.2 ⟨e, he, rfl⟩)))).1 ho⟩
      · intro h
        obtain ⟨c, hr, hx⟩ := h
        exact ⟨_, mem_of_reach hb hI hr, (mem_exits_body (hb c hr)).2 hx⟩
    have hnone : (none : Option (Out σ ε β)) ∉ G.flatMap (fun e => exits e.2) := by
      intro h
      obtain ⟨e, _, hn⟩ := List.mem_flatMap.1 h
      exact none_not_mem_exits hn
    show Exact (Act.loop k a) s
      (if G.all (fun e => e.2.all Option.isSome) && decide ((a, s) ∈ sat (G ++ G.reverse) G.length []) then
        G.flatMap fun e => exits e.2 else none :: G.flatMap fun e => exits e.2)
    split
    · rename_i hc
      exact ⟨hout _, ⟨fun _ => hsat.1 hc, fun _ => hnone⟩⟩
    · rename_i hc
      refine ⟨?_, ⟨fun hn => absurd (List.mem_cons_self ..) hn, fun hh => absurd (hsat.2 hh) hc⟩⟩
      intro o
      rw [← hout o]
      exact ⟨fun h => (List.mem_cons.1 h).elim (fun e => nomatch e) id,
        fun h => List.mem_cons_of_mem _ h⟩

end search

end Act

end Composed
