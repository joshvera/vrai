import Composed.Finite

/-!
# Finite state and finite loop variables: the readings are decidable

`Act.eval n` (`Act.lean`, `EvalFuel.lean`) only semi-decides `Halts` and `wp`: on a program
that diverges it gives up at every fuel. This file removes the fuel for a listed program whose
state type and loop variable types are finite. A loop `loop k a` then has finitely many
configurations `(a, s)`, and

* it halts from a configuration iff every body run reachable from it halts and no cycle of
  configurations is reachable (`Act.diverges_of_cycle`, `Act.evalLoop_halts`);
* each of its outcomes is reached along a path without a repeated configuration
  (`Act.Finds.simple`).

So a search of depth `|α × σ|` through that loop is exact: it gives up iff the loop diverges,
and it finds every outcome whether or not the loop diverges. `Act.evalF` is `Act.eval` with
that depth at each loop in place of the fuel. The evaluator terminates by structural
recursion (on the witness, and on the depth in `Act.evalLoop`); the pigeonhole argument is in
the proofs, not in the definition. All statements below are proved.

| | |
|---|---|
| `Act.Finitary x` | the witness: every step is a list, every loop variable type has an `Enum` |
| `Act.evalF w s` | the search, with no fuel; `none` marks a divergence |
| `Act.run_iff_evalF` | `x.Run s o ↔ some o ∈ evalF w s`, also when `x` diverges |
| `Act.halts_iff_evalF`, `Act.diverges_iff_evalF` | `x.Halts s ↔ none ∉ evalF w s` |
| `Act.evalFin`, `Act.evalFin_eq_none`, `Act.evalFin_eq_some` | `none` iff `x` diverges; else the list of exactly the outcomes |
| `Act.Finitary.decHalts`, `decDiverges`, `decWlp`, `decWpD`, `decWpA`, `decToTransition` | `Decidable` instances from a witness |

The witness. `Finitary x` is data over the program tree, like `Velvet.Listing`: a loop's
variable type is an index of `Act.loop`, differs from loop to loop, and carries no instance,
so each `loop` node of the witness holds the `Enum` of its own type. The state type is one
type for the whole program and is a class argument, `[Enum σ]`. Result and error types are
not restricted, and no `DecidableEq` is needed to search (`decToTransition` compares states).

Cost. The search is a tree search without a visited set: its size is bounded by the
branching to the power `|α × σ|` at each loop. It is a decision procedure for small models,
not a model checker.

Prior art for the graph algorithm (not used here): verse-lab/Lasso verifies SCC and nested
DFS emptiness checks for finite-reach systems in Lean 4, and CAVA does so in Isabelle/HOL.
What this file adds is the proved link from such a search to `Run` and `Halts`.
-/

namespace Composed

namespace Act

variable {σ ε α β : Type}

/-! ## Counting -/

open Classical in
/-- Pigeonhole: a list without duplicates is no longer than a list that holds its elements. -/
theorem length_le_of_nodup {τ : Type} : ∀ (l m : List τ), l.Nodup → (∀ x, x ∈ l → x ∈ m) →
    l.length ≤ m.length := by
  intro l
  induction l with
  | nil => exact fun _ _ _ => Nat.zero_le _
  | cons x l ih =>
    intro m hn hs
    have hn' := List.nodup_cons.1 hn
    have hx : x ∈ m := hs x (List.mem_cons_self ..)
    have h1 := ih (m.erase x) hn'.2 fun y hy =>
      (List.mem_erase_of_ne (fun (e : y = x) => hn'.1 (e ▸ hy))).2 (hs y (List.mem_cons_of_mem _ hy))
    have h2 := List.length_erase_of_mem hx
    have h3 : 0 < m.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem all_isSome_iff {τ : Type} {l : List (Option τ)} :
    l.all Option.isSome = true ↔ none ∉ l := by
  rw [List.all_eq_true]
  constructor
  · intro h hm
    exact Bool.false_ne_true (h none hm)
  · intro h y hy
    cases y with
    | none => exact absurd hy h
    | some _ => rfl

/-! ## The configuration graph of a loop -/

section graph
variable {k : α → Act σ ε (α ⊕ β)}

/-- One round of the loop `k`: from configuration `c` the body can go round again to `c'`. -/
def Next (k : α → Act σ ε (α ⊕ β)) (c c' : α × σ) : Prop :=
  (k c.1).Run c.2 (.ok (.inl c'.1) c'.2)

/-- One round or more. -/
inductive Plus (k : α → Act σ ε (α ⊕ β)) : α × σ → α × σ → Prop where
  | one {c c' : α × σ} (h : Next k c c') : Plus k c c'
  | head {c c' c'' : α × σ} (h : Next k c c') (hp : Plus k c' c'') : Plus k c c''

theorem Plus.tail {c c' c'' : α × σ} (h : Plus k c c') (hn : Next k c' c'') :
    Plus k c c'' := by
  induction h with
  | one h => exact .head h (.one hn)
  | head h _ ih => exact .head h (ih hn)

/-- A loop that halts from `c` halts from the next configuration. -/
theorem halts_next {c c' : α × σ} (h : (Act.loop k c.1).Halts c.2) (hn : Next k c c') :
    (Act.loop k c'.1).Halts c'.2 :=
  (halts_bind.1 (halts_loop.1 h)).2 (.inl c'.1) c'.2 hn

/-- **A cycle of configurations is a divergence**: the configurations that reach `c` are a
recurrent set (`diverges_loop`). -/
theorem diverges_of_cycle {c : α × σ} (h : Plus k c c) : (Act.loop k c.1).Diverges c.2 := by
  refine diverges_loop (R := fun a s => Plus k (a, s) c) ?_ h
  intro a s hr
  cases hr with
  | one hn => exact ⟨c.1, c.2, hn, h⟩
  | head hn hp => exact ⟨_, _, hn, hp⟩

/-- **Depth `|α × σ|` finds the end of every halting loop.** `body` is a search of the loop
body that is sound and gives up only where the body diverges, and `cs` lists every
configuration. `path` holds the configurations passed so far: they reach `c`, so a repeat is
a cycle; without repeats there are at most `cs.length` of them. -/
theorem evalLoop_halts {body : α → σ → List (Option (Out σ ε (α ⊕ β)))} (cs : List (α × σ))
    (hcs : ∀ c, c ∈ cs) (hs : ∀ a s r, some r ∈ body a s → (k a).Run s r)
    (hh : ∀ a s, (k a).Halts s → none ∉ body a s) :
    ∀ (n : Nat) (c : α × σ) (path : List (α × σ)), (Act.loop k c.1).Halts c.2 →
      path.Nodup → (∀ c', c' ∈ path → Plus k c' c) → cs.length ≤ path.length + n →
      none ∉ evalLoop body n c.1 c.2 := by
  intro n
  induction n with
  | zero =>
    intro c path hc hnd hp hlen _
    have hnot : c ∉ path := fun hm => diverges_of_cycle (hp c hm) hc
    have h1 := length_le_of_nodup (c :: path) cs (List.nodup_cons.2 ⟨hnot, hnd⟩)
      (fun x _ => hcs x)
    simp only [List.length_cons] at h1
    omega
  | succ n ih =>
    intro c path hc hnd hp hlen hmem
    have hnot : c ∉ path := fun hm => diverges_of_cycle (hp c hm) hc
    have hmem' : none ∈ (body c.1 c.2).flatMap (evalK (evalAgain (evalLoop body n))) := hmem
    rcases none_mem_flatMap_evalK.1 hmem' with h1 | ⟨r, s', hr, h1⟩
    · exact hh _ _ (halts_bind.1 (halts_loop.1 hc)).1 h1
    · cases r with
      | inl a' =>
        have hn : Next k c (a', s') := hs _ _ _ hr
        refine ih (a', s') (c :: path) (halts_next hc hn) (List.nodup_cons.2 ⟨hnot, hnd⟩)
          ?_ ?_ h1
        · intro c' hc'
          rcases List.mem_cons.1 hc' with e | e
          · subst e
            exact .one hn
          · exact (hp c' e).tail hn
        · simp only [List.length_cons]
          omega
      | inr b => exact none_not_mem_singleton_some h1

/-- `Finds k p c o`: the loop `k` from `c` ends in `o` after passing the configurations `p`,
the first of which is `c`. -/
inductive Finds (k : α → Act σ ε (α ⊕ β)) : List (α × σ) → α × σ → Out σ ε β → Prop where
  | ret {c : α × σ} {b : β} {t : σ} (h : (k c.1).Run c.2 (.ok (.inr b) t)) :
      Finds k [c] c (.ok b t)
  | err {c : α × σ} {e : ε} {t : σ} (h : (k c.1).Run c.2 (.err e t)) :
      Finds k [c] c (.err e t)
  | next {c c' : α × σ} {p : List (α × σ)} {o : Out σ ε β} (h : Next k c c')
      (hp : Finds k p c' o) : Finds k (c :: p) c o

/-- Every outcome of a loop is reached along some path of configurations. -/
theorem finds_of_run {a : α} {s : σ} {o : Out σ ε β} (h : (Act.loop k a).Run s o) :
    ∃ p, Finds k p (a, s) o := by
  have hw : (Act.loop k a).wlp (fun b t => ∃ p, Finds k p (a, s) (.ok b t))
      (fun e t => ∃ p, Finds k p (a, s) (.err e t)) s := by
    refine wlp_loop_inv
      (I := fun a' s' => ∀ o, (∃ p, Finds k p (a', s') o) → ∃ p, Finds k p (a, s) o) ?_
      (fun _ h => h)
    intro a' s' hI r hr
    cases r with
    | ok r t =>
      cases r with
      | inl a'' =>
        intro o hp
        obtain ⟨p, hp⟩ := hp
        exact hI o ⟨_, Finds.next (c := (a', s')) (c' := (a'', t)) hr hp⟩
      | inr b => exact hI _ ⟨_, Finds.ret (c := (a', s')) hr⟩
    | err e t => exact hI _ ⟨_, Finds.err (c := (a', s')) hr⟩
  have hp := hw o h
  cases o with
  | ok b t => exact hp
  | err e t => exact hp

/-- From any configuration on a path without repeats, the rest of the path. -/
theorem Finds.suffix {p : List (α × σ)} {c : α × σ} {o : Out σ ε β} (h : Finds k p c o) :
    p.Nodup → ∀ c', c' ∈ p → ∃ p', Finds k p' c' o ∧ p'.Nodup := by
  induction h with
  | ret h =>
    intro hnd c' hc'
    cases List.mem_singleton.1 hc'
    exact ⟨_, .ret h, hnd⟩
  | err h =>
    intro hnd c' hc'
    cases List.mem_singleton.1 hc'
    exact ⟨_, .err h, hnd⟩
  | next hn hp ih =>
    intro hnd c' hc'
    rcases List.mem_cons.1 hc' with e | e
    · subst e
      exact ⟨_, .next hn hp, hnd⟩
    · exact ih (List.nodup_cons.1 hnd).2 c' e

/-- **Loops in a path can be cut out**: every outcome is reached along a path without a
repeated configuration. -/
theorem Finds.simple {p : List (α × σ)} {c : α × σ} {o : Out σ ε β} (h : Finds k p c o) :
    ∃ p', Finds k p' c o ∧ p'.Nodup := by
  induction h with
  | ret h => exact ⟨_, .ret h, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩⟩
  | err h => exact ⟨_, .err h, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩⟩
  | @next c c' p o hn hp ih =>
    obtain ⟨p', hp', hnd⟩ := ih
    by_cases hm : c ∈ p'
    · exact hp'.suffix hnd c hm
    · exact ⟨_, .next hn hp', List.nodup_cons.2 ⟨hm, hnd⟩⟩

/-- A search as deep as the path is long finds the outcome; `body` finds every body run. -/
theorem evalLoop_of_finds {body : α → σ → List (Option (Out σ ε (α ⊕ β)))}
    (hc : ∀ a s r, (k a).Run s r → some r ∈ body a s) {p : List (α × σ)} {c : α × σ}
    {o : Out σ ε β} (h : Finds k p c o) :
    ∀ n, p.length ≤ n → some o ∈ evalLoop body n c.1 c.2 := by
  induction h with
  | @ret c b t h =>
    intro n hn
    cases n with
    | zero => exact absurd hn (Nat.not_succ_le_zero _)
    | succ n =>
      show some (Out.ok b t) ∈ (body c.1 c.2).flatMap (evalK (evalAgain (evalLoop body n)))
      exact mem_flatMap_evalK.2 (Or.inl ⟨.inr b, t, hc _ _ _ h, List.mem_singleton.2 rfl⟩)
  | @err c e t h =>
    intro n hn
    cases n with
    | zero => exact absurd hn (Nat.not_succ_le_zero _)
    | succ n =>
      show some (Out.err e t) ∈ (body c.1 c.2).flatMap (evalK (evalAgain (evalLoop body n)))
      exact mem_flatMap_evalK.2 (Or.inr ⟨e, t, hc _ _ _ h, rfl⟩)
  | @next c c' p o hn hp ih =>
    intro n hlen
    cases n with
    | zero => exact absurd hlen (Nat.not_succ_le_zero _)
    | succ n =>
      show some o ∈ (body c.1 c.2).flatMap (evalK (evalAgain (evalLoop body n)))
      exact mem_flatMap_evalK.2 (Or.inl ⟨.inl c'.1, c'.2, hc _ _ _ hn,
        ih n (Nat.le_of_succ_le_succ hlen)⟩)

/-- **Depth `|α × σ|` finds every outcome of a loop**, whether or not the loop halts. -/
theorem evalLoop_complete {body : α → σ → List (Option (Out σ ε (α ⊕ β)))}
    (cs : List (α × σ)) (hcs : ∀ c, c ∈ cs) (hc : ∀ a s r, (k a).Run s r → some r ∈ body a s)
    {a : α} {s : σ} {o : Out σ ε β} (h : (Act.loop k a).Run s o) :
    some o ∈ evalLoop body cs.length a s := by
  obtain ⟨p, hp⟩ := finds_of_run h
  obtain ⟨p', hp', hnd⟩ := hp.simple
  exact evalLoop_of_finds hc hp' _ (length_le_of_nodup p' cs hnd fun x _ => hcs x)

end graph

/-! ## The witness and the search -/

/-- A witness that `x` is finitary: every atomic step gives its outcomes as a list (`Listed`),
and every loop variable type is enumerated. With an enumerated state type, each loop then has
finitely many configurations. -/
inductive Finitary {σ ε : Type} : {α : Type} → Act σ ε α → Type 1 where
  | step {α : Type} {f : σ → Dom (Out σ ε α)} (h : (Act.step f).Listed) :
      Finitary (Act.step f)
  | bind {α β : Type} {x : Act σ ε α} {f : α → Act σ ε β} (hx : Finitary x)
      (hf : ∀ a, Finitary (f a)) : Finitary (Act.bind x f)
  | loop {α β : Type} [e : Enum α] {k : α → Act σ ε (α ⊕ β)} {a : α}
      (hk : ∀ a, Finitary (k a)) : Finitary (Act.loop k a)

namespace Finitary

/-- A deterministic step, hence `pure`, `get`, `set`, `modify` and `fail`. -/
def det {g : σ → Out σ ε α} : Finitary (Act.det g) := .step listed_det

/-- A choice from a list, hence `assume`. -/
def pick {xs : List α} : Finitary (Act.pick (.list xs) : Act σ ε α) := .step listed_pick

/-- A finitary program is listed. -/
theorem listed : ∀ {α : Type} {x : Act σ ε α}, Finitary x → x.Listed := by
  intro α x w
  induction w with
  | step h => exact h
  | bind hx hf ihx ihf => exact ⟨ihx, ihf⟩
  | loop hk ih => exact ih

end Finitary

/-- The outcomes of a finitary program over an enumerated state type: `eval` with, at each
loop, depth `|α × σ|` in place of the fuel. `none` marks a divergence (`halts_iff_evalF`), and
the `some`s are exactly the outcomes (`run_iff_evalF`). -/
def evalF [Enum σ] : {α : Type} → {x : Act σ ε α} → Finitary x → σ →
    List (Option (Out σ ε α))
  | _, _, .step (f := f) _, s => (f s).enum
  | _, _, .bind hx hf, s => (evalF hx s).flatMap (evalK fun a s' => evalF (hf a) s')
  | _, _, .loop (α := α) (e := _) (a := a) hk, s =>
      evalLoop (fun a s => evalF (hk a) s) (Enum.elems : List (α × σ)).length a s

section spec
variable [Enum σ]

/-- The search is sound, as `eval` is at any fuel (`eval_lists`). -/
theorem evalF_lists : ∀ {α : Type} {x : Act σ ε α} (w : Finitary x) (s : σ),
    Lists x s (evalF w s) := by
  intro α x w
  induction w with
  | step h => exact fun s => lists_step
  | bind hx hf ihx ihf => exact fun s => lists_bind (ihx s) (fun a s' => ihf a s')
  | loop hk ih => exact fun s => lists_evalLoop (fun a s => ih a s) _ _ s

/-- The search gives up only on a divergence. -/
theorem evalF_halts : ∀ {α : Type} {x : Act σ ε α} (w : Finitary x) (s : σ),
    x.Halts s → none ∉ evalF w s := by
  intro α x w
  induction w with
  | step h => exact fun s _ => eval_step_listed h 0 s
  | @bind _ _ x f hx hf ihx ihf =>
    intro s hh hmem
    have hmem' : none ∈ (evalF hx s).flatMap (evalK fun a s' => evalF (hf a) s') := hmem
    rcases none_mem_flatMap_evalK.1 hmem' with h1 | ⟨a, s', hr, h1⟩
    · exact ihx s (halts_bind.1 hh).1 h1
    · exact ihf a s' ((halts_bind.1 hh).2 a s' ((evalF_lists hx s).1 _ hr)) h1
  | @loop α _ e k a hk ih =>
    intro s hh
    exact evalLoop_halts (Enum.elems : List (α × σ)) Enum.complete
      (fun a s r hr => (evalF_lists (hk a) s).1 r hr) (fun a s h => ih a s h) _ (a, s) [] hh
      List.nodup_nil (fun _ h => nomatch h) (Nat.le_add_left _ _)

/-- The search finds every outcome, whether or not the program halts. -/
theorem evalF_complete : ∀ {α : Type} {x : Act σ ε α} (w : Finitary x) (s : σ)
    (o : Out σ ε α), x.Run s o → some o ∈ evalF w s := by
  intro α x w
  induction w with
  | step h =>
    exact fun s o hr => Dom.enum_of_mem (eval_step_listed h 0 s) (run_step.1 hr)
  | @bind _ _ x f hx hf ihx ihf =>
    intro s o hr
    show some o ∈ (evalF hx s).flatMap (evalK fun a s' => evalF (hf a) s')
    rcases run_bind.1 hr with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, ho⟩
    · exact mem_flatMap_evalK.2 (Or.inl ⟨a, s', ihx s _ h1, ihf a s' _ h2⟩)
    · exact mem_flatMap_evalK.2 (Or.inr ⟨e, s', ihx s _ h1, ho⟩)
  | @loop α _ e k a hk ih =>
    intro s o hr
    exact evalLoop_complete (Enum.elems : List (α × σ)) Enum.complete
      (fun a s r hr => ih a s r hr) hr

variable {x : Act σ ε α} (w : Finitary x) {s : σ}

/-- **The search lists exactly the outcomes**, of a program that halts or not. -/
theorem run_iff_evalF {o : Out σ ε α} : x.Run s o ↔ some o ∈ evalF w s :=
  ⟨evalF_complete w s o, (evalF_lists w s).1 o⟩

/-- **A finitary program halts iff the search never gives up.** No fuel is quantified. -/
theorem halts_iff_evalF : x.Halts s ↔ none ∉ evalF w s :=
  ⟨evalF_halts w s, fun h => ((evalF_lists w s).2 h).1⟩

/-- **A finitary program diverges iff the search gives up.** -/
theorem diverges_iff_evalF : x.Diverges s ↔ none ∈ evalF w s :=
  ⟨fun h => Classical.byContradiction fun hn => h ((halts_iff_evalF w).2 hn),
   fun h hh => (halts_iff_evalF w).1 hh h⟩

theorem wlp_iff_evalF {Q : α → σ → Prop} {E : ε → σ → Prop} :
    x.wlp Q E s ↔ ∀ o, some o ∈ evalF w s → o.post Q E :=
  ⟨fun h o ho => h o ((run_iff_evalF w).2 ho), fun h o ho => h o ((run_iff_evalF w).1 ho)⟩

theorem wpA_iff_evalF {Q : α → σ → Prop} {E : ε → σ → Prop} :
    x.wpA Q E s ↔ ∃ o, some o ∈ evalF w s ∧ o.post Q E :=
  ⟨fun ⟨o, ho, hp⟩ => ⟨o, (run_iff_evalF w).1 ho, hp⟩,
   fun ⟨o, ho, hp⟩ => ⟨o, (run_iff_evalF w).2 ho, hp⟩⟩

/-- The exact evaluator: `none` when `x` diverges from `s`, and otherwise the list of the
outcomes of `x` from `s`. -/
def evalFin (s : σ) : Option (List (Out σ ε α)) :=
  if (evalF w s).all Option.isSome then some ((evalF w s).filterMap id) else none

/-- **`evalFin` returns `none` exactly on a divergence.** -/
theorem evalFin_eq_none : evalFin w s = none ↔ x.Diverges s := by
  unfold evalFin
  by_cases h : (evalF w s).all Option.isSome = true
  · simp only [h, ↓reduceIte]
    exact ⟨fun e => (nomatch e), fun hd => absurd ((halts_iff_evalF w).2 (all_isSome_iff.1 h)) hd⟩
  · simp only [h]
    exact ⟨fun _ hh => h (all_isSome_iff.2 ((halts_iff_evalF w).1 hh)), fun _ => rfl⟩

/-- **A list returned by `evalFin` holds exactly the outcomes**, and the program halts. -/
theorem evalFin_eq_some {l : List (Out σ ε α)} (h : evalFin w s = some l) :
    x.Halts s ∧ ∀ o, o ∈ l ↔ x.Run s o := by
  unfold evalFin at h
  by_cases hs : (evalF w s).all Option.isSome = true
  · simp only [hs, ↓reduceIte] at h
    cases h
    refine ⟨(halts_iff_evalF w).2 (all_isSome_iff.1 hs), fun o => ?_⟩
    rw [run_iff_evalF w]
    simp
  · simp only [hs] at h
    cases h

/-- **`evalFin` returns a list exactly when the program halts.** -/
theorem isSome_evalFin : (evalFin w s).isSome = true ↔ x.Halts s := by
  cases h : evalFin w s with
  | none => exact ⟨fun e => (nomatch e), fun hh => absurd hh ((evalFin_eq_none w).1 h)⟩
  | some l => exact ⟨fun _ => (evalFin_eq_some w h).1, fun _ => rfl⟩

end spec

/-! ## Decidable readings

A witness is data, so these are definitions and not global instances: a program declares its
instances from its witness, as the examples do. -/

namespace Finitary

variable [Enum σ] {x : Act σ ε α} (w : Finitary x) {s : σ}

/-- **Halting of a finitary program over a finite state is decidable.** -/
def decHalts : Decidable (x.Halts s) :=
  decidable_of_iff ((evalF w s).all Option.isSome = true)
    (all_isSome_iff.trans (halts_iff_evalF w).symm)

/-- **Divergence is decidable.** -/
def decDiverges : Decidable (x.Diverges s) :=
  decidable_of_iff ((evalF w s).all Option.isSome = false) <| by
    rw [Bool.eq_false_iff]
    exact not_congr (all_isSome_iff.trans (halts_iff_evalF w).symm)

variable {Q : α → σ → Prop} {E : ε → σ → Prop} [∀ a t, Decidable (Q a t)]
  [∀ e t, Decidable (E e t)]

/-- **Partial correctness is decidable**: a check of the listed outcomes, which are all the
outcomes even when the program diverges. -/
def decWlp : Decidable (x.wlp Q E s) :=
  decidable_of_iff _ (wlp_iff_evalF w).symm

/-- **The demonic precondition is decidable** at any decidable divergence postcondition `D`;
total correctness `wp` is `D = False`. -/
def decWpD {D : Prop} [Decidable D] : Decidable (x.wpD D Q E s) :=
  haveI : Decidable (x.Halts s) := w.decHalts
  haveI : Decidable (x.wlp Q E s) := w.decWlp
  inferInstanceAs (Decidable ((D ∨ x.Halts s) ∧ x.wlp Q E s))

/-- **The angelic precondition is decidable.** -/
def decWpA : Decidable (x.wpA Q E s) :=
  decidable_of_iff _ (wpA_iff_evalF w).symm

/-- **The transition relation is decidable**, for a state type with decidable equality. -/
def decToTransition [DecidableEq σ] {s' : σ} : Decidable (x.toTransition s s') :=
  haveI : Decidable (x.wpA (fun _ t => t = s') (fun _ _ => False) s) := w.decWpA
  decidable_of_iff _ toTransition_iff_wpA.symm

end Finitary

end Act

end Composed
