import Composed.Act

/-!
# Fuel and the evaluator on listed programs

`Act.eval n` is a bounded search: `none` in its result marks a branch where it gave up (out
of fuel in a loop, or a choice over a predicate). `Act.lean` proves it sound, monotone in
fuel, and complete for outcomes of `Listed` programs. This file adds what fuel does to the
`none`s. All statements are proved.

| | |
|---|---|
| `Act.eval_stable` | a search that never gave up returns the same list with more fuel |
| `Act.eval_halts`, `Act.halts_iff_eval` | a listed program halts iff the search with some fuel never gives up |
| `Act.run_iff_exists_eval` | the outcomes of a listed program are those found with some fuel |
| `Act.wp_iff_exists_eval` | total correctness of a listed program: semi-decided, `∃` fuel |
| `Act.wlp_iff_forall_eval`, `Act.diverges_iff_eval` | partial correctness and divergence: `∀` fuel |
| `Act.wpA_iff_eval`, `Act.toTransition_iff_eval` | the angelic readings: `∃` fuel |
| `Act.eval_noLoop` | a listed program without loops: the search never gives up, at any fuel |

None of these is a decision procedure for programs with loops: each quantifies over fuel.
At a fixed fuel where the search did not give up, `Act.wpD_iff_eval` is a check of a list.
-/

namespace Composed

namespace Act

variable {σ ε α β : Type}

/-! ## The search stabilises -/

/-- A list of one outcome holds no `none`. -/
theorem none_not_mem_singleton_some {τ : Type} {o : τ} : none ∉ [some o] := by
  intro h
  cases List.mem_singleton.1 h

theorem none_not_mem_enum_list {τ : Type} {xs : List τ} : none ∉ (Dom.list xs).enum := by
  intro h
  have h1 : none ∈ xs.map some := h
  obtain ⟨_, _, he⟩ := List.mem_map.1 h1
  cases he

/-- The search never gives up at a listed step, with any fuel. -/
theorem eval_step_listed {f : σ → Dom (Out σ ε α)} (h : (Act.step f).Listed) (n : Nat)
    (s : σ) : none ∉ eval n (Act.step f) s := by
  have h' : ∀ s, ∃ xs, f s = Dom.list xs := h
  obtain ⟨xs, hxs⟩ := h' s
  show none ∉ (f s).enum
  rw [hxs]
  exact none_not_mem_enum_list

/-- A continued search gives up where the first search did, or after one of its results. -/
theorem none_mem_flatMap_evalK {l : List (Option (Out σ ε α))}
    {k : α → σ → List (Option (Out σ ε β))} :
    none ∈ l.flatMap (evalK k) ↔
      none ∈ l ∨ ∃ a s', some (.ok a s') ∈ l ∧ none ∈ k a s' := by
  constructor
  · intro h
    obtain ⟨y, hy, hny⟩ := List.mem_flatMap.1 h
    cases y with
    | none => exact Or.inl hy
    | some o1 =>
      cases o1 with
      | ok a s' => exact Or.inr ⟨a, s', hy, hny⟩
      | err e s' => exact absurd hny none_not_mem_singleton_some
  · intro h
    rcases h with hy | ⟨a, s', hy, hk⟩
    · have h0 : (none : Option (Out σ ε β)) ∈ [(none : Option (Out σ ε β))] :=
        List.mem_singleton.2 rfl
      exact List.mem_flatMap.2 ⟨none, hy, h0⟩
    · exact List.mem_flatMap.2 ⟨some (.ok a s'), hy, hk⟩

theorem flatMap_evalK_congr {k k' : α → σ → List (Option (Out σ ε β))} :
    ∀ {l : List (Option (Out σ ε α))},
      (∀ a s', some (.ok a s') ∈ l → k' a s' = k a s') →
      l.flatMap (evalK k') = l.flatMap (evalK k) := by
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons y l ih =>
    intro h
    rw [List.flatMap_cons, List.flatMap_cons,
      ih (fun a s' hm => h a s' (List.mem_cons_of_mem _ hm))]
    have hy : evalK k' y = evalK k y := by
      cases y with
      | none => rfl
      | some o =>
        cases o with
        | ok a s' => exact h a s' (List.mem_cons_self ..)
        | err e s' => rfl
    rw [hy]

theorem evalLoop_stable {body body' : α → σ → List (Option (Out σ ε (α ⊕ β)))}
    (hb : ∀ a s, none ∉ body a s → body' a s = body a s) :
    ∀ (n m : Nat), n ≤ m → ∀ (a : α) (s : σ),
      none ∉ evalLoop body n a s → evalLoop body' m a s = evalLoop body n a s := by
  intro n
  induction n with
  | zero =>
    intro m _ a s h
    exact False.elim (h (List.mem_singleton.2 rfl))
  | succ n ih =>
    intro m hm a s h
    cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero n)
    | succ m =>
      have h1 : none ∉ (body a s).flatMap (evalK (evalAgain (evalLoop body n))) := h
      show (body' a s).flatMap (evalK (evalAgain (evalLoop body' m))) =
        (body a s).flatMap (evalK (evalAgain (evalLoop body n)))
      rw [hb a s (fun hn => h1 (none_mem_flatMap_evalK.2 (Or.inl hn)))]
      refine flatMap_evalK_congr ?_
      intro r s' hr
      cases r with
      | inl a' =>
        exact ih m (Nat.le_of_succ_le_succ hm) a' s'
          (fun hn => h1 (none_mem_flatMap_evalK.2 (Or.inr ⟨_, s', hr, hn⟩)))
      | inr b => rfl

/-- **The search stabilises.** Once a search never gave up, more fuel returns the same list. -/
theorem eval_stable {n m : Nat} (hnm : n ≤ m) :
    ∀ {α : Type} (x : Act σ ε α) (s : σ), none ∉ eval n x s → eval m x s = eval n x s := by
  intro α x
  induction x with
  | step f =>
    intro s _
    rfl
  | bind x f ihx ihf =>
    intro s h
    have h1 : none ∉ (eval n x s).flatMap (evalK fun a s' => eval n (f a) s') := h
    show (eval m x s).flatMap (evalK fun a s' => eval m (f a) s') =
      (eval n x s).flatMap (evalK fun a s' => eval n (f a) s')
    rw [ihx s (fun hn => h1 (none_mem_flatMap_evalK.2 (Or.inl hn)))]
    refine flatMap_evalK_congr ?_
    intro a s' hr
    exact ihf a s' (fun hn => h1 (none_mem_flatMap_evalK.2 (Or.inr ⟨a, s', hr, hn⟩)))
  | loop k a ih =>
    intro s h
    exact evalLoop_stable (fun a s hn => ih a s hn) n m hnm a s h

/-! ## Listed programs: halting is found with some fuel -/

private theorem exists_fuel {ι : Type} (P : Nat → ι → Prop)
    (hmono : ∀ n m y, n ≤ m → P n y → P m y) :
    ∀ l : List ι, (∀ y, y ∈ l → ∃ n, P n y) → ∃ n, ∀ y, y ∈ l → P n y := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨0, fun _ hy => nomatch hy⟩
  | cons z l ih =>
    intro h
    obtain ⟨n1, h1⟩ := h z (List.mem_cons_self ..)
    obtain ⟨n2, h2⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨max n1 n2, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with hyz | hyl
    · subst hyz
      exact hmono n1 _ _ (Nat.le_max_left n1 n2) h1
    · exact hmono n2 _ _ (Nat.le_max_right n1 n2) (h2 y hyl)

/-- **Termination is found.** If a listed program halts, the search with some fuel never
gives up. A listed program branches finitely, so one fuel serves all branches. -/
theorem eval_halts : ∀ {α : Type} {x : Act σ ε α} {s : σ},
    x.Halts s → x.Listed → ∃ n, none ∉ eval n x s := by
  intro α x s h
  induction h with
  | @step _ f s =>
    intro hfin
    exact ⟨0, eval_step_listed hfin 0 s⟩
  | @bind _ _ x f s hx hf ihx ihf =>
    intro hfin
    have hfin' : x.Listed ∧ ∀ a, (f a).Listed := hfin
    obtain ⟨n1, h1⟩ := ihx hfin'.1
    have hmono : ∀ n m (y : Option (Out σ ε _)), n ≤ m →
        none ∉ evalK (fun a s' => eval n (f a) s') y →
        none ∉ evalK (fun a s' => eval m (f a) s') y := by
      intro n m y hnm hy
      cases y with
      | none => exact hy
      | some o =>
        cases o with
        | err e s' => exact hy
        | ok a s' =>
          have hy' : none ∉ eval n (f a) s' := hy
          show none ∉ eval m (f a) s'
          rw [eval_stable hnm (f a) s' hy']
          exact hy'
    obtain ⟨n2, h2⟩ := exists_fuel
      (fun n y => none ∉ evalK (fun a s' => eval n (f a) s') y) hmono (eval n1 x s) (by
        intro y hy
        cases y with
        | none => exact absurd hy h1
        | some o =>
          cases o with
          | err e s' => exact ⟨0, none_not_mem_singleton_some⟩
          | ok a s' => exact ihf a s' (eval_sound hy) (hfin'.2 a))
    refine ⟨max n1 n2, ?_⟩
    show none ∉ (eval (max n1 n2) x s).flatMap (evalK fun a s' => eval (max n1 n2) (f a) s')
    rw [eval_stable (Nat.le_max_left n1 n2) x s h1]
    intro hmem
    obtain ⟨y, hy, hny⟩ := List.mem_flatMap.1 hmem
    exact hmono n2 _ y (Nat.le_max_right n1 n2) (h2 y hy) hny
  | @loop _ _ k a s h ih =>
    intro hfin
    have hfin' : ∀ a, (k a).Listed := hfin
    have hb : (Act.bind (k a) (again k)).Listed := by
      have hr : ∀ r, (again k r).Listed := by
        intro r
        cases r with
        | inl a' => exact hfin
        | inr b => exact fun s => ⟨[Out.ok b s], rfl⟩
      exact ⟨hfin' a, hr⟩
    obtain ⟨n, hn⟩ := ih hb
    have hfun : (fun r s' => eval n (again k r) s') =
        evalAgain (evalLoop (fun a s => eval n (k a) s) n) := by
      funext r s'
      cases r with
      | inl a' => rfl
      | inr b => rfl
    have hn' : none ∉ evalLoop (fun a s => eval n (k a) s) (n + 1) a s := by
      show none ∉ (eval n (k a) s).flatMap
        (evalK (evalAgain (evalLoop (fun a s => eval n (k a) s) n)))
      rw [← hfun]
      exact hn
    refine ⟨n + 1, ?_⟩
    show none ∉ evalLoop (fun a s => eval (n + 1) (k a) s) (n + 1) a s
    rw [evalLoop_stable (fun a s h => eval_stable (Nat.le_succ n) (k a) s h) (n + 1) (n + 1)
      (Nat.le_refl _) a s hn']
    exact hn'

section listed
variable {x : Act σ ε α} {Q : α → σ → Prop} {E : ε → σ → Prop} {s : σ}

/-- **A listed program halts iff the search with some fuel never gives up.** The search then
lists exactly its outcomes (`eval_exact`), and so does every search with more fuel
(`eval_stable`). -/
theorem halts_iff_eval (hx : x.Listed) : x.Halts s ↔ ∃ n, none ∉ eval n x s :=
  ⟨fun h => eval_halts h hx, fun ⟨_, h⟩ => halts_of_eval h⟩

/-- A listed program diverges iff the search gives up with every fuel. This is not a
decision procedure: it quantifies over all fuel. -/
theorem diverges_iff_eval (hx : x.Listed) : x.Diverges s ↔ ∀ n, none ∈ eval n x s := by
  constructor
  · intro h n
    exact Classical.byContradiction fun hn => h (halts_of_eval hn)
  · intro h hh
    obtain ⟨n, hn⟩ := eval_halts hh hx
    exact hn (h n)

/-- **The outcomes of a listed program are those the search finds with some fuel.** -/
theorem run_iff_exists_eval (hx : x.Listed) {o : Out σ ε α} :
    x.Run s o ↔ ∃ n, some o ∈ eval n x s :=
  ⟨fun h => eval_complete h hx, fun ⟨_, h⟩ => eval_sound h⟩

/-- After a search that never gave up, the demonic precondition is a check of the listed
outcomes, at any divergence postcondition; `wp_iff_eval` is the case `D = False`. -/
theorem wpD_iff_eval {n : Nat} (h : none ∉ eval n x s) {D : Prop} :
    x.wpD D Q E s ↔ ∀ o, some o ∈ eval n x s → o.post Q E :=
  ⟨fun hw o ho => hw.2 o (eval_sound ho),
   fun hl => ⟨Or.inr (halts_of_eval h), fun o ho => hl o ((eval_exact h o).2 ho)⟩⟩

/-- **Total correctness of a listed program is semi-decided by `eval`**: `wp` holds iff, with
some fuel, the search never gives up and all its outcomes satisfy the postcondition. Each
fuel is one check of a list; no bound on the fuel is given. -/
theorem wp_iff_exists_eval (hx : x.Listed) :
    x.wp Q E s ↔ ∃ n, none ∉ eval n x s ∧ ∀ o, some o ∈ eval n x s → o.post Q E := by
  constructor
  · intro hw
    obtain ⟨n, hn⟩ := eval_halts (wp_halts hw) hx
    exact ⟨n, hn, (wp_iff_eval hn).1 hw⟩
  · intro h
    obtain ⟨n, hn, hl⟩ := h
    exact (wp_iff_eval hn).2 hl

/-- **Partial correctness of a listed program**: `wlp` holds iff every outcome found with any
fuel satisfies the postcondition. One fuel suffices when the search never gave up
(`wpD_iff_eval`); a listed program that diverges needs them all. -/
theorem wlp_iff_forall_eval (hx : x.Listed) :
    x.wlp Q E s ↔ ∀ n o, some o ∈ eval n x s → o.post Q E := by
  constructor
  · intro hw _ o ho
    exact hw o (eval_sound ho)
  · intro h o ho
    obtain ⟨n, hn⟩ := eval_complete ho hx
    exact h n o hn

/-- A found outcome that satisfies the postcondition proves the angelic precondition, for any
program and any fuel. -/
theorem wpA_of_eval {n : Nat} {o : Out σ ε α} (ho : some o ∈ eval n x s) (hp : o.post Q E) :
    x.wpA Q E s := ⟨o, eval_sound ho, hp⟩

/-- **The angelic precondition of a listed program is found by `eval` with some fuel.** The
program need not halt. -/
theorem wpA_iff_eval (hx : x.Listed) :
    x.wpA Q E s ↔ ∃ n o, some o ∈ eval n x s ∧ o.post Q E := by
  constructor
  · intro h
    obtain ⟨o, ho, hp⟩ := h
    obtain ⟨n, hn⟩ := eval_complete ho hx
    exact ⟨n, o, hn, hp⟩
  · intro h
    obtain ⟨n, o, ho, hp⟩ := h
    exact wpA_of_eval ho hp

/-- The transitions of a listed program are the results `eval` finds. -/
theorem toTransition_iff_eval (hx : x.Listed) {s' : σ} :
    x.toTransition s s' ↔ ∃ n a, some (Out.ok a s') ∈ eval n x s := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h
    obtain ⟨n, hn⟩ := eval_complete ha hx
    exact ⟨n, a, hn⟩
  · intro h
    obtain ⟨n, a, ha⟩ := h
    exact ⟨a, eval_sound ha⟩

end listed

/-! ## Without loops, any fuel -/

/-- `x` has no `loop`. -/
def NoLoop {σ ε : Type} : {α : Type} → Act σ ε α → Prop
  | _, .step _ => True
  | _, .bind x f => NoLoop x ∧ ∀ a, NoLoop (f a)
  | _, .loop _ _ => False

/-- **A listed program without loops is evaluated with any fuel**: the search never gives up,
so it lists exactly the outcomes (`eval_exact`) and `wpD_iff_eval` applies. -/
theorem eval_noLoop (n : Nat) : ∀ {α : Type} (x : Act σ ε α), x.Listed → x.NoLoop →
    ∀ s, none ∉ eval n x s := by
  intro α x
  induction x with
  | step f =>
    intro hfin _ s
    exact eval_step_listed hfin n s
  | bind x f ihx ihf =>
    intro hfin hnl s
    have hfin' : x.Listed ∧ ∀ a, (f a).Listed := hfin
    have hnl' : x.NoLoop ∧ ∀ a, (f a).NoLoop := hnl
    show none ∉ (eval n x s).flatMap (evalK fun a s' => eval n (f a) s')
    intro h
    rcases none_mem_flatMap_evalK.1 h with h1 | ⟨a, s', _, h1⟩
    · exact ihx hfin'.1 hnl'.1 s h1
    · exact ihf a (hfin'.2 a) (hnl'.2 a) s' h1
  | loop k a _ =>
    intro _ hnl
    exact False.elim hnl

/-- The outcomes of a listed program without loops are the list at any fuel. -/
theorem run_iff_eval_noLoop (n : Nat) {x : Act σ ε α} (hl : x.Listed) (hn : x.NoLoop) {s : σ}
    {o : Out σ ε α} : x.Run s o ↔ some o ∈ eval n x s :=
  (eval_exact (eval_noLoop n x hl hn s) o).symm

/-- The search through the loop that never ends gives up, with any fuel. -/
theorem eval_diverge (n : Nat) (s : σ) :
    eval n (Act.diverge : Act σ ε α) s = [none] := by
  have h : ∀ m s, evalLoop
      (fun (_ : Unit) s => eval n (Act.pure (Sum.inl ()) : Act σ ε (Unit ⊕ α)) s) m () s =
      [none] := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro s
      show [some (Out.ok (Sum.inl ()) s)].flatMap (evalK (evalAgain (evalLoop
        (fun (_ : Unit) s => eval n (Act.pure (Sum.inl ()) : Act σ ε (Unit ⊕ α)) s) m))) =
        [none]
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact ih s
  exact h n s

end Act

end Composed
