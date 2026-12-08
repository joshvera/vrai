import Composed.Finite

/-!
# The configuration graph of a loop

A loop `loop k a` started in state `s` moves through configurations `(a, s) : α × σ`: one
round of the body `k` goes round again to a next configuration (`Next`), or ends the loop
(`Exit`). This file reads `Run` and `Halts` of a loop off that graph. No evaluator occurs
in its theorems on `Run` and `Halts`; `DecideSearch.lean` searches the graph. All statements are proved.

| | |
|---|---|
| `Act.Exact x s l` | the specification of an exact search: the `some`s of `l` are the outcomes, and `none ∈ l` iff `x` diverges |
| `Act.run_loop_iff_reach` | the outcomes of a loop are the exits of its reachable configurations |
| `Act.diverges_of_cycle` | a cycle of configurations is a divergence |
| `Act.succs`, `Act.exits` | the next configurations and the loop outcomes in a listed result of the body |
| `Act.diverges_loop_iff_lasso` | with the reachable configurations in a list, a loop diverges iff it reaches a configuration where the body diverges, or one on a cycle |

Divergence is may-divergence. `Diverges` is `¬ Halts`, and `Halts` says that every run is
finite. A loop with one infinite run and other finite runs diverges and still has outcomes;
`Diverges` does not say that no run ends.

The finiteness hypothesis of `diverges_loop_iff_lasso` is a list that holds the configurations
reachable from the start (finite reach); the types `α` and `σ` may be infinite. Without it the
lasso still implies divergence, and the converse fails: `Velvet.coin` over `Nat` diverges
through configurations that never repeat.
-/

namespace Composed

namespace Act

variable {σ ε α β : Type}

/-- `l` lists `x` from `s` exactly: its `some`s are the outcomes of `x`, and it holds a `none`
iff `x` diverges. `Lists` (`Act.lean`) is the one-sided form that a search with fuel has. The
list may repeat an outcome: it is exact as a set. -/
structure Exact (x : Act σ ε α) (s : σ) (l : List (Option (Out σ ε α))) : Prop where
  /-- The outcomes found are the outcomes, whether or not `x` halts. -/
  run : ∀ {o}, some o ∈ l ↔ x.Run s o
  /-- The search gives up exactly on a divergence. -/
  halts : none ∉ l ↔ x.Halts s

/-! ## The configuration graph -/

section graph
variable {k : α → Act σ ε (α ⊕ β)}

/-- One round of the loop `k`: from configuration `c` the body can go round again to `c'`. -/
def Next (k : α → Act σ ε (α ⊕ β)) (c c' : α × σ) : Prop :=
  (k c.1).Run c.2 (.ok (.inl c'.1) c'.2)

/-- One round of the loop `k` from `c` ends the loop in `o`. -/
def Exit (k : α → Act σ ε (α ⊕ β)) (c : α × σ) : Out σ ε β → Prop
  | .ok b t => (k c.1).Run c.2 (.ok (.inr b) t)
  | .err e t => (k c.1).Run c.2 (.err e t)

/-- One round or more. -/
inductive Plus (k : α → Act σ ε (α ⊕ β)) : α × σ → α × σ → Prop where
  | one {c c' : α × σ} (h : Next k c c') : Plus k c c'
  | head {c c' c'' : α × σ} (h : Next k c c') (hp : Plus k c' c'') : Plus k c c''

theorem Plus.tail {c c' c'' : α × σ} (h : Plus k c c') (hn : Next k c' c'') :
    Plus k c c'' := by
  induction h with
  | one h => exact .head h (.one hn)
  | head h _ ih => exact .head h (ih hn)

/-- The configurations reachable from `c` in any number of rounds. -/
inductive Reach (k : α → Act σ ε (α ⊕ β)) (c : α × σ) : α × σ → Prop where
  | refl : Reach k c c
  | tail {c' c'' : α × σ} (h : Reach k c c') (hn : Next k c' c'') : Reach k c c''

/-- A loop that halts from `c` halts from the next configuration. -/
theorem halts_next {c c' : α × σ} (h : (Act.loop k c.1).Halts c.2) (hn : Next k c c') :
    (Act.loop k c'.1).Halts c'.2 :=
  (halts_bind.1 (halts_loop.1 h)).2 (.inl c'.1) c'.2 hn

theorem halts_reach {c c' : α × σ} (h : (Act.loop k c.1).Halts c.2) (hr : Reach k c c') :
    (Act.loop k c'.1).Halts c'.2 := by
  induction hr with
  | refl => exact h
  | tail _ hn ih => exact halts_next ih hn

/-- The body of a loop that halts from `c` halts there. -/
theorem halts_body {c : α × σ} (h : (Act.loop k c.1).Halts c.2) : (k c.1).Halts c.2 :=
  (halts_bind.1 (halts_loop.1 h)).1

/-- A loop halts from `c` when its body does and the loop halts from every next
configuration. -/
theorem halts_of_next {c : α × σ} (hb : (k c.1).Halts c.2)
    (hn : ∀ c', Next k c c' → (Act.loop k c'.1).Halts c'.2) : (Act.loop k c.1).Halts c.2 := by
  refine halts_loop.2 (halts_bind.2 ⟨hb, fun r s' hr => ?_⟩)
  cases r with
  | inl a' => exact hn (a', s') hr
  | inr b => exact Halts.step

/-- **A cycle of configurations is a divergence**: the configurations that reach `c` are a
recurrent set (`diverges_loop`). -/
theorem diverges_of_cycle {c : α × σ} (h : Plus k c c) : (Act.loop k c.1).Diverges c.2 := by
  refine diverges_loop (R := fun a s => Plus k (a, s) c) ?_ h
  intro a s hr
  cases hr with
  | one hn => exact ⟨c.1, c.2, hn, h⟩
  | head hn hp => exact ⟨_, _, hn, hp⟩

theorem run_of_next {c c' : α × σ} {o : Out σ ε β} (hn : Next k c c')
    (h : (Act.loop k c'.1).Run c'.2 o) : (Act.loop k c.1).Run c.2 o :=
  Run.loop (Run.bindOk hn h)

theorem run_of_exit {c : α × σ} {o : Out σ ε β} (h : Exit k c o) :
    (Act.loop k c.1).Run c.2 o := by
  cases o with
  | ok b t =>
    have h' : (k c.1).Run c.2 (.ok (.inr b) t) := h
    have hp : (again k (.inr b)).Run t (.ok b t) := run_pure.2 rfl
    exact Run.loop (Run.bindOk h' hp)
  | err e t =>
    have h' : (k c.1).Run c.2 (.err e t) := h
    exact Run.loop (Run.bindErr h')

/-- **The outcomes of a loop are the exits of its reachable configurations**, whether or not
the loop halts. -/
theorem run_loop_iff_reach {a : α} {s : σ} {o : Out σ ε β} :
    (Act.loop k a).Run s o ↔ ∃ c, Reach k (a, s) c ∧ Exit k c o := by
  constructor
  · intro h
    have hw : (Act.loop k a).wlp (fun b t => ∃ c, Reach k (a, s) c ∧ Exit k c (.ok b t))
        (fun e t => ∃ c, Reach k (a, s) c ∧ Exit k c (.err e t)) s := by
      refine wlp_loop_inv (I := fun a' s' => Reach k (a, s) (a', s')) ?_ Reach.refl
      intro a' s' hI r hr
      cases r with
      | ok r t =>
        cases r with
        | inl a'' => exact Reach.tail (c'' := (a'', t)) hI hr
        | inr b => exact ⟨(a', s'), hI, hr⟩
      | err e t => exact ⟨(a', s'), hI, hr⟩
    have hp := hw o h
    cases o with
    | ok b t => exact hp
    | err e t => exact hp
  · intro h
    obtain ⟨c, hr, he⟩ := h
    have hrun := run_of_exit he
    clear he
    induction hr with
    | refl => exact hrun
    | tail _ hn ih => exact ih (run_of_next hn hrun)

/-- Divergence from a reachable configuration is divergence from the start. -/
theorem diverges_of_reach {c c' : α × σ} (hr : Reach k c c')
    (hd : (Act.loop k c'.1).Diverges c'.2) : (Act.loop k c.1).Diverges c.2 :=
  fun h => hd (halts_reach h hr)

/-- The pigeonhole: with the reachable configurations in `cs`, no reachable cycle and no
reachable divergence of the body, the loop halts. `path` holds the configurations passed so
far; they reach `c`, so none repeats, and at most `cs.length` of them exist. -/
theorem halts_of_no_lasso {c0 : α × σ} (cs : List (α × σ)) (hcs : ∀ c, Reach k c0 c → c ∈ cs)
    (hb : ∀ c, Reach k c0 c → (k c.1).Halts c.2) (hcy : ∀ c, Reach k c0 c → ¬ Plus k c c) :
    ∀ (n : Nat) (c : α × σ) (path : List (α × σ)), Reach k c0 c → path.Nodup →
      (∀ c', c' ∈ path → Reach k c0 c' ∧ Plus k c' c) → cs.length ≤ path.length + n →
      (Act.loop k c.1).Halts c.2 := by
  intro n
  induction n with
  | zero =>
    intro c path hc hnd hp hlen
    have hnot : c ∉ path := fun hm => hcy c hc (hp c hm).2
    have h1 := length_le_of_nodup (c :: path) cs (List.nodup_cons.2 ⟨hnot, hnd⟩) (by
      intro x hx
      rcases List.mem_cons.1 hx with e | e
      · exact e ▸ hcs c hc
      · exact hcs x (hp x e).1)
    simp only [List.length_cons] at h1
    omega
  | succ n ih =>
    intro c path hc hnd hp hlen
    have hnot : c ∉ path := fun hm => hcy c hc (hp c hm).2
    refine halts_of_next (hb c hc) fun c' hn => ?_
    refine ih c' (c :: path) (hc.tail hn) (List.nodup_cons.2 ⟨hnot, hnd⟩) ?_ ?_
    · intro x hx
      rcases List.mem_cons.1 hx with e | e
      · subst e
        exact ⟨hc, .one hn⟩
      · exact ⟨(hp x e).1, (hp x e).2.tail hn⟩
    · simp only [List.length_cons]
      omega

/-- **A loop with finitely many reachable configurations diverges iff it reaches a lasso**: a
configuration where the body diverges, or one that lies on a cycle. No evaluator is involved;
`cs` is any list that holds the configurations reachable from the start. Without such a list
the right side still implies the left, and the converse fails (`Velvet.coin` over `Nat`
diverges through configurations that never repeat). -/
theorem diverges_loop_iff_lasso {a : α} {s : σ} (cs : List (α × σ))
    (hcs : ∀ c, Reach k (a, s) c → c ∈ cs) :
    (Act.loop k a).Diverges s ↔
      ∃ c, Reach k (a, s) c ∧ ((k c.1).Diverges c.2 ∨ Plus k c c) := by
  constructor
  · intro hd
    apply Classical.byContradiction
    intro hne
    refine hd (halts_of_no_lasso cs hcs ?_ ?_ cs.length (a, s) [] .refl List.nodup_nil
      (fun _ h => nomatch h) (Nat.le_add_left _ _))
    · intro c hc
      exact Classical.byContradiction fun h => hne ⟨c, hc, Or.inl h⟩
    · intro c hc h
      exact hne ⟨c, hc, Or.inr h⟩
  · intro h
    obtain ⟨c, hr, h⟩ := h
    rcases h with h | h
    · exact diverges_of_reach hr fun hh => h (halts_body hh)
    · exact diverges_of_reach hr (diverges_of_cycle h)

end graph

/-! ## The rows of the graph -/

/-- The configurations to which a listed body result goes round again. -/
def succs (l : List (Option (Out σ ε (α ⊕ β)))) : List (α × σ) :=
  l.filterMap fun
    | some (.ok (.inl a) s) => some (a, s)
    | _ => none

/-- The outcomes of the loop among the results of one round of its body. -/
def exits (l : List (Option (Out σ ε (α ⊕ β)))) : List (Option (Out σ ε β)) :=
  l.filterMap fun
    | some (.ok (.inr b) s) => some (some (.ok b s))
    | some (.err e s) => some (some (.err e s))
    | _ => none

theorem mem_succs {l : List (Option (Out σ ε (α ⊕ β)))} {c : α × σ} :
    c ∈ succs l ↔ some (.ok (.inl c.1) c.2) ∈ l := by
  unfold succs
  rw [List.mem_filterMap]
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := h
    cases y with
    | none => simp at he
    | some o =>
      cases o with
      | err e s => simp at he
      | ok r s =>
        cases r with
        | inr b => simp at he
        | inl a =>
          simp only [Option.some.injEq] at he
          subst he
          exact hy
  · intro h
    exact ⟨_, h, rfl⟩

theorem mem_exits_ok {l : List (Option (Out σ ε (α ⊕ β)))} {b : β} {t : σ} :
    some (Out.ok b t) ∈ exits l ↔ some (.ok (.inr b) t) ∈ l := by
  unfold exits
  rw [List.mem_filterMap]
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := h
    cases y with
    | none => simp at he
    | some o =>
      cases o with
      | err e s => simp at he
      | ok r s =>
        cases r with
        | inl a => simp at he
        | inr b' =>
          simp only [Option.some.injEq, Out.ok.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact hy
  · intro h
    exact ⟨_, h, rfl⟩

theorem mem_exits_err {l : List (Option (Out σ ε (α ⊕ β)))} {e : ε} {t : σ} :
    some (Out.err e t : Out σ ε β) ∈ exits l ↔ some (.err e t) ∈ l := by
  unfold exits
  rw [List.mem_filterMap]
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := h
    cases y with
    | none => simp at he
    | some o =>
      cases o with
      | err e' s =>
        simp only [Option.some.injEq, Out.err.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hy
      | ok r s =>
        cases r with
        | inl a => simp at he
        | inr b' => simp at he
  · intro h
    exact ⟨_, h, rfl⟩

theorem none_not_mem_exits {l : List (Option (Out σ ε (α ⊕ β)))} :
    (none : Option (Out σ ε β)) ∉ exits l := by
  unfold exits
  rw [List.mem_filterMap]
  intro h
  obtain ⟨y, _, he⟩ := h
  cases y with
  | none => simp at he
  | some o =>
    cases o with
    | err e s => simp at he
    | ok r s => cases r <;> simp at he

section rows
variable {k : α → Act σ ε (α ⊕ β)} {body : α → σ → List (Option (Out σ ε (α ⊕ β)))}

theorem mem_succs_body (hb : ∀ a s, Exact (k a) s (body a s)) {c c' : α × σ} :
    c' ∈ succs (body c.1 c.2) ↔ Next k c c' :=
  mem_succs.trans (hb c.1 c.2).run

theorem mem_exits_body (hb : ∀ a s, Exact (k a) s (body a s)) {c : α × σ} {o : Out σ ε β} :
    some o ∈ exits (body c.1 c.2) ↔ Exit k c o := by
  cases o with
  | ok b t => exact mem_exits_ok.trans (hb c.1 c.2).run
  | err e t => exact mem_exits_err.trans (hb c.1 c.2).run

end rows

end Act

end Composed
