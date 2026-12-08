import Composed.DecideSearch

/-!
# Finite reach: the readings are decidable

`Act.eval n` (`Act.lean`, `EvalFuel.lean`) only semi-decides `Halts` and `wp`: on a program
that diverges it gives up at every fuel. This file removes the fuel for a listed program in
which every loop reaches finitely many configurations `(a, s)`. `Act.evalF` is `Act.eval`
with, at each loop, the search of the loop's configuration graph (`Act.evalGraph`,
`DecideSearch.lean`) in place of the bounded unfolding. All statements are proved.

| | |
|---|---|
| `Act.Bound k a` | for each start state, a list that holds the configurations the loop reaches |
| `Act.Finitary x` | the witness: every step is a list, every loop has a `Bound` and `DecidableEq` on its variable type |
| `Act.evalF w s` | the search, with no fuel; `none` marks a divergence |
| `Act.evalF_exact` | `Exact x s (evalF w s)`: exactly the outcomes, and `none` iff `x` diverges |
| `Act.run_iff_evalF`, `Act.halts_iff_evalF`, `Act.diverges_iff_evalF` | its parts |
| `Act.evalFin`, `Act.evalFin_eq_none`, `Act.evalFin_eq_some` | `none` iff `x` diverges; else a list of exactly the outcomes |
| `Act.wp_iff_evalFin` | total correctness: `evalFin` returns a list and every outcome in it satisfies the postcondition |
| `Act.Exact.decHalts`, `decDiverges`, `decWlp`, `decWpD`, `decWpA`, `decToTransition` | `Decidable` from any exact list |
| `Act.Exact.congr` | an exact list of `x` is one of any `Act.Equiv` program: the one transport of all the readings |

What the statements mean.

* Divergence is may-divergence: `x.Diverges s` is `¬ x.Halts s`, some run of `x` from `s` is
  infinite. A diverging program can have outcomes, and `evalF` lists them next to the `none`;
  `evalFin` drops them and returns `none`.
* The outcome list is exact as a set. It may repeat an outcome (two configurations of a loop
  that exit alike, two branches of a choice that agree), and it does not count runs.

The hypothesis. `Finitary x` is data over the program tree, like `Velvet.Listing`: a loop's
variable type is an index of `Act.loop`, differs from loop to loop, and carries no instance.
Each `loop` node holds decidable equality on its variable type and a `Bound`: a list, for
each start state, of the configurations the loop reaches from there, with a proof. The state
type needs `DecidableEq` and nothing else. Two ways to a `Bound`:

* `Bound.enum`: the state type and the loop variable type are finite (`Enum`). No proof is
  owed. The search still visits only the reachable configurations.
* `Bound.closed`: a list that holds the start and is closed under one round, for types of any
  size. The proof is owed for every start state. `DecideScale.lean` does this for
  `Velvet.tosses`, whose state and loop variable are in `Nat`.

The limits. A loop variable in `Nat` or `Int` has no `Enum`, so each such loop needs a list
and a closure proof by hand; the search does not find the bound. A loop that reaches infinitely
many configurations has no `Bound` (`Velvet.coin` over `Nat`), and nothing here applies to
it. The search itself needs only the length of the list. If a witness could be built with a
list too short, `explore` would run out of fuel and `evalGraph` would answer `[none]`; the
proof in `Bound` excludes that.

Prior art for verified graph search (Lasso in Lean 4, CAVA in Isabelle/HOL) is named in
`DecideSearch.lean`; neither is used. The contribution is the proof against `Run` and `Halts`.
-/

namespace Composed

namespace Act

variable {σ ε α β : Type}

/-! ## Results without the marks -/

/-- The results of a search in which no branch gave up; `none` if one did. One pass. -/
def collect {τ : Type} : List (Option τ) → Option (List τ)
  | [] => some []
  | none :: _ => none
  | some x :: l => (collect l).map (x :: ·)

theorem collect_eq_none {τ : Type} {l : List (Option τ)} : collect l = none ↔ none ∈ l := by
  induction l with
  | nil => simp [collect]
  | cons y l ih =>
    cases y with
    | none => simp [collect]
    | some x => simp [collect, ih]

theorem mem_collect {τ : Type} : ∀ {l : List (Option τ)} {m : List τ}, collect l = some m →
    ∀ {x : τ}, x ∈ m ↔ some x ∈ l := by
  intro l
  induction l with
  | nil =>
    intro m h x
    cases h
    simp
  | cons y l ih =>
    intro m h x
    cases y with
    | none => cases h
    | some y =>
      cases hc : collect l with
      | none => simp [collect, hc] at h
      | some m' =>
        simp only [collect, hc, Option.map_some, Option.some.injEq] at h
        subst h
        simp [ih hc]

/-! ## What an exact list decides -/

namespace Exact

theorem step {f : σ → Dom (Out σ ε α)} (h : (Act.step f).Listed) (s : σ) :
    Exact (Act.step f) s (f s).enum :=
  ⟨⟨fun ho => Run.step (Dom.mem_of_enum ho),
      fun hr => Dom.enum_of_mem (eval_step_listed h 0 s) (run_step.1 hr)⟩,
    ⟨fun _ => Halts.step, fun _ => eval_step_listed h 0 s⟩⟩

theorem bind {x : Act σ ε α} {f : α → Act σ ε β} {s : σ} {l : List (Option (Out σ ε α))}
    {kk : α → σ → List (Option (Out σ ε β))} (hx : Exact x s l)
    (hf : ∀ a s', Exact (f a) s' (kk a s')) :
    Exact (Act.bind x f) s (l.flatMap (evalK kk)) := by
  constructor
  · intro o
    rw [mem_flatMap_evalK, run_bind]
    constructor
    · intro h
      rcases h with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩
      · exact Or.inl ⟨a, s', hx.run.1 h1, (hf a s').run.1 h2⟩
      · exact Or.inr ⟨e, s', hx.run.1 h1, h2⟩
    · intro h
      rcases h with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩
      · exact Or.inl ⟨a, s', hx.run.2 h1, (hf a s').run.2 h2⟩
      · exact Or.inr ⟨e, s', hx.run.2 h1, h2⟩
  · rw [none_mem_flatMap_evalK, halts_bind]
    constructor
    · intro h
      exact ⟨hx.halts.1 fun hn => h (Or.inl hn), fun a s' hr =>
        (hf a s').halts.1 fun hn => h (Or.inr ⟨a, s', hx.run.2 hr, hn⟩)⟩
    · intro h hn
      rcases hn with hn | ⟨a, s', h1, h2⟩
      · exact hx.halts.2 h.1 hn
      · exact (hf a s').halts.2 (h.2 a s' (hx.run.1 h1)) h2

variable {x y : Act σ ε α} {s : σ} {l : List (Option (Out σ ε α))}

/-- **The one transport**: an exact list of `x` is an exact list of any equivalent program, so
whatever an exact list decides is decided for both. -/
theorem congr (h : Equiv x y) (hx : Exact x s l) : Exact y s l :=
  ⟨hx.run.trans h.run, hx.halts.trans h.halts⟩

variable (h : Exact x s l)
include h

/-- The search gives up iff the program diverges. -/
theorem diverges : none ∈ l ↔ x.Diverges s :=
  ⟨fun hm hh => h.halts.2 hh hm, fun hd => (none_mem_or l).elim id fun hn => absurd (h.halts.1 hn) hd⟩

theorem wlp_iff {Q : α → σ → Prop} {E : ε → σ → Prop} :
    x.wlp Q E s ↔ ∀ o, some o ∈ l → o.post Q E :=
  ⟨fun hw o ho => hw o (h.run.1 ho), fun hw o ho => hw o (h.run.2 ho)⟩

theorem wpA_iff {Q : α → σ → Prop} {E : ε → σ → Prop} :
    x.wpA Q E s ↔ ∃ o, some o ∈ l ∧ o.post Q E :=
  ⟨fun ⟨o, ho, hp⟩ => ⟨o, h.run.2 ho, hp⟩, fun ⟨o, ho, hp⟩ => ⟨o, h.run.1 ho, hp⟩⟩

/-- `collect` returns `none` exactly on a divergence. -/
theorem collect_eq_none : collect l = none ↔ x.Diverges s :=
  Act.collect_eq_none.trans h.diverges

/-- A list returned by `collect` holds exactly the outcomes, and the program halts. -/
theorem collect_eq_some {m : List (Out σ ε α)} (hc : collect l = some m) :
    x.Halts s ∧ ∀ o, o ∈ m ↔ x.Run s o :=
  ⟨h.halts.1 fun hn => (nomatch (Act.collect_eq_none.2 hn).symm.trans hc),
    fun _ => (mem_collect hc).trans h.run⟩

/-- `collect` returns a list exactly when the program halts. -/
theorem isSome_collect : (collect l).isSome = true ↔ x.Halts s := by
  cases hc : collect l with
  | none => exact ⟨fun e => (nomatch e), fun hh => absurd hh (h.collect_eq_none.1 hc)⟩
  | some m => exact ⟨fun _ => (h.collect_eq_some hc).1, fun _ => rfl⟩

/-- Total correctness: the search returns a list, and every outcome in it satisfies the
postcondition. -/
theorem wp_iff {Q : α → σ → Prop} {E : ε → σ → Prop} :
    x.wp Q E s ↔ ∃ m, collect l = some m ∧ ∀ o, o ∈ m → o.post Q E := by
  rw [Act.wp_iff]
  constructor
  · intro hw
    cases hc : collect l with
    | none => exact absurd hw.1 (h.collect_eq_none.1 hc)
    | some m => exact ⟨m, rfl, fun o ho => hw.2 o (((h.collect_eq_some hc).2 o).1 ho)⟩
  · intro hw
    obtain ⟨m, hc, hm⟩ := hw
    exact ⟨(h.collect_eq_some hc).1, fun o ho => hm o (((h.collect_eq_some hc).2 o).2 ho)⟩

/-- Halting is decided by an exact list. -/
def decHalts : Decidable (x.Halts s) :=
  decidable_of_iff (l.all Option.isSome = true) (all_isSome_iff.trans h.halts)

/-- Divergence is decided by an exact list. -/
def decDiverges : Decidable (x.Diverges s) :=
  haveI := h.decHalts
  inferInstanceAs (Decidable (¬ x.Halts s))

variable {Q : α → σ → Prop} {E : ε → σ → Prop} [∀ a t, Decidable (Q a t)]
  [∀ e t, Decidable (E e t)]

/-- Partial correctness is decided by a check of the listed outcomes, which are all the
outcomes even when the program diverges. -/
def decWlp : Decidable (x.wlp Q E s) :=
  decidable_of_iff _ h.wlp_iff.symm

/-- The demonic precondition is decided at any decidable divergence postcondition `D`;
total correctness `wp` is `D = False`. -/
def decWpD {D : Prop} [Decidable D] : Decidable (x.wpD D Q E s) :=
  haveI : Decidable (x.Halts s) := h.decHalts
  haveI : Decidable (x.wlp Q E s) := h.decWlp
  inferInstanceAs (Decidable ((D ∨ x.Halts s) ∧ x.wlp Q E s))

/-- The angelic precondition is decided. -/
def decWpA : Decidable (x.wpA Q E s) :=
  decidable_of_iff _ h.wpA_iff.symm

omit [∀ a t, Decidable (Q a t)] [∀ e t, Decidable (E e t)] in
/-- The transition relation is decided, for a state type with decidable equality. -/
def decToTransition [DecidableEq σ] {s' : σ} : Decidable (x.toTransition s s') :=
  haveI : Decidable (x.wpA (fun _ t => t = s') (fun _ _ => False) s) := h.decWpA
  decidable_of_iff _ toTransition_iff_wpA.symm

end Exact

/-! ## The witness and the search -/

/-- A list, for each start state, that holds the configurations the loop `k` reaches from
`a`. This is the finiteness that the search of a loop needs. -/
structure Bound (k : α → Act σ ε (α ⊕ β)) (a : α) : Type where
  /-- The list for the start state `s`; only its length is used by the search. -/
  cs : σ → List (α × σ)
  /-- Every configuration reachable from `(a, s)` is listed. -/
  reach : ∀ s c, Reach k (a, s) c → c ∈ cs s

/-- Finite types: every configuration is listed. -/
def Bound.enum [Enum α] [Enum σ] {k : α → Act σ ε (α ⊕ β)} {a : α} : Bound k a :=
  ⟨fun _ => Enum.elems, fun _ c _ => Enum.complete c⟩

/-- Finite reach: lists that hold the start and are closed under one round. The types may be
infinite. -/
def Bound.closed {k : α → Act σ ε (α ⊕ β)} {a : α} (cs : σ → List (α × σ))
    (h0 : ∀ s, (a, s) ∈ cs s) (hcl : ∀ s c c', c ∈ cs s → Next k c c' → c' ∈ cs s) :
    Bound k a :=
  ⟨cs, fun s c hr => by
    induction hr with
    | refl => exact h0 s
    | tail _ hn ih => exact hcl s _ _ ih hn⟩

/-- A witness that `x` is finitary: every atomic step gives its outcomes as a list (`Listed`),
and every loop has a `Bound` and decidable equality on its variable type. -/
inductive Finitary {σ ε : Type} : {α : Type} → Act σ ε α → Type 1 where
  | step {α : Type} {f : σ → Dom (Out σ ε α)} (h : (Act.step f).Listed) :
      Finitary (Act.step f)
  | bind {α β : Type} {x : Act σ ε α} {f : α → Act σ ε β} (hx : Finitary x)
      (hf : ∀ a, Finitary (f a)) : Finitary (Act.bind x f)
  | loop {α β : Type} [d : DecidableEq α] {k : α → Act σ ε (α ⊕ β)} {a : α}
      (hk : ∀ a, Finitary (k a)) (b : Bound k a) : Finitary (Act.loop k a)

namespace Finitary

/-- A deterministic step, hence `pure`, `get`, `set`, `modify` and `fail`. -/
def det {g : σ → Out σ ε α} : Finitary (Act.det g) := .step listed_det

/-- A choice from a list, hence `assume`. -/
def pick {xs : List α} : Finitary (Act.pick (.list xs) : Act σ ε α) := .step listed_pick

/-- A loop over a finite state type and a finite loop variable type. -/
def loopEnum [Enum σ] [Enum α] [DecidableEq α] {k : α → Act σ ε (α ⊕ β)} {a : α}
    (hk : ∀ a, Finitary (k a)) : Finitary (Act.loop k a) := .loop hk .enum

/-- A finitary program is listed. -/
theorem listed : ∀ {α : Type} {x : Act σ ε α}, Finitary x → x.Listed := by
  intro α x w
  induction w with
  | step h => exact h
  | bind hx hf ihx ihf => exact ⟨ihx, ihf⟩
  | loop hk b ih => exact ih

end Finitary

/-- The search of a finitary program, with no fuel: `eval` with, at each loop, the search of
its configuration graph (`evalGraph`). `none` marks a divergence and the `some`s are the
outcomes (`evalF_exact`). -/
def evalF [DecidableEq σ] : {α : Type} → {x : Act σ ε α} → Finitary x → σ →
    List (Option (Out σ ε α))
  | _, _, .step (f := f) _, s => (f s).enum
  | _, _, .bind hx hf, s => (evalF hx s).flatMap (evalK fun a s' => evalF (hf a) s')
  | _, _, .loop (d := _) (a := a) hk b, s =>
      evalGraph (fun a s => evalF (hk a) s) (b.cs s).length a s

/-- The exact evaluator: `none` when `x` diverges from `s`, and otherwise the list of the
outcomes of `x` from `s`. -/
def evalFin [DecidableEq σ] {x : Act σ ε α} (w : Finitary x) (s : σ) :
    Option (List (Out σ ε α)) :=
  collect (evalF w s)

section spec
variable [DecidableEq σ]

/-- **The search is exact**: it lists exactly the outcomes, of a program that halts or not,
and gives up iff the program diverges. No fuel is quantified. -/
theorem evalF_exact : ∀ {α : Type} {x : Act σ ε α} (w : Finitary x) (s : σ),
    Exact x s (evalF w s) := by
  intro α x w
  induction w with
  | step h => exact fun s => Exact.step h s
  | bind hx hf ihx ihf => exact fun s => (ihx s).bind fun a s' => ihf a s'
  | loop hk b ih => exact fun s => evalGraph_exact (fun a s => ih a s) (b.cs s) (b.reach s)

variable {x : Act σ ε α} (w : Finitary x) {s : σ}

/-- **The search lists exactly the outcomes**, of a program that halts or not. -/
theorem run_iff_evalF {o : Out σ ε α} : x.Run s o ↔ some o ∈ evalF w s :=
  (evalF_exact w s).run.symm

/-- **A finitary program halts iff the search never gives up.** -/
theorem halts_iff_evalF : x.Halts s ↔ none ∉ evalF w s := (evalF_exact w s).halts.symm

/-- **A finitary program diverges iff the search gives up.** -/
theorem diverges_iff_evalF : x.Diverges s ↔ none ∈ evalF w s := (evalF_exact w s).diverges.symm

/-- **`evalFin` returns `none` exactly on a divergence.** -/
theorem evalFin_eq_none : evalFin w s = none ↔ x.Diverges s :=
  (evalF_exact w s).collect_eq_none

/-- **A list returned by `evalFin` holds exactly the outcomes**, and the program halts. -/
theorem evalFin_eq_some {l : List (Out σ ε α)} (h : evalFin w s = some l) :
    x.Halts s ∧ ∀ o, o ∈ l ↔ x.Run s o :=
  (evalF_exact w s).collect_eq_some h

/-- **`evalFin` returns a list exactly when the program halts.** -/
theorem isSome_evalFin : (evalFin w s).isSome = true ↔ x.Halts s :=
  (evalF_exact w s).isSome_collect

/-- **Total correctness by the exact evaluator**: it returns a list, and every outcome in the
list satisfies the postcondition. -/
theorem wp_iff_evalFin {Q : α → σ → Prop} {E : ε → σ → Prop} :
    x.wp Q E s ↔ ∃ l, evalFin w s = some l ∧ ∀ o, o ∈ l → o.post Q E :=
  (evalF_exact w s).wp_iff

end spec

end Act

end Composed
