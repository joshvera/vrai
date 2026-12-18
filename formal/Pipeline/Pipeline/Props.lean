import Pipeline.RefineVerify
import Pipeline.LiveRefute
import Pipeline.Temp

/-!
# Temporal properties under a model's fairness

A spock model's `properties` are temporal formulas (`spock_ir::Temporal`) over predicates of a
state and of a step, which must hold on every behaviour that satisfies the model's fairness.
`Temp` is that syntax, with the predicates as Typed TLA expressions over `self` (and `next`)
and the binders of `all` and `exists`, and `Temp.Sat` its meaning on a behaviour.

**Step predicates.** As in spock (RFD0006, `spock_engine::live`), a step predicate is TLA's
`[A]_state` (a stutter satisfies it) where the nearest temporal operator above it, once
negations are pushed to the predicates, is `always`, and `<<A>>_state` (a stutter does not)
where it is `eventually`. `Temp.Sat` carries that polarity: `true` under `always`, `false`
under `eventually`, flipped by a negation and by the left of an implication. A formula whose
step predicates all stand under a temporal operator is then insensitive to stuttering
(`Temp.sat_stutterRefines`, `Pipeline/FxLive.lean`); a step predicate at the top of a formula
reads the behaviour's first step and is not. Every shape the checker decides is of the
first kind.

**Errors.** Before using Boolean predicates for seed selection or progress, the
checker requires Boolean results for every predicate of the instantiated goal.
This includes both sides of an implication or leads-to, even when its trigger
never holds. Failure to check a property gives no evidence of its negation.

**The verdict** `Holds M φ`: every fair behaviour of `M` (`Model.FairBehavior`: `init`, then
`next` steps or stutters, and every weak and strong fairness condition of the model) satisfies
`φ`. It is vacuous for a model without fair behaviours; `Surface.ElabProps` also states
`MachineClosed`.

**The checker.** `Temp.goals` splits a formula at its top-level conjunctions and `all`
binders (each binder's domain evaluated) into goals of seven shapes: `□p`, `□[A]`, `p ~> q`,
`□◇q`, `□◇<<A>>`, `◇□p` and `p ⇒ ◇q` (`◇q`) at the start. Each is checked on a set of states that holds every
reachable state (`coversB`). The safety shapes are checked state by state. The liveness
shapes are one question: can a fair behaviour stay, from a seed on, in a region of states
along some steps while visiting `Rec` infinitely often? `exitB` decides "no" from an
`ExitRep` (`Pipeline.fair_exit`), whose ranks `Pipeline.Scc` computes and nothing trusts.
Other shapes (`¬`, `∨`, `exists`, nested `◇` under `□` of a conjunction, ...) are not
checked: `goals` answers `none` and so does the checker.
-/

namespace Pipeline

open TypedTLA

/-- The elements of a binder's domain. -/
def domOf (M : Model) (ρ : ValEnv) (d : Expr) : Option (List Val) :=
  match M.ev ρ d with
  | .ok (.set vs) => some vs
  | _ => none

/-- **What a formula means** at position `k` of `σ`, with the binders `ρ`; `box` is the
polarity of a step predicate (`true`: `[A]`, `false`: `<<A>>`). -/
def Temp.Sat (M : Model) (σ : Behavior Val) : ValEnv → Bool → Temp → Nat → Prop
  | ρ, _, .state e, k => M.ev (stEnv ρ (σ k)) e = .ok (.bool true)
  | ρ, box, .step e, k =>
    if box then σ (k + 1) = σ k ∨ M.ev (spEnv ρ (σ k) (σ (k + 1))) e = .ok (.bool true)
    else σ (k + 1) ≠ σ k ∧ M.ev (spEnv ρ (σ k) (σ (k + 1))) e = .ok (.bool true)
  | ρ, box, .not φ, k => ¬ Temp.Sat M σ ρ (!box) φ k
  | ρ, box, .and φ ψ, k => Temp.Sat M σ ρ box φ k ∧ Temp.Sat M σ ρ box ψ k
  | ρ, box, .or φ ψ, k => Temp.Sat M σ ρ box φ k ∨ Temp.Sat M σ ρ box ψ k
  | ρ, box, .imp φ ψ, k => ¬ Temp.Sat M σ ρ (!box) φ k ∨ Temp.Sat M σ ρ box ψ k
  | ρ, _, .always φ, k => ∀ m, k ≤ m → Temp.Sat M σ ρ true φ m
  | ρ, _, .eventually φ, k => ∃ m, k ≤ m ∧ Temp.Sat M σ ρ false φ m
  | ρ, _, .leadsTo φ ψ, k =>
    ∀ m, k ≤ m → ¬ Temp.Sat M σ ρ false φ m ∨ ∃ n, m ≤ n ∧ Temp.Sat M σ ρ false ψ n
  | ρ, box, .all x d φ, k =>
    ∃ vs, domOf M ρ d = some vs ∧ ∀ v ∈ vs, Temp.Sat M σ (ρ.extend x v) box φ k
  | ρ, box, .any x d φ, k =>
    ∃ vs, domOf M ρ d = some vs ∧ ∃ v ∈ vs, Temp.Sat M σ (ρ.extend x v) box φ k

/-- **A property holds of a model**: every fair behaviour satisfies it from its start. -/
def Temp.Holds (M : Model) (φ : Temp) : Prop :=
  ∀ σ, M.FairBehavior σ → φ.Sat M σ (fun _ => none) true 0

/-! ## Goals -/

/-- The shapes the checker decides. -/
inductive Goal where
  /-- `□p` -/
  | inv (p : Expr)
  /-- `□[A]` -/
  | stepInv (a : Expr)
  /-- `p ~> q`; without `p`, `□◇q` -/
  | leads (p : Option Expr) (q : Expr)
  /-- `□◇<<A>>` -/
  | inf (a : Expr)
  /-- `◇□p` -/
  | stab (p : Expr)
  /-- `p ⇒ ◇q` at the start; without `p`, `◇q` -/
  | ev (p : Option Expr) (q : Expr)
  /-- `p ⇒ □q` at the start: an invariant of the behaviours that start in `p` -/
  | invFrom (p q : Expr)
  deriving Repr

/-- The goal a formula is, when it has one of the shapes. -/
def Temp.shape : Temp → Option Goal
  | .always (.state p) => some (.inv p)
  | .always (.step a) => some (.stepInv a)
  | .always (.eventually (.state q)) => some (.leads none q)
  | .always (.eventually (.step a)) => some (.inf a)
  | .always (.imp (.state p) (.eventually (.state q))) => some (.leads (some p) q)
  | .leadsTo (.state p) (.state q) => some (.leads (some p) q)
  | .eventually (.always (.state p)) => some (.stab p)
  | .eventually (.state q) => some (.ev none q)
  | .imp (.state p) (.eventually (.state q)) => some (.ev (some p) q)
  | .imp (.state p) (.always (.state q)) => some (.invFrom p q)
  | _ => none

/-- `f` at each element, appended; `none` if it is `none` at one. -/
def allGoals {α β : Type} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | v :: vs => do return (← f v) ++ (← allGoals f vs)

theorem allGoals_sound {α β : Type} {f : α → Option (List β)} :
    ∀ {vs : List α} {gs : List β}, allGoals f vs = some gs →
      ∀ v ∈ vs, ∃ g, f v = some g ∧ ∀ x ∈ g, x ∈ gs
  | [], _, _, v, hv => by cases hv
  | w :: ws, gs, h, v, hv => by
    simp only [allGoals, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨a, ha, fun x hx => List.mem_append_left _ hx⟩
    · obtain ⟨g, hg, hsub⟩ := allGoals_sound hb v hv
      exact ⟨g, hg, fun x hx => List.mem_append_right _ (hsub x hx)⟩

/-- A formula as goals, each with its binders: split at conjunctions and `all`, each binder's
domain evaluated; `none` where a part has none of the shapes. -/
def Temp.goals (M : Model) : ValEnv → Temp → Option (List (ValEnv × Goal))
  | ρ, .and φ ψ => do return (← φ.goals M ρ) ++ (← ψ.goals M ρ)
  | ρ, .all x d φ => do allGoals (fun v => φ.goals M (ρ.extend x v)) (← domOf M ρ d)
  | ρ, φ@(.state _) | ρ, φ@(.step _) | ρ, φ@(.not _) | ρ, φ@(.or _ _) | ρ, φ@(.imp _ _)
  | ρ, φ@(.always _) | ρ, φ@(.eventually _) | ρ, φ@(.leadsTo _ _) | ρ, φ@(.any _ _ _) =>
    φ.shape.map fun g => [(ρ, g)]

/-- A state predicate, decided: `true` exactly where it evaluates to `true`. -/
def stB (M : Model) (ρ : ValEnv) (p : Expr) (s : Val) : Bool := isTrue (M.ev (stEnv ρ s) p)

/-- A step predicate, decided. -/
def spB (M : Model) (ρ : ValEnv) (a : Expr) (s s' : Val) : Bool :=
  isTrue (M.ev (spEnv ρ s s') a)

/-- What a goal states of every fair behaviour. -/
def Goal.Holds (M : Model) (ρ : ValEnv) : Goal → Prop
  | .inv p => ∀ σ, M.FairBehavior σ → ∀ m, stB M ρ p (σ m) = true
  | .stepInv a => ∀ σ, M.FairBehavior σ → ∀ m, σ (m + 1) = σ m ∨ spB M ρ a (σ m) (σ (m + 1)) = true
  | .leads p q => ∀ σ, M.FairBehavior σ → ∀ m, (p.all fun p => stB M ρ p (σ m)) = true →
      ∃ n, m ≤ n ∧ stB M ρ q (σ n) = true
  | .inf a => ∀ σ, M.FairBehavior σ → ∀ m, ∃ n, m ≤ n ∧ σ (n + 1) ≠ σ n ∧
      spB M ρ a (σ n) (σ (n + 1)) = true
  | .stab p => ∀ σ, M.FairBehavior σ → ∃ m, ∀ n, m ≤ n → stB M ρ p (σ n) = true
  | .ev p q => ∀ σ, M.FairBehavior σ → (p.all fun p => stB M ρ p (σ 0)) = true →
      ∃ n, stB M ρ q (σ n) = true
  | .invFrom p q => ∀ σ, M.FairBehavior σ → stB M ρ p (σ 0) = true → ∀ m, stB M ρ q (σ m) = true

theorem stB_iff {M : Model} {ρ : ValEnv} {p : Expr} {s : Val} :
    stB M ρ p s = true ↔ M.ev (stEnv ρ s) p = .ok (.bool true) := isTrue_iff

theorem spB_iff {M : Model} {ρ : ValEnv} {a : Expr} {s s' : Val} :
    spB M ρ a s s' = true ↔ M.ev (spEnv ρ s s') a = .ok (.bool true) := isTrue_iff

/-- **A goal states its formula.** -/
theorem Temp.shape_sound {M : Model} {φ : Temp} {g : Goal} {ρ : ValEnv} (h : φ.shape = some g)
    (hg : g.Holds M ρ) : ∀ σ, M.FairBehavior σ → φ.Sat M σ ρ true 0 := by
  intro σ hσ
  unfold Temp.shape at h
  split at h <;> cases h
  · next p => exact fun m _ => stB_iff.1 (hg σ hσ m)
  · next a =>
    intro m _
    simp only [Temp.Sat, ↓reduceIte]
    rcases hg σ hσ m with e | e
    · exact Or.inl e
    · exact Or.inr (spB_iff.1 e)
  · next q =>
    intro m _
    obtain ⟨n, hn, hq⟩ := hg σ hσ m rfl
    exact ⟨n, hn, stB_iff.1 hq⟩
  · next a =>
    intro m _
    obtain ⟨n, hn, hne, ha⟩ := hg σ hσ m
    refine ⟨n, hn, ?_⟩
    simp only [Temp.Sat, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hne, spB_iff.1 ha⟩
  · next p q =>
    intro m _
    simp only [Temp.Sat]
    by_cases hp : M.ev (stEnv ρ (σ m)) p = .ok (.bool true)
    · obtain ⟨n, hn, hq⟩ := hg σ hσ m (by simpa [Option.all] using stB_iff.2 hp)
      exact Or.inr ⟨n, hn, stB_iff.1 hq⟩
    · exact Or.inl hp
  · next p q =>
    intro m _
    simp only [Temp.Sat]
    by_cases hp : M.ev (stEnv ρ (σ m)) p = .ok (.bool true)
    · obtain ⟨n, hn, hq⟩ := hg σ hσ m (by simpa [Option.all] using stB_iff.2 hp)
      exact Or.inr ⟨n, hn, stB_iff.1 hq⟩
    · exact Or.inl hp
  · next p =>
    obtain ⟨m, hm⟩ := hg σ hσ
    exact ⟨m, Nat.zero_le _, fun n hn => stB_iff.1 (hm n hn)⟩
  · next q =>
    obtain ⟨n, hn⟩ := hg σ hσ rfl
    exact ⟨n, Nat.zero_le _, stB_iff.1 hn⟩
  · next p q =>
    simp only [Temp.Sat]
    by_cases hp : M.ev (stEnv ρ (σ 0)) p = .ok (.bool true)
    · obtain ⟨n, hn⟩ := hg σ hσ (by simpa [Option.all] using stB_iff.2 hp)
      exact Or.inr ⟨n, Nat.zero_le _, stB_iff.1 hn⟩
    · exact Or.inl hp
  · next p q =>
    simp only [Temp.Sat]
    by_cases hp : M.ev (stEnv ρ (σ 0)) p = .ok (.bool true)
    · exact Or.inr fun m _ => stB_iff.1 (hg σ hσ (stB_iff.2 hp) m)
    · exact Or.inl hp

/-- **The goals of a formula state it.** -/
theorem Temp.goals_sound {M : Model} {φ : Temp} : ∀ {ρ : ValEnv} {gs : List (ValEnv × Goal)},
    φ.goals M ρ = some gs → (∀ g ∈ gs, g.2.Holds M g.1) →
    ∀ σ, M.FairBehavior σ → φ.Sat M σ ρ true 0 := by
  induction φ with
  | and φ ψ ih1 ih2 =>
    intro ρ gs h hg σ hσ
    simp only [Temp.goals, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨ih1 ha (fun g hg' => hg g (List.mem_append_left _ hg')) σ hσ,
      ih2 hb (fun g hg' => hg g (List.mem_append_right _ hg')) σ hσ⟩
  | all x d φ ih =>
    intro ρ gs h hg σ hσ
    simp only [Temp.goals, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨vs, hvs, h⟩ := h
    refine ⟨vs, hvs, fun v hv => ?_⟩
    obtain ⟨g, hg1, hsub⟩ := allGoals_sound h v hv
    exact ih hg1 (fun g' hg' => hg g' (hsub g' hg')) σ hσ
  | _ =>
    intro ρ gs h hg σ hσ
    simp only [Temp.goals, Option.map_eq_some_iff] at h
    obtain ⟨g, hs, rfl⟩ := h
    exact Temp.shape_sound hs (hg _ List.mem_cons_self) σ hσ

/-! ## Leaving a region -/

/-- One liveness question: does a fair behaviour stay, from a state of `seeds` on, among the
states where `inR` holds, on steps where `edge` holds, while `recur` holds infinitely often?
`exitB` answers "no". -/
structure Exit where
  seeds : List Val
  inR : Val → Bool
  edge : Val → Val → Bool
  recur : Val → Bool

/-- The successors of `s` by each fairness action of the model. -/
def fairCs (M : Model) (s : Val) : List (List Val) := M.fairness.map fun a => succs M a.act s

/-- What `exitB` checks at a state `x` of the region `R`, ranked by `rk`: `x` is in the
region; `LevelOK` at each level of its rank; and each state-changing successor on an `edge`
step that stays in the region is in `R`, ranked no higher, and out of every class whose
action the step takes. -/
def exitAt (M : Model) (E : Exit) (R : VTree) (rk : Val → List Nat) (depth : Nat) (x : Val) :
    Bool :=
  let cs := fairCs M x
  let r := rk x
  E.inR x && decide (0 < r.length) && decide (r.length ≤ depth) &&
  (List.range r.length).all (levelB M.fairness cs (E.recur x) r x) &&
  (succs M M.next x).all fun x' =>
    StateEq.eq x' x || !E.edge x x' || !E.inR x' ||
      (R.mem x' && noUpB (rk x') r &&
        (List.range r.length).all (leaveB M.fairness.length cs r (rk x') x'))

/-- The seeds are in the region `R`, and `exitAt` at each state of `R`. -/
def exitB (M : Model) (E : Exit) (R : VTree) (rk : Val → List Nat) (depth : Nat) : Bool :=
  E.seeds.all (R.mem ·) && R.all (exitAt M E R rk depth)

/-- The sub-action condition at the states of `t`: wherever a fairness action is enabled, one
of its state-changing steps is a step of `next`. Linear in the states, where `closedB`'s
backward sweeps are not. -/
def subOn (M : Model) (t : VTree) : Bool :=
  t.all fun x =>
    let nx := succs M M.next x
    M.fairness.all fun a =>
      let l := succs M a.act x
      !enabledIn l x || l.any fun y => !StateEq.eq y x && memB y nx

theorem subOn_sound {M : Model} {t : VTree}
    (ht : ∀ s, Reachable M.Init M.Next s → s ∈ t.toList) (h : subOn M t = true) :
    M.SubAction := by
  intro s hs a ha hen
  simp only [Model.Fairness, List.mem_map] at ha
  obtain ⟨f, hf, rfl⟩ := ha
  have hx := VTree.all_sound h s (ht s hs)
  simp only [List.all_eq_true] at hx
  have h1 := hx f hf
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true] at h1
  rcases h1 with hd | ⟨y, hy, hne, hm⟩
  · have := enabledIn_succs.2 hen
    rw [hd] at this
    cases this
  · refine ⟨y, ⟨mem_succs.1 hy, fun e => ?_⟩, memB_iff.1 hm⟩
    rw [StateEq.eq_iff.2 e] at hne
    cases hne

theorem fairCs_get {M : Model} {s : Val} {i : Nat} {l : List Val}
    (h : (fairCs M s)[i]? = some l) :
    ∃ a, M.fairness[i]? = some a ∧ l = succs M a.act s ∧ M.Fairness[i]? = some (a.on M) := by
  simp only [fairCs, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha, rfl, by simp [Model.Fairness, ha]⟩

/-- **No fair behaviour stays.** -/
theorem exitB_sound {M : Model} {E : Exit} {R : VTree} {rk : Val → List Nat} {depth : Nat}
    (h : exitB M E R rk depth = true) (σ : Behavior Val) (hσ : M.FairBehavior σ) (k : Nat)
    (hk : σ k ∈ E.seeds)
    (hstay : ∀ m, k ≤ m → E.inR (σ m) = true ∧ (σ (m + 1) ≠ σ m → E.edge (σ m) (σ (m + 1)) = true))
    (hrec : ∀ j, ∃ m, m ≥ j ∧ E.recur (σ m) = true) : False := by
  simp only [exitB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hseed, hall⟩ := h
  have hat : ∀ x ∈ R.toList, exitAt M E R rk depth x = true := fun x hx => VTree.all_sound hall x hx
  -- What `exitAt` gives at a state of `R`.
  have hfacts : ∀ x ∈ R.toList, E.inR x = true ∧ 0 < (rk x).length ∧ (rk x).length ≤ depth ∧
      (∀ d, d < (rk x).length → levelB M.fairness (fairCs M x) (E.recur x) (rk x) x d = true) ∧
      ∀ x' ∈ succs M M.next x, x' ≠ x → E.edge x x' = true → E.inR x' = true →
        x' ∈ R.toList ∧ noUpB (rk x') (rk x) = true ∧
        ∀ d, d < (rk x).length →
          leaveB M.fairness.length (fairCs M x) (rk x) (rk x') x' d = true := by
    intro x hx
    have := hat x hx
    simp only [exitAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true'] at this
    obtain ⟨⟨⟨⟨hin, h0⟩, hd⟩, hlev⟩, hsucc⟩ := this
    refine ⟨hin, h0, hd, hlev, fun x' hx' hne he hi => ?_⟩
    rcases hsucc x' hx' with ((hq | hq) | hq) | ⟨⟨hm, hn⟩, hl⟩
    · exact absurd (StateEq.eq_iff.1 hq) hne
    · rw [he] at hq; cases hq
    · rw [hi] at hq; cases hq
    · exact ⟨VTree.mem_sound hm, hn, hl⟩
  -- The behaviour stays in `R`.
  have hin : ∀ m, k ≤ m → σ m ∈ R.toList := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => exact VTree.mem_sound (hseed _ hk)
    | succ d ih =>
      have ih := ih (by omega)
      show σ (k + d + 1) ∈ R.toList
      by_cases he : σ (k + d + 1) = σ (k + d)
      · rw [he]; exact ih
      · rcases hσ.2.1 (k + d) with hn | hn
        · exact ((hfacts _ ih).2.2.2.2 _ (mem_succs.2 hn) he ((hstay (k + d) (by omega)).2 he)
            (hstay (k + d + 1) (by omega)).1).1
        · exact absurd hn he
  let X : ExitRep M.Next M.Fairness (· ∈ R.toList) (E.recur · = true) (E.edge · · = true)
      (· = ·) (· ∈ R.toList) :=
    { depth, rk, tag := tagOf M.fairness.length
      level := by
        rintro s x rfl hx -
        obtain ⟨-, h0, hd, hlev, -⟩ := hfacts s hx
        refine ⟨h0, hd, fun d hdl => ?_⟩
        have hl := levelB_sound (hlev d hdl)
        unfold LevelOK
        split at hl
        · next ht =>
          rw [ht]
          exact ⟨hl.1, fun hr => by rw [hr] at hl; cases hl.2⟩
        · next i ht =>
          rw [ht]
          obtain ⟨a, l, ha, hl', hcase⟩ := hl
          obtain ⟨a', ha', rfl, hF⟩ := fairCs_get hl'
          cases ha.symm.trans ha'
          refine ⟨a.on M, hF, ?_⟩
          by_cases hd' : d + 1 = (rk s).length
          · simp only [hd', ↓reduceIte] at hcase ⊢
            exact enabledIn_succs.1 hcase
          · simp only [hd', ↓reduceIte] at hcase ⊢
            exact ⟨hcase.1, fun he => by rw [enabledIn_succs.2 he] at hcase; cases hcase.2⟩
      step := by
        rintro s x s' rfl hx - hs' hn hne hedge
        obtain ⟨-, -, -, -, hsucc⟩ := hfacts s hx
        obtain ⟨hr', hnu, hlv⟩ := hsucc s' (mem_succs.2 hn) hne hedge (hfacts s' hs').1
        refine ⟨s', rfl, hr', noUpB_sound hnu, fun d i a hd htag ha hact => ?_⟩
        have hi : i < (fairCs M s).length := by
          simp only [fairCs, List.length_map]
          have := (List.getElem?_eq_some_iff.1 ha).1
          simpa [Model.Fairness] using this
        have hl : (fairCs M s)[i]? = some (fairCs M s)[i] := List.getElem?_eq_getElem hi
        obtain ⟨b, hb, hlb, hF⟩ := fairCs_get hl
        rw [hF] at ha
        cases ha
        refine leaveB_sound (hlv d hd) htag hl ?_
        rw [hlb]
        exact mem_succs.2 hact }
  exact fair_exit X σ hσ.2.1 hσ.2.2 k (σ k) ⟨rfl, hin k (Nat.le_refl _)⟩
    (fun m hm => ⟨hin m hm, (hstay m hm).2⟩) hrec

/-! ## The goals, checked on the reachable states -/

/-- Every initial state, and every successor of a state of `t`, is in `t`. -/
def coversB (M : Model) (t : VTree) : Bool :=
  (M.evA (fun _ => none) M.init).1.all (t.mem ·) &&
    t.all fun s => (succs M M.next s).all (t.mem ·)

theorem coversB_sound {M : Model} {t : VTree} (h : coversB M t = true) :
    ∀ s, Reachable M.Init M.Next s → s ∈ t.toList := by
  simp only [coversB, Bool.and_eq_true, List.all_eq_true] at h
  intro s hs
  induction hs with
  | init hi => exact VTree.mem_sound (h.1 _ hi)
  | step _ hn ih =>
    rcases hn with hn | rfl
    · exact VTree.mem_sound ((List.all_eq_true.1 (VTree.all_sound h.2 _ ih)) _ (mem_succs.2 hn))
    · exact ih

/-- The question a liveness goal asks, on the states `S` (every reachable state). -/
def Goal.exit (M : Model) (ρ : ValEnv) (S : List Val) : Goal → Option Exit
  | .leads p q => some { seeds := S.filter fun s => (p.all fun p => stB M ρ p s) && !stB M ρ q s
                         inR := fun s => !stB M ρ q s, edge := fun _ _ => true
                         recur := fun _ => true }
  | .inf a => some { seeds := S, inR := fun _ => true, edge := fun s s' => !spB M ρ a s s'
                     recur := fun _ => true }
  | .stab p => some { seeds := S, inR := fun _ => true, edge := fun _ _ => true
                      recur := fun s => !stB M ρ p s }
  | .ev p q => some { seeds := (M.evA (fun _ => none) M.init).1.filter fun s =>
                        (p.all fun p => stB M ρ p s) && !stB M ρ q s
                      inR := fun s => !stB M ρ q s, edge := fun _ _ => true
                      recur := fun _ => true }
  | _ => none

/-- The region of an `Exit` (the states reachable from its seeds on its steps, within it) and
the ranks of `Pipeline.Scc` on it. Not trusted: `exitB` checks them. `fuel` bounds the
search's depth. -/
def exitHints (M : Model) (E : Exit) (fuel : Nat) : VTree × (Val → List Nat) × Nat :=
  let seeds := E.seeds.filter E.inR
  let succ := fun x => (succs M M.next x).filter fun x' => E.edge x x' && E.inR x'
  -- Seeds that come sorted (from the states' tree) start a balanced tree: inserting them one
  -- by one into `Tree.search`'s unbalanced tree costs quadratic time.
  let sorted := (seeds.zip seeds.tail).all fun (a, b) => Val.cmp a b == .lt
  let R := if sorted then Tree.bfs Val.cmp succ fuel seeds (Tree.ofList seeds)
    else Tree.search Val.cmp succ seeds fuel
  let S := R.toList
  let n := S.length
  let ix := indexIn Val.cmp (indexTree S) n
  -- each state's successors and fairness successors, evaluated once
  let nodes := S.map fun x =>
    let cs := fairCs M x
    (((succs M M.next x).filter fun x' =>
        !StateEq.eq x' x && E.edge x x' && E.inR x' && decide (ix x' < n)).map fun x' =>
          (ix x', holders x' cs),
      cs.map (enabledIn · x))
  let g : Scc.Graph :=
    { strong := M.fairness.map (·.strong)
      edges := (nodes.map (·.1)).toArray
      enabled := (nodes.map (·.2)).toArray
      recs := (S.map E.recur).toArray }
  let rks := Scc.ranks g (Array.replicate n true)
  (R, fun x => rks.getD (ix x) [], M.fairness.length + 1)

/-- `exitB` with the hints `exitHints` computes. -/
def exitOn (M : Model) (E : Exit) (fuel : Nat) : Bool :=
  match exitHints M E fuel with
  | (R, rk, depth) => exitB M E R rk depth

theorem exitOn_sound {M : Model} {E : Exit} {fuel : Nat} (h : exitOn M E fuel = true)
    (σ : Behavior Val) (hσ : M.FairBehavior σ) (k : Nat) (hk : σ k ∈ E.seeds)
    (hstay : ∀ m, k ≤ m → E.inR (σ m) = true ∧ (σ (m + 1) ≠ σ m → E.edge (σ m) (σ (m + 1)) = true))
    (hrec : ∀ j, ∃ m, m ≥ j ∧ E.recur (σ m) = true) : False :=
  exitB_sound h σ hσ k hk hstay hrec

/-- The states reachable from the initial states where `p` holds, searched; and `q` at each.
The search is not trusted: the check asks that its states hold those initial states and are
closed under `next`. -/
def invFromB (M : Model) (ρ : ValEnv) (p q : Expr) (fuel : Nat) : Bool :=
  let inits := (M.evA (fun _ => none) M.init).1.filter (stB M ρ p)
  let R : VTree := Tree.search Val.cmp (succs M M.next) inits fuel
  inits.all (R.mem ·) && R.all fun s => stB M ρ q s && (succs M M.next s).all (R.mem ·)

theorem invFromB_sound {M : Model} {ρ : ValEnv} {p q : Expr} {fuel : Nat}
    (h : invFromB M ρ p q fuel = true) : (Goal.invFrom p q).Holds M ρ := by
  simp only [invFromB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hi, hR⟩ := h
  intro σ hσ hp
  have hin : ∀ m, σ m ∈ (Tree.search Val.cmp (succs M M.next)
      ((M.evA (fun _ => none) M.init).1.filter (stB M ρ p)) fuel).toList := by
    intro m
    induction m with
    | zero => exact VTree.mem_sound (hi _ (List.mem_filter.2 ⟨hσ.1, hp⟩))
    | succ m ih =>
      have hx := VTree.all_sound hR _ ih
      simp only [Bool.and_eq_true, List.all_eq_true] at hx
      rcases hσ.2.1 m with hn | he
      · exact VTree.mem_sound (hx.2 _ (mem_succs.2 hn))
      · rw [he]; exact ih
  intro m
  have hx := VTree.all_sound hR _ (hin m)
  simp only [Bool.and_eq_true] at hx
  exact hx.1

/-- Check both polarities before using a truth test. Use the actual binder
environment and all searched states, including for initial implications.
For a step, inspect every explicit Next edge. An implicit stutter has its
truth value from the temporal operator and needs no predicate evaluation. -/
def goalDefined (M : Model) (t : VTree) (g : ValEnv × Goal) : Bool :=
  let (ρ, goal) := g
  let state := fun p => t.all fun s => M.ev (stEnv ρ s) p matches .ok (.bool _)
  match goal with
  | .inv p | .stab p => state p
  | .leads p q | .ev p q => p.all state && state q
  | .invFrom p q => state p && state q
  | .stepInv a | .inf a => t.all fun s =>
      (succs M M.next s).all fun u => M.ev (spEnv ρ s u) a matches .ok (.bool _)

/-- The Boolean search is private to the checked entry point below. -/
private def checkDefinedGoal (M : Model) (t : VTree) (fuel : Nat) : ValEnv × Goal → Bool
  | (ρ, .inv p) => t.all (stB M ρ p)
  | (ρ, .stepInv a) => t.all fun s =>
    (succs M M.next s).all fun s' => StateEq.eq s' s || spB M ρ a s s'
  | (ρ, .invFrom p q) => invFromB M ρ p q fuel
  | (ρ, g) => match g.exit M ρ t.toList with
    | some E => exitOn M E fuel
    | none => false

def checkGoal (M : Model) (t : VTree) (fuel : Nat) (g : ValEnv × Goal) : Bool :=
  goalDefined M t g && checkDefinedGoal M t fuel g

theorem checkGoal_sound {M : Model} {t : VTree} {fuel : Nat} {ρ : ValEnv} {g : Goal}
    (ht : ∀ s, Reachable M.Init M.Next s → s ∈ t.toList) (h : checkGoal M t fuel (ρ, g) = true) :
    g.Holds M ρ := by
  have h := (Bool.and_eq_true _ _).mp h |>.2
  have hreach : ∀ σ, M.FairBehavior σ → ∀ m, σ m ∈ t.toList :=
    fun σ hσ m => ht _ (reachable_of_behavior hσ.1 hσ.2.1 m)
  cases g with
  | inv p => exact fun σ hσ m => VTree.all_sound h _ (hreach σ hσ m)
  | stepInv a =>
    intro σ hσ m
    have hs := List.all_eq_true.1 (VTree.all_sound h _ (hreach σ hσ m))
    rcases hσ.2.1 m with hn | he
    · rcases Bool.or_eq_true _ _ ▸ hs _ (mem_succs.2 hn) with hq | hq
      · exact Or.inl (StateEq.eq_iff.1 hq)
      · exact Or.inr hq
    · exact Or.inl he
  | leads p q =>
    simp only [checkDefinedGoal, Goal.exit] at h
    intro σ hσ m hp
    refine Classical.byContradiction fun hno => ?_
    have hq : ∀ n, m ≤ n → stB M ρ q (σ n) = false := fun n hn =>
      Bool.eq_false_iff.2 fun hq => hno ⟨n, hn, hq⟩
    exact exitOn_sound h σ hσ m
      (List.mem_filter.2 ⟨hreach σ hσ m, by simp [hp, hq m (Nat.le_refl _)]⟩)
      (fun n hn => ⟨by simp [hq n hn], fun _ => rfl⟩) (fun j => ⟨j, Nat.le_refl _, rfl⟩)
  | inf a =>
    simp only [checkDefinedGoal, Goal.exit] at h
    intro σ hσ m
    refine Classical.byContradiction fun hno => ?_
    have ha : ∀ n, m ≤ n → σ (n + 1) ≠ σ n → spB M ρ a (σ n) (σ (n + 1)) = false :=
      fun n hn hne => Bool.eq_false_iff.2 fun ha => hno ⟨n, hn, hne, ha⟩
    exact exitOn_sound h σ hσ m
      (hreach σ hσ m) (fun n hn => ⟨rfl, fun hne => by simp [ha n hn hne]⟩)
      (fun j => ⟨j, Nat.le_refl _, rfl⟩)
  | stab p =>
    simp only [checkDefinedGoal, Goal.exit] at h
    intro σ hσ
    refine Classical.byContradiction fun hno => ?_
    have hp : ∀ j, ∃ n, n ≥ j ∧ stB M ρ p (σ n) = false := fun j =>
      Classical.byContradiction fun hj => hno ⟨j, fun n hn =>
        Classical.byContradiction fun hn' => hj ⟨n, hn, Bool.eq_false_iff.2 hn'⟩⟩
    exact exitOn_sound h σ hσ 0
      (hreach σ hσ 0) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun j => let ⟨n, hn, hpn⟩ := hp j; ⟨n, hn, by simp [hpn]⟩)
  | ev p q =>
    simp only [checkDefinedGoal, Goal.exit] at h
    intro σ hσ hp
    refine Classical.byContradiction fun hno => ?_
    have hq : ∀ n, stB M ρ q (σ n) = false := fun n =>
      Bool.eq_false_iff.2 fun hqn => hno ⟨n, hqn⟩
    exact exitOn_sound h σ hσ 0 (List.mem_filter.2 ⟨hσ.1, by simp [hp, hq 0]⟩)
      (fun n _ => ⟨by simp [hq n], fun _ => rfl⟩) (fun j => ⟨j, Nat.le_refl _, rfl⟩)
  | invFrom p q => exact invFromB_sound h

/-- The goals of a property on states `t` already known to hold every reachable state. -/
def checkPropIn (M : Model) (t : VTree) (fuel : Nat) (φ : Temp) : Bool :=
  match φ.goals M (fun _ => none) with
  | some gs => gs.all (checkGoal M t fuel)
  | none => false

/-- A successful check never relies on a failed evaluation to remove a
trigger, even in a conjunction or under a quantified binder. -/
theorem checkPropIn_defined {M : Model} {t : VTree} {fuel : Nat} {φ : Temp}
    (h : checkPropIn M t fuel φ = true) :
    ∃ gs, φ.goals M (fun _ => none) = some gs ∧ ∀ g ∈ gs, goalDefined M t g = true := by
  unfold checkPropIn at h
  split at h
  · next gs hgs =>
    refine ⟨gs, hgs, ?_⟩
    intro g hg
    have hg' := List.all_eq_true.1 h g hg
    exact ((Bool.and_eq_true _ _).mp hg').1
  · cases h

/-- **A property, checked**: the states of `t` hold every reachable state, and every goal of
the formula holds on them. -/
def checkProp (M : Model) (t : VTree) (fuel : Nat) (φ : Temp) : Bool :=
  coversB M t && checkPropIn M t fuel φ

theorem checkPropIn_sound {M : Model} {t : VTree} {fuel : Nat} {φ : Temp}
    (ht : ∀ s, Reachable M.Init M.Next s → s ∈ t.toList) (h : checkPropIn M t fuel φ = true) :
    φ.Holds M := by
  unfold checkPropIn at h
  split at h
  · next gs hgs =>
    exact Temp.goals_sound hgs (fun g hg => checkGoal_sound ht (List.all_eq_true.1 h g hg))
  · cases h

theorem checkProp_sound {M : Model} {t : VTree} {fuel : Nat} {φ : Temp}
    (h : checkProp M t fuel φ = true) : φ.Holds M := by
  simp only [checkProp, Bool.and_eq_true] at h
  exact checkPropIn_sound (coversB_sound h.1) h.2

/-- A property, for the compiler: the reachable states from the untrusted search. -/
def verifyPropN (M : Model) (φ : Temp) : Bool :=
  match searchSorted M with
  | .ok S => checkProp M (Tree.ofList S) (S.length + 1) φ
  | .error _ => false

/-- A property, for the kernel. `fuel` bounds the searches' depth. -/
def verifyPropK (M : Model) (φ : Temp) (fuel : Nat := 1000) : Bool :=
  checkProp M (SearchK.search M fuel) fuel φ

theorem verifyPropN_sound {M : Model} {φ : Temp} (h : verifyPropN M φ = true) : φ.Holds M := by
  unfold verifyPropN at h
  split at h
  · exact checkProp_sound h
  · cases h

theorem verifyPropK_sound {M : Model} {φ : Temp} {fuel : Nat} (h : verifyPropK M φ fuel = true) :
    φ.Holds M :=
  checkProp_sound h

end Pipeline
