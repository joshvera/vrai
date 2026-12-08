import Composed.EffectLift

/-!
# Log-directed replay

Trace validation checks a logged line against the model. `replay h M x` runs `x` on a state that
carries the wire log still to be matched: each operation runs its handler, keeps only the
outcomes whose result is the next logged entry, and consumes it. An operation's own outcomes are
all computed; the log prunes what continues after it.

* `run_replay`: a replayed run from `(s, L)` is exactly a logged run of `x` whose encoded log is a
  prefix of `L`, with the rest of `L` left over.
* A `Line` names the action, its encoded operations, and optionally an observation of the
  state after (RFD0008's `state?`, read through a `view`). `WStep` is what a line means; a line
  always ends well, so accepted logs are reachable model behaviours (`steps_reach`).
* `verdict` folds a frontier of states over a log of lines with `Act.eval`. It answers `none` if
  a search gave up (more fuel may help) and is otherwise exact (`verdict_exact`), so an empty
  answer is a rejection. `checkLines_complete`: with enough fuel and listed handlers every
  behaviour is found.
* `verdict_accepts`, **the driver theorem**: a driver whose handler simulates the model's
  (`HSim`) writes only logs the verdict accepts, from a related state.
* `countHeads_log` runs the validator on a two-line log in the kernel.

A log is wire data: a list of entries of a type `W : Type` with decidable equality. Events live
in `Type 1`, since an event carries its result type, so they cannot be part of a step-layer
state. The effect supplies an injective encoding `enc : Event E ε → W` (`Matcher`), so a wire
line determines the events behind it (`wStep_iff`).
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α β : Type}

/-- How events are written to the wire. -/
structure Matcher (E : Type → Type) (ε W : Type) where
  enc : Event E ε → W
  /-- The wire keeps every event apart, so a wire log determines the events behind it. -/
  enc_inj : ∀ ev ev', enc ev = enc ev' → ev = ev'

variable {W : Type} [DecidableEq W]

/-- Step-layer programs leave the log alone: the first-projection lens. -/
abbrev keepL : Lift (σ × List W) σ ε := (Lens.fst σ (List W)).lift ε

/-- The head of the log, if it is the call `c` with result `x`; then the rest of the log. -/
def popIf (M : Matcher E ε W) (c : E β) (x : Except ε β) : List W → Option (List W)
  | w :: rest => if w = M.enc ⟨c, x⟩ then some rest else none
  | [] => none

theorem popIf_eq (M : Matcher E ε W) (c : E β) (x : Except ε β) (L rest : List W) :
    popIf M c x L = some rest ↔ L = M.enc ⟨c, x⟩ :: rest := by
  cases L with
  | nil => simp [popIf]
  | cons ev L =>
    simp only [popIf, List.cons.injEq]
    by_cases ht : ev = M.enc ⟨c, x⟩
    · simp [ht]
    · simp [ht]

/-- During the call `c`, an error ends the call: keep it only if it is the logged result. -/
def errL (M : Matcher E ε W) (c : E β) : Lift (σ × List W) σ ε where
  get := Prod.fst
  ok r s := (s, r.2)
  err r e s := (popIf M c (.error e) r.2).map (s, ·)
  get_ok _ _ := rfl
  ok_ok _ _ _ := rfl
  ok_get _ := rfl
  err_ok _ _ := rfl

/-- After the call `c` returns `b`, keep the run only if that is the logged result. -/
def popOk (M : Matcher E ε W) (c : E β) (b : β) : Act (σ × List W) ε β :=
  .step fun r => .list ((popIf M c (.ok b) r.2).toList.map fun rest => .ok b (r.1, rest))

/-- The replay handler: run the operation's handler on the model's state, matched against the
log. -/
def repH (h : Handler E σ ε) (M : Matcher E ε W) : Handler E (σ × List W) ε :=
  fun β c => Act.bind (Act.liftAct (errL M c) (h β c)) (popOk M c)

theorem run_repH (h : Handler E σ ε) (M : Matcher E ε W) (c : E β) (r : σ × List W)
    (o' : Out (σ × List W) ε β) :
    (repH h M β c).Run r o' ↔
      ∃ o rest, (h β c).Run r.1 o ∧ r.2 = M.enc ⟨c, o.toExcept⟩ :: rest ∧
        o' = o.mapState (·, rest) := by
  unfold repH
  rw [Act.run_bind]
  constructor
  · rintro (⟨b, r₁, h₁, h₂⟩ | ⟨e, r₁, h₁, rfl⟩)
    · obtain ⟨o, ho, he⟩ := (Act.run_liftAct _ _ _ _).1 h₁
      cases o with
      | err e s => simp [Lift.out] at he
      | ok b' s₁ =>
        simp only [Lift.out, errL, Option.some.injEq, Out.ok.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have h₂' := Act.run_step.1 h₂
        simp only [Dom.Mem, List.mem_map, Option.mem_toList] at h₂'
        obtain ⟨rest, hp, rfl⟩ := h₂'
        exact ⟨.ok _ s₁, rest, ho, (popIf_eq M c _ _ _).1 hp, rfl⟩
    · obtain ⟨o, ho, he⟩ := (Act.run_liftAct _ _ _ _).1 h₁
      cases o with
      | ok b s => simp [Lift.out] at he
      | err e' s₁ =>
        simp only [Lift.out, errL] at he
        cases hp : popIf M c (.error e') r.2 with
        | none => simp [hp] at he
        | some rest =>
          simp only [hp, Option.map_some, Option.some.injEq, Out.err.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨.err e' s₁, rest, ho, (popIf_eq M c _ _ _).1 hp, rfl⟩
  · rintro ⟨o, rest, ho, hL, rfl⟩
    have hp := (popIf_eq M c o.toExcept r.2 rest).2 hL
    cases o with
    | ok b s₁ =>
      refine Or.inl ⟨b, (s₁, r.2), (Act.run_liftAct _ _ _ _).2 ⟨_, ho, rfl⟩, ?_⟩
      refine Act.run_step.2 ?_
      simp only [Out.toExcept] at hp
      simp only [hp, Dom.Mem, Option.toList, List.map_cons, List.map_nil,
        List.mem_singleton, Out.mapState]
    | err e s₁ =>
      refine Or.inr ⟨e, (s₁, rest), (Act.run_liftAct _ _ _ _).2 ⟨_, ho, ?_⟩, rfl⟩
      simp only [Out.toExcept] at hp
      simp [Lift.out, errL, hp]

theorem toExcept_mapState {σ' : Type} (f : σ → σ') (o : Out σ ε α) :
    (o.mapState f).toExcept = o.toExcept := by
  cases o <;> rfl

/-- Step-layer parts run on the model's part of the state. -/
abbrev liftP {α : Type} (x : Prog E σ ε α) : Prog E (σ × List W) ε α := inWorld (List W) x

/-- **Log-directed replay** of `x` under `h`. -/
def replay (h : Handler E σ ε) (M : Matcher E ε W) (x : Prog E σ ε α) :
    Act (σ × List W) ε α :=
  handle (repH h M) (liftP x)

/-- `y` runs `x` on the model's part of the state. `liftP` is one such program; the extra
`pure` case lets loops unfold (`again` returns a plain `pure`). -/
inductive Sim : {α : Type} → Prog E σ ε α → Prog E (σ × List W) ε α → Prop
  | act {α : Type} (x : Act σ ε α) : Sim (.act x) (.act (Act.liftAct keepL x))
  | pure {α : Type} (a : α) : Sim (.act (Act.pure a)) (.act (Act.pure a))
  | op {α : Type} (c : E α) : Sim (.op c) (.op c)
  | bind {α β : Type} {x : Prog E σ ε α} {y : Prog E (σ × List W) ε α}
      {f : α → Prog E σ ε β} {g : α → Prog E (σ × List W) ε β}
      (hx : Sim x y) (hf : ∀ a, Sim (f a) (g a)) : Sim (.bind x f) (.bind y g)
  | loop {α β : Type} {k : α → Prog E σ ε (α ⊕ β)} {k' : α → Prog E (σ × List W) ε (α ⊕ β)}
      (hk : ∀ a, Sim (k a) (k' a)) (a : α) : Sim (.loop k a) (.loop k' a)

theorem sim_again {k : α → Prog E σ ε (α ⊕ β)} {k' : α → Prog E (σ × List W) ε (α ⊕ β)}
    (hk : ∀ a, Sim (k a) (k' a)) (r : α ⊕ β) : Sim (again k r) (again k' r) := by
  cases r with
  | inl a => exact Sim.loop hk a
  | inr b => exact Sim.pure b

theorem sim_liftP : ∀ {α : Type} (x : Prog E σ ε α), Sim x (liftP (W := W) x)
  | _, .act x => Sim.act x
  | _, .op c => Sim.op c
  | _, .bind x f => Sim.bind (sim_liftP x) (fun a => sim_liftP (f a))
  | _, .loop k a => Sim.loop (fun a => sim_liftP (k a)) a

/-- A replayed run is a logged run. -/
theorem runL_of_replay {h : Handler E σ ε} {M : Matcher E ε W} {α : Type}
    {y : Prog E (σ × List W) ε α} {r : σ × List W} {tr' : List (Event E ε)}
    {o' : Out (σ × List W) ε α} (hr : RunL (repH h M) y r tr' o') :
    ∀ x, Sim x y → ∃ tr rest o, r.2 = tr.map M.enc ++ rest ∧ RunL h x r.1 tr o ∧
      o' = o.mapState (·, rest) := by
  induction hr with
  | @act α y r o' hy =>
    intro x hs
    cases hs with
    | act x =>
      obtain ⟨o, ho, rfl⟩ := (Act.run_zoom (Lens.fst σ (List W)) x r o').1 hy
      exact ⟨[], r.2, o, rfl, RunL.act ho, rfl⟩
    | pure a =>
      rw [Act.run_pure] at hy
      subst hy
      exact ⟨[], r.2, .ok a r.1, rfl, RunL.act (Act.run_pure.2 rfl), rfl⟩
  | @op α c r o' hc =>
    intro x hs
    cases hs
    obtain ⟨o, rest, ho, hL, rfl⟩ := (run_repH h M c r o').1 hc
    exact ⟨[⟨c, o.toExcept⟩], rest, o, hL, RunL.op ho, rfl⟩
  | bindOk _ _ ih₁ ih₂ =>
    intro x hs
    cases hs with
    | bind hx hf =>
      obtain ⟨tr₁, rest₁, o₁, hL₁, h₁, he₁⟩ := ih₁ _ hx
      cases o₁ with
      | err _ _ => simp [Out.mapState] at he₁
      | ok a₁ s₁ =>
        simp only [Out.mapState, Out.ok.injEq] at he₁
        obtain ⟨rfl, rfl⟩ := he₁
        obtain ⟨tr₂, rest, o, hL₂, h₂, rfl⟩ := ih₂ _ (hf _)
        exact ⟨tr₁ ++ tr₂, rest, o, by rw [hL₁, show rest₁ = _ from hL₂, List.map_append, List.append_assoc],
          RunL.bindOk h₁ h₂, rfl⟩
  | bindErr _ ih =>
    intro x hs
    cases hs with
    | bind hx hf =>
      obtain ⟨tr, rest, o, hL, h₁, he⟩ := ih _ hx
      cases o with
      | ok _ _ => simp [Out.mapState] at he
      | err e s₁ =>
        simp only [Out.mapState, Out.err.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨tr, rest, .err _ s₁, hL, RunL.bindErr h₁, rfl⟩
  | loop _ ih =>
    intro x hs
    cases hs with
    | loop hk =>
      obtain ⟨tr, rest, o, hL, h₁, rfl⟩ := ih _ (Sim.bind (hk _) (sim_again hk))
      exact ⟨tr, rest, o, hL, RunL.loop h₁, rfl⟩

/-- A logged run replays against any log it is a prefix of. -/
theorem replay_of_runL {h : Handler E σ ε} (M : Matcher E ε W) {α : Type} {x : Prog E σ ε α}
    {s : σ} {tr : List (Event E ε)} {o : Out σ ε α} (hr : RunL h x s tr o) :
    ∀ (rest : List W) (y : Prog E (σ × List W) ε α), Sim x y →
      RunL (repH h M) y (s, tr.map M.enc ++ rest) tr (o.mapState (·, rest)) := by
  induction hr with
  | @act α x s o hx =>
    intro rest y hs
    cases hs with
    | act x => exact RunL.act ((Act.run_zoom (Lens.fst σ (List W)) x _ _).2 ⟨o, hx, rfl⟩)
    | pure a =>
      rw [Act.run_pure] at hx
      subst hx
      exact RunL.act (Act.run_pure.2 rfl)
  | @op α c s o hc =>
    intro rest y hs
    cases hs
    have h₁ := RunL.op (h := repH h M)
      ((run_repH h M c (s, M.enc ⟨c, o.toExcept⟩ :: rest) _).2 ⟨o, rest, hc, rfl, rfl⟩)
    rw [toExcept_mapState] at h₁
    exact h₁
  | bindOk _ _ ih₁ ih₂ =>
    intro rest y hs
    cases hs with
    | bind hx hf =>
      rw [List.map_append, List.append_assoc]
      exact RunL.bindOk (ih₁ _ _ hx) (ih₂ rest _ (hf _))
  | bindErr _ ih =>
    intro rest y hs
    cases hs with
    | bind hx hf => exact RunL.bindErr (ih rest _ hx)
  | loop _ ih =>
    intro rest y hs
    cases hs with
    | loop hk => exact RunL.loop (ih rest _ (Sim.bind (hk _) (sim_again hk)))

/-- **What a replay is.** A replayed run from `(s, L)` is a logged run of `x` from `s` whose log
is a prefix of `L`; the rest of `L` is left over. -/
theorem run_replay (h : Handler E σ ε) (M : Matcher E ε W) (x : Prog E σ ε α) (s : σ)
    (L : List W) (o' : Out (σ × List W) ε α) :
    (replay h M x).Run (s, L) o' ↔
      ∃ tr rest o, L = tr.map M.enc ++ rest ∧ RunL h x s tr o ∧ o' = o.mapState (·, rest) := by
  unfold replay
  rw [run_handle]
  constructor
  · rintro ⟨tr', hr⟩
    exact runL_of_replay hr x (sim_liftP x)
  · rintro ⟨tr, rest, o, rfl, hr, rfl⟩
    exact ⟨tr, replay_of_runL M hr rest _ (sim_liftP x)⟩

theorem state_mapState {σ' : Type} (f : σ → σ') (o : Out σ ε α) :
    (o.mapState f).state = f o.state := by
  cases o <;> rfl

/-- A whole line: the replay consumed the wire log. -/
theorem replay_end (h : Handler E σ ε) (M : Matcher E ε W) (x : Prog E σ ε α) (s : σ)
    (w : List W) (o' : Out (σ × List W) ε α) (ho : o'.state.2 = []) :
    (replay h M x).Run (s, w) o' ↔
      ∃ tr o, w = tr.map M.enc ∧ RunL h x s tr o ∧ o' = o.mapState (·, []) := by
  rw [run_replay]
  constructor
  · rintro ⟨tr, rest, o, hL, hr, rfl⟩
    rw [state_mapState] at ho
    simp only at ho
    subst ho
    rw [List.append_nil] at hL
    exact ⟨tr, o, hL, hr, rfl⟩
  · rintro ⟨tr, o, rfl, hr, rfl⟩
    exact ⟨tr, [], o, (List.append_nil _).symm, hr, rfl⟩

/-! ## Lines -/

/-- One line of a wire log: the action, its operations as written to the wire, and optionally
what was observed of the state after. A line always ends well: an operation that can fail
returns its failure as a result (an `Except` in its result type), which the action handles, so
every accepted line is a step of the model (`wStep_lStep`). A run that ends in an error `ε`
(a model assertion, a handler fault) is never a line. -/
structure Line (Lab W Ob : Type) where
  lab : Lab
  ops : List W
  obs : Option Ob := none

variable {Lab Ob : Type} [DecidableEq Ob]

/-- The line's observation agrees with the state `s'`. -/
def Line.accepts (view : σ → Ob) (ln : Line Lab W Ob) (s' : σ) : Bool :=
  match ln.obs with
  | none => true
  | some b => decide (view s' = b)

theorem accepts_congr {σ' : Type} {view : σ → Ob} {view' : σ' → Ob} (ln : Line Lab W Ob) {s : σ}
    {s'' : σ'} (hv : view s = view' s'') : ln.accepts view s = ln.accepts view' s'' := by
  unfold Line.accepts; rw [hv]

/-- What a line means: action `ln.lab` ran from `s`, performed operations whose encoding is
`ln.ops`, ended well in `s'`, and `s'` looks as `ln.obs` says. -/
def WStep (h : Handler E σ ε) (M : Matcher E ε W) (acts : Lab → Prog E σ ε α) (view : σ → Ob)
    (s : σ) (ln : Line Lab W Ob) (s' : σ) : Prop :=
  ∃ tr a, ln.ops = tr.map M.enc ∧ RunL h (acts ln.lab) s tr (.ok a s') ∧
    ln.accepts view s' = true

theorem map_inj.{u, v} {τ : Type u} {τ' : Type v} {f : τ → τ'} (hf : ∀ a b, f a = f b → a = b) :
    ∀ l l' : List τ, l.map f = l'.map f → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a b h.1, map_inj hf l l' h.2]

/-- Because the encoding is injective, a wire line is exactly its logged step. -/
theorem wStep_iff (h : Handler E σ ε) (M : Matcher E ε W) (acts : Lab → Prog E σ ε α)
    (view : σ → Ob) (s s' : σ) (l : Lab) (tr : List (Event E ε)) (ob : Option Ob) :
    WStep h M acts view s ⟨l, tr.map M.enc, ob⟩ s' ↔
      LStep h acts s (l, tr) s' ∧ ∀ b, ob = some b → view s' = b := by
  have key : (Line.accepts view ⟨l, tr.map M.enc, ob⟩ s' = true ↔
      ∀ b, ob = some b → view s' = b) := by
    cases ob <;> simp [Line.accepts]
  constructor
  · rintro ⟨tr', a, hw, hr, ha⟩
    have : tr = tr' := map_inj M.enc_inj tr tr' hw
    subst this
    exact ⟨⟨a, hr⟩, key.1 ha⟩
  · rintro ⟨⟨a, hr⟩, ha⟩
    exact ⟨tr, a, rfl, hr, key.2 ha⟩

/-- **Every accepted line is a step of the model.** -/
theorem wStep_lStep {h : Handler E σ ε} {M : Matcher E ε W} {acts : Lab → Prog E σ ε α}
    {view : σ → Ob} {s s' : σ} {ln : Line Lab W Ob} (hw : WStep h M acts view s ln s') :
    ∃ tr, LStep h acts s (ln.lab, tr) s' :=
  let ⟨tr, a, _, hr, _⟩ := hw
  ⟨tr, a, hr⟩

/-- **Accepted logs stay in the checked state space**: their end states are reachable in the
handled system, which is what the model checker explores. -/
theorem steps_reach {h : Handler E σ ε} {M : Matcher E ε W} {acts : Lab → Prog E σ ε α}
    {view : σ → Ob} {s s' : σ} {lines : List (Line Lab W Ob)}
    (hs : Steps (WStep h M acts view) s lines s') :
    Reach (fun t t' => ∃ l, (handle h (acts l)).toTransition t t') s s' := by
  induction hs with
  | refl s => exact Reach.refl s
  | step h₁ _ ih =>
    obtain ⟨tr, a, hr⟩ := wStep_lStep h₁
    exact Reach.step ⟨_, a, run_of_runL hr⟩ ih

/-- A step of the handled system is a line with no observation. -/
theorem wStep_of_lStep (h : Handler E σ ε) (M : Matcher E ε W) (acts : Lab → Prog E σ ε α)
    (view : σ → Ob) {s s' : σ} {l : Lab} {tr : List (Event E ε)}
    (hl : LStep h acts s (l, tr) s') : WStep h M acts view s ⟨l, tr.map M.enc, none⟩ s' :=
  let ⟨_, hr⟩ := hl
  ⟨tr, _, rfl, hr, rfl⟩

/-! ## Checking one line -/

/-- The model state of a found outcome that ended well, consumed the whole log, and that `acc`
accepts. -/
def endState (acc : σ → Bool) : Option (Out (σ × List W) ε α) → Option σ
  | some (.ok _ (s', [])) => if acc s' then some s' else none
  | _ => none

theorem endState_eq {acc : σ → Bool} {r : Option (Out (σ × List W) ε α)} {s' : σ} :
    endState acc r = some s' ↔ ∃ a, r = some (.ok a (s', [])) ∧ acc s' = true := by
  match r with
  | none => simp [endState]
  | some (.err _ _) => simp [endState]
  | some (.ok a (s₁, _ :: _)) => simp [endState]
  | some (.ok a (s₁, [])) =>
    by_cases ha : acc s₁ = true
    · simp only [endState, ha, ite_true, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨a, rfl, ha⟩
      · rintro ⟨a', he, -⟩; cases he; rfl
    · simp only [endState, ha, Bool.false_eq_true, ite_false, reduceCtorEq, false_iff,
        not_exists, not_and]
      intro a' he; cases he; exact ha

/-- The states one line can end in, found by `Act.eval` with loop fuel `n`. -/
def lineEnds (n : Nat) (h : Handler E σ ε) (M : Matcher E ε W) (x : Prog E σ ε α)
    (acc : σ → Bool) (s : σ) (w : List W) : List σ :=
  (Act.eval n (replay h M x) (s, w)).filterMap (endState acc)

/-- The search for this line gave up somewhere (a loop ran out of fuel, or a choice was over a
predicate); then an empty `lineEnds` is not a rejection. -/
def gaveUp (n : Nat) (h : Handler E σ ε) (M : Matcher E ε W) (x : Prog E σ ε α) (s : σ)
    (w : List W) : Bool :=
  (Act.eval n (replay h M x) (s, w)).any Option.isNone

section OneLine

variable {n : Nat} {h : Handler E σ ε} {M : Matcher E ε W} {x : Prog E σ ε α}
  {acc : σ → Bool} {s s' : σ} {w : List W}

theorem mem_lineEnds :
    s' ∈ lineEnds n h M x acc s w ↔
      ∃ a, some (Out.ok a (s', [])) ∈ Act.eval n (replay h M x) (s, w) ∧ acc s' = true := by
  simp only [lineEnds, List.mem_filterMap, endState_eq]
  constructor
  · rintro ⟨r, hr, a, rfl, ha⟩
    exact ⟨a, hr, ha⟩
  · rintro ⟨a, ho, ha⟩
    exact ⟨_, ho, a, rfl, ha⟩

theorem replay_ok {a : α} : (replay h M x).Run (s, w) (.ok a (s', [])) ↔
    ∃ tr, w = tr.map M.enc ∧ RunL h x s tr (.ok a s') := by
  rw [replay_end h M x s w _ rfl]
  constructor
  · rintro ⟨tr, o, hw, hr, he⟩
    cases o with
    | err _ _ => cases he
    | ok a' s₁ => cases he; exact ⟨tr, hw, hr⟩
  · rintro ⟨tr, hw, hr⟩
    exact ⟨tr, _, hw, hr, rfl⟩

/-- **The line check is sound**: every state it lists ends a logged run of the line. -/
theorem lineEnds_sound (hm : s' ∈ lineEnds n h M x acc s w) :
    ∃ tr a, w = tr.map M.enc ∧ RunL h x s tr (.ok a s') ∧ acc s' = true := by
  obtain ⟨a, ho, ha⟩ := mem_lineEnds.1 hm
  obtain ⟨tr, hw, hr⟩ := replay_ok.1 (Act.eval_sound ho)
  exact ⟨tr, a, hw, hr, ha⟩

/-- **The line check is exact** when the search did not give up. -/
theorem lineEnds_exact (hg : gaveUp n h M x s w = false) :
    s' ∈ lineEnds n h M x acc s w ↔
      ∃ tr a, w = tr.map M.enc ∧ RunL h x s tr (.ok a s') ∧ acc s' = true := by
  refine ⟨lineEnds_sound, ?_⟩
  rintro ⟨tr, a, rfl, hr, ha⟩
  have hn : none ∉ Act.eval n (replay h M x) (s, tr.map M.enc) := by
    intro hn
    have := List.any_eq_false.1 hg none hn
    simp at this
  exact mem_lineEnds.2 ⟨a, (Act.eval_exact hn _).2 (replay_ok.2 ⟨tr, rfl, hr⟩), ha⟩

theorem lineEnds_mono {m : Nat} (hnm : n ≤ m) (hm : s' ∈ lineEnds n h M x acc s w) :
    s' ∈ lineEnds m h M x acc s w := by
  obtain ⟨a, ho, ha⟩ := mem_lineEnds.1 hm
  exact mem_lineEnds.2 ⟨a, Act.eval_mono hnm _ _ _ ho, ha⟩

end OneLine

/-- Every step-layer part of the program lists its outcomes. -/
def Listed : {α : Type} → Prog E σ ε α → Prop
  | _, .act x => x.Listed
  | _, .op _ => True
  | _, .bind x f => Listed x ∧ ∀ a, Listed (f a)
  | _, .loop k _ => ∀ a, Listed (k a)

theorem listed_handle {h : Handler E σ ε} (hh : ∀ β (c : E β), (h β c).Listed) :
    ∀ {α : Type} (x : Prog E σ ε α), Listed x → (handle h x).Listed
  | _, .act _, hl => hl
  | _, .op c, _ => hh _ c
  | _, .bind x f, hl => ⟨listed_handle hh x hl.1, fun a => listed_handle hh (f a) (hl.2 a)⟩
  | _, .loop k _, hl => fun a => listed_handle hh (k a) (hl a)

theorem listed_liftP : ∀ {α : Type} (x : Prog E σ ε α), Listed x →
    Listed (liftP (W := W) x)
  | _, .act x, hl => Act.listed_liftAct keepL x hl
  | _, .op _, _ => trivial
  | _, .bind x f, hl => ⟨listed_liftP x hl.1, fun a => listed_liftP (f a) (hl.2 a)⟩
  | _, .loop k _, hl => fun a => listed_liftP (k a) (hl a)

theorem listed_replay {h : Handler E σ ε} (M : Matcher E ε W)
    (hh : ∀ β (c : E β), (h β c).Listed) {x : Prog E σ ε α} (hx : Listed x) :
    (replay h M x).Listed :=
  listed_handle (fun β c => by
      show Act.Listed (Act.bind _ _)
      exact ⟨Act.listed_liftAct _ _ (hh β c), fun _ _ => ⟨_, rfl⟩⟩) _
    (listed_liftP x hx)

/-- **The line check is complete** for listed handlers and programs: every logged run of the
line is found with enough fuel. -/
theorem lineEnds_complete {h : Handler E σ ε} (M : Matcher E ε W)
    (hh : ∀ β (c : E β), (h β c).Listed) {x : Prog E σ ε α} (hx : Listed x)
    {acc : σ → Bool} {s s' : σ} {tr : List (Event E ε)} {a : α}
    (hr : RunL h x s tr (.ok a s')) (ha : acc s' = true) :
    ∃ n, s' ∈ lineEnds n h M x acc s (tr.map M.enc) := by
  obtain ⟨n, hn⟩ := Act.eval_complete (replay_ok.2 ⟨tr, rfl, hr⟩) (listed_replay M hh hx)
  exact ⟨n, mem_lineEnds.2 ⟨a, hn, ha⟩⟩

/-! ## Checking a log -/

section Log

variable {n : Nat} {h : Handler E σ ε} {M : Matcher E ε W} {acts : Lab → Prog E σ ε α}
  {view : σ → Ob}

/-- The states a wire log of lines can end in, from any state of `front`. -/
def checkLines (n : Nat) (h : Handler E σ ε) (M : Matcher E ε W) (acts : Lab → Prog E σ ε α)
    (view : σ → Ob) : List σ → List (Line Lab W Ob) → List σ
  | front, [] => front
  | front, ln :: lines =>
    checkLines n h M acts view
      (front.flatMap fun s => lineEnds n h M (acts ln.lab) (ln.accepts view) s ln.ops) lines

theorem step_of_lineEnds {ln : Line Lab W Ob} {s s' : σ}
    (hm : s' ∈ lineEnds n h M (acts ln.lab) (ln.accepts view) s ln.ops) :
    WStep h M acts view s ln s' := by
  exact lineEnds_sound hm

/-- Sound: every state the validator lists ends a logged behaviour from the frontier. -/
theorem checkLines_sound :
    ∀ (lines : List (Line Lab W Ob)) (front : List σ) (s' : σ),
      s' ∈ checkLines n h M acts view front lines →
        ∃ s ∈ front, Steps (WStep h M acts view) s lines s'
  | [], front, s', hm => ⟨s', hm, Steps.refl _⟩
  | ln :: lines, front, s', hm => by
    obtain ⟨s₁, hs₁, hst⟩ := checkLines_sound lines _ s' hm
    obtain ⟨s, hs, hm₁⟩ := List.mem_flatMap.1 hs₁
    exact ⟨s, hs, Steps.step (step_of_lineEnds hm₁) hst⟩

theorem checkLines_mono {m : Nat} (hnm : n ≤ m) :
    ∀ (lines : List (Line Lab W Ob)) (front front' : List σ), (∀ s ∈ front, s ∈ front') →
      ∀ s', s' ∈ checkLines n h M acts view front lines →
        s' ∈ checkLines m h M acts view front' lines
  | [], _, _, hf, s', hm => hf s' hm
  | ln :: lines, front, front', hf, s', hm => by
    refine checkLines_mono hnm lines _ _ ?_ s' hm
    intro s₁ hs₁
    obtain ⟨s, hs, hm₁⟩ := List.mem_flatMap.1 hs₁
    exact List.mem_flatMap.2 ⟨s, hf s hs, lineEnds_mono hnm hm₁⟩

/-- Complete, for listed handlers and actions: every logged behaviour is found with enough
fuel. -/
theorem checkLines_complete (M : Matcher E ε W) (hh : ∀ β (c : E β), (h β c).Listed)
    (ha : ∀ l, Listed (acts l)) {s s' : σ} {lines : List (Line Lab W Ob)}
    (hs : Steps (WStep h M acts view) s lines s') :
    ∃ n, ∀ front, s ∈ front → s' ∈ checkLines n h M acts view front lines := by
  induction hs with
  | refl s => exact ⟨0, fun front hf => hf⟩
  | @step s s₁ s' ln ls h₁ _ ih =>
    obtain ⟨tr, a, hw, ha₁, hacc⟩ := h₁
    obtain ⟨n₁, hn₁⟩ := lineEnds_complete M hh (ha ln.lab) ha₁ hacc
    rw [← hw] at hn₁
    obtain ⟨n₂, hn₂⟩ := ih
    refine ⟨max n₁ n₂, fun front hf => ?_⟩
    have h₂ := hn₂ [s₁] (List.mem_singleton_self _)
    refine checkLines_mono (Nat.le_max_right n₁ n₂) ls [s₁] _ ?_ s' h₂
    intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    exact List.mem_flatMap.2 ⟨s, hf, lineEnds_mono (Nat.le_max_left n₁ n₂) hn₁⟩

/-- No line search gave up, from any state of any frontier. -/
def exhaustive (n : Nat) (h : Handler E σ ε) (M : Matcher E ε W) (acts : Lab → Prog E σ ε α)
    (view : σ → Ob) : List σ → List (Line Lab W Ob) → Bool
  | _, [] => true
  | front, ln :: lines =>
    front.all (fun s => !gaveUp n h M (acts ln.lab) s ln.ops) &&
      exhaustive n h M acts view
        (front.flatMap fun s => lineEnds n h M (acts ln.lab) (ln.accepts view) s ln.ops) lines

/-- **The verdict is exact.** When no search gave up, the validator lists exactly the states
the logged behaviour can end in: an empty list is a rejection. -/
theorem checkLines_exact :
    ∀ (lines : List (Line Lab W Ob)) (front : List σ),
      exhaustive n h M acts view front lines = true → ∀ s',
        s' ∈ checkLines n h M acts view front lines ↔
          ∃ s ∈ front, Steps (WStep h M acts view) s lines s'
  | [], front, _, s' => by
    constructor
    · intro hm; exact ⟨s', hm, Steps.refl _⟩
    · rintro ⟨s, hs, hst⟩
      cases hst
      exact hs
  | ln :: lines, front, hx, s' => by
    simp only [exhaustive, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hx
    refine ⟨checkLines_sound _ front s', ?_⟩
    rintro ⟨s, hs, hst⟩
    cases hst with
    | step h₁ h₂ =>
      refine (checkLines_exact lines _ hx.2 s').2 ⟨_, ?_, h₂⟩
      exact List.mem_flatMap.2 ⟨s, hs, (lineEnds_exact (hx.1 s hs)).2 h₁⟩

/-- The validator's answer: `none` if a search gave up (more fuel may help), else the end
states, exactly (`verdict_exact`). -/
def verdict (n : Nat) (h : Handler E σ ε) (M : Matcher E ε W) (acts : Lab → Prog E σ ε α)
    (view : σ → Ob) (front : List σ) (lines : List (Line Lab W Ob)) : Option (List σ) :=
  if exhaustive n h M acts view front lines then some (checkLines n h M acts view front lines)
  else none

theorem verdict_exact {front : List σ} {lines : List (Line Lab W Ob)} {ends : List σ}
    (hv : verdict n h M acts view front lines = some ends) (s' : σ) :
    s' ∈ ends ↔ ∃ s ∈ front, Steps (WStep h M acts view) s lines s' := by
  unfold verdict at hv
  split at hv
  · cases hv
    exact checkLines_exact lines front (by assumption) s'
  · cases hv

end Log

/-! ## The driver theorem -/

section Driver

variable {σ₁ σ₂ : Type}

/-- A driver whose handler simulates the model's, on actions that simulate the model's, with
views that agree on related states, writes only logs the model explains. -/
theorem steps_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E ε W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {s₁ s₁' : σ₁} {lines : List (Line Lab W Ob)}
    (hs : Steps (WStep h₁ M acts₁ view₁) s₁ lines s₁') :
    ∀ s₂, R s₁ s₂ → ∃ s₂', Steps (WStep h₂ M acts₂ view₂) s₂ lines s₂' ∧ R s₁' s₂' := by
  induction hs with
  | refl s => intro s₂ hR; exact ⟨s₂, Steps.refl _, hR⟩
  | @step u u₁ u' l ls h₁ _ ih =>
    intro s₂ hR
    obtain ⟨tr, a, hw, hr, hacc⟩ := h₁
    obtain ⟨o₂, ho₂, he, hR'⟩ := runL_sim hh hr trivial _ _ (ha _) hR
    cases o₂ with
    | err _ _ => cases he
    | ok a₂ t₂ =>
      cases he
      obtain ⟨s₂', hst, hR''⟩ := ih _ hR'
      refine ⟨s₂', Steps.step ⟨tr, a, hw, ho₂, ?_⟩ hst, hR''⟩
      have hv' : view₁ u₁ = view₂ t₂ := hv _ _ hR'
      rw [← accepts_congr _ hv']
      exact hacc

/-- **The driver theorem.** When the validator answers, it does not reject a simulating
driver's log: some end state it lists is related to the driver's. -/
theorem verdict_accepts {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E ε W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : Steps (WStep h₁ M acts₁ view₁) s₁ lines s₁') {n : Nat} {ends : List σ₂}
    (hver : verdict n h₂ M acts₂ view₂ [s₂] lines = some ends) : ∃ s₂' ∈ ends, R s₁' s₂' := by
  obtain ⟨s₂', hst, hR'⟩ := steps_sim hh M ha hv hs s₂ hR
  exact ⟨s₂', (verdict_exact hver s₂').2 ⟨s₂, List.mem_singleton_self _, hst⟩, hR'⟩

/-- **The driver's log is accepted.** For listed model handlers and actions, some loop fuel makes
the validator list an end state related to the driver's. A verdict can still be `none` (another
branch of a line may never stop), but this end state is found. -/
theorem driver_accepted {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E ε W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l))
    {s₁ s₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : Steps (WStep h₁ M acts₁ view₁) s₁ lines s₁') :
    ∃ n, ∃ s₂' ∈ checkLines n h₂ M acts₂ view₂ [s₂] lines, R s₁' s₂' := by
  obtain ⟨s₂', hst, hR'⟩ := steps_sim hh M ha hv hs s₂ hR
  obtain ⟨n, hn⟩ := checkLines_complete M hl hla hst
  exact ⟨n, s₂', hn [s₂] (List.mem_singleton_self _), hR'⟩

end Driver

/-! ## A validator run, end to end -/

/-- A coin with one operation. -/
inductive Coin : Type → Type where
  | flip : Coin Bool

/-- Coin events go on the wire as their result. -/
def coinM : Matcher Coin Empty Bool where
  enc := fun
    | ⟨.flip, .ok b⟩ => b
    | ⟨.flip, .error e⟩ => e.elim
  enc_inj := by
    rintro ⟨c, x⟩ ⟨c', x'⟩ he
    cases c; cases c'
    cases x with
    | error e => exact e.elim
    | ok b =>
      cases x' with
      | error e => exact e.elim
      | ok b' => cases he; rfl

/-- One flip of a fair coin, counted in the state. -/
def countHeads : Prog Coin Nat Empty Unit :=
  .bind (.op .flip) fun b => .act (Act.modify fun n => if b then n + 1 else n)

def fairCoin : Handler Coin Nat Empty := fun
  | _, .flip => Act.pick (.list [true, false])

/-- The action of every line is `countHeads`. -/
def countActs : Unit → Prog Coin Nat Empty Unit := fun _ => countHeads

/-- A line that flipped `b` and ended well, with no observation. -/
abbrev flipped (b : Bool) : Line Unit Bool Unit := ⟨(), [b], none⟩

/-- The validator accepts a two-line log and computes its end state... -/
example : verdict 0 fairCoin coinM countActs (fun _ => ()) [0] [flipped true, flipped false] =
    some [1] := by
  decide +kernel

/-- ...and rejects a line that performs no flip, or two. -/
example : verdict 0 fairCoin coinM countActs (fun _ => ()) [0] [⟨(), [], none⟩] =
    some [] := by
  decide +kernel

example : verdict 0 fairCoin coinM countActs (fun _ => ()) [0] [⟨(), [true, true], none⟩] =
    some [] := by
  decide +kernel

/-- An observation prunes: counting the state as `0` after heads is rejected. -/
example : verdict 0 fairCoin coinM countActs id [0] [⟨(), [true], some 0⟩] = some [] := by
  decide +kernel

/-- The verdict is exact, so `1` is the only state the logged behaviour reaches. -/
theorem countHeads_log (s' : Nat) :
    Steps (WStep fairCoin coinM countActs (fun _ => ())) 0 [flipped true, flipped false] s' ↔
      s' = 1 := by
  have hv : verdict 0 fairCoin coinM countActs (fun _ => ()) [0] [flipped true, flipped false] =
      some [1] := by
    decide +kernel
  rw [← List.mem_singleton, verdict_exact hv]
  simp

/-! ## Enabledness does not transfer through `Within` -/

/-- Wherever an operation has an outcome under `h₂`, it has one under `h₁`. -/
def Live (h₁ h₂ : Handler E σ ε) : Prop :=
  ∀ (β : Type) (c : E β) (s : σ), (∃ o, (h₂ β c).Run s o) → ∃ o, (h₁ β c).Run s o

/-- **`Within` and `Live` do not transfer enabledness to programs.** The biased coin is within
the fair one and live wherever it is, but `flip` then `assume` heads is enabled only under the
fair coin. `Covers` does transfer it (`toTransition_covers`). -/
theorem live_within_not_enough :
    let fair : Handler Coin Unit Empty := fun | _, .flip => Act.pick (.list [true, false])
    let biased : Handler Coin Unit Empty := fun | _, .flip => Act.pick (.list [false])
    let x : Prog Coin Unit Empty Unit := .bind (.op .flip) fun b => .act (Act.assume (b = true))
    Within biased fair ∧ Live biased fair ∧
      (∃ o, (handle fair x).Run () o) ∧ ¬ ∃ o, (handle biased x).Run () o := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β c s o ho
    cases c
    simp only [Act.run_pick, Dom.Mem, List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    obtain ⟨b, rfl, hb⟩ := ho
    exact ⟨false, Or.inr rfl, hb⟩
  · intro β c s _
    cases c
    exact ⟨.ok false s, Act.run_pick.2 ⟨false, List.mem_singleton_self _, rfl⟩⟩
  · exact ⟨.ok () (), by
      simp [handle, Act.run_bind, Act.run_pick, Act.run_assume, Dom.Mem]⟩
  · rintro ⟨o, ho⟩
    simp [handle, Act.run_bind, Act.run_pick, Act.run_assume, Dom.Mem] at ho

end Prog

end Composed
