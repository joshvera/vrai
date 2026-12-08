import Composed.EffectLift

/-!
# Log-directed replay

Trace validation checks a logged line against the model. Enumerating every logged run of an
action and filtering by the log explores operation outcomes the log has already ruled out.
`replay h M x` instead runs `x` on a state that carries the log still to be matched: each
operation runs its handler, keeps only the outcomes whose result is the next logged event, and
consumes that event.

* `run_replay`: a replayed run from `(s, L)` is exactly a logged run of `x` whose log is a
  prefix of `L`, with the rest of `L` left over.
* `lineEnds` evaluates one line with `Act.eval`; `mem_lineEnds` (sound) and
  `lineEnds_complete` (complete, for listed handlers and programs) relate it to `LStep`.
* `checkLines` folds a frontier of states over a multi-line log of labelled lines;
  `checkLines_sound` and `checkLines_complete` relate it to `Steps (LStep h acts)`.
* `countHeads_log` runs the validator on a two-line log in the kernel.

A log is wire data: a list of entries of a type `W : Type` (events themselves live in `Type 1`,
since an event carries its result type, so they cannot be part of a step-layer state). The
effect supplies a `Matcher`: how an event is written to the wire (`enc`), and a test that decides
whether an entry is a given call with a given result. `enc` need not be injective; the theorems
speak of logs whose encoding is the wire log.
-/

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α β : Type}

/-- How events are written to the wire, and how a wire entry is matched against a call. -/
structure Matcher (E : Type → Type) (ε W : Type) where
  enc : Event E ε → W
  test : (β : Type) → E β → W → Except ε β → Bool
  test_iff : ∀ β (c : E β) w x, test β c w x = true ↔ w = enc ⟨c, x⟩

variable {W : Type}

/-- Step-layer programs leave the log alone. -/
def keepL : Lift (σ × List W) σ ε where
  get := Prod.fst
  ok r s := (s, r.2)
  err r _ s := some (s, r.2)
  get_ok _ _ := rfl
  ok_ok _ _ _ := rfl
  ok_get _ := rfl
  err_ok _ _ := rfl

/-- The head of the log, if it is the call `c` with result `x`; then the rest of the log. -/
def popIf (M : Matcher E ε W) (c : E β) (x : Except ε β) : List W → Option (List W)
  | ev :: rest => if M.test β c ev x then some rest else none
  | [] => none

theorem popIf_eq (M : Matcher E ε W) (c : E β) (x : Except ε β) (L rest : List W) :
    popIf M c x L = some rest ↔ L = M.enc ⟨c, x⟩ :: rest := by
  cases L with
  | nil => simp [popIf]
  | cons ev L =>
    simp only [popIf, List.cons.injEq]
    by_cases ht : M.test β c ev x = true
    · have he := (M.test_iff β c ev x).1 ht
      rw [ite_eq_left_iff.mpr (fun h => absurd ht h), Option.some.injEq]
      exact ⟨fun h => ⟨he, h⟩, fun h => h.2⟩
    · simp only [ht, Bool.false_eq_true, ite_false, reduceCtorEq, false_iff, not_and]
      intro he; exact absurd ((M.test_iff β c ev x).2 he) ht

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
def liftP : {α : Type} → Prog E σ ε α → Prog E (σ × List W) ε α
  | _, .act x => .act (Act.liftAct keepL x)
  | _, .op c => .op c
  | _, .bind x f => .bind (liftP x) (fun a => liftP (f a))
  | _, .loop k a => .loop (fun a => liftP (k a)) a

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

theorem run_keepL (x : Act σ ε α) (r : σ × List W) (o' : Out (σ × List W) ε α) :
    (Act.liftAct keepL x).Run r o' ↔ ∃ o, x.Run r.1 o ∧ o' = o.mapState (·, r.2) := by
  rw [Act.run_liftAct]
  constructor
  · rintro ⟨o, ho, he⟩
    refine ⟨o, ho, ?_⟩
    cases o <;> simp [Lift.out, keepL, Out.mapState] at he ⊢ <;> exact he.symm
  · rintro ⟨o, ho, rfl⟩
    refine ⟨o, ho, ?_⟩
    cases o <;> simp [Lift.out, keepL, Out.mapState]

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
      obtain ⟨o, ho, rfl⟩ := (run_keepL x r o').1 hy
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
    | act x => exact RunL.act ((run_keepL x _ _).2 ⟨o, hx, rfl⟩)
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

/-- A whole line: the replay consumed the wire log and ended well. -/
theorem replay_line (h : Handler E σ ε) (M : Matcher E ε W) (x : Prog E σ ε α) (s s' : σ)
    (w : List W) (a : α) :
    (replay h M x).Run (s, w) (.ok a (s', [])) ↔
      ∃ tr, w = tr.map M.enc ∧ RunL h x s tr (.ok a s') := by
  rw [run_replay]
  constructor
  · rintro ⟨tr, rest, o, hL, hr, he⟩
    cases o with
    | err _ _ => simp [Out.mapState] at he
    | ok a' s₁ =>
      simp only [Out.mapState, Out.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rw [List.append_nil] at hL
      exact ⟨tr, hL, hr⟩
  · rintro ⟨tr, rfl, hr⟩
    exact ⟨tr, [], _, (List.append_nil _).symm, hr, rfl⟩

/-! ## The validator -/

/-- One line of a wire log: action `l` ran from `s`, performed operations whose encoding is `w`,
and ended well in `s'` (an RFD0008 line: the action, its operations, the state after). -/
def WStep {Lab : Type} (h : Handler E σ ε) (M : Matcher E ε W) (acts : Lab → Prog E σ ε α)
    (s : σ) (line : Lab × List W) (s' : σ) : Prop :=
  ∃ tr a, line.2 = tr.map M.enc ∧ RunL h (acts line.1) s tr (.ok a s')

theorem wStep_iff {Lab : Type} (h : Handler E σ ε) (M : Matcher E ε W)
    (acts : Lab → Prog E σ ε α) (s s' : σ) (l : Lab) (w : List W) :
    WStep h M acts s (l, w) s' ↔ ∃ tr, w = tr.map M.enc ∧ LStep h acts s (l, tr) s' :=
  ⟨fun ⟨tr, a, hw, hr⟩ => ⟨tr, hw, a, hr⟩, fun ⟨tr, hw, a, hr⟩ => ⟨tr, a, hw, hr⟩⟩

/-- The states one line can end in, found by `Act.eval` with loop fuel `n`. -/
def lineEnds (n : Nat) (h : Handler E σ ε) (M : Matcher E ε W) (x : Prog E σ ε α) (s : σ)
    (w : List W) : List σ :=
  (Act.eval n (replay h M x) (s, w)).filterMap fun
    | some (.ok _ (s', [])) => some s'
    | _ => none

theorem mem_lineEnds {n : Nat} {h : Handler E σ ε} {M : Matcher E ε W} {x : Prog E σ ε α}
    {s s' : σ} {w : List W} :
    s' ∈ lineEnds n h M x s w ↔
      ∃ a, some (Out.ok a (s', [])) ∈ Act.eval n (replay h M x) (s, w) := by
  simp only [lineEnds, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, he⟩
    match r, he with
    | some (.ok a (s₁, [])), he =>
      simp only [Option.some.injEq] at he
      subst he
      exact ⟨a, hr⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, ha, rfl⟩

/-- **The line check is sound**: every state it lists ends a logged run of the line. -/
theorem lineEnds_sound {n : Nat} {h : Handler E σ ε} {M : Matcher E ε W} {x : Prog E σ ε α}
    {s s' : σ} {w : List W} (hm : s' ∈ lineEnds n h M x s w) :
    ∃ tr a, w = tr.map M.enc ∧ RunL h x s tr (.ok a s') := by
  obtain ⟨a, ha⟩ := mem_lineEnds.1 hm
  obtain ⟨tr, hw, hr⟩ := (replay_line h M x s s' w a).1 (Act.eval_sound ha)
  exact ⟨tr, a, hw, hr⟩

theorem lineEnds_mono {n m : Nat} (hnm : n ≤ m) {h : Handler E σ ε} {M : Matcher E ε W}
    {x : Prog E σ ε α} {s s' : σ} {w : List W} (hm : s' ∈ lineEnds n h M x s w) :
    s' ∈ lineEnds m h M x s w := by
  obtain ⟨a, ha⟩ := mem_lineEnds.1 hm
  exact mem_lineEnds.2 ⟨a, Act.eval_mono hnm _ _ _ ha⟩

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
    (hh : ∀ β (c : E β), (h β c).Listed) {x : Prog E σ ε α} (hx : Listed x) {s s' : σ}
    {tr : List (Event E ε)} {a : α} (hr : RunL h x s tr (.ok a s')) :
    ∃ n, s' ∈ lineEnds n h M x s (tr.map M.enc) := by
  obtain ⟨n, hn⟩ := Act.eval_complete ((replay_line h M x s s' _ a).2 ⟨tr, rfl, hr⟩)
    (listed_replay M hh hx)
  exact ⟨n, mem_lineEnds.2 ⟨a, hn⟩⟩

/-- **The trace validator.** The states a wire log of labelled lines can end in, from any state
of `front`; line `(l, w)` runs action `acts l` and performs operations encoded as `w`. -/
def checkLines {Lab : Type} (n : Nat) (h : Handler E σ ε) (M : Matcher E ε W)
    (acts : Lab → Prog E σ ε α) : List σ → List (Lab × List W) → List σ
  | front, [] => front
  | front, (l, w) :: lines =>
    checkLines n h M acts (front.flatMap fun s => lineEnds n h M (acts l) s w) lines

/-- Sound: every state the validator lists ends a logged behaviour from the frontier. -/
theorem checkLines_sound {Lab : Type} {n : Nat} {h : Handler E σ ε} {M : Matcher E ε W}
    {acts : Lab → Prog E σ ε α} :
    ∀ (lines : List (Lab × List W)) (front : List σ) (s' : σ),
      s' ∈ checkLines n h M acts front lines → ∃ s ∈ front, Steps (WStep h M acts) s lines s'
  | [], front, s', hm => ⟨s', hm, Steps.refl _⟩
  | (l, w) :: lines, front, s', hm => by
    obtain ⟨s₁, hs₁, hst⟩ := checkLines_sound lines _ s' hm
    obtain ⟨s, hs, hm₁⟩ := List.mem_flatMap.1 hs₁
    exact ⟨s, hs, Steps.step (lineEnds_sound hm₁) hst⟩

theorem checkLines_mono {Lab : Type} {n m : Nat} (hnm : n ≤ m) {h : Handler E σ ε}
    {M : Matcher E ε W} {acts : Lab → Prog E σ ε α} :
    ∀ (lines : List (Lab × List W)) (front front' : List σ), (∀ s ∈ front, s ∈ front') →
      ∀ s', s' ∈ checkLines n h M acts front lines → s' ∈ checkLines m h M acts front' lines
  | [], _, _, hf, s', hm => hf s' hm
  | (l, w) :: lines, front, front', hf, s', hm => by
    refine checkLines_mono hnm lines _ _ ?_ s' hm
    intro s₁ hs₁
    obtain ⟨s, hs, hm₁⟩ := List.mem_flatMap.1 hs₁
    exact List.mem_flatMap.2 ⟨s, hf s hs, lineEnds_mono hnm hm₁⟩

/-- Complete, for listed handlers and actions: every logged behaviour is found with enough
fuel. -/
theorem checkLines_complete {Lab : Type} {h : Handler E σ ε} (M : Matcher E ε W)
    (hh : ∀ β (c : E β), (h β c).Listed) {acts : Lab → Prog E σ ε α}
    (ha : ∀ l, Listed (acts l)) {s s' : σ} {lines : List (Lab × List W)}
    (hs : Steps (WStep h M acts) s lines s') :
    ∃ n, ∀ front, s ∈ front → s' ∈ checkLines n h M acts front lines := by
  induction hs with
  | refl s => exact ⟨0, fun front hf => hf⟩
  | @step s s₁ s' l ls h₁ _ ih =>
    obtain ⟨tr, a, hw, ha₁⟩ := h₁
    obtain ⟨n₁, hn₁⟩ := lineEnds_complete M hh (ha l.1) ha₁
    rw [← hw] at hn₁
    obtain ⟨n₂, hn₂⟩ := ih
    refine ⟨max n₁ n₂, fun front hf => ?_⟩
    have h₂ := hn₂ [s₁] (List.mem_singleton_self _)
    refine checkLines_mono (Nat.le_max_right n₁ n₂) ls [s₁] _ ?_ s' h₂
    intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    exact List.mem_flatMap.2 ⟨s, hf, lineEnds_mono (Nat.le_max_left n₁ n₂) hn₁⟩

/-! ## A validator run, end to end -/

/-- A coin with one operation. -/
inductive Coin : Type → Type where
  | flip : Coin Bool

/-- Coin events go on the wire as their result. -/
def coinM : Matcher Coin Empty Bool where
  enc := fun
    | ⟨.flip, .ok b⟩ => b
    | ⟨.flip, .error e⟩ => e.elim
  test := fun
    | _, .flip, w, .ok b => w == b
    | _, .flip, _, .error e => e.elim
  test_iff := by
    intro β c w x
    cases c
    cases x with
    | ok b => simp only [beq_iff_eq]
    | error e => exact e.elim

/-- One flip of a fair coin, counted in the state. -/
def countHeads : Prog Coin Nat Empty Unit :=
  .bind (.op .flip) fun b => .act (Act.modify fun n => if b then n + 1 else n)

def fairCoin : Handler Coin Nat Empty := fun
  | _, .flip => Act.pick (.list [true, false])

/-- The action of every line is `countHeads`. -/
def countActs : Unit → Prog Coin Nat Empty Unit := fun _ => countHeads

/-- The validator accepts a two-line log and computes its end state... -/
example : checkLines 0 fairCoin coinM countActs [0] [((), [true]), ((), [false])] = [1] := by
  decide +kernel

/-- ...and rejects a line that performs no flip, or two. -/
example : checkLines 0 fairCoin coinM countActs [0] [((), [])] = [] := by
  decide +kernel

example : checkLines 0 fairCoin coinM countActs [0] [((), [true, true])] = [] := by
  decide +kernel

/-- By soundness and completeness, `1` is the only state the logged behaviour reaches. -/
theorem countHeads_log (s' : Nat) :
    Steps (WStep fairCoin coinM countActs) 0 [((), [true]), ((), [false])] s' ↔ s' = 1 := by
  have hv : ∀ n, checkLines n fairCoin coinM countActs [0]
      [((), [true]), ((), [false])] = [1] := by
    -- `countHeads` has no loop, so the fuel does not matter.
    intro n
    have h0 : checkLines 0 fairCoin coinM countActs [0] [((), [true]), ((), [false])] = [1] := by
      decide +kernel
    exact h0
  constructor
  · intro hs
    have hh : ∀ β (c : Coin β), (fairCoin β c).Listed := by
      intro β c; cases c; exact Act.listed_pick
    have ha : ∀ l, Listed (countActs l) := fun _ => ⟨trivial, fun _ => Act.listed_det⟩
    obtain ⟨n, hn⟩ := checkLines_complete coinM hh ha hs
    have := hn [0] (List.mem_singleton_self _)
    rw [hv] at this
    exact List.mem_singleton.1 this
  · rintro rfl
    obtain ⟨s, hs, hst⟩ :=
      checkLines_sound (n := 0) _ [0] 1 (by rw [hv]; exact List.mem_singleton_self _)
    rw [List.mem_singleton] at hs
    subst hs
    exact hst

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
