import Composed.EffectFrontier
import Composed.Decide

/-!
# The validator answers for models with loops

`acheck` searches a line with `Act.eval` and loop fuel. `acheck_answers` (`EffectAnswer.lean`)
proves that it answers for a model without loops. A model with a loop was left: there the
search can give up at a fuel, and where a loop of the model can run forever it gives up at
every fuel (`Act.diverges_iff_eval`), so `acheck` never answers on such a line, though the line
has a verdict.

This file makes the same searches with `Act.evalF` (`Decide.lean`), the search of a loop's
finite configuration graph, which has no fuel and lists exactly the outcomes of a program
whether it halts or not (`Act.run_iff_evalF`). Nothing is added to that machinery.

* `acheckF C F view` is the validator `acheckBy` (`EffectAbort.lean`, the one `acheck` is an
  instance of) over these searches. `F : FinModel h M N acts` holds a `Act.Finitary` witness
  for the replay of every action and of every stopped action.
* **Its verdict is exact** (`acheckF_exact`, the statement of `acheck_exact_gap`), **and it
  answers on every log**, from every frontier, when the closer is exact on every frontier
  (`acheckF_answers`). No hypothesis on loops: the model may have loops, and they may diverge.
  Where `acheck` answers, the two agree (`acheckF_agrees`).
* So safe is never rejected (`safeF_iff_never_rejectedF`), and the driver theorem over attempts
  is about every log (`acheckF_attempts`).
* **The witness, from the model.** `RFin h x` is a witness on the program: a part without loops
  that lists its outcomes, a bind, or a loop whose body has no loop and whose configurations
  `(a, s)`, at the level of the model, are in a list closed under one round (`LoopInv`). It
  gives the `Finitary` witness of the replay (`RFin.replay`: the replay of a round consumes a
  prefix of the line, so the loop's configurations are those of the model with a suffix of the
  line), and that of the stopped action (`RFin.stop`, by `runL_cut_some_inv`).
  `FinModel.ofRFin` puts them together.
* Not covered: a loop inside the body of a loop (`RFin.loop` asks for a body without loops;
  `FinModel` itself does not), and a loop that reaches infinitely many configurations of the
  model, which has no `Bound`.
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Act

variable {σ ε : Type}

/-- A listed program without loops is finitary. -/
def Finitary.ofNoLoop : {α : Type} → (x : Act σ ε α) → x.Listed → x.NoLoop → Finitary x
  | _, .step _, hl, _ => .step hl
  | _, .bind x g, hl, hn =>
    .bind (ofNoLoop x hl.1 hn.1) fun a => ofNoLoop (g a) (hl.2 a) (hn.2 a)
  | _, .loop _ _, _, hn => hn.elim

end Act

namespace Prog

variable {E : Type → Type} {σ ε α : Type} {W : Type} [DecidableEq W] {Lab Ob : Type}
  [DecidableEq Ob] {A : Type} [DecidableEq A]

/-! ## The witness on the program -/

/-- The suffixes of a list. -/
def suffixes {τ : Type} : List τ → List (List τ)
  | [] => [[]]
  | x :: l => (x :: l) :: suffixes l

theorem mem_suffixes {τ : Type} : ∀ {w l : List τ}, l ∈ suffixes w ↔ ∃ pre, w = pre ++ l
  | [], l => by
    simp only [suffixes, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], rfl⟩
    · rintro ⟨pre, h⟩
      exact (List.append_eq_nil_iff.1 h.symm).2
  | x :: w, l => by
    simp only [suffixes, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact ⟨[], rfl⟩
      · obtain ⟨pre, rfl⟩ := mem_suffixes.1 h
        exact ⟨x :: pre, rfl⟩
    · rintro ⟨pre, h⟩
      cases pre with
      | nil => exact Or.inl h.symm
      | cons y pre =>
        cases h
        exact Or.inr (mem_suffixes.2 ⟨pre, rfl⟩)

/-- **The loop reaches finitely many configurations of the model**: a list, for each start
state, that holds the start and is closed under one round of the body that goes round again,
whatever operations the round performed. -/
structure LoopInv (h : Handler E σ ε) {α β : Type} (k : α → Prog E σ ε (α ⊕ β)) (a : α) where
  cs : σ → List (α × σ)
  start : ∀ s, (a, s) ∈ cs s
  closed : ∀ s c a' s' tr, c ∈ cs s → RunL h (k c.1) c.2 tr (.ok (.inl a') s') → (a', s') ∈ cs s

/-- **A program the validator can search with no fuel**: a part without loops that lists its
outcomes, a bind of such programs, or a loop whose body has no loop and that reaches finitely
many configurations of the model. -/
inductive RFin (h : Handler E σ ε) : {α : Type} → Prog E σ ε α → Type 1 where
  | plain {α : Type} {x : Prog E σ ε α} (hl : Listed x) (hn : NoLoop x) : RFin h x
  | bind {α β : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} (hx : RFin h x)
      (hf : ∀ a, RFin h (f a)) : RFin h (.bind x f)
  | loop {α β : Type} [d : DecidableEq α] {k : α → Prog E σ ε (α ⊕ β)} {a : α}
      (hl : ∀ a, Listed (k a)) (hn : ∀ a, NoLoop (k a)) (inv : LoopInv h k a) :
      RFin h (.loop k a)

/-- **The loop of the replay reaches finitely many configurations**: those of the model, each
with a suffix of the line. A round of the replay consumes a prefix of what is left of the
line. -/
def LoopInv.bound {h : Handler E σ ε} {α β : Type} {k : α → Prog E σ ε (α ⊕ β)} {a : α}
    (inv : LoopInv h k a) (M : Matcher E W) :
    Act.Bound (fun a => replay h M (k a)) a :=
  Act.Bound.closed
    (fun r => (inv.cs r.1).flatMap fun c => (suffixes r.2).map fun w => (c.1, (c.2, w)))
    (fun r => List.mem_flatMap.2 ⟨(a, r.1), inv.start r.1,
      List.mem_map.2 ⟨r.2, mem_suffixes.2 ⟨[], rfl⟩, rfl⟩⟩)
    (fun r c c' hc hn => by
      obtain ⟨c₀, hc₀, hm⟩ := List.mem_flatMap.1 hc
      obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.1 hm
      obtain ⟨tr, rest, o, hw, hr, ho⟩ :=
        (run_replay h M (k c₀.1) c₀.2 w₀ _).1 (show (replay h M (k c₀.1)).Run (c₀.2, w₀)
          (.ok (.inl c'.1) c'.2) from hn)
      cases o with
      | err _ _ => cases ho
      | ok r' s' =>
        simp only [Out.mapState, Out.ok.injEq] at ho
        obtain ⟨rfl, hs⟩ := ho
        obtain ⟨pre, hpre⟩ := mem_suffixes.1 hw₀
        refine List.mem_flatMap.2 ⟨(c'.1, s'), inv.closed r.1 c₀ c'.1 s' tr hc₀ hr,
          List.mem_map.2 ⟨rest, mem_suffixes.2 ⟨pre ++ tr.map M.enc, ?_⟩, ?_⟩⟩
        · rw [hpre, hw, List.append_assoc]
        · exact Prod.ext rfl hs.symm)

section Witness

variable {h : Handler E σ ε} (hl : ∀ β (c : E β), (h β c).Listed)
  (hn : ∀ β (c : E β), (h β c).NoLoop) (M : Matcher E W)

/-- **The replay of such a program is finitary**, under handlers that list their outcomes and
have no loop. -/
def RFin.replay : {α : Type} → {x : Prog E σ ε α} → RFin h x → Act.Finitary (replay h M x)
  | _, _, .plain hxl hxn => Act.Finitary.ofNoLoop _ (listed_replay M hl hxl) (noLoop_replay M hn hxn)
  | _, _, .bind hx hf => Act.Finitary.bind (RFin.replay hx) fun a => RFin.replay (hf a)
  | _, _, .loop (d := d) (k := k) hkl hkn inv =>
    Act.Finitary.loop (d := d) (k := fun a => Prog.replay h M (k a))
      (fun a => Act.Finitary.ofNoLoop _ (listed_replay M hl (hkl a)) (noLoop_replay M hn (hkn a)))
      (inv.bound M)

end Witness

/-! ## The stopped action -/

section Cut

variable {h : Handler E σ ε}

/-- **A run of the interruptible action that was not stopped is a run of the action**, for an
action without loops. `runL_cut_some` is the converse. -/
theorem runL_cut_some_inv {stop : (β : Type) → E β → Bool} :
    ∀ {α : Type} (x : Prog E σ ε α), NoLoop x →
    ∀ {s s' : σ} {tr : List (Event E)} {a : α},
      RunL h (cutP stop x) s tr (.ok (some a) s') → RunL h x s tr (.ok a s')
  | _, .act z, _, s, s', tr, a, hr => by
    rcases runL_bind_iff.1 hr with ⟨r, s₁, tr₁, tr₂, hx, hf, rfl⟩ | ⟨_, _, _, he⟩
    · obtain ⟨rfl, he⟩ := runL_ret_iff.1 hf
      cases he
      rw [List.append_nil]
      exact hx
    · cases he
  | _, .op c, _, s, s', tr, a, hr => by
    rcases runL_bind_iff.1 hr with ⟨go, s₁, tr₁, tr₂, hx, hf, rfl⟩ | ⟨_, _, _, he⟩
    · obtain ⟨rfl, hp⟩ := runL_act_iff.1 hx
      obtain ⟨_, -, hs⟩ := Act.run_pick.1 hp
      cases hs
      cases go with
      | false =>
        obtain ⟨-, he⟩ := runL_ret_iff.1 hf
        cases he
      | true =>
        rcases runL_bind_iff.1 hf with ⟨b, s₂, tr₃, tr₄, h₃, h₄, rfl⟩ | ⟨_, _, _, he⟩
        · obtain ⟨rfl, he⟩ := runL_ret_iff.1 h₄
          cases he
          simpa using h₃
        · cases he
    · cases he
  | _, .bind x f, hnl, s, s', tr, a, hr => by
    rcases runL_bind_iff.1 hr with ⟨r, s₁, tr₁, tr₂, hx, hf, rfl⟩ | ⟨_, _, _, he⟩
    · cases r with
      | none =>
        obtain ⟨-, he⟩ := runL_ret_iff.1 hf
        cases he
      | some b => exact .bindOk (runL_cut_some_inv x hnl.1 hx) (runL_cut_some_inv (f b) (hnl.2 b) hf)
    · cases he
  | _, .loop _ _, hnl, _, _, _, _, _ => hnl.elim

/-- The interruptible loop reaches the configurations of the loop. -/
def LoopInv.cut {α β : Type} {k : α → Prog E σ ε (α ⊕ β)} {a : α} (inv : LoopInv h k a)
    (hkn : ∀ a, NoLoop (k a)) (stop : (β : Type) → E β → Bool) :
    LoopInv h (fun a => .bind (cutP stop (k a)) cutL) a where
  cs := inv.cs
  start := inv.start
  closed := fun s c a' s' tr hc hr => by
    rcases runL_bind_iff.1 hr with ⟨r, s₁, tr₁, tr₂, hx, hf, rfl⟩ | ⟨_, _, _, he⟩
    · cases r with
      | none =>
        obtain ⟨-, he⟩ := runL_ret_iff.1 hf
        cases he
      | some r =>
        cases r with
        | inr b =>
          obtain ⟨-, he⟩ := runL_ret_iff.1 hf
          cases he
        | inl a'' =>
          obtain ⟨rfl, he⟩ := runL_ret_iff.1 hf
          cases he
          exact inv.closed s c a' s' tr₁ hc (runL_cut_some_inv (k c.1) (hkn c.1) hx)
    · cases he

/-- **The interruptible action of such a program is one.** -/
def RFin.cut (stop : (β : Type) → E β → Bool) :
    {α : Type} → {x : Prog E σ ε α} → RFin h x → RFin h (cutP stop x)
  | _, _, .plain hxl hxn => .plain (listed_cut stop _ hxl) (noLoop_cut stop _ hxn)
  | _, _, .bind hx hf => .bind (RFin.cut stop hx) fun r =>
      match r with
      | none => .plain (listed_ret _) trivial
      | some a => RFin.cut stop (hf a)
  | _, _, .loop (d := d) hkl hkn inv =>
    .loop (d := d)
      (fun a => ⟨listed_cut stop _ (hkl a), fun r => by
        rcases r with _ | _ | _ <;> exact listed_ret _⟩)
      (fun a => ⟨noLoop_cut stop _ (hkn a), fun r => by
        rcases r with _ | _ | _ <;> exact trivial⟩)
      (inv.cut hkn stop)

/-- **And so is the stopped action.** -/
def RFin.stop (stop : (β : Type) → E β → Bool) {x : Prog E σ ε α} (w : RFin h x) :
    RFin h (stopP stop x) :=
  .bind (w.cut stop) fun _ => .plain Act.listed_pick trivial

end Cut

/-! ## The searches, with no fuel -/

/-- **A model the validator can search with no fuel**: a finitary witness for the replay of
every action, and of every action stopped before an operation. -/
structure FinModel (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) : Type 1 where
  line : ∀ l, Act.Finitary (replay h M (acts l))
  stop : ∀ l a, Act.Finitary (replay h M (stopP (N.is a) (acts l)))

/-- The witness of a model, from a witness on each action. -/
def FinModel.ofRFin {h : Handler E σ ε} (hl : ∀ β (c : E β), (h β c).Listed)
    (hn : ∀ β (c : E β), (h β c).NoLoop) (M : Matcher E W) (N : OpName E A)
    {acts : Lab → Prog E σ ε α} (w : ∀ l, RFin h (acts l)) : FinModel h M N acts where
  line l := (w l).replay hl hn M
  stop l a := ((w l).stop (N.is a)).replay hl hn M

section Search

variable [DecidableEq σ] {h : Handler E σ ε} {M : Matcher E W} {N : OpName E A}
  {acts : Lab → Prog E σ ε α} {view : σ → Ob}

/-- The states one line can end in, found by the search of `Act.evalF`. -/
def lineEndsF {γ : Type} {x : Prog E σ ε γ} (w : Act.Finitary (replay h M x)) (acc : σ → Bool)
    (s : σ) (ops : List W) : List σ :=
  (Act.evalF w (s, ops)).filterMap (endState acc)

/-- **The line check with no fuel is exact**, for a program that halts or not. -/
theorem mem_lineEndsF {γ : Type} {x : Prog E σ ε γ} (w : Act.Finitary (replay h M x))
    {acc : σ → Bool} {s s' : σ} {ops : List W} :
    s' ∈ lineEndsF w acc s ops ↔
      ∃ tr a, ops = tr.map M.enc ∧ RunL h x s tr (.ok a s') ∧ acc s' = true := by
  simp only [lineEndsF, List.mem_filterMap, endState_eq]
  constructor
  · rintro ⟨r, hr, a, rfl, ha⟩
    obtain ⟨tr, hw, hrun⟩ := replay_ok.1 ((Act.run_iff_evalF w).2 hr)
    exact ⟨tr, a, hw, hrun, ha⟩
  · rintro ⟨tr, a, hw, hrun, ha⟩
    exact ⟨_, (Act.run_iff_evalF w).1 (replay_ok.2 ⟨tr, hw, hrun⟩), a, rfl, ha⟩

/-- Whether some state of `front` has a good run with operations `ops`. -/
def runsF {γ : Type} {x : Prog E σ ε γ} (w : Act.Finitary (replay h M x)) (front : List σ)
    (ops : List W) : Bool :=
  front.any fun s => !(lineEndsF w (fun _ => true) s ops).isEmpty

theorem runsF_iff {γ : Type} {x : Prog E σ ε γ} (w : Act.Finitary (replay h M x))
    {front : List σ} {ops : List W} :
    runsF w front ops = true ↔
      ∃ s ∈ front, ∃ tr r s', ops = tr.map M.enc ∧ RunL h x s tr (.ok r s') := by
  simp only [runsF, List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨s, hs, s', hm⟩
    obtain ⟨tr, a, hw, hr, -⟩ := (mem_lineEndsF w).1 hm
    exact ⟨s, hs, tr, a, s', hw, hr⟩
  · rintro ⟨s, hs, tr, a, s', hw, hr⟩
    exact ⟨s, hs, s', (mem_lineEndsF w).2 ⟨tr, a, hw, hr, rfl⟩⟩

/-- **The searches with no fuel.** They always answer. -/
def Search.fin (F : FinModel h M N acts) (view : σ → Ob) : Search σ Lab W Ob A where
  line front ln :=
    some (front.flatMap fun s => lineEndsF (F.line ln.lab) (ln.accepts view) s ln.ops)
  abort front lab ops a :=
    some (match a with
      | some a => runsF (F.stop lab a) front ops
      | none => !ops.isEmpty && runsF (F.line lab) front ops)

theorem Search.fin_exact (F : FinModel h M N acts) :
    (Search.fin F view).Exact h M N acts view where
  line := fun {front ln front'} hl s' => by
    cases hl
    rw [List.mem_flatMap]
    exact ⟨fun ⟨t, ht, hm⟩ => ⟨t, ht, (mem_lineEndsF _).1 hm⟩,
      fun ⟨t, ht, hw⟩ => ⟨t, ht, (mem_lineEndsF _).2 hw⟩⟩
  abort := fun {front lab ops a b} hb => by
    cases hb
    cases a with
    | some a =>
      show runsF _ _ _ = true ↔ _
      rw [runsF_iff]
      constructor
      · rintro ⟨s, hs, tr, u, t, hw, hr⟩; exact ⟨s, hs, tr, t, hw, runL_stopP.1 hr⟩
      · rintro ⟨s, hs, tr, t, hw, hr⟩; exact ⟨s, hs, tr, (), t, hw, runL_stopP.2 hr⟩
    | none =>
      show (!ops.isEmpty && runsF _ _ _) = true ↔ _
      rw [Bool.and_eq_true, runsF_iff]
      constructor
      · rintro ⟨he, s, hs, hp⟩
        exact ⟨s, hs, fun h0 => by simp [h0] at he, hp⟩
      · rintro ⟨s, hs, hne, hp⟩
        refine ⟨?_, s, hs, hp⟩
        cases ops with
        | nil => exact (hne rfl).elim
        | cons _ _ => rfl

/-- **The validator with no fuel**: `acheckBy` over the searches of `Act.evalF`. -/
def acheckF {G : σ → σ → Prop} (C : Closer σ G) (F : FinModel h M N acts) (view : σ → Ob) :
    List σ → List (ALine Lab W Ob A) → Option (AEnd σ) :=
  acheckBy C (Search.fin F view)

variable {G : σ → σ → Prop} {C : Closer σ G} {F : FinModel h M N acts}

/-- **Its verdict is exact**, with hidden steps between entries: the statement of
`acheck_exact_gap`. -/
theorem acheckF_exact {front : List σ} {entries : List (ALine Lab W Ob A)} {res : AEnd σ}
    (hv : acheckF C F view front entries = some res) (o' : AState σ) :
    res.Has o' ↔ ∃ s ∈ front, HSteps (aGap G) (AStep h M N acts view) (.live s) entries o' :=
  acheckBy_exact (Search.fin_exact F) entries front res hv o'

/-- **The validator with no fuel answers on every log**, from every frontier, when its closer
is exact on every frontier. The model may have loops, and they may diverge. -/
theorem acheckF_answers (hok : ∀ front, C.ok front = true) :
    ∀ (entries : List (ALine Lab W Ob A)) (front : List σ),
      ∃ res, acheckF C F view front entries = some res
  | [], front => ⟨_, by rw [acheckF, acheckBy, ite_eq_left (hok front)]⟩
  | .line ln :: rest, front => by
    obtain ⟨res, hres⟩ := acheckF_answers hok rest
      (((C.list front).flatMap fun s =>
        lineEndsF (F.line ln.lab) (ln.accepts view) s ln.ops))
    exact ⟨res, by rw [acheckF, acheckBy, ite_eq_left (hok front)]; exact hres⟩
  | .abort lab ops a :: rest, front => ⟨_, by rw [acheckF, acheckBy, ite_eq_left (hok front)]; rfl⟩

/-- **Where the validator with fuel answers, the two agree.** -/
theorem acheckF_agrees {n : Nat} {front : List σ} {entries : List (ALine Lab W Ob A)}
    {res res' : AEnd σ} (hv : acheck C n h M N acts view front entries = some res)
    (hv' : acheckF C F view front entries = some res') (o : AState σ) :
    res.Has o ↔ res'.Has o :=
  (acheck_exact_gap entries front res hv o).trans (acheckF_exact hv' o).symm

theorem acheckF_agrees_rejected {n : Nat} {front : List σ} {entries : List (ALine Lab W Ob A)}
    {res res' : AEnd σ} (hv : acheck C n h M N acts view front entries = some res)
    (hv' : acheckF C F view front entries = some res') :
    res.isRejected = res'.isRejected := by
  rw [Bool.eq_iff_iff, AEnd.isRejected_iff, AEnd.isRejected_iff]
  exact ⟨fun hr o ho => hr o ((acheckF_agrees hv hv' o).2 ho),
    fun hr o ho => hr o ((acheckF_agrees hv hv' o).1 ho)⟩

/-! ## Safe is never rejected, and the driver theorem -/

section Driver

variable {σ₁ : Type} {rc : Recover E σ₁ ε} {h₁ : Handler E σ₁ ε} {acts₁ : Lab → Prog E σ₁ ε α}
  {view₁ : σ₁ → Ob}

/-- **Safe is never rejected, for a model with loops**: the model explains every log of the
driver from the frontier exactly when the validator with no fuel answers on the log of every
execution and does not reject it. That it answers is `acheckF_answers`; no hypothesis is
left. -/
theorem safeF_iff_never_rejectedF (hok : ∀ front, C.ok front = true) {s₁ : σ₁}
    {front : List σ} :
    SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G h M N acts view) s₁ (· ∈ front) ↔
      ∀ atts o₁, Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁ →
        ∃ res, acheckF C F view front (logOf atts) = some res ∧ res.isRejected = false := by
  constructor
  · intro hsafe atts o₁ hs
    obtain ⟨res, hres⟩ := acheckF_answers (F := F) (view := view) hok (logOf atts) front
    obtain ⟨s₂, hF, o₂, hst⟩ := hsafe _ _ hs
    exact ⟨res, hres, Bool.eq_false_iff.2 fun hrej =>
      AEnd.isRejected_iff.1 hrej o₂ ((acheckF_exact hres o₂).2 ⟨s₂, hF, hst⟩)⟩
  · intro hall atts o₁ hs
    obtain ⟨res, hres, hacc⟩ := hall atts o₁ hs
    refine Classical.byContradiction fun hne => ?_
    have hrej : res.isRejected = true := AEnd.isRejected_iff.2 fun o ho =>
      let ⟨s, hs, hst⟩ := (acheckF_exact hres o).1 ho
      hne ⟨s, hs, o, hst⟩
    rw [hacc] at hrej
    cases hrej

/-- **The driver theorem over attempts, for a model with loops.** The hypotheses are those of
`attempts_sim`. The validator with no fuel answers on the log of every execution, and its
answer holds an end related to the driver's. -/
theorem acheckF_attempts {R : σ₁ → σ → Prop} (hh : HSim R h₁ h) (ha : ∀ l, PSim R (acts₁ l) (acts l))
    (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view s₂) (hP : Pre G)
    (hF : GapSim R (Skip rc h₁ acts₁) G) (hok : ∀ front, C.ok front = true) {s₁ : σ₁} {s₂ : σ}
    (hR : R s₁ s₂) {atts : List (Attempt Lab W Ob A)} {o₁ : AState σ₁}
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁) :
    ∃ res, acheckF C F view [s₂] (logOf atts) = some res ∧ ∃ o₂, res.Has o₂ ∧ aGap R o₁ o₂ := by
  obtain ⟨res, hres⟩ := acheckF_answers (F := F) (view := view) hok (logOf atts) [s₂]
  obtain ⟨o₂, hst, hR'⟩ := attempts_sim hh M ha hv N hP hF hR hs
  exact ⟨res, hres, o₂, (acheckF_exact hres o₂).2 ⟨s₂, List.mem_singleton_self _, hst⟩, hR'⟩

end Driver

end Search

end Prog

end Composed
