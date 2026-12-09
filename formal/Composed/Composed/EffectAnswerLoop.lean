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
  instance of) over these searches. `F : FinModel h M N acts P` holds a witness for the replay
  of every action and of every stopped action, finitary **from the states in `P`**
  (`Act.FinitaryOn`): `P` is an invariant of the validator's frontier (`FrontInv`: the gap and
  every line keep it), so a loop need be finite only from the states the validator meets.
  `P = True` is the witness from every state. A model whose loop is finite from its reachable
  states and from no other has the first and not the second (`Examples/NetAttemptFrom.lean`).
* **Its verdict is exact** from a frontier in `P` (`acheckF_exact`, the statement of
  `acheck_exact_gap`): the searches are exact there (`Search.fin_exactOn`), for loops that halt
  or not. This is the content.
* **It answers on every log** from a frontier in `P`, when the closer says ok on the frontiers
  in `P` (`acheckF_answers`). The searches answer by construction (`Search.fin` returns
  `some`); the statement is about the closer and the invariant. No hypothesis on loops beyond
  the witness: they may diverge. Where `acheck` answers, the two agree (`acheckF_agrees`).
* So safe is never rejected (`safeF_iff_never_rejectedF`), and the driver theorem over attempts
  is about every log (`acheckF_attempts`). Both are the cases, for these searches, of the
  statements over any exact searches (`safeF_iff_never_rejectedBy`, `acheckBy_attempts`).
* **The witness, from the model.** `RFin h P x` is a witness on the program, from the starts in
  `P`: a part without loops that lists its outcomes, a bind whose second part is searchable
  from the states the first can end in, or a loop whose body has no loop and whose
  configurations `(a, s)`, at the level of the model, are in a list closed under one round
  (`LoopInv`, owed from the starts in `P`). It gives the witness of the replay (`RFin.replay`:
  the replay of a round consumes a prefix of the line, so the loop's configurations are those
  of the model with a suffix of the line), and that of the stopped action (`RFin.stop`, by
  `runL_cut_some_inv`, which holds for programs with loops by `runL_loop_ind`).
  `FinModel.ofRFin` puts them together.
* Not covered: a loop inside the body of a loop (`RFin.loop` asks for a body without loops;
  `FinModel` itself does not), and a loop that reaches infinitely many configurations of the
  model from a state of the frontier, which has no witness.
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

/-- **From a start state in `P`, the loop reaches finitely many configurations of the model**:
a list, for each start state, that holds the start and is closed under one round of the body
that goes round again, whatever operations the round performed. The proofs are owed for the
start states in `P` only; `P = True` asks for every start. The list is the invariant of the
loop: closure is asked from its members. -/
structure LoopInv (h : Handler E σ ε) (P : σ → Prop) {α β : Type}
    (k : α → Prog E σ ε (α ⊕ β)) (a : α) where
  cs : σ → List (α × σ)
  start : ∀ s, P s → (a, s) ∈ cs s
  closed : ∀ s c a' s' tr, P s → c ∈ cs s → RunL h (k c.1) c.2 tr (.ok (.inl a') s') →
    (a', s') ∈ cs s

/-- **A program the validator can search with no fuel from the start states in `P`**: a part
without loops that lists its outcomes, a bind of such programs, the second from the states `Q`
the first can end in, or a loop whose body has no loop and that reaches finitely many
configurations of the model from a start in `P`. -/
inductive RFin (h : Handler E σ ε) : {α : Type} → (σ → Prop) → Prog E σ ε α → Type 1 where
  | plain {α : Type} {P : σ → Prop} {x : Prog E σ ε α} (hl : Listed x) (hn : NoLoop x) :
      RFin h P x
  | bind {α β : Type} {P : σ → Prop} {Q : α → σ → Prop} {x : Prog E σ ε α}
      {f : α → Prog E σ ε β} (hx : RFin h P x) (hf : ∀ a, RFin h (Q a) (f a))
      (hQ : ∀ s tr a s', P s → RunL h x s tr (.ok a s') → Q a s') : RFin h P (.bind x f)
  | loop {α β : Type} [d : DecidableEq α] {P : σ → Prop} {k : α → Prog E σ ε (α ⊕ β)} {a : α}
      (hl : ∀ a, Listed (k a)) (hn : ∀ a, NoLoop (k a)) (inv : LoopInv h P k a) :
      RFin h P (.loop k a)

/-- A bind whose second part is searchable from every state. -/
def RFin.bindAll {h : Handler E σ ε} {α β : Type} {P : σ → Prop} {x : Prog E σ ε α}
    {f : α → Prog E σ ε β} (hx : RFin h P x) (hf : ∀ a, RFin h (fun _ => True) (f a)) :
    RFin h P (.bind x f) :=
  .bind (Q := fun _ _ => True) hx hf fun _ _ _ _ _ _ => trivial

section Witness

variable {h : Handler E σ ε} (hl : ∀ β (c : E β), (h β c).Listed)
  (hn : ∀ β (c : E β), (h β c).NoLoop) (M : Matcher E W)

/-- **The loop of the replay reaches finitely many configurations from a start in `P`**: those
of the model, each with a suffix of the line. A round of the replay consumes a prefix of what
is left of the line. -/
def LoopInv.replay {P : σ → Prop} {α β : Type} [DecidableEq α] {k : α → Prog E σ ε (α ⊕ β)}
    {a : α} (inv : LoopInv h P k a) (hkl : ∀ a, Listed (k a)) (hkn : ∀ a, NoLoop (k a)) :
    Act.FinitaryOn (fun r : σ × List W => P r.1) (replay h M (.loop k a)) :=
  Act.FinitaryOn.loopClosed (k := fun a => Prog.replay h M (k a)) (Q := fun _ _ => True)
    (fun a => (Act.Finitary.ofNoLoop _ (listed_replay M hl (hkl a))
      (noLoop_replay M hn (hkn a))).on _)
    (fun r => (inv.cs r.1).flatMap fun c => (suffixes r.2).map fun w => (c.1, (c.2, w)))
    (fun r hr => ⟨List.mem_flatMap.2 ⟨(a, r.1), inv.start r.1 hr,
      List.mem_map.2 ⟨r.2, mem_suffixes.2 ⟨[], rfl⟩, rfl⟩⟩, trivial⟩)
    (fun r hr c c' hc _ hnx => by
      obtain ⟨c₀, hc₀, hm⟩ := List.mem_flatMap.1 hc
      obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.1 hm
      obtain ⟨tr, rest, o, hw, hrun, ho⟩ :=
        (run_replay h M (k c₀.1) c₀.2 w₀ _).1 (show (Prog.replay h M (k c₀.1)).Run (c₀.2, w₀)
          (.ok (.inl c'.1) c'.2) from hnx)
      cases o with
      | err _ _ => cases ho
      | ok r' s' =>
        simp only [Out.mapState, Out.ok.injEq] at ho
        obtain ⟨rfl, hs⟩ := ho
        obtain ⟨pre, hpre⟩ := mem_suffixes.1 hw₀
        refine ⟨List.mem_flatMap.2 ⟨(c'.1, s'), inv.closed r.1 c₀ c'.1 s' tr hr hc₀ hrun,
          List.mem_map.2 ⟨rest, mem_suffixes.2 ⟨pre ++ tr.map M.enc, ?_⟩, ?_⟩⟩, trivial⟩
        · rw [hpre, hw, List.append_assoc]
        · exact Prod.ext rfl hs.symm)

/-- **The replay of such a program is finitary from the starts in `P`**, with any line left,
under handlers that list their outcomes and have no loop. -/
def RFin.replay : {α : Type} → {P : σ → Prop} → {x : Prog E σ ε α} → RFin h P x →
    Act.FinitaryOn (fun r : σ × List W => P r.1) (replay h M x)
  | _, _, _, .plain hxl hxn =>
    (Act.Finitary.ofNoLoop _ (listed_replay M hl hxl) (noLoop_replay M hn hxn)).on _
  | _, _, _, .bind (Q := Q) (x := x) hx hf hQ =>
    Act.FinitaryOn.bind (Q := fun a (r : σ × List W) => Q a r.1) (RFin.replay hx)
      (fun a => RFin.replay (hf a)) fun r a r' hr hrun => by
        obtain ⟨tr, rest, o, -, hrl, ho⟩ := (run_replay h M x r.1 r.2 _).1 hrun
        cases o with
        | err _ _ => cases ho
        | ok a' s' =>
          simp only [Out.mapState, Out.ok.injEq] at ho
          obtain ⟨rfl, rfl⟩ := ho
          exact hQ _ _ _ _ hr hrl
  | _, _, _, .loop (d := d) hkl hkn inv => inv.replay hl hn M hkl hkn

end Witness

/-! ## The stopped action -/

section Cut

variable {h : Handler E σ ε}

/-- **Induction over the rounds of a loop**, on its logged runs: the loop exits or fails in a
round, or a round goes round again and the rest is a run of the loop. -/
theorem runL_loop_ind {α β : Type} {k : α → Prog E σ ε (α ⊕ β)}
    {motive : α → σ → List (Event E) → Out σ ε β → Prop}
    (exit : ∀ a s tr b s', RunL h (k a) s tr (.ok (.inr b) s') → motive a s tr (.ok b s'))
    (err : ∀ a s tr e s', RunL h (k a) s tr (.err e s') → motive a s tr (.err e s'))
    (round : ∀ a s tr₁ a' s₁ tr₂ o, RunL h (k a) s tr₁ (.ok (.inl a') s₁) →
      RunL h (.loop k a') s₁ tr₂ o → motive a' s₁ tr₂ o → motive a s (tr₁ ++ tr₂) o)
    {a : α} {s : σ} {tr : List (Event E)} {o : Out σ ε β} (hr : RunL h (.loop k a) s tr o) :
    motive a s tr o := by
  have key : ∀ {γ : Type} {y : Prog E σ ε γ} {s : σ} {tr : List (Event E)} {o : Out σ ε γ},
      RunL h y s tr o → ∀ (_ : γ = β),
        (∀ a o', HEq y (Prog.loop k a) → HEq o o' → motive a s tr o') ∧
        (∀ a o', HEq y (Prog.bind (k a) (again k)) → HEq o o' → motive a s tr o') := by
    intro γ y s tr o hy
    induction hy with
    | act hx => intro e; subst e; exact ⟨fun _ _ hy => (by cases hy), fun _ _ hy => by cases hy⟩
    | op hc => intro e; subst e; exact ⟨fun _ _ hy => (by cases hy), fun _ _ hy => by cases hy⟩
    | @bindOk _ _ x f s s' r tr₁ tr₂ o₂ hx hf _ ihf =>
      intro e; subst e
      refine ⟨fun _ _ hy => (by cases hy), fun a o' hy ho => ?_⟩
      cases hy
      cases ho
      cases r with
      | inl a' => exact round a s tr₁ a' s' tr₂ o₂ hx hf ((ihf rfl).1 a' o₂ HEq.rfl HEq.rfl)
      | inr b =>
        obtain ⟨rfl, rfl⟩ := runL_ret_iff.1 hf
        rw [List.append_nil]
        exact exit a s tr₁ b s' hx
    | bindErr hx _ =>
      intro e; subst e
      refine ⟨fun _ _ hy => (by cases hy), fun a o' hy ho => ?_⟩
      cases hy
      cases ho
      exact err a _ _ _ _ hx
    | loop hl ih =>
      intro e; subst e
      refine ⟨fun a o' hy ho => ?_, fun _ _ hy => by cases hy⟩
      cases hy
      cases ho
      exact (ih rfl).2 _ _ HEq.rfl HEq.rfl
  exact (key hr rfl).1 a o HEq.rfl HEq.rfl

/-- **A run of the interruptible action that was not stopped is a run of the action**, loops
included. `runL_cut_some` is the converse. -/
theorem runL_cut_some_inv {stop : (β : Type) → E β → Bool} {α : Type} (x : Prog E σ ε α) :
    ∀ {s s' : σ} {tr : List (Event E)} {a : α},
      RunL h (cutP stop x) s tr (.ok (some a) s') → RunL h x s tr (.ok a s') := by
  induction x with
  | act z =>
    intro s s' tr a hr
    rcases runL_bind_iff.1 hr with ⟨r, s₁, tr₁, tr₂, hx, hf, rfl⟩ | ⟨_, _, _, he⟩
    · obtain ⟨rfl, he⟩ := runL_ret_iff.1 hf
      cases he
      rw [List.append_nil]
      exact hx
    · cases he
  | op c =>
    intro s s' tr a hr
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
  | bind x f ihx ihf =>
    intro s s' tr a hr
    rcases runL_bind_iff.1 hr with ⟨r, s₁, tr₁, tr₂, hx, hf, rfl⟩ | ⟨_, _, _, he⟩
    · cases r with
      | none =>
        obtain ⟨-, he⟩ := runL_ret_iff.1 hf
        cases he
      | some b => exact .bindOk (ihx hx) (ihf b hf)
    · cases he
  | loop k a₀ ih =>
    intro s s' tr b hr
    refine runL_loop_ind (h := h) (k := fun a => Prog.bind (cutP stop (k a)) cutL)
      (motive := fun a s tr o => ∀ b s', o = .ok (some b) s' →
        RunL h (.loop k a) s tr (.ok b s')) ?_ ?_ ?_ hr b s' rfl
    · intro a s tr ob s₁ hk b s' ho
      cases ho
      rcases runL_bind_iff.1 hk with ⟨r, s₂, tr₁, tr₂, hx, hf, rfl⟩ | ⟨_, _, _, he⟩
      · rcases r with _ | a' | b'
        · obtain ⟨-, he⟩ := runL_ret_iff.1 hf
          cases he
        · obtain ⟨-, he⟩ := runL_ret_iff.1 hf
          cases he
        · obtain ⟨rfl, he⟩ := runL_ret_iff.1 hf
          cases he
          exact .loop (.bindOk (ih a hx) runL_ret)
      · cases he
    · intro a s tr e s₁ _ b s' ho
      cases ho
    · intro a s tr₁ a' s₁ tr₂ o hk _ ih' b s' ho
      rcases runL_bind_iff.1 hk with ⟨r, s₂, tr₃, tr₄, hx, hf, rfl⟩ | ⟨_, _, _, he⟩
      · rcases r with _ | a'' | b'
        · obtain ⟨-, he⟩ := runL_ret_iff.1 hf
          cases he
        · obtain ⟨rfl, he⟩ := runL_ret_iff.1 hf
          cases he
          rw [List.append_nil]
          exact .loop (.bindOk (ih a hx) (ih' b s' ho))
        · obtain ⟨-, he⟩ := runL_ret_iff.1 hf
          cases he
      · cases he

/-- The interruptible loop reaches the configurations of the loop. -/
def LoopInv.cut {P : σ → Prop} {α β : Type} {k : α → Prog E σ ε (α ⊕ β)} {a : α}
    (inv : LoopInv h P k a) (stop : (β : Type) → E β → Bool) :
    LoopInv h P (fun a => .bind (cutP stop (k a)) cutL) a where
  cs := inv.cs
  start := inv.start
  closed := fun s c a' s' tr hp hc hr => by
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
          exact inv.closed s c a' s' tr₁ hp hc (runL_cut_some_inv (k c.1) hx)
    · cases he

/-- **The interruptible action of such a program is one**, from the same starts. -/
def RFin.cut (stop : (β : Type) → E β → Bool) :
    {α : Type} → {P : σ → Prop} → {x : Prog E σ ε α} → RFin h P x → RFin h P (cutP stop x)
  | _, _, _, .plain hxl hxn => .plain (listed_cut stop _ hxl) (noLoop_cut stop _ hxn)
  | _, _, _, .bind (Q := Q) (x := x) hx hf hQ =>
    .bind (Q := fun r s => match r with | none => True | some a => Q a s) (RFin.cut stop hx)
      (fun r =>
        match r with
        | none => .plain (listed_ret _) trivial
        | some a => RFin.cut stop (hf a))
      (fun s tr r s' hp hr =>
        match r, hr with
        | none, _ => trivial
        | some a, hr => hQ s tr a s' hp (runL_cut_some_inv x hr))
  | _, _, _, .loop (d := d) hkl hkn inv =>
    .loop (d := d)
      (fun a => ⟨listed_cut stop _ (hkl a), fun r => by
        rcases r with _ | _ | _ <;> exact listed_ret _⟩)
      (fun a => ⟨noLoop_cut stop _ (hkn a), fun r => by
        rcases r with _ | _ | _ <;> exact trivial⟩)
      (inv.cut stop)

/-- **And so is the stopped action.** -/
def RFin.stop (stop : (β : Type) → E β → Bool) {P : σ → Prop} {x : Prog E σ ε α}
    (w : RFin h P x) : RFin h P (stopP stop x) :=
  (w.cut stop).bindAll fun _ => .plain Act.listed_pick trivial

end Cut

/-! ## The searches, with no fuel -/

/-- **A model the validator can search with no fuel from the states in `P`**: a witness,
finitary from the starts in `P` with any line left, for the replay of every action, and of
every action stopped before an operation. `P` is meant to be an invariant of the validator's
frontier (`FrontInv`); `P = True` asks for every state. An action whose loop is finite from the
states the model reaches and from no other has such a witness and no global one
(`Examples/NetAttemptFrom.lean`). -/
structure FinModel (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (P : σ → Prop) : Type 1 where
  line : ∀ l, Act.FinitaryOn (fun r : σ × List W => P r.1) (replay h M (acts l))
  stop : ∀ l a,
    Act.FinitaryOn (fun r : σ × List W => P r.1) (replay h M (stopP (N.is a) (acts l)))

/-- The witness of a model, from a witness on each action. -/
def FinModel.ofRFin {h : Handler E σ ε} (hl : ∀ β (c : E β), (h β c).Listed)
    (hn : ∀ β (c : E β), (h β c).NoLoop) (M : Matcher E W) (N : OpName E A)
    {acts : Lab → Prog E σ ε α} {P : σ → Prop} (w : ∀ l, RFin h P (acts l)) :
    FinModel h M N acts P where
  line l := (w l).replay hl hn M
  stop l a := ((w l).stop (N.is a)).replay hl hn M

section Search

variable [DecidableEq σ] {h : Handler E σ ε} {M : Matcher E W} {N : OpName E A}
  {acts : Lab → Prog E σ ε α} {view : σ → Ob}

/-- The states one line can end in, found by the search of `Act.evalFOn`. -/
def lineEndsF {γ : Type} {x : Prog E σ ε γ} {Pr : σ × List W → Prop}
    (w : Act.FinitaryOn Pr (replay h M x)) (acc : σ → Bool) (s : σ) (ops : List W) : List σ :=
  (Act.evalFOn w (s, ops)).filterMap (endState acc)

/-- **The line check with no fuel is exact** from a start the witness covers, for a program
that halts or not. -/
theorem mem_lineEndsF {γ : Type} {x : Prog E σ ε γ} {Pr : σ × List W → Prop}
    (w : Act.FinitaryOn Pr (replay h M x)) {acc : σ → Bool} {s s' : σ} {ops : List W}
    (hp : Pr (s, ops)) :
    s' ∈ lineEndsF w acc s ops ↔
      ∃ tr a, ops = tr.map M.enc ∧ RunL h x s tr (.ok a s') ∧ acc s' = true := by
  simp only [lineEndsF, List.mem_filterMap, endState_eq]
  constructor
  · rintro ⟨r, hr, a, rfl, ha⟩
    obtain ⟨tr, hw, hrun⟩ := replay_ok.1 ((Act.run_iff_evalFOn w hp).2 hr)
    exact ⟨tr, a, hw, hrun, ha⟩
  · rintro ⟨tr, a, hw, hrun, ha⟩
    exact ⟨_, (Act.run_iff_evalFOn w hp).1 (replay_ok.2 ⟨tr, hw, hrun⟩), a, rfl, ha⟩

/-- Whether some state of `front` has a good run with operations `ops`. -/
def runsF {γ : Type} {x : Prog E σ ε γ} {Pr : σ × List W → Prop}
    (w : Act.FinitaryOn Pr (replay h M x)) (front : List σ) (ops : List W) : Bool :=
  front.any fun s => !(lineEndsF w (fun _ => true) s ops).isEmpty

theorem runsF_iff {γ : Type} {x : Prog E σ ε γ} {Pr : σ × List W → Prop}
    (w : Act.FinitaryOn Pr (replay h M x)) {front : List σ} {ops : List W}
    (hp : ∀ s ∈ front, Pr (s, ops)) :
    runsF w front ops = true ↔
      ∃ s ∈ front, ∃ tr r s', ops = tr.map M.enc ∧ RunL h x s tr (.ok r s') := by
  simp only [runsF, List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨s, hs, s', hm⟩
    obtain ⟨tr, a, hw, hr, -⟩ := (mem_lineEndsF w (hp s hs)).1 hm
    exact ⟨s, hs, tr, a, s', hw, hr⟩
  · rintro ⟨s, hs, tr, a, s', hw, hr⟩
    exact ⟨s, hs, s', (mem_lineEndsF w (hp s hs)).2 ⟨tr, a, hw, hr, rfl⟩⟩

variable {P : σ → Prop}

/-- **The searches with no fuel.** They always answer. -/
def Search.fin (F : FinModel h M N acts P) (view : σ → Ob) : Search σ Lab W Ob A where
  line front ln :=
    some (front.flatMap fun s => lineEndsF (F.line ln.lab) (ln.accepts view) s ln.ops)
  abort front lab ops a :=
    some (match a with
      | some a => runsF (F.stop lab a) front ops
      | none => !ops.isEmpty && runsF (F.line lab) front ops)

/-- They answer by construction, from every frontier. Their content is that the answer is
right (`Search.fin_exactOn`). -/
theorem Search.fin_answers (F : FinModel h M N acts P) (P' : σ → Prop) :
    (Search.fin F view).AnswersOn P' :=
  ⟨fun _ _ _ => ⟨_, rfl⟩, fun _ _ _ _ _ => ⟨_, rfl⟩⟩

/-- **The searches with no fuel are exact from the frontiers in `P`**, for a model with loops
that halt or not. This is where the witness is used. -/
theorem Search.fin_exactOn (F : FinModel h M N acts P) :
    (Search.fin F view).ExactOn P h M N acts view where
  line := fun {front ln front'} hf hl s' => by
    cases hl
    rw [List.mem_flatMap]
    exact ⟨fun ⟨t, ht, hm⟩ => ⟨t, ht, (mem_lineEndsF _ (hf t ht)).1 hm⟩,
      fun ⟨t, ht, hw⟩ => ⟨t, ht, (mem_lineEndsF _ (hf t ht)).2 hw⟩⟩
  abort := fun {front lab ops a b} hf hb => by
    cases hb
    cases a with
    | some a =>
      show runsF _ _ _ = true ↔ _
      rw [runsF_iff _ fun s hs => hf s hs]
      constructor
      · rintro ⟨s, hs, tr, u, t, hw, hr⟩; exact ⟨s, hs, tr, t, hw, runL_stopP.1 hr⟩
      · rintro ⟨s, hs, tr, t, hw, hr⟩; exact ⟨s, hs, tr, (), t, hw, runL_stopP.2 hr⟩
    | none =>
      show (!ops.isEmpty && runsF _ _ _) = true ↔ _
      rw [Bool.and_eq_true, runsF_iff _ fun s hs => hf s hs]
      constructor
      · rintro ⟨he, s, hs, hp⟩
        exact ⟨s, hs, fun h0 => by simp [h0] at he, hp⟩
      · rintro ⟨s, hs, hne, hp⟩
        refine ⟨?_, s, hs, hp⟩
        cases ops with
        | nil => exact (hne rfl).elim
        | cons _ _ => rfl

/-- The searches of a witness from every state are exact. -/
theorem Search.fin_exact (F : FinModel h M N acts fun _ => True) :
    (Search.fin F view).Exact h M N acts view :=
  (Search.fin_exactOn F).exact

/-- **The validator with no fuel**: `acheckBy` over the searches of `Act.evalFOn`. -/
def acheckF {G : σ → σ → Prop} (C : Closer σ G) (F : FinModel h M N acts P) (view : σ → Ob) :
    List σ → List (ALine Lab W Ob A) → Option (AEnd σ) :=
  acheckBy C (Search.fin F view)

variable {G : σ → σ → Prop} {C : Closer σ G} {F : FinModel h M N acts P}

/-- **Its verdict is exact**, with hidden steps between entries, from a frontier in `P`, for
`P` an invariant of the frontier: the statement of `acheck_exact_gap`. -/
theorem acheckF_exact (hI : FrontInv P G h M acts view) {front : List σ}
    {entries : List (ALine Lab W Ob A)} {res : AEnd σ} (hf : ∀ s ∈ front, P s)
    (hv : acheckF C F view front entries = some res) (o' : AState σ) :
    res.Has o' ↔ ∃ s ∈ front, HSteps (aGap G) (AStep h M N acts view) (.live s) entries o' :=
  acheckBy_exactOn (Search.fin_exactOn F) hI entries front res hf hv o'

/-- **The validator with no fuel answers on every log**, from every frontier in `P`, when its
closer says ok on the frontiers in `P`. That its searches answer is by construction
(`Search.fin` returns `some`); what this statement carries is the closer, and the invariant
that keeps the frontier in `P`. The content for a model with loops is that the answer is the
model's: `Search.fin_exactOn`, `acheckF_exact`. -/
theorem acheckF_answers (hI : FrontInv P G h M acts view)
    (hok : ∀ front, (∀ s ∈ front, P s) → C.ok front = true)
    (entries : List (ALine Lab W Ob A)) (front : List σ) (hf : ∀ s ∈ front, P s) :
    ∃ res, acheckF C F view front entries = some res :=
  acheckBy_answersOn (Search.fin_exactOn F) hI (Search.fin_answers F P) hok entries front hf

/-- **Where the validator with fuel answers, the two agree.** -/
theorem acheckF_agrees (hI : FrontInv P G h M acts view) {n : Nat} {front : List σ}
    {entries : List (ALine Lab W Ob A)} {res res' : AEnd σ} (hf : ∀ s ∈ front, P s)
    (hv : acheck C n h M N acts view front entries = some res)
    (hv' : acheckF C F view front entries = some res') (o : AState σ) :
    res.Has o ↔ res'.Has o :=
  (acheck_exact_gap entries front res hv o).trans (acheckF_exact hI hf hv' o).symm

theorem acheckF_agrees_rejected (hI : FrontInv P G h M acts view) {n : Nat} {front : List σ}
    {entries : List (ALine Lab W Ob A)} {res res' : AEnd σ} (hf : ∀ s ∈ front, P s)
    (hv : acheck C n h M N acts view front entries = some res)
    (hv' : acheckF C F view front entries = some res') :
    res.isRejected = res'.isRejected := by
  rw [Bool.eq_iff_iff, AEnd.isRejected_iff, AEnd.isRejected_iff]
  exact ⟨fun hr o ho => hr o ((acheckF_agrees hI hf hv hv' o).2 ho),
    fun hr o ho => hr o ((acheckF_agrees hI hf hv hv' o).1 ho)⟩

/-! ## Safe is never rejected, and the driver theorem -/

section Driver

variable {σ₁ : Type} {rc : Recover E σ₁ ε} {h₁ : Handler E σ₁ ε} {acts₁ : Lab → Prog E σ₁ ε α}
  {view₁ : σ₁ → Ob}

/-- **Safe is never rejected, for a model with loops**: the model explains every log of the
driver from a frontier in `P` exactly when the validator with no fuel answers on the log of
every execution and does not reject it. The case of `safeF_iff_never_rejectedBy` for the
searches with no fuel; that the validator answers is `acheckF_answers`. -/
theorem safeF_iff_never_rejectedF (hI : FrontInv P G h M acts view)
    (hok : ∀ front, (∀ s ∈ front, P s) → C.ok front = true) {s₁ : σ₁} {front : List σ}
    (hf : ∀ s ∈ front, P s) :
    SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G h M N acts view) s₁ (· ∈ front) ↔
      ∀ atts o₁, Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁ →
        ∃ res, acheckF C F view front (logOf atts) = some res ∧ res.isRejected = false :=
  safeF_iff_never_rejectedBy C (Search.fin_exactOn F) hI hf fun entries =>
    acheckF_answers hI hok entries front hf

/-- **The driver theorem over attempts, for a model with loops.** The hypotheses are those of
`attempts_sim`, and the model's start is in the invariant `P`. The validator with no fuel
answers on the log of every execution, and its answer holds an end related to the driver's:
`acheckF_answers` and the case of `acheckBy_attempts` for the searches with no fuel. -/
theorem acheckF_attempts {R : σ₁ → σ → Prop} (hh : HSim R h₁ h) (ha : ∀ l, PSim R (acts₁ l) (acts l))
    (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view s₂) (hP : Pre G)
    (hF : GapSim R (Skip rc h₁ acts₁) G) (hI : FrontInv P G h M acts view)
    (hok : ∀ front, (∀ s ∈ front, P s) → C.ok front = true) {s₁ : σ₁} {s₂ : σ}
    (hR : R s₁ s₂) (hp : P s₂) {atts : List (Attempt Lab W Ob A)} {o₁ : AState σ₁}
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁) :
    ∃ res, acheckF C F view [s₂] (logOf atts) = some res ∧ ∃ o₂, res.Has o₂ ∧ aGap R o₁ o₂ := by
  obtain ⟨res, hres⟩ := acheckF_answers (F := F) hI hok (logOf atts) [s₂]
    fun _ hm => List.mem_singleton.1 hm ▸ hp
  exact ⟨res, hres,
    acheckBy_attempts hh M ha hv N hP hF C (Search.fin_exactOn F) hI hp hR hs hres⟩

end Driver

end Search

end Prog

end Composed
