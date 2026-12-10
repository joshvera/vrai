import Pipeline.Fx
import Composed.EffectSubst

/-!
# Handler substitution into Typed TLA is the semantics of effects

`formal/Composed` gives a program with operations (`Prog`) a meaning under any handler
(`Prog.handle`), and proves handler substitution on models built from such programs
(`EModel.step_sim`, `EModel.behaviour_subst`). This file reads an `FAct` as such a program
(`FAct.den`) and a Typed TLA handler `H : Ops` as a handler over the state `Val` (`hdOf H`),
and proves:

* `inline_sim`, **conservativity**: the Typed TLA action `A.inline H`, run with the handler's
  state in `hV`, has exactly the outcomes of the program `A.den` under `hdOf H`: its
  successors are the pairs of a workload state and a handler state that a good run ends in,
  and it errs exactly when some run fails. The proof is one induction on `A`; the operation
  case goes through the leaves of the handler's action (`graft_mem`, `graft_err`).

The hypotheses are syntactic and decided (`Ops.okB`, `FAct.wf`): a handler's action reads only
`hV` and `aV`; the workload neither reads nor binds a name of `Hid`, which holds `hV`, `aV`,
`rV` and every name a handler's action binds.
-/

namespace Pipeline

open TypedTLA Composed

variable {cf : Cfg}

/-- The interface of an `FAct`: an operation by name, on a value, returning a value. -/
inductive FxOp : Type → Type where
  | call (n : OpName) (arg : Val) : FxOp Val

/-- A workload: a program over its own state, a `Val`. -/
abbrev FProg := Prog FxOp Val Unit Unit

def failP : FProg := .act (Act.fail ())
def blockP : FProg := .act (Act.assume False)

mutual
/-- **The meaning of an `FAct`** in the environment `ρ`: a program whose steps evaluate Typed
TLA expressions, whose `ret e` writes the workload's next state, and whose operations are
operations. No handler and no handler state appears. -/
def FAct.den (cf : Cfg) : FAct → ValEnv → FProg
  | .ret e, ρ => match evalM cf .empty ρ e with
    | .ok v => .act (Act.set v)
    | .err => failP
  | .letAct x e a, ρ => match evalM cf .empty ρ e with
    | .ok v => a.den cf (ρ.extend x v)
    | .err => failP
  | .req c a, ρ => match evalM cf .empty ρ c with
    | .ok (.bool true) => a.den cf ρ
    | .ok (.bool false) => blockP
    | _ => failP
  | .any bs, ρ => FAct.dens cf bs ρ
  | .oneOf x d a, ρ => match evalM cf .empty ρ d with
    | .ok (.set xs) =>
      .bind (.act (Act.pick (.list (sortVals xs)))) fun v => a.den cf (ρ.extend x v)
    | _ => failP
  | .op n arg x k, ρ => match evalM cf .empty ρ arg with
    | .ok a => .bind (.op (.call n a)) fun r => k.den cf (ρ.extend x r)
    | .err => failP
def FAct.dens (cf : Cfg) : List FAct → ValEnv → FProg
  | [], _ => blockP
  | a :: rest, ρ =>
    .bind (.act (Act.pick (.list [true, false]))) fun b =>
      bif b then a.den cf ρ else FAct.dens cf rest ρ
end

/-- The environment of a handler's action: its state and the operation's argument. -/
def henv (c a : Val) : ValEnv := ValEnv.extend (ValEnv.extend (fun _ => none) hV c) aV a

/-- The outcomes of an operation from the handler state `c`: per value `(c', r)` the handler's
action returns, the result `r` in state `c'`; a failure for a value that is no pair, and for
an error of the action. -/
def outsOf (c : Val) (r : List Val × Bool) : List (Out Val Unit Val) :=
  r.1.map (fun v => match v with
    | .pair c' r => .ok r c'
    | _ => .err () c) ++ (if r.2 then [.err () c] else [])

/-- **A Typed TLA handler as a handler of `formal/Composed`**, over the state `Val`. -/
def hdOf (cf : Cfg) (H : Ops) : Handler FxOp Val Unit := fun _ op =>
  match op with
  | .call n a => .step fun c => .list (outsOf c (evalActionM cf (henv c a) (H.body n)))

/-- A workload in the world, its interface bound to `h` (`EModel.bound`'s body). -/
def wrld {τ : Type} (h : Handler FxOp τ Unit) (P : FProg) : Act (Val × τ) Unit Unit :=
  Prog.handle (Handler.at (Lens.snd Val τ) h) (Prog.inWorld τ P)

theorem wrld_act {τ : Type} (h : Handler FxOp τ Unit) (x : Act Val Unit Unit) :
    wrld h (.act x) = Act.zoom (Lens.fst Val τ) x := rfl

theorem wrld_bind_act {τ α : Type} (h : Handler FxOp τ Unit) (x : Act Val Unit α)
    (f : α → FProg) :
    wrld h (.bind (.act x) f) = Act.bind (Act.zoom (Lens.fst Val τ) x) (fun a => wrld h (f a)) :=
  rfl

theorem wrld_bind_op {τ : Type} (h : Handler FxOp τ Unit) (c : FxOp Val) (f : Val → FProg) :
    wrld h (.bind (.op c) f) =
      Act.bind (Act.zoom (Lens.snd Val τ) (h _ c)) (fun a => wrld h (f a)) := rfl

/-! ## Runs of the pieces -/

section runs

variable {τ : Type}

theorem run_fail_w {w : Val × τ} {o : Out (Val × τ) Unit Unit} :
    (Act.zoom (Lens.fst Val τ) (Act.fail ())).Run w o ↔ o = .err () w := by
  rw [Act.run_zoom]
  constructor
  · rintro ⟨o', ho, rfl⟩; rw [Act.run_fail.1 ho]; rfl
  · rintro rfl; exact ⟨_, Act.run_fail.2 rfl, rfl⟩

theorem run_block_w {w : Val × τ} {o : Out (Val × τ) Unit Unit} :
    ¬ (Act.zoom (Lens.fst Val τ) (Act.assume False)).Run w o := by
  rw [Act.run_zoom]
  rintro ⟨o', ho, -⟩
  exact (Act.run_assume.1 ho).1

theorem run_set_w {w : Val × τ} {v : Val} {o : Out (Val × τ) Unit Unit} :
    (Act.zoom (Lens.fst Val τ) (Act.set v)).Run w o ↔ o = .ok () (v, w.2) := by
  rw [Act.run_zoom]
  constructor
  · rintro ⟨o', ho, rfl⟩; rw [Act.run_set.1 ho]; rfl
  · rintro rfl; exact ⟨_, Act.run_set.2 rfl, rfl⟩

theorem run_pick_w {α : Type} {xs : List α} {f : α → Act (Val × τ) Unit Unit} {w : Val × τ}
    {o : Out (Val × τ) Unit Unit} :
    (Act.bind (Act.zoom (Lens.fst Val τ) (Act.pick (.list xs))) f).Run w o ↔
      ∃ x ∈ xs, (f x).Run w o := by
  rw [Act.run_bind]
  constructor
  · rintro (⟨a, s', hx, hf⟩ | ⟨e, s', hx, -⟩)
    · obtain ⟨o', ho, he⟩ := (Act.run_zoom _ _ _ _).1 hx
      obtain ⟨x, hm, rfl⟩ := Act.run_pick.1 ho
      cases he
      exact ⟨_, hm, hf⟩
    · obtain ⟨o', ho, he⟩ := (Act.run_zoom _ _ _ _).1 hx
      obtain ⟨x, hm, rfl⟩ := Act.run_pick.1 ho
      cases he
  · rintro ⟨x, hm, hf⟩
    exact .inl ⟨x, w, (Act.run_zoom _ _ _ _).2 ⟨_, Act.run_pick.2 ⟨x, hm, rfl⟩, rfl⟩, hf⟩

end runs

/-- What the handler `hdOf H` does in the world, by the values its action returns. -/
theorem run_hd (H : Ops) (n : OpName) (a d c : Val) (o : Out (Val × Val) Unit Val) :
    (Act.zoom (Lens.snd Val Val) (hdOf cf H _ (.call n a))).Run (d, c) o ↔
      (∃ c' r, Val.pair c' r ∈ (evalActionM cf (henv c a) (H.body n)).1 ∧ o = .ok r (d, c')) ∨
      (((∃ v ∈ (evalActionM cf (henv c a) (H.body n)).1, ∀ c' r, v ≠ .pair c' r) ∨
          (evalActionM cf (henv c a) (H.body n)).2 = true) ∧ o = .err () (d, c)) := by
  rw [Act.run_zoom]
  simp only [hdOf, Act.run_step, Dom.mem_list, outsOf, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨o', (⟨v, hv, rfl⟩ | ho), rfl⟩
    · cases v with
      | pair c' r => exact .inl ⟨c', r, hv, rfl⟩
      | _ => exact .inr ⟨.inl ⟨_, hv, by intro _ _ h; cases h⟩, rfl⟩
    · split at ho
      · next hf => cases List.mem_singleton.1 ho; exact .inr ⟨.inr hf, rfl⟩
      · cases ho
  · rintro (⟨c', r, hv, rfl⟩ | ⟨(⟨v, hv, hne⟩ | hf), rfl⟩)
    · exact ⟨_, .inl ⟨_, hv, rfl⟩, rfl⟩
    · refine ⟨.err () c, .inl ⟨v, hv, ?_⟩, rfl⟩
      cases v with
      | pair c' r => exact absurd rfl (hne c' r)
      | _ => rfl
    · refine ⟨.err () c, .inr ?_, rfl⟩
      show Out.err () c ∈ (if (evalActionM cf (henv c a) (H.body n)).2 = true then [Out.err () c] else [])
      simp only [hf, ↓reduceIte, List.mem_singleton]

/-! ## The simulation -/

/-- An action of the world and a Typed TLA result `(successors, erred)` agree: the good runs
end in the successors, read as pairs; some run fails exactly when the result erred. -/
structure Sim (x : Act (Val × Val) Unit Unit) (w : Val × Val) (r : List Val × Bool) : Prop where
  ok : ∀ d' c', x.Run w (.ok () (d', c')) ↔ Val.pair d' c' ∈ r.1
  err : (∃ e w', x.Run w (.err e w')) ↔ r.2 = true
  pairs : ∀ v ∈ r.1, ∃ d' c', v = .pair d' c'

theorem sim_fail (w : Val × Val) :
    Sim (Act.zoom (Lens.fst Val Val) (Act.fail ())) w ([], true) where
  ok d' c' := by simp [run_fail_w]
  err := by simp only [run_fail_w, iff_true]; exact ⟨(), w, rfl⟩
  pairs := by simp

theorem sim_block (w : Val × Val) :
    Sim (Act.zoom (Lens.fst Val Val) (Act.assume False)) w ([], false) where
  ok d' c' := by simp [run_block_w]
  err := by simp [run_block_w]
  pairs := by simp

theorem sim_choice {f : Bool → Act (Val × Val) Unit Unit} {w : Val × Val}
    {r₁ r₂ : List Val × Bool} (h₁ : Sim (f true) w r₁) (h₂ : Sim (f false) w r₂) :
    Sim (Act.bind (Act.zoom (Lens.fst Val Val) (Act.pick (.list [true, false]))) f) w
      (r₁.1 ++ r₂.1, r₁.2 || r₂.2) where
  ok d' c' := by
    simp only [run_pick_w, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, h₁.ok, h₂.ok, List.mem_append]
  err := by
    simp only [run_pick_w, List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true,
      ← h₁.err, ← h₂.err]
    constructor
    · rintro ⟨e, w', b, rfl | rfl, h⟩
      · exact .inl ⟨e, w', h⟩
      · exact .inr ⟨e, w', h⟩
    · rintro (⟨e, w', h⟩ | ⟨e, w', h⟩)
      · exact ⟨e, w', true, .inl rfl, h⟩
      · exact ⟨e, w', false, .inr rfl, h⟩
  pairs v hv := by
    rcases List.mem_append.1 hv with h | h
    · exact h₁.pairs v h
    · exact h₂.pairs v h

theorem sim_oneOf {f : Val → Act (Val × Val) Unit Unit} {w : Val × Val}
    {g : Val → List Val × Bool} {xs : List Val} (h : ∀ v ∈ xs, Sim (f v) w (g v)) :
    Sim (Act.bind (Act.zoom (Lens.fst Val Val) (Act.pick (.list xs))) f) w
      (evalAction.evalOneOfList g xs) where
  ok d' c' := by
    simp only [run_pick_w, evalOneOfList_mem]
    exact exists_congr fun v => and_congr_right fun hv => (h v hv).ok d' c'
  err := by
    simp only [run_pick_w, evalOneOfList_err]
    constructor
    · rintro ⟨e, w', v, hv, hr⟩; exact ⟨v, hv, (h v hv).err.1 ⟨e, w', hr⟩⟩
    · rintro ⟨v, hv, hr⟩
      obtain ⟨e, w', hr⟩ := (h v hv).err.2 hr
      exact ⟨e, w', v, hv, hr⟩
  pairs v hv := by
    obtain ⟨u, hu, hv⟩ := evalOneOfList_mem.1 hv
    exact (h u hu).pairs v hv

/-! ## The decided hypotheses -/

/-- No free variable of `e` is in `Hid`. -/
def fresh (Hid : List Var) (e : Expr) : Bool := (free e).all fun y => !Hid.contains y

mutual
/-- The workload neither reads nor binds a name of `Hid`. -/
def FAct.wf (Hid : List Var) : FAct → Bool
  | .ret e => fresh Hid e
  | .letAct x e a => fresh Hid e && !Hid.contains x && a.wf Hid
  | .req c a => fresh Hid c && a.wf Hid
  | .any bs => FAct.wfs Hid bs
  | .oneOf x d a => fresh Hid d && !Hid.contains x && a.wf Hid
  | .op _ arg x k => fresh Hid arg && !Hid.contains x && k.wf Hid
def FAct.wfs (Hid : List Var) : List FAct → Bool
  | [] => true
  | a :: rest => a.wf Hid && FAct.wfs Hid rest
end

theorem FAct.wfs_mem {Hid : List Var} : ∀ {bs : List FAct}, FAct.wfs Hid bs = true →
    ∀ a ∈ bs, a.wf Hid = true
  | [], _, _, h => nomatch h
  | b :: rest, hw, a, h => by
    simp only [FAct.wfs, Bool.and_eq_true] at hw
    rcases List.mem_cons.1 h with rfl | h
    · exact hw.1
    · exact FAct.wfs_mem hw.2 a h

theorem fresh_eval {Hid : List Var} {e : Expr} (hf : fresh Hid e = true) {ρi ρd : ValEnv}
    (hag : ∀ y, y ∉ Hid → ρi y = ρd y) : evalM cf .empty ρi e = evalM cf .empty ρd e := by
  refine eval_congr e fun x hx => hag x fun hin => ?_
  have := List.all_eq_true.1 hf x hx
  simp [hin] at this

/-- The names a substituted action hides from the workload: the three reserved ones and
every name a handler's action binds. -/
def Ops.hidden (H : Ops) : List Var := hV :: aV :: rV :: H.flatMap fun p => binders p.2

/-- Every handler action reads only its state and its argument. -/
def Ops.okB (H : Ops) : Bool :=
  H.all fun p => (freeA p.2).all fun y => y == hV || y == aV

theorem Ops.body_mem (H : Ops) (n : OpName) : H.body n = .any [] ∨ (n, H.body n) ∈ H := by
  unfold Ops.body
  induction H with
  | nil => exact .inl rfl
  | cons p rest ih =>
    obtain ⟨m, b⟩ := p
    simp only [List.lookup]
    by_cases hnm : n == m
    · simp only [hnm, Option.getD_some]
      exact .inr (by simp [beq_iff_eq.1 hnm])
    · simp only [hnm]
      rcases ih with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

theorem Ops.free_body {H : Ops} (hH : H.okB = true) (n : OpName) :
    ∀ y ∈ freeA (H.body n), y = hV ∨ y = aV := by
  intro y hy
  rcases H.body_mem n with h | h
  · rw [h] at hy; simp [freeA, freeAs] at hy
  · have := List.all_eq_true.1 (List.all_eq_true.1 hH _ h) y hy
    simpa using this

theorem Ops.binders_body (H : Ops) (n : OpName) : ∀ y ∈ binders (H.body n), y ∈ H.hidden := by
  intro y hy
  rcases H.body_mem n with h | h
  · rw [h] at hy; simp [binders, bindersL] at hy
  · simp only [Ops.hidden, List.mem_cons, List.mem_flatMap]
    exact .inr (.inr (.inr ⟨_, h, hy⟩))

theorem cont_eval (x : Var) (K : Action) (e : Expr) (ρ : ValEnv) :
    evalActionM cf ρ (cont x K e) = match evalM cf .empty ρ e with
      | .ok (.pair c' r) => evalActionM cf (((ρ.extend rV (.pair c' r)).extend hV c').extend x r) K
      | _ => ([], true) := by
  simp only [cont, evalActionM]
  cases evalM cf .empty ρ e with
  | err => rfl
  | ok v =>
    cases v <;> simp [evalM, ValEnv.extend, hV, rV]

/-- **Conservativity of handler substitution.** With the handler's state `c` in `hV`, and
environments that agree outside the hidden names, the substituted action `A.inline H` and the
program `A.den` under the handler `hdOf H`, run from the world `(d, c)`, agree (`Sim`). -/
theorem inline_sim (H : Ops) (hH : H.okB = true) : ∀ (A : FAct), A.wf H.hidden = true →
    ∀ (ρi ρd : ValEnv) (d c : Val), (∀ y, y ∉ H.hidden → ρi y = ρd y) → ρi hV = some c →
      Sim (wrld (hdOf cf H) (A.den cf ρd)) (d, c) (evalActionM cf ρi (A.inline H)) := by
  have hhV : hV ∈ H.hidden := by simp [Ops.hidden]
  have haV : aV ∈ H.hidden := by simp [Ops.hidden]
  have hrV : rV ∈ H.hidden := by simp [Ops.hidden]
  have hin : ∀ {x : Var}, (!H.hidden.contains x) = true → x ∉ H.hidden := by
    intro x h; simpa using h
  have hext : ∀ {ρi ρd : ValEnv} {x : Var} (v : Val), (∀ y, y ∉ H.hidden → ρi y = ρd y) →
      ∀ y, y ∉ H.hidden → ρi.extend x v y = ρd.extend x v y := by
    intro ρi ρd x v h y hy
    simp only [ValEnv.extend]
    split
    · rfl
    · exact h y hy
  intro A
  induction A using FAct.ind with
  | ret e =>
    intro hw ρi ρd d c hag hc
    simp only [FAct.wf] at hw
    simp only [FAct.den, FAct.inline, evalActionM, evalM, hc, fresh_eval hw hag]
    cases evalM cf .empty ρd e with
    | err => exact sim_fail _
    | ok v =>
      simp only [wrld_act]
      exact ⟨fun d' c' => by simp [run_set_w, eq_comm], by simp [run_set_w], by simp⟩
  | letAct x e a ih =>
    intro hw ρi ρd d c hag hc
    simp only [FAct.wf, Bool.and_eq_true] at hw
    simp only [FAct.den, FAct.inline, evalActionM, fresh_eval hw.1.1 hag]
    cases evalM cf .empty ρd e with
    | err => exact sim_fail _
    | ok v =>
      refine ih hw.2 _ _ d c (hext v hag) ?_
      have : hV ≠ x := fun h => hin hw.1.2 (h ▸ hhV)
      simp [ValEnv.extend, this, hc]
  | req c' a ih =>
    intro hw ρi ρd d c hag hc
    simp only [FAct.wf, Bool.and_eq_true] at hw
    simp only [FAct.den, FAct.inline, evalActionM, fresh_eval hw.1 hag]
    cases evalM cf .empty ρd c' with
    | err => exact sim_fail _
    | ok v =>
      cases v with
      | bool b =>
        cases b with
        | true => exact ih hw.2 _ _ d c hag hc
        | false => exact sim_block _
      | _ => exact sim_fail _
  | any bs ih =>
    intro hw ρi ρd d c hag hc
    simp only [FAct.wf] at hw
    simp only [FAct.den, FAct.inline]
    induction bs with
    | nil => simp only [FAct.dens, FAct.inlines, evalActionM]; exact sim_block _
    | cons b rest ihr =>
      simp only [FAct.wfs, Bool.and_eq_true] at hw
      simp only [FAct.dens, FAct.inlines, evalActionM, wrld_bind_act]
      exact sim_choice (ih b List.mem_cons_self hw.1 _ _ d c hag hc)
        (ihr (fun a ha => ih a (List.mem_cons_of_mem _ ha)) hw.2)
  | oneOf x dm a ih =>
    intro hw ρi ρd d c hag hc
    simp only [FAct.wf, Bool.and_eq_true] at hw
    simp only [FAct.den, FAct.inline, evalActionM, fresh_eval hw.1.1 hag]
    cases evalM cf .empty ρd dm with
    | err => exact sim_fail _
    | ok v =>
      cases v with
      | set xs =>
        simp only [wrld_bind_act]
        refine sim_oneOf fun v _ => ih hw.2 _ _ d c (hext v hag) ?_
        have : hV ≠ x := fun h => hin hw.1.2 (h ▸ hhV)
        simp [ValEnv.extend, this, hc]
      | _ => exact sim_fail _
  | op n arg x k ih =>
    intro hw ρi ρd d c hag hc
    simp only [FAct.wf, Bool.and_eq_true] at hw
    obtain ⟨⟨hwa, hwx⟩, hwk⟩ := hw
    have hxh : x ∉ H.hidden := hin hwx
    simp only [FAct.den, FAct.inline, evalActionM, fresh_eval hwa hag]
    cases evalM cf .empty ρd arg with
    | err => exact sim_fail _
    | ok a =>
      simp only [wrld_bind_op]
      -- the handler's action reads `hV` and `aV` only
      have hR : evalActionM cf (ρi.extend aV a) (H.body n) = evalActionM cf (henv c a) (H.body n) := by
        refine evalAction_congr _ fun y hy => ?_
        rcases H.free_body hH n y hy with rfl | rfl
        · show (if hV = aV then some a else ρi hV) =
            (if hV = aV then some a else if hV = hV then some c else none)
          simp only [show hV ≠ aV by decide, ↓reduceIte]; exact hc
        · show (if aV = aV then some a else ρi aV) =
            (if aV = aV then some a else if aV = hV then some c else none)
          simp only [↓reduceIte]
      -- at a leaf that returned `(c', r)`, what follows agrees with the rest of the program
      have hleaf : ∀ {ρ' : ValEnv} {e : Expr} {c' r : Val}, Leaf cf (H.body n) (ρi.extend aV a) ρ' e →
          Sim (wrld (hdOf cf H) (k.den cf (ρd.extend x r))) (d, c')
            (evalActionM cf (((ρ'.extend rV (.pair c' r)).extend hV c').extend x r) (k.inline H)) := by
        intro ρ' e c' r hl
        refine ih hwk _ _ d c' (fun y hy => ?_) ?_
        · simp only [ValEnv.extend]
          split
          · rfl
          · have h1 : y ≠ hV := fun h => hy (h ▸ hhV)
            have h2 : y ≠ rV := fun h => hy (h ▸ hrV)
            have h3 : y ≠ aV := fun h => hy (h ▸ haV)
            simp only [h1, h2, ite_false]
            rw [hl.agree y fun hb => hy (H.binders_body n y hb)]
            simp only [ValEnv.extend, h3, ite_false]
            exact hag y hy
        · have : hV ≠ x := fun h => hxh (h ▸ hhV)
          simp [ValEnv.extend, this]
      refine ⟨fun d' c' => ?_, ?_, fun v hv => ?_⟩
      · rw [graft_mem, Act.run_bind]
        constructor
        · rintro (⟨r, w', hx, hf⟩ | ⟨e, w', hx, he⟩)
          · rcases (run_hd H n a d c _).1 hx with ⟨c1, r1, hv, ho⟩ | ⟨-, ho⟩
            · cases ho
              rw [← hR] at hv
              obtain ⟨ρ', e, hl, he⟩ := (evalAction_mem_leaf _ _ _).1 hv
              refine ⟨ρ', e, hl, ?_⟩
              rw [cont_eval, he]
              exact ((hleaf hl).ok d' c').1 hf
            · cases ho
          · cases he
        · rintro ⟨ρ', e, hl, hs⟩
          rw [cont_eval] at hs
          cases he : evalM cf .empty ρ' e with
          | err => rw [he] at hs; cases hs
          | ok v =>
            rw [he] at hs
            cases v with
            | pair c1 r1 =>
              have hv : Val.pair c1 r1 ∈ (evalActionM cf (henv c a) (H.body n)).1 := by
                rw [← hR]; exact (evalAction_mem_leaf _ _ _).2 ⟨ρ', e, hl, he⟩
              exact .inl ⟨r1, (d, c1), (run_hd H n a d c _).2 (.inl ⟨c1, r1, hv, rfl⟩),
                ((hleaf hl).ok d' c').2 hs⟩
            | _ => cases hs
      · rw [graft_err]
        constructor
        · rintro ⟨e0, w0, hrun⟩
          rcases Act.run_bind.1 hrun with ⟨r, w', hx, hf⟩ | ⟨e, w', hx, he⟩
          · rcases (run_hd H n a d c _).1 hx with ⟨c1, r1, hv, ho⟩ | ⟨-, ho⟩
            · cases ho
              rw [← hR] at hv
              obtain ⟨ρ', e, hl, he⟩ := (evalAction_mem_leaf _ _ _).1 hv
              refine .inr ⟨ρ', e, hl, ?_⟩
              rw [cont_eval, he]
              exact (hleaf hl).err.1 ⟨e0, w0, hf⟩
            · cases ho
          · rcases (run_hd H n a d c _).1 hx with ⟨c1, r1, hv, ho⟩ | ⟨hbad, -⟩
            · cases ho
            · rcases hbad with ⟨v, hv, hne⟩ | hf
              · rw [← hR] at hv
                obtain ⟨ρ', e, hl, he⟩ := (evalAction_mem_leaf _ _ _).1 hv
                refine .inr ⟨ρ', e, hl, ?_⟩
                rw [cont_eval, he]
                cases v with
                | pair c1 r1 => exact absurd rfl (hne c1 r1)
                | _ => rfl
              · rw [← hR] at hf
                rcases (evalAction_err_leaf _ _).1 hf with hp | ⟨ρ', e, hl, he⟩
                · exact .inl hp
                · exact .inr ⟨ρ', e, hl, by rw [cont_eval, he]⟩
        · rintro (hp | ⟨ρ', e, hl, hs⟩)
          · have hf : (evalActionM cf (henv c a) (H.body n)).2 = true := by
              rw [← hR]; exact (evalAction_err_leaf _ _).2 (.inl hp)
            exact ⟨(), (d, c), Act.run_bind.2 (.inr ⟨(), (d, c),
              (run_hd H n a d c _).2 (.inr ⟨.inr hf, rfl⟩), rfl⟩)⟩
          · rw [cont_eval] at hs
            cases he : evalM cf .empty ρ' e with
            | err =>
              have hf : (evalActionM cf (henv c a) (H.body n)).2 = true := by
                rw [← hR]; exact (evalAction_err_leaf _ _).2 (.inr ⟨ρ', e, hl, he⟩)
              exact ⟨(), (d, c), Act.run_bind.2 (.inr ⟨(), (d, c),
                (run_hd H n a d c _).2 (.inr ⟨.inr hf, rfl⟩), rfl⟩)⟩
            | ok v =>
              rw [he] at hs
              have hv : v ∈ (evalActionM cf (henv c a) (H.body n)).1 := by
                rw [← hR]; exact (evalAction_mem_leaf _ _ _).2 ⟨ρ', e, hl, he⟩
              by_cases hp : ∃ c1 r1, v = .pair c1 r1
              · obtain ⟨c1, r1, rfl⟩ := hp
                obtain ⟨e1, w1, hrun⟩ := (hleaf hl).err.2 hs
                exact ⟨e1, w1, Act.run_bind.2 (.inl ⟨r1, (d, c1),
                  (run_hd H n a d c _).2 (.inl ⟨c1, r1, hv, rfl⟩), hrun⟩)⟩
              · exact ⟨(), (d, c), Act.run_bind.2 (.inr ⟨(), (d, c),
                  (run_hd H n a d c _).2 (.inr ⟨.inl ⟨v, hv, fun c1 r1 h => hp ⟨c1, r1, h⟩⟩, rfl⟩),
                  rfl⟩)⟩
      · obtain ⟨ρ', e, hl, hs⟩ := (graft_mem _ _ _ _).1 hv
        rw [cont_eval] at hs
        cases he : evalM cf .empty ρ' e with
        | err => rw [he] at hs; cases hs
        | ok u =>
          rw [he] at hs
          cases u with
          | pair c1 r1 => exact (hleaf hl).pairs v hs
          | _ => cases hs

end Pipeline
