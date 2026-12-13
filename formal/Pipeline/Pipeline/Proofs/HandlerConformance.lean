import Pipeline.FxVerify
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.EffectsTokenRing

/-!
# Availability at the handler boundary (F0014, C6)

A successful call may leave the handler state unchanged. Availability asks for a possible
success, including such a stutter, only when the model has one. It says nothing about
termination, which outcome a driver will choose, service of fairness actions or recovery
after errors.
-/

namespace Pipeline

open Composed TypedTLA

/-- The domain is a predicate on the model state, operation name and argument. Only
availability is restricted to that domain. Every success must still match, and an error
is permitted only where the model can err, even on a call with no successful outcome. -/
structure FxModel.StrongConforms (F : FxModel) (relevant : Val → OpName → Val → Prop)
    {τ : Type} (R : τ → Val → Prop) (h : Handler FxOp τ Unit) (t₀ : τ) : Prop
    extends F.Conforms R h t₀ where
  available : ∀ t c n a, R t c → relevant c n a →
    (∃ c', (hdOf F.cfg F.ops _ (.call n a)).toTransition c c') →
    ∃ t', (h _ (.call n a)).toTransition t t'
  errors : Prog.ESimW R h (hdOf F.cfg F.ops)

namespace Proofs.HandlerConformance

def alwaysFail : Handler FxOp Val Unit := fun _ _ => Act.fail ()

/-- Even with identical initial states, ordinary conformance alone admits total failure. -/
theorem alwaysFail_conforms (F : FxModel) : F.Conforms Eq alwaysFail pre := by
  refine ⟨?_, rfl⟩
  intro β op t c r t' _ h
  cases Act.run_fail.mp h

open Pipeline.Surface

/-! ## The translated token ring (spock/examples/effects/token_ring.spock)

The one-field structs are the flight set itself. The handle and the only message
constructor are both encoded by false. Nullary calls take true. Delivered is the left
injection of false, Lost the right. The bindings below retain the translator's names
so the guards can compare the entire models, including the shared workload. -/

private def deliver : Action :=
  .ret (.pair (.setUnion (.var hV)
    (.setInsert (.pair (.var "send.to") (.var "send.m")) .setEmpty)) (.inl preE))

private def sendBody (a : Action) : Action :=
  .letAct "send.to" (.fst (.var aV)) (.letAct "send.m" (.snd (.var aV)) a)

private def sendOrLose : Action := .any [deliver, .ret (.pair (.var hV) (.inr preE))]

private def net (send : Action) : Ops :=
  [("Net.new", .ret (.pair .setEmpty preE)),
   ("Net.send", sendBody send),
   ("Net.recv", .oneOf "recv.p" (.var hV)
     (.ret (.pair (.setDiff (.var hV) (.setInsert (.var "recv.p") .setEmpty)) (.var "recv.p"))))]

def bag : Ops := net deliver
def lossy : Ops := net sendOrLose

private def nodes : TypedTLA.Expr := .rangeSet (.intLit 0) (.intLit 2)
private def holders : TypedTLA.Expr := .fst (.var "self")

private def pass : FAct :=
  let n := Expr.var "State::pass.n"
  let sent := Expr.var "State::pass.__s"
  let result := Expr.var "State::pass.__l986"
  let state := fun has => FAct.ret (.pair has (.var "State::pass.net"))
  let branch := fun b => Expr.matchSum sent "_" (.boolLit b) "State::pass.__m"
    (.letIn "_" (.var "State::pass.__m") (.boolLit (!b)))
  .oneOf "next.n" nodes <|
  .letAct "State::pass.n" (.var "next.n") <|
  .req (.mapIdx holders n) <|
  .op "Net.send" (.pair (.mod (.add n (.intLit 1)) (.intLit 3)) preE) "State::pass.__r986" <|
  .letAct "State::pass.__l986" (.pair preE (.var "State::pass.__r986")) <|
  .letAct "State::pass.net" (.fst result) <|
  .letAct "State::pass.sent" (.snd result) <|
  .letAct "State::pass.__s" (.var "State::pass.sent") <|
  .any [.req (branch true) (state (.mapUpdate holders n preE)), .req (branch false) (state holders)]

private def receive : FAct :=
  let result := Expr.var "State::deliver.__l992"
  .op "Net.recv" (.boolLit true) "State::deliver.__r992" <|
  .letAct "State::deliver.__l992" (.pair preE (.var "State::deliver.__r992")) <|
  .letAct "State::deliver.net" (.fst result) <|
  .letAct "State::deliver.to" (.fst (.snd result)) <|
  .letAct "State::deliver.m" (.snd (.snd result)) <|
  .letAct "State::deliver.__s" (.var "State::deliver.m") <|
  .any [.req (.letIn "_" (.var "State::deliver.__s") (.boolLit true))
    (.ret (.pair (.mapUpdate holders (.var "State::deliver.to") (.boolLit true))
      (.var "State::deliver.net")))]

def atMostOne : TypedTLA.Expr :=
  let count := fun i => Expr.letIn "State::holders.n" (.intLit i)
    (.ite (.mapIdx holders (.var "State::holders.n")) (.intLit 1) (.intLit 0))
  .le (.add (.add (.add (.intLit 0) (count 0)) (count 1)) (count 2)) (.intLit 1)

def ring (ops : Ops) : FxModel where
  ops := ops
  cfg := elabCfg
  init := .op "Net.new" (.boolLit true) "init.__r998" <|
    .letAct "init.__l998" preE <|
    .letAct "init.net" (.var "init.__l998") <|
    .ret (.pair (.mapOf "init.n" nodes (.eq (.var "init.n") (.intLit 0))) (.var "init.net"))
  next := .any [pass, receive]
  invs := [.forallIn "type_ok.399" (.mapDom holders) (.mem (.var "type_ok.399") nodes), atMostOne]
  hinvs := [.forallIn "type_ok.398" (.var hV) (.mem (.fst (.var "type_ok.398")) nodes)]

-- Local equality for the nested branch lists of FAct.
mutual
private def eqAct (a b : FAct) : Decidable (a = b) := by
  cases a <;> cases b <;> try (apply isFalse; intro h; solve | cases h)
  all_goals
    simp only [FAct.ret.injEq, FAct.letAct.injEq, FAct.req.injEq, FAct.any.injEq,
      FAct.oneOf.injEq, FAct.op.injEq]
    repeat' first
      | refine @instDecidableAnd _ _ ?_ ?_
      | exact eqAct _ _
      | exact eqActs _ _
      | infer_instance

private def eqActs (a b : List FAct) : Decidable (a = b) := by
  cases a <;> cases b <;> try (apply isFalse; intro h; solve | cases h)
  · exact .isTrue rfl
  · simp only [List.cons.injEq]
    exact @instDecidableAnd _ _ (eqAct _ _) (eqActs _ _)
end

/-- Exact structural comparison with the translator's output, including the workload
and the handler. The JSON parser is opaque to the kernel, so the two guards are
executable regression checks. None of the conformance or safety proofs assumes them. -/
def matchesSource (name : String) (ops : Ops) : Bool :=
  match (Tr.Frontend.ofJson GenG.effectsTokenRing).fxMeaning name with
  | .error _ => false
  | .ok r =>
    let f := r.model
    let m := ring ops
    letI : DecidableEq FAct := eqAct
    decide (f.ops = ops ∧ f.cfg = m.cfg ∧ f.init = m.init ∧ f.next = m.next ∧
      f.invs = m.invs ∧ f.hinvs = m.hinvs ∧ f.assumes = m.assumes ∧ f.deadlock = m.deadlock) &&
    f.fairness.isEmpty && f.props.isEmpty

#guard matchesSource "bag" bag
#guard matchesSource "lossy" lossy

theorem matchesSource_sound {name : String} {ops : Ops} (h : matchesSource name ops = true) :
    ∃ r, (Tr.Frontend.ofJson GenG.effectsTokenRing).fxMeaning name = .ok r ∧
      r.model = ring ops := by
  unfold matchesSource at h
  split at h
  · cases h
  · next r hr =>
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨ho, hc, hi, hn, hv, hh, ha, hd⟩, hf⟩, hp⟩ := h
    generalize r.model = F at *
    cases F
    simp only [ring] at *
    subst_vars
    rfl

theorem lossy_safe : FxSafe (ring lossy) :=
  verifyFxK_sound (fuel := 10) (by decide +kernel)

/-- Adding another branch preserves all outcomes of the first, including errors. -/
private theorem left_branch (cf : Cfg) (ρ : ValEnv) (c : Val) (a b : Action) :
    outsOf c (evalActionM cf ρ a) ⊆ outsOf c (evalActionM cf ρ (.any [a, b])) := by
  intro o ho
  simp only [evalActionM, evalActionsM, outsOf, List.map_append, List.mem_append] at ho ⊢
  rcases ho with h | h
  · exact .inl (.inl h)
  · split at h
    · next he => exact .inr (by simpa [he] using h)
    · cases h

/-- Only send differs. A malformed argument fails in the shared parameter bindings
before either body can run. The inclusion is unconditional, even for malformed states. -/
theorem bag_within_lossy : Prog.Within (hdOf elabCfg bag) (hdOf elabCfg lossy) := by
  intro β op c o h
  cases op with
  | call n a =>
    simp only [hdOf, Act.run_step, Dom.mem_list] at h ⊢
    by_cases hs : n = "Net.send"
    · subst n
      change o ∈ outsOf c (evalActionM elabCfg (henv c a) (sendBody deliver)) at h
      change o ∈ outsOf c (evalActionM elabCfg (henv c a) (sendBody sendOrLose))
      simp only [sendBody, evalActionM] at h ⊢
      split at h
      · split at h
        · exact left_branch _ _ _ _ _ h
        · exact h
      · exact h
    · have same : lossy.body n = bag.body n := by
        simp [Ops.body, lossy, bag, net, List.lookup_cons, show (n == "Net.send") = false from
          beq_eq_false_iff_ne.mpr hs]
      rwa [same]

/-- Structural call domain. Creation at pre, send of any pair and receive on any flight
set, including the empty set. No reachability, node bound or singleton assumption. -/
inductive NetCall : Val → OpName → Val → Prop where
  | new : NetCall pre "Net.new" (.bool true)
  | send (xs : List Val) (n m : Val) : NetCall (.set xs) "Net.send" (.pair n m)
  | recv (xs : List Val) : NetCall (.set xs) "Net.recv" (.bool true)

theorem bag_send (xs : List Val) (n m : Val) :
    (hdOf elabCfg bag _ (.call "Net.send" (.pair n m))).Run (.set xs)
      (.ok (.inl pre) (.set (canonSet (xs ++ [.pair n m])))) := by
  exact Act.run_step.mpr (Dom.mem_list.mpr (.head _))

theorem bag_implements_lossy :
    (ring lossy).StrongConforms NetCall Eq (hdOf elabCfg bag) pre := by
  refine ⟨⟨Prog.hsim_of_within bag_within_lossy, rfl⟩, ?_, ?_⟩
  · intro t c n a eq call enabled
    subst t
    cases call with
    | new => exact enabled
    | recv => exact enabled
    | send xs n m => exact ⟨_, _, bag_send xs n m⟩
  · intro β op t c e t' eq h
    subst t
    exact ⟨e, t', bag_within_lossy β op c _ h⟩

/-! ## Controls at the operation and workload boundaries -/

def token : Val := .pair (.int 1) pre

theorem new_enabled :
    (hdOf elabCfg lossy _ (.call "Net.new" (.bool true))).Run pre (.ok pre (.set [])) :=
  Act.run_step.mpr (Dom.mem_list.mpr (.head _))

/-- The initial pair alone forces availability. No choice of relation can hide it. -/
theorem alwaysFail_not_strong (R : Val → Val → Prop) :
    ¬ (ring lossy).StrongConforms NetCall R alwaysFail pre := by
  intro hc
  obtain ⟨_, _, h⟩ := hc.available _ _ _ _ hc.init .new ⟨_, _, new_enabled⟩
  cases Act.run_fail.mp h

/-- Legitimate blocking has no outcomes at all, even errors. -/
theorem empty_recv (o : Out Val Unit Val) :
    ¬ (hdOf elabCfg bag _ (.call "Net.recv" (.bool true))).Run (.set []) o ∧
    ¬ (hdOf elabCfg lossy _ (.call "Net.recv" (.bool true))).Run (.set []) o := by
  constructor <;> intro h <;> exact List.not_mem_nil (Dom.mem_list.mp (Act.run_step.mp h))

/-- Availability makes no demand on empty receive. Error simulation still excludes
turning that blocked call into a failure. -/
theorem alwaysFail_unexpected_error :
    ¬ Prog.ESimW Eq alwaysFail (hdOf elabCfg lossy) := by
  intro h
  obtain ⟨e, c, he⟩ := h _ (.call "Net.recv" (.bool true)) (.set []) _ () _ rfl
    (Act.run_fail.mpr rfl)
  exact (empty_recv (.err e c)).2 he

/-- Send actually adds the token. Receive returns that very pair and removes it. -/
theorem round_trip :
    (hdOf elabCfg bag _ (.call "Net.send" token)).Run (.set []) (.ok (.inl pre) (.set [token])) ∧
    (hdOf elabCfg bag _ (.call "Net.recv" (.bool true))).Run (.set [token]) (.ok token (.set [])) ∧
    Val.set [token] ≠ .set [] :=
  ⟨bag_send [] (.int 1) pre, Act.run_step.mpr (Dom.mem_list.mpr (.head _)), by decide⟩

theorem lost :
    (hdOf elabCfg lossy _ (.call "Net.send" token)).Run (.set []) (.ok (.inr pre) (.set [])) :=
  Act.run_step.mpr (Dom.mem_list.mpr (.tail _ (.head _)))

/-- A matching new forces Bag's empty flight set. No successor from there answers Lost. -/
theorem lossy_not_bag (R : Val → Val → Prop) :
    ¬ (ring bag).Conforms R (hdOf elabCfg lossy) pre := by
  intro hc
  obtain ⟨s, hs, hr⟩ := hc.sim _ _ _ _ _ _ hc.init new_enabled
  have h : Out.ok pre s = (Out.ok pre (.set []) : Out Val Unit Val) :=
    List.mem_singleton.mp (Dom.mem_list.mp (Act.run_step.mp hs))
  cases h
  obtain ⟨s', hs', _⟩ := hc.sim _ _ _ _ _ _ hr lost
  have h' : Out.ok (.inr pre) s' = (Out.ok (.inl pre) (.set [token]) : Out Val Unit Val) :=
    List.mem_singleton.mp (Dom.mem_list.mp (Act.run_step.mp hs'))
  cases h'

/-- A real behaviour of the substituted workload: node 0 passes to node 1, then idle. -/
theorem bag_moves : ∃ b, (ring lossy).Behavior (hdOf elabCfg bag) pre b ∧
    (b 0).2 = .set [] ∧ (b 1).2 = .set [token] ∧ (b 0).1 ≠ (b 1).1 := by
  let state := fun b => Val.pair (.map [(.int 0, .bool b), (.int 1, pre), (.int 2, pre)]) pre
  let b : Behavior (Val × Val) := fun k =>
    if k = 0 then (state true, .set []) else (state false, .set [token])
  refine ⟨b, ?_, rfl, rfl, ?_⟩
  · change (ring bag).Behavior (hdOf (ring bag).cfg (ring bag).ops) pre b
    apply ((ring bag).behavior_iff (by decide +kernel) b).mpr
    constructor
    · unfold Model.Init
      decide +kernel
    · intro k
      cases k with
      | zero => left; unfold Model.Next; decide +kernel
      | succ => exact .inr rfl
  · decide +kernel

/-- The safety transfer uses just the ordinary part of the stronger proof. -/
theorem atMostOne_under_bag {b : Behavior (Val × Val)}
    (hb : (ring lossy).Behavior (hdOf elabCfg bag) pre b) (k : Nat) :
    evalM elabCfg .empty (Model.env (b k).1) atMostOne = .ok (.bool true) :=
  lossy_safe.transfers bag_implements_lossy.toConforms hb k atMostOne (by simp [ring])

/-- The extra error obligation lets the existing error transfer theorem apply as well. -/
theorem bag_next_error_free {b : Behavior (Val × Val)}
    (hb : (ring lossy).Behavior (hdOf elabCfg bag) pre b) (k : Nat) :
    ¬ ((ring lossy).emodel.bound (hdOf elabCfg bag) .next).Errs (b k) :=
  (ring lossy).errFree_subst lossy_safe.wf lossy_safe.safe bag_implements_lossy.toConforms
    bag_implements_lossy.errors hb k

end Proofs.HandlerConformance
end Pipeline
