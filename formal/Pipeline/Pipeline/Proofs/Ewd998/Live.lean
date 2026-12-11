import Pipeline.Proofs.Ewd998.Four
import Pipeline.Surface.Gen.AsyncTerminationDetection

/-!
# `ewd998.spock`'s `four` refines `AsyncTerminationDetection` and detects termination, under its constraint and its fairness (F0017 ML-L)

Two theorems about the model `elabRefine` and `elabFull` make of the trees `ast_dump` wrote,
under checked 64-bit integers, with nothing enumerated but the initial states. Axioms: Lean's
three. No `native_decide`.

* `ewd998FourRefines : ElabRefinesC (.elab Gen.ewd998 deps) "four"`: `ConstrainedRefines`
  (`Pipeline/Constrained.lean`) of `four`, the spec `async_termination_detection::main` and
  the mapping `as_td`, and `SimOut`: the steps into the states the constraint excludes are
  simulated too. Fairness is `weakly_fair(system)` in the model, with `system` enabled where
  it has a step into the model, and `weakly_fair(detect_termination)` in the spec.
* `ewd998FourLeadsTo : ElabLeadsToFC (.elab Gen.ewd998 []) "four" "liveness"`: `LeadsToFC` of
  `termination` and `termination_detected`, on the same fair behaviours.

Neither is vacuous: the constrained system has a fair behaviour (`fourNonvacuous`).

The proof is a `LiveCertC` (`Pipeline/ProofCert.lean`) over M2a's safety certificate `cert`
(`Four.lean`), and `SafeCertC.leadsToFC`. Its parts:

* `refine_elab`, `leads_elab`: the spec `td`, the mapping `fourMap` and the two predicates
  (`Model.lean`, generated) are what `elabRefine` and `elabFull` give. The kernel evaluates
  both.
* **Evaluation equations**, by `sym_eval` at an encoded state: the mapping is `encA (F x)`
  (`map_eq`); the two predicates are `term x` and `tdet x` (`leadP_eq`, `leadQ_eq`); the
  model's fairness action `system` gives the encodings of `sys x` (`fair_eq`); the spec's
  `next` gives the encodings of `succsA a` (`tdnext_eq`), and its fairness action
  `detect_termination` one state where `offB a` (`tdfair_eq`). The spec's `init` is evaluated
  by the kernel (`tdinit_eq`).
* **Simulation** (`sim_flag`): the image of every successor, in the model or not, is a step
  of the spec from the image of the state, or the same. One goal for each successor.
* **The ranking** is the one `specs/ewd998.spock` declares for both properties
  (`rankings`): one level, the rank `rank = round() * N + token.pos`, the helper `system`.
  `elab` does not read `rankings`, so `rank`, `round`, `clean` here are written after the
  source and are not stated equal to it; the proof needs only that they are a ranking.
  - Node rule (`sys_enabled`): where the nodes have terminated and termination is not
    detected, `system` has a state-changing step into the model. The witness depends on the
    state: `initiate_probe` where the token is at node 0, whose guard `inv` gives;
    `pass_token(pos)` elsewhere, whose sum `qb` keeps within the constraint.
  - Edge rule (`live_step`): from such a state every successor has terminated and has a
    lower rank.
* **Sub-action** (`sys_sub`): every step of `system` is a step of `next`, which gives
  machine closure of the constrained system (`subActionC_of_steps`). It is the semantic
  condition, proved from the two evaluation equations; no syntactic rule is used.

`Sa`, `encA`, `F`, `succsA`, `initsA`, `sys` and `rank` are written by hand for N = 4 and are
not trusted: the equations above say that they are the model's and the spec's.
-/

namespace Pipeline.Proofs.Ewd998

open TypedTLA Pipeline.SymEval Pipeline.Surface

set_option linter.unusedSimpArgs false

/-- The file `ewd998.spock` uses. -/
def deps : List (String × File) :=
  [("async_termination_detection", Gen.asyncTerminationDetection)]

set_option maxRecDepth 100000 in
/-- **The spec and the mapping of the proof are the ones `elabRefine` gives**, with the model
of M2a. -/
theorem refine_elab :
    elabRefine Gen.ewd998 deps "four" = .ok { model := four, spec := td, map := fourMap } := by
  kernel_rfl

set_option maxRecDepth 100000 in
/-- **The predicates of the leads-to are the ones `elabFull` gives** for the property
`liveness`. -/
theorem leads_elab :
    Except.map (fun r : Meaning => (r.model, r.leads.lookup "liveness"))
        ((Frontend.elab Gen.ewd998 []).meaning "four") = .ok (four, some (fourLeadP, fourLeadQ)) := by
  kernel_rfl

/-! ### The shallow spec and the mapping -/

/-- A state of the spec: `a` is `active`, `p` is `pending`, `td` is
`termination_detected`. -/
structure Sa where
  (a0 a1 a2 a3 : Bool)
  (p0 p1 p2 p3 : Int)
  (td : Bool)
  deriving DecidableEq

/-- The state as the value `elabRefine` lays it out. -/
def encA (a : Sa) : Val :=
  .pair (.map [(.int 0, .bool a.a0), (.int 1, .bool a.a1), (.int 2, .bool a.a2), (.int 3, .bool a.a3)])
  (.pair (.map [(.int 0, .int a.p0), (.int 1, .int a.p1), (.int 2, .int a.p2), (.int 3, .int a.p3)])
    (.bool a.td))

/-- `termination_detected`. -/
def tdet (x : St) : Prop :=
  x.pos = 0 ∧ x.tc = false ∧ x.q + x.k0 = 0 ∧ x.c0 = false ∧ x.a0 = false

instance (x : St) : Decidable (tdet x) := by unfold tdet; infer_instance

/-- `termination`: no node is active and no message is pending. -/
def term (x : St) : Prop :=
  (x.a0 = false ∧ x.a1 = false ∧ x.a2 = false ∧ x.a3 = false) ∧ x.p0 + x.p1 + x.p2 + x.p3 = 0

instance (x : St) : Decidable (term x) := by unfold term; infer_instance

/-- The mapping `as_td` with the value of `termination_detected` given. -/
def Fb (x : St) (t : Bool) : Sa :=
  { a0 := x.a0, a1 := x.a1, a2 := x.a2, a3 := x.a3, p0 := x.p0, p1 := x.p1, p2 := x.p2,
    p3 := x.p3, td := t }

/-- The mapping `as_td`. -/
def F (x : St) : Sa := Fb x (decide (tdet x))

/-! ### Evaluation at an encoded state -/

/-- **The mapping at a state**, in the model or one step outside it: `inv` and `qb` bound
the sum `termination_detected` adds. -/
theorem map_eq (x : St) (hI : I x) (hN : Near x) :
    four.ev (Model.env (enc x)) fourMap = .ok (encA (F x)) := by
  obtain ⟨hk0, hp0, hk1, hp1, hk2, hp2, hk3, hp3⟩ := hN
  obtain ⟨⟨hpos0, hpos1⟩, ⟨hp0', hp1', hp2', hp3'⟩, ⟨hsum, -⟩, hq0, hq1⟩ := hI
  ev_four [fourMap, encA, F, Fb, tdet, Bool.and_assoc]

/-- `termination`. -/
theorem leadP_eq (x : St) (hC : C x) (hI : I x) :
    four.ev (Model.env (enc x)) fourLeadP = .ok (.bool (decide (term x))) := by
  obtain ⟨⟨⟨hk0, hp0⟩, ⟨hk1, hp1⟩, ⟨hk2, hp2⟩, hk3, hp3⟩, hq⟩ := hC
  obtain ⟨⟨hpos0, hpos1⟩, ⟨hp0', hp1', hp2', hp3'⟩, ⟨hsum, -⟩, hq0, hq1⟩ := hI
  ev_four [fourLeadP, term, Bool.and_assoc, Int.add_assoc]

/-- `termination_detected`. -/
theorem leadQ_eq (x : St) (hC : C x) (hI : I x) :
    four.ev (Model.env (enc x)) fourLeadQ = .ok (.bool (decide (tdet x))) := by
  obtain ⟨⟨⟨hk0, hp0⟩, ⟨hk1, hp1⟩, ⟨hk2, hp2⟩, hk3, hp3⟩, hq⟩ := hC
  obtain ⟨⟨hpos0, hpos1⟩, ⟨hp0', hp1', hp2', hp3'⟩, ⟨hsum, -⟩, hq0, hq1⟩ := hI
  ev_four [fourLeadQ, tdet, Bool.and_assoc]

/-- The successors by `system`, in its order: `initiate_probe`, `pass_token(i)`. The first
four entries of `succs`. -/
def sys (x : St) : List St :=
  (if x.pos = 0 then (if (x.tc = true ∨ x.c0 = true) ∨ 0 < x.k0 + x.q then [{ x with c0 := false, pos := 3, q := 0, tc := false }] else []) else []) ++
  (if x.a1 = false ∧ x.pos = 1 then [{ x with c1 := false, pos := 0, q := x.q + x.k1, tc := (x.c1 || x.tc) }] else []) ++
  (if x.a2 = false ∧ x.pos = 2 then [{ x with c2 := false, pos := 1, q := x.q + x.k2, tc := (x.c2 || x.tc) }] else []) ++
  (if x.a3 = false ∧ x.pos = 3 then [{ x with c3 := false, pos := 2, q := x.q + x.k3, tc := (x.c3 || x.tc) }] else [])

set_option maxRecDepth 100000 in
/-- **The model's fairness action `system` at a state of the model.** -/
theorem fair_eq (x : St) (hC : C x) (hI : I x) :
    four.evA (Model.env (enc x)) fourFair0 = ((sys x).map enc, false) := by
  obtain ⟨⟨⟨hk0, hp0⟩, ⟨hk1, hp1⟩, ⟨hk2, hp2⟩, hk3, hp3⟩, hq⟩ := hC
  obtain ⟨⟨hpos0, hpos1⟩, ⟨hp0', hp1', hp2', hp3'⟩, ⟨hsum, -⟩, hq0, hq1⟩ := hI
  unfold sys
  ev_four [fourFair0, map_ite_nil]


/-- Evaluation at an abstract state. -/
local syntax "ev_td" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| ev_td [$ls,*]) => `(tactic|
      sym_eval [$ls,*, Model.ev, Model.evA, Model.env, td, encA, range_0_3, sorted_0_3,
        update_0, update_1, update_2, update_3, evalOneOfList_bool2, map_ite_nil, map_ite,
        Bool.and_assoc])

/-- `terminated` of the spec: every node is idle and no message is pending. -/
def offB (a : Sa) : Bool :=
  !a.a0 && (decide (a.p0 = 0) && (!a.a1 && (decide (a.p1 = 0) && (!a.a2 && (decide (a.p2 = 0) &&
    (!a.a3 && decide (a.p3 = 0)))))))

/-- **The spec's fairness action `detect_termination`.** -/
theorem tdfair_eq (a : Sa) :
    td.evA (Model.env (encA a)) tdFair0 =
      ((if offB a = true then [{ a with td := true }] else []).map encA, false) := by
  ev_td [tdFair0, offB]

/-- The successors of the spec, in `next`'s order: for each node `i`, `rcv_msg(i)` and
`terminate(i)`; `send_msg(i, j)`; `detect_termination`. -/
def succsA (a : Sa) : List Sa :=
  (if 0 < a.p0 then [{ a with a0 := true, p0 := a.p0 - 1 }] else []) ++
  (if a.a0 = true then (if a.td = offB { a with a0 := false } then [{ a with a0 := false }] else [{ a with a0 := false, td := false }, { a with a0 := false, td := true }]) else []) ++
  (if 0 < a.p1 then [{ a with a1 := true, p1 := a.p1 - 1 }] else []) ++
  (if a.a1 = true then (if a.td = offB { a with a1 := false } then [{ a with a1 := false }] else [{ a with a1 := false, td := false }, { a with a1 := false, td := true }]) else []) ++
  (if 0 < a.p2 then [{ a with a2 := true, p2 := a.p2 - 1 }] else []) ++
  (if a.a2 = true then (if a.td = offB { a with a2 := false } then [{ a with a2 := false }] else [{ a with a2 := false, td := false }, { a with a2 := false, td := true }]) else []) ++
  (if 0 < a.p3 then [{ a with a3 := true, p3 := a.p3 - 1 }] else []) ++
  (if a.a3 = true then (if a.td = offB { a with a3 := false } then [{ a with a3 := false }] else [{ a with a3 := false, td := false }, { a with a3 := false, td := true }]) else []) ++
  (if a.a0 = true then [{ a with p0 := a.p0 + 1 }] else []) ++
  (if a.a0 = true then [{ a with p1 := a.p1 + 1 }] else []) ++
  (if a.a0 = true then [{ a with p2 := a.p2 + 1 }] else []) ++
  (if a.a0 = true then [{ a with p3 := a.p3 + 1 }] else []) ++
  (if a.a1 = true then [{ a with p0 := a.p0 + 1 }] else []) ++
  (if a.a1 = true then [{ a with p1 := a.p1 + 1 }] else []) ++
  (if a.a1 = true then [{ a with p2 := a.p2 + 1 }] else []) ++
  (if a.a1 = true then [{ a with p3 := a.p3 + 1 }] else []) ++
  (if a.a2 = true then [{ a with p0 := a.p0 + 1 }] else []) ++
  (if a.a2 = true then [{ a with p1 := a.p1 + 1 }] else []) ++
  (if a.a2 = true then [{ a with p2 := a.p2 + 1 }] else []) ++
  (if a.a2 = true then [{ a with p3 := a.p3 + 1 }] else []) ++
  (if a.a3 = true then [{ a with p0 := a.p0 + 1 }] else []) ++
  (if a.a3 = true then [{ a with p1 := a.p1 + 1 }] else []) ++
  (if a.a3 = true then [{ a with p2 := a.p2 + 1 }] else []) ++
  (if a.a3 = true then [{ a with p3 := a.p3 + 1 }] else []) ++
  (if offB a = true then [{ a with td := true }] else [])

set_option maxRecDepth 100000 in
/-- **The spec's `next` at a state whose pending counts are within the constraint**: the
encodings of `succsA a`, and no error. -/
theorem tdnext_eq (a : Sa) (h0 : 0 ≤ a.p0 ∧ a.p0 ≤ 3) (h1 : 0 ≤ a.p1 ∧ a.p1 ≤ 3)
    (h2 : 0 ≤ a.p2 ∧ a.p2 ≤ 3) (h3 : 0 ≤ a.p3 ∧ a.p3 ≤ 3) :
    td.evA (Model.env (encA a)) tdNext = ((succsA a).map encA, false) := by
  unfold succsA
  ev_td [tdNext, offB]

/-- `terminated`, as a proposition. -/
def off (a : Sa) : Prop :=
  (a.a0 = false ∧ a.p0 = 0) ∧ (a.a1 = false ∧ a.p1 = 0) ∧ (a.a2 = false ∧ a.p2 = 0) ∧
    a.a3 = false ∧ a.p3 = 0

/-! ### Steps of the spec -/

theorem offB_iff (a : Sa) : offB a = true ↔ off a := by
  simp only [offB, off, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  grind

/-- A step of the spec: `rcv_msg(i)` and `terminate(i)` for each node, `send_msg`,
`detect_termination`. -/
def StepA (a b : Sa) : Prop :=
  (0 < a.p0 ∧ b = { a with a0 := true, p0 := a.p0 - 1 }) ∨
  (a.a0 = true ∧ (b.a0 = false ∧ b.a1 = a.a1 ∧ b.a2 = a.a2 ∧ b.a3 = a.a3 ∧ b.p0 = a.p0 ∧ b.p1 = a.p1 ∧ b.p2 = a.p2 ∧ b.p3 = a.p3) ∧
      (b.td = a.td ∨ (b.td = true ↔ off { a with a0 := false }))) ∨
  (0 < a.p1 ∧ b = { a with a1 := true, p1 := a.p1 - 1 }) ∨
  (a.a1 = true ∧ (b.a0 = a.a0 ∧ b.a1 = false ∧ b.a2 = a.a2 ∧ b.a3 = a.a3 ∧ b.p0 = a.p0 ∧ b.p1 = a.p1 ∧ b.p2 = a.p2 ∧ b.p3 = a.p3) ∧
      (b.td = a.td ∨ (b.td = true ↔ off { a with a1 := false }))) ∨
  (0 < a.p2 ∧ b = { a with a2 := true, p2 := a.p2 - 1 }) ∨
  (a.a2 = true ∧ (b.a0 = a.a0 ∧ b.a1 = a.a1 ∧ b.a2 = false ∧ b.a3 = a.a3 ∧ b.p0 = a.p0 ∧ b.p1 = a.p1 ∧ b.p2 = a.p2 ∧ b.p3 = a.p3) ∧
      (b.td = a.td ∨ (b.td = true ↔ off { a with a2 := false }))) ∨
  (0 < a.p3 ∧ b = { a with a3 := true, p3 := a.p3 - 1 }) ∨
  (a.a3 = true ∧ (b.a0 = a.a0 ∧ b.a1 = a.a1 ∧ b.a2 = a.a2 ∧ b.a3 = false ∧ b.p0 = a.p0 ∧ b.p1 = a.p1 ∧ b.p2 = a.p2 ∧ b.p3 = a.p3) ∧
      (b.td = a.td ∨ (b.td = true ↔ off { a with a3 := false }))) ∨
  ((a.a0 = true ∨ a.a1 = true ∨ a.a2 = true ∨ a.a3 = true) ∧
      (b = { a with p0 := a.p0 + 1 } ∨ b = { a with p1 := a.p1 + 1 } ∨
        b = { a with p2 := a.p2 + 1 } ∨ b = { a with p3 := a.p3 + 1 })) ∨
  (off a ∧ b = { a with td := true })

/-- A step of the spec is among the successors its `next` gives. -/
theorem mem_succsA (a b : Sa) (h : StepA a b) : b ∈ succsA a := by
  unfold succsA
  simp only [List.mem_append, mem_ite, List.mem_cons, List.not_mem_nil, or_false]
  unfold StepA at h
  rcases a with ⟨a0, a1, a2, a3, p0, p1, p2, p3, t⟩
  rcases b with ⟨b0, b1, b2, b3, r0, r1, r2, r3, u⟩
  simp only [Sa.mk.injEq] at h ⊢
  rcases h with h | h | h | h | h | h | h | h | ⟨ha | ha | ha | ha, hb | hb | hb | hb⟩ | h <;>
    grind [offB_iff, off]

/-! ### The verification conditions of the refinement -/

/-- `termination_detection`, from the inductive invariant. -/
theorem td_term (x : St) (hI : I x) : tdet x → term x := by
  obtain ⟨⟨hpos0, hpos1⟩, ⟨hp0', hp1', hp2', hp3'⟩, ⟨hsum, hdisj⟩, hq0, hq1⟩ := hI
  rcases x with ⟨a0, a1, a2, a3, c0, c1, c2, c3, k0, k1, k2, k3, p0, p1, p2, p3, pos, q, tc⟩
  simp only [tdet, term] at *
  grind

/-- **The step simulation**, with the two values of `termination_detected` as variables: the
image of every successor, in the model or not, is a step of the spec from the image of the
state, or the same. One goal for each successor. -/
theorem sim_flag (x : St) (hC : C x) (hI : I x) (tx : Bool) (htx : tx = true ↔ tdet x) :
    ∀ y ∈ succs x, ∀ ty : Bool, (ty = true ↔ tdet y) → (tdet y → term y) →
      StepA (Fb x tx) (Fb y ty) ∨ Fb y ty = Fb x tx := by
  have hx := td_term x hI
  obtain ⟨⟨⟨hk0, hp0⟩, ⟨hk1, hp1⟩, ⟨hk2, hp2⟩, hk3, hp3⟩, hq⟩ := hC
  obtain ⟨⟨hpos0, hpos1⟩, ⟨hp0', hp1', hp2', hp3'⟩, -, -⟩ := hI
  unfold succs
  simp only [List.forall_mem_append, forall_mem_ite_nil, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  rcases x with ⟨a0, a1, a2, a3, c0, c1, c2, c3, k0, k1, k2, k3, p0, p1, p2, p3, pos, q, tc⟩
  simp only [tdet, term] at hx htx
  simp only at *
  (repeat' first | refine ⟨?_, ?_⟩ | intro _) <;>
    (simp only [StepA, Fb, off, tdet, term, Sa.mk.injEq] at *; grind)

/-- The step simulation at the mapping. -/
theorem sim_succ (x : St) (hC : C x) (hI : I x) (y : St) (hy : y ∈ succs x) (hIy : I y) :
    F y ∈ succsA (F x) ∨ F y = F x :=
  (sim_flag x hC hI _ (by simp) y hy _ (by simp) (td_term y hIy)).imp_left (mem_succsA _ _)

/-! ### The initial states of the spec -/

/-- The initial states of the spec, in `init`'s order. -/
def initsA : List Sa :=
  [false, true].flatMap fun a0 =>
  [false, true].flatMap fun a1 =>
  [false, true].flatMap fun a2 =>
  [false, true].flatMap fun a3 =>
    let s : Sa := { a0, a1, a2, a3, p0 := 0, p1 := 0, p2 := 0, p3 := 0, td := false }
    if offB s then [s, { s with td := true }] else [s]

set_option maxRecDepth 100000 in
/-- The spec's `init`, evaluated by the kernel. -/
theorem tdinit_eq : td.evA (fun _ => none) td.init = (initsA.map encA, false) := by kernel_rfl

/-- Every initial state of the model maps to an initial state of the spec. -/
theorem init_sim : ∀ x ∈ inits, F x ∈ initsA := by decide +kernel

/-! ### The ranking -/

/-- `clean`: no node and not the token is black, and the token's sum is that of the counters
above it. -/
def clean (x : St) : Prop :=
  (x.c0 = false ∧ x.c1 = false ∧ x.c2 = false ∧ x.c3 = false) ∧ x.tc = false ∧
    x.q = (if x.pos + 1 ≤ 0 then x.k0 else 0) + (if x.pos + 1 ≤ 1 then x.k1 else 0) +
      (if x.pos + 1 ≤ 2 then x.k2 else 0) + (if x.pos + 1 ≤ 3 then x.k3 else 0)

/-- No node above the token is black. -/
def above (x : St) : Prop :=
  (x.pos + 1 ≤ 0 → x.c0 = false) ∧ (x.pos + 1 ≤ 1 → x.c1 = false) ∧
    (x.pos + 1 ≤ 2 → x.c2 = false) ∧ (x.pos + 1 ≤ 3 → x.c3 = false)

instance (x : St) : Decidable (clean x) := by unfold clean; infer_instance
instance (x : St) : Decidable (above x) := by unfold above; infer_instance

/-- `round`: the rounds a probe may still take. -/
def round (x : St) : Int := if clean x then 0 else if above x then 1 else 2

/-- `rank`, the ranking `specs/ewd998.spock` declares for both properties:
`round() * N + token.pos`. -/
def rank (x : St) : Int := round x * 4 + x.pos

set_option maxHeartbeats 4000000 in
/-- **The edge rule and `stay`.** From a terminated state every successor is terminated, and
where termination is not detected its rank is lower. One goal for each successor and each
position of the token. -/
theorem live_step (x : St) (hC : C x) (hI : I x) (ht : term x) :
    ∀ y ∈ succs x, term y ∧ (¬ tdet x → rank y < rank x ∧ 0 ≤ rank y) := by
  obtain ⟨⟨⟨hk0, hp0⟩, ⟨hk1, hp1⟩, ⟨hk2, hp2⟩, hk3, hp3⟩, hq⟩ := hC
  unfold succs
  simp only [List.forall_mem_append, forall_mem_ite_nil, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  open_state x hI <;> (repeat' first | refine ⟨?_, ?_⟩ | intro _) <;>
    ((simp only [term, tdet, rank, round, clean, above] at *) <;> grind)

/-- **The node rule: `system` is enabled in the constrained system** wherever the nodes have
terminated and termination is not detected, by a witness that depends on the state:
`initiate_probe` where the token is at node 0, `pass_token(pos)` elsewhere. `inv` gives the
guard of `initiate_probe`, and `qb` keeps the sum of `pass_token` within the constraint. -/
theorem sys_enabled (x : St) (hC : C x) (hI : I x) (ht : term x) (hd : ¬ tdet x) :
    ∃ y ∈ sys x, C y ∧ y ≠ x := by
  obtain ⟨⟨⟨hk0, hp0⟩, ⟨hk1, hp1⟩, ⟨hk2, hp2⟩, hk3, hp3⟩, hq⟩ := hC
  obtain ⟨⟨hpos0, hpos1⟩, ⟨hp0', hp1', hp2', hp3'⟩, ⟨hsum, hdisj⟩, hq0, hq1⟩ := hI
  rcases x with ⟨a0, a1, a2, a3, c0, c1, c2, c3, k0, k1, k2, k3, p0, p1, p2, p3, pos, q, tc⟩
  simp only [term, tdet] at *
  have hpos : pos = 0 ∨ pos = 1 ∨ pos = 2 ∨ pos = 3 := by omega
  rcases hpos with h | h | h | h <;> subst h
  · refine ⟨{ a0, a1, a2, a3, c0 := false, c1, c2, c3, k0, k1, k2, k3, p0, p1, p2, p3,
              pos := 3, q := 0, tc := false }, ?_, ?_, by simp⟩
    · simp only [sys] at *; grind
    · simp only [C]; omega
  · refine ⟨{ a0, a1, a2, a3, c0, c1 := false, c2, c3, k0, k1, k2, k3, p0, p1, p2, p3,
              pos := 0, q := q + k1, tc := (c1 || tc) }, ?_, ?_, by simp⟩
    · simp only [sys] at *; grind
    · simp only [C]; omega
  · refine ⟨{ a0, a1, a2, a3, c0, c1, c2 := false, c3, k0, k1, k2, k3, p0, p1, p2, p3,
              pos := 1, q := q + k2, tc := (c2 || tc) }, ?_, ?_, by simp⟩
    · simp only [sys] at *; grind
    · simp only [C]; omega
  · refine ⟨{ a0, a1, a2, a3, c0, c1, c2, c3 := false, k0, k1, k2, k3, p0, p1, p2, p3,
              pos := 2, q := q + k3, tc := (c3 || tc) }, ?_, ?_, by simp⟩
    · simp only [sys] at *; grind
    · simp only [C]; omega

/-- **The sub-action condition**: every step of `system` is a step of `next`. -/
theorem sys_sub (x : St) : ∀ y ∈ sys x, y ∈ succs x := by
  intro y hy
  unfold succs
  unfold sys at hy
  simp only [List.mem_append] at hy ⊢
  grind

/-! ### Reading a state back -/

def decB : Val → Option Bool
  | .bool b => some b
  | _ => none

def decI : Val → Option Int
  | .int n => some n
  | _ => none

def decC : Val → Option Bool
  | .inl _ => some false
  | .inr _ => some true
  | _ => none

def dec4 {α : Type} (f : Val → Option α) : Val → Option (α × α × α × α)
  | .map [(_, a), (_, b), (_, c), (_, d)] => do return (← f a, ← f b, ← f c, ← f d)
  | _ => none

/-- The state a value encodes. -/
def dec : Val → Option St
  | .pair a (.pair c (.pair k (.pair p (.pair pos (.pair q tc))))) => do
    let (a0, a1, a2, a3) ← dec4 decB a
    let (c0, c1, c2, c3) ← dec4 decC c
    let (k0, k1, k2, k3) ← dec4 decI k
    let (p0, p1, p2, p3) ← dec4 decI p
    return { a0, a1, a2, a3, c0, c1, c2, c3, k0, k1, k2, k3, p0, p1, p2, p3,
             pos := ← decI pos, q := ← decI q, tc := ← decC tc }
  | _ => none

@[simp] theorem decC_col (b : Bool) : decC (col b) = some b := by cases b <;> rfl

theorem dec_enc (x : St) : dec (enc x) = some x := by
  simp [dec, enc, dec4, decB, decI]

theorem enc_inj {x y : St} (h : enc x = enc y) : x = y :=
  Option.some.inj ((dec_enc x).symm.trans ((congrArg dec h).trans (dec_enc y)))

/-- The rank of a state, as a natural number. -/
def rankV (s : Val) : Nat :=
  match dec s with
  | some x => (rank x).toNat
  | none => 0

theorem rankV_enc (x : St) : rankV (enc x) = (rank x).toNat := by simp [rankV, dec_enc]


/-! ### The certificates -/

/-- The mapping as a function of the state's value: what `as_td` evaluates to. -/
@[irreducible] def Fval (s : Val) : Val :=
  match four.ev (Model.env s) fourMap with
  | .ok v => v
  | .err => s

theorem Fval_enc (x : St) (hI : I x) (hN : Near x) : Fval (enc x) = encA (F x) := by
  unfold Fval
  simp only [map_eq x hI hN]

theorem good_parts {y : St} (h : Good y) : I y ∧ Near y := by
  unfold Good at h
  exact h

theorem off_term {x : St} {t : Bool} (h : off (Fb x t)) : term x := by
  simp only [off, Fb] at h
  obtain ⟨⟨a0, p0⟩, ⟨a1, p1⟩, ⟨a2, p2⟩, a3, p3⟩ := h
  exact ⟨⟨a0, a1, a2, a3⟩, by omega⟩

/-- The image of a state of the invariant is within the bounds `tdnext_eq` asks. -/
theorem next_td (x : St) (hC : C x) (hI : I x) :
    (td.evA (Model.env (encA (F x))) td.next).1 = (succsA (F x)).map encA := by
  obtain ⟨⟨⟨hk0, hp0⟩, ⟨hk1, hp1⟩, ⟨hk2, hp2⟩, hk3, hp3⟩, hq⟩ := hC
  obtain ⟨-, ⟨hp0', hp1', hp2', hp3'⟩, -, -⟩ := hI
  rw [show td.next = tdNext from rfl,
    tdnext_eq (F x) ⟨hp0', hp0⟩ ⟨hp1', hp1⟩ ⟨hp2', hp2⟩ ⟨hp3', hp3⟩]

/-- A successor of the image by `succsA` is a step of the spec. -/
theorem td_next (x y : St) (hC : C x) (hI : I x) (h : F y ∈ succsA (F x)) :
    td.Next (encA (F x)) (encA (F y)) := by
  have : encA (F y) ∈ (td.evA (Model.env (encA (F x))) td.next).1 := by
    rw [next_td x hC hI]
    exact List.mem_map_of_mem (f := encA) h
  exact this

/-- **Every step `next` gives from a state of the invariant simulates**, into the model or
not. -/
theorem out_sim (s s' : Val) (hs : Inv s) (hN : four.Next s s') :
    td.Next (Fval s) (Fval s') ∨ Fval s' = Fval s := by
  have hs : Inv s := hs
  obtain ⟨x, rfl, hC, hI⟩ := hs
  obtain ⟨y, hy, rfl⟩ := next_enc hC hI hN
  obtain ⟨hIy, hNy⟩ := good_parts (step_inv x hC hI y hy)
  rw [Fval_enc x hI (good_parts (good_of x hC hI)).2, Fval_enc y hIy hNy]
  rcases sim_succ x hC hI y hy hIy with h | h
  · exact Or.inl (td_next x y hC hI h)
  · exact Or.inr (congrArg encA h)

/-- **The refinement certificate of `four`**: the safety certificate and the mapping `as_td`. -/
def refCert : RefCertC four td fourMap where
  toSafeCertC := cert
  F := Fval
  mapOk := fun s hs => by
    have hs : Inv s := hs
    obtain ⟨x, rfl, hC, hI⟩ := hs
    have hN := (good_parts (good_of x hC hI)).2
    rw [Fval_enc x hI hN]
    exact map_eq x hI hN
  absInit := fun s hs => by
    obtain ⟨x, hx, rfl⟩ := init_enc hs.1
    obtain ⟨hC, hI⟩ := init_inv x hx
    rw [Fval_enc x hI (good_parts (good_of x hC hI)).2]
    show encA (F x) ∈ (td.evA (fun _ => none) td.init).1
    rw [tdinit_eq]
    exact List.mem_map_of_mem (f := encA) (init_sim x hx)
  sim := fun s s' hs hN => out_sim s s' hs hN.1

/-- Where the spec's `detect_termination` is enabled at the image, the nodes have terminated
and termination is not detected. -/
theorem enabled_td {x : St} (h : Enabled (td.Act tdFair0) (encA (F x))) : term x ∧ ¬ tdet x := by
  obtain ⟨s', hs', hne⟩ := h
  have hs' : s' ∈ (td.evA (Model.env (encA (F x))) tdFair0).1 := hs'
  rw [tdfair_eq] at hs'
  by_cases hoff : offB (F x) = true
  · simp only [hoff, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hs'
    subst hs'
    refine ⟨off_term ((offB_iff _).1 hoff), fun hd => hne ?_⟩
    simp [F, Fb, hd]
  · simp [hoff] at hs'

/-- **The exit of both liveness proofs**: on states where the nodes have terminated and
termination is not detected, `system` is enabled in the constrained system and every step
lowers `rank`. One level, the helper `system`. -/
def exitCert {U Rec : Val → Prop} {Edge : Val → Val → Prop}
    (hU : ∀ x, C x → I x → U (enc x) → term x ∧ ¬ tdet x) :
    ExitRep four.NextC four.FairnessC U Rec Edge (fun s x => x = s) Inv :=
  ExitRep.single 0 ((⟨false, fourFair0⟩ : Fair).onC four) rfl rankV
    (fun s hs hUs => by
      have hs : Inv s := hs
      obtain ⟨x, rfl, hC, hI⟩ := hs
      obtain ⟨ht, hd⟩ := hU x hC hI hUs
      obtain ⟨y, hy, hCy, hne⟩ := sys_enabled x hC hI ht hd
      refine ⟨enc y, ⟨?_, ?_⟩, fun h => hne (enc_inj h)⟩
      · show enc y ∈ (four.evA (Model.env (enc x)) fourFair0).1
        rw [fair_eq x hC hI]
        exact List.mem_map_of_mem hy
      · rw [inModel_enc]; simp [hCy])
    (fun s s' hs hUs _ hN _ _ => by
      have hs' := cert.step s s' hs hN
      have hs : Inv s := hs
      obtain ⟨x, rfl, hC, hI⟩ := hs
      obtain ⟨ht, hd⟩ := hU x hC hI hUs
      obtain ⟨y, hy, rfl⟩ := next_enc hC hI hN.1
      have := ((live_step x hC hI ht) y hy).2 hd
      rw [rankV_enc, rankV_enc]
      exact ⟨hs', by omega, fun _ => by omega⟩)

/-- **The liveness certificate of `four`**: the exit for the spec's one fairness condition,
`weakly_fair(detect_termination)`, and the sub-action condition of `system`. -/
def liveCert : LiveCertC four td fourMap where
  toRefCertC := refCert
  exit := fun b hb => by
    have hb : b ∈ [(⟨false, tdFair0⟩ : Fair).on td] := hb
    rw [List.mem_singleton] at hb
    subst hb
    refine ⟨exitCert fun x hC hI h => ?_⟩
    rcases h with h | h
    · cases h
    · have h : Enabled (td.Act tdFair0) (Fval (enc x)) := h
      rw [Fval_enc x hI (good_parts (good_of x hC hI)).2] at h
      exact enabled_td h
  sub := subActionC_of_steps fun a ha s s' hs hact => by
    have ha : a ∈ [(⟨false, fourFair0⟩ : Fair)] := ha
    rw [List.mem_singleton] at ha
    subst ha
    have hs : Inv s := hs
    obtain ⟨x, rfl, hC, hI⟩ := hs
    have hact : s' ∈ (four.evA (Model.env (enc x)) fourFair0).1 := hact
    rw [fair_eq x hC hI] at hact
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hact
    show enc y ∈ (four.evA (Model.env (enc x)) four.next).1
    rw [next_eq x hC hI]
    exact List.mem_map_of_mem (sys_sub x y hy)

/-! ### The theorems -/

/-- `four` refines `async_termination_detection::main` as a constrained system. -/
theorem fourRefines : ConstrainedRefines four td fourMap := liveCert.constrainedRefines

/-- The steps of `four` into the states its constraint excludes are simulated too. -/
theorem fourSimOut : SimOut four td fourMap :=
  refCert.simOut
    (fun s s' hs hN => by
      have hs : Inv s := hs
      obtain ⟨x, rfl, hC, hI⟩ := hs
      obtain ⟨y, hy, rfl⟩ := next_enc hC hI hN
      obtain ⟨hIy, hNy⟩ := good_parts (step_inv x hC hI y hy)
      show four.ev (Model.env (enc y)) fourMap = .ok (Fval (enc y))
      rw [Fval_enc y hIy hNy]
      exact map_eq y hIy hNy)
    out_sim

/-- `termination ~> termination_detected` on the fair behaviours of the constrained `four`. -/
theorem fourLeadsTo : LeadsToFC four fourLeadP fourLeadQ :=
  cert.leadsToFC (fun s => ∃ x, s = enc x ∧ term x)
    (fun s hs hP => by
      have hs : Inv s := hs
      obtain ⟨x, rfl, hC, hI⟩ := hs
      rw [leadP_eq x hC hI] at hP
      exact ⟨x, rfl, by simpa using hP⟩)
    (fun s s' hs hR _ hN => by
      have hs : Inv s := hs
      obtain ⟨x, rfl, hC, hI⟩ := hs
      obtain ⟨x', hx', ht⟩ := hR
      cases enc_inj hx'
      obtain ⟨y, hy, rfl⟩ := next_enc hC hI hN.1
      exact ⟨y, rfl, ((live_step x hC hI ht) y hy).1⟩)
    (exitCert fun x hC hI h => by
      obtain ⟨⟨x', hx', ht⟩, hQ⟩ := h
      cases enc_inj hx'
      rw [leadQ_eq x hC hI] at hQ
      exact ⟨ht, fun hd => hQ (by simp [hd])⟩)

/-- **The refinement is not vacuous**: an initial state holds the constraint, so the
constrained `four` has a fair behaviour, and its image is a fair behaviour of the spec. -/
theorem fourNonvacuous :
    ∃ σ, four.FairBehaviorC σ ∧
      ∃ τ : Behavior Val, (∀ k, four.ev (Model.env (σ k)) fourMap = .ok (τ k)) ∧
        td.FairBehavior τ := by
  refine fourRefines.nonvacuous ⟨enc (inits.head (by decide)), ?_, ?_⟩
  · rw [Model.Init, init_eq]
    exact List.mem_map_of_mem (List.head_mem _)
  · rw [stateIn_enc]
    simp [(init_inv _ (List.head_mem (by decide))).1]

/-- **`ewd998.spock`'s `four` refines `async_termination_detection::main` under its
constraint and its fairness** (N = 4, 219 million states by TLC's count), by an inductive
invariant, the mapping `as_td` and the ranking `rank` with the helper `system`, and no
enumeration. Of what `elabRefine` gives under checked 64-bit integers: the constrained
system is safe, its fairness `weakly_fair(system)` is machine closed, every fair behaviour
of it maps to a fair behaviour of the spec, with `weakly_fair(detect_termination)`; and
every step from a state of the model, also into a state the constraint excludes, maps to a
step of the spec or to no change. -/
theorem ewd998FourRefines : ElabRefinesC (.elab Gen.ewd998 deps) "four" :=
  ⟨_, refine_elab, rfl, fourRefines, fourSimOut⟩

/-- **`ewd998.spock`'s `four` satisfies its property `liveness`,
`leads_to(termination, termination_detected)`, under its constraint and its fairness
`weakly_fair(system)`**, by the same invariant and ranking. -/
theorem ewd998FourLeadsTo : ElabLeadsToFC (.elab Gen.ewd998 []) "four" "liveness" :=
  OfElabLeads.of_parts leads_elab fourLeadsTo

end Pipeline.Proofs.Ewd998

#print axioms Pipeline.Proofs.Ewd998.ewd998FourRefines
#print axioms Pipeline.Proofs.Ewd998.ewd998FourLeadsTo
