import Pipeline.SymEval
import Pipeline.ProofCert
import Pipeline.Proofs.Ewd998.Model
import Pipeline.Proofs.Ewd998.Shallow
import Pipeline.Surface.Verify
import Pipeline.Surface.Gen.Ewd998

/-!
# `ewd998.spock`'s `four` is safe under its constraint, by an inductive invariant (F0017 M2a)

`ewd998Four : ElabSafeC Gen.ewd998 "four"`: `SafeC` (`Pipeline/Constrained.lean`) of the model
`elabModel` makes of the tree `ast_dump` wrote, under checked 64-bit integers. The model has
219 million states by TLC's count. Nothing is enumerated but the 1,024 initial states: the
proof is a `SafeCertC` (`Pipeline/ProofCert.lean`) whose invariant is
`Inv s := ∃ x, s = enc x ∧ C x ∧ I x`, with `C` the model's constraint and `I` its
`inductive` list (`type_ok`, `inv`, `qb`) and the declared type of the token's position.
Axioms: Lean's three. No `native_decide`.

The parts:

* `four_elab`: the model `four` (`Model.lean`, generated) is what `elabModel` gives. The
  kernel evaluates `elabModel`.
* **Evaluation equations**, by `sym_eval` (`Pipeline/SymEval.lean`) at `enc x` for a variable
  `x`: the constraint is `C x` (`con_eq`); `next` gives the encodings of `succs x` and does
  not err (`next_eq`, from `C x` and `I x`, which bound every sum); each invariant is `true`
  at a state of `I` whose counters and pending messages are at most 4 (`inv0_eq` to
  `inv3_eq`), which covers the successors the constraint excludes.
* **The verification conditions** (`step_inv`): every successor of a state of `C` and `I`
  holds `I`, and its counters and pending messages are at most 4. One goal for each successor
  and each position of the token, 96 in all, each closed by `grind`.
* **The initial states**: `init` gives the encodings of `inits` (`init_eq`, by evaluation in
  the kernel), and each holds `C` and `I` (`init_inv`, by `decide`).

`St`, `enc`, `C`, `I`, `inits` and `succs` (`Shallow.lean`) are generated and not trusted:
the equations above say that they are the model's.

Negative test (`cti_not_local`): without `qb` the invariant admits a state at which `next`
errs, on the overflow of `pass_token`'s sum.
-/

namespace Pipeline.Proofs.Ewd998

open TypedTLA Pipeline.SymEval Pipeline.Surface

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000 in
/-- **The model of the proof is the one `elabModel` gives.** -/
theorem four_elab : elabModel Gen.ewd998 "four" = .ok four := by kernel_rfl

/-! ### Evaluation at an encoded state -/

@[simp] theorem col_black (c : Bool) : (col c = .inr (.bool false)) = (c = true) := by
  cases c <;> simp [col]
@[simp] theorem col_white (c : Bool) : (col c = .inl (.bool false)) = (c = false) := by
  cases c <;> simp [col]
@[simp] theorem col_true : col true = .inr (.bool false) := rfl
@[simp] theorem col_false : col false = .inl (.bool false) := rfl
theorem col_ite (p : Prop) [Decidable p] (c : Bool) :
    (if p then Val.inr (.bool false) else col c) = col (decide p || c) := by
  by_cases h : p <;> simp [h, col]

/-- `sym_eval` with the facts of this model: its encoding, the ranges of its quantifiers and
the updates of its maps. -/
local syntax "ev_four" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| ev_four [$ls,*]) => `(tactic|
      sym_eval [$ls,*, Model.ev, Model.evA, Model.env, four, enc, range_0_0, range_0_1,
        range_0_2, range_0_3, range_1_3, range_2_3, range_3_3, range_4_3, sorted_0_0, sorted_0_1,
        sorted_0_2, sorted_0_3, sorted_1_3, sorted_2_3, sorted_3_3, sorted_4_3, canon_0_3,
        update_0, update_1, update_2, update_3, col_ite, col_true, col_false])

/-- Opens a state and its invariant `I`, and splits on the token's position, which the ranges
of `inv`'s quantifiers and sums depend on. -/
local macro "open_state" x:ident hI:ident : tactic => `(tactic|
  (obtain ⟨⟨hpos0, hpos1⟩, ⟨hp0', hp1', hp2', hp3'⟩, ⟨hsum, hdisj⟩, hq0, hq1⟩ := $hI
   rcases $x:ident with
     ⟨a0, a1, a2, a3, c0, c1, c2, c3, k0, k1, k2, k3, p0, p1, p2, p3, pos, q, tc⟩
   simp only at *
   have hpos : pos = 0 ∨ pos = 1 ∨ pos = 2 ∨ pos = 3 := by omega
   rcases hpos with h | h | h | h <;> subst h))

/-- The constraint at an encoded state. It has no arithmetic, so it never errs. -/
theorem con_eq (x : St) :
    four.ev (Model.env (enc x)) fourCon0 = .ok (.bool (decide (C x))) := by
  ev_four [fourCon0, C]

set_option maxRecDepth 100000 in
/-- **`next` at a state of the model**: the encodings of `succs x`, and no error. The
constraint and the invariant bound the three sums of a step. -/
theorem next_eq (x : St) (hC : C x) (hI : I x) :
    four.evA (Model.env (enc x)) four.next = ((succs x).map enc, false) := by
  obtain ⟨⟨⟨hk0, hp0⟩, ⟨hk1, hp1⟩, ⟨hk2, hp2⟩, hk3, hp3⟩, hq⟩ := hC
  obtain ⟨⟨hpos0, hpos1⟩, ⟨hp0', hp1', hp2', hp3'⟩, ⟨hsum, -⟩, hq0, hq1⟩ := hI
  unfold succs
  ev_four [fourNext, map_ite_nil]

/-- The declared types. -/
theorem inv0_eq (x : St) (hI : I x) :
    four.ev (Model.env (enc x)) fourInv0 = .ok (.bool true) := by
  obtain ⟨⟨hpos0, hpos1⟩, -⟩ := hI
  ev_four [fourInv0]
  omega

set_option maxRecDepth 100000 in
/-- `termination_detection`. -/
theorem inv1_eq (x : St) (hI : I x) (hN : Near x) :
    four.ev (Model.env (enc x)) fourInv1 = .ok (.bool true) := by
  obtain ⟨hk0, hp0, hk1, hp1, hk2, hp2, hk3, hp3⟩ := hN
  open_state x hI <;> ev_four [fourInv1] <;> grind

set_option maxRecDepth 100000 in
/-- `inv`. -/
theorem inv2_eq (x : St) (hI : I x) (hN : Near x) :
    four.ev (Model.env (enc x)) fourInv2 = .ok (.bool true) := by
  obtain ⟨hk0, hp0, hk1, hp1, hk2, hp2, hk3, hp3⟩ := hN
  open_state x hI <;> ev_four [fourInv2] <;> grind

/-- `type_ok`. -/
theorem inv3_eq (x : St) (hI : I x) :
    four.ev (Model.env (enc x)) fourInv3 = .ok (.bool true) := by
  obtain ⟨-, hp, -⟩ := hI
  ev_four [fourInv3]
  exact hp

/-! ### The verification conditions -/

/-- What every successor of a state of the model holds, in the model or not. -/
@[irreducible] def Good (y : St) : Prop := I y ∧ Near y

/-- **Consecution, also for the successors the constraint excludes.** One goal for each
successor and each position of the token. -/
theorem step_inv (x : St) (hC : C x) (hI : I x) : ∀ y ∈ succs x, Good y := by
  obtain ⟨⟨⟨hk0, hp0⟩, ⟨hk1, hp1⟩, ⟨hk2, hp2⟩, hk3, hp3⟩, hq⟩ := hC
  unfold succs
  simp only [List.forall_mem_append, forall_mem_ite_nil, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  open_state x hI <;> (repeat' first | refine ⟨?_, ?_⟩ | intro _) <;>
    (simp only [Good, I, posOk, typeOk, inv, qb, Near]; grind)

/-! ### The initial states -/

set_option maxRecDepth 1000000 in
theorem init_eq : four.evA (fun _ => none) four.init = (inits.map enc, false) := by kernel_rfl

theorem init_inv : ∀ x ∈ inits, C x ∧ I x := by decide +kernel

/-! ### The certificate -/

/-- The invariant of the certificate: an encoded state that holds the constraint and the
inductive invariant. -/
def Inv (s : Val) : Prop := ∃ x, s = enc x ∧ C x ∧ I x

theorem good_of (x : St) (hC : C x) (hI : I x) : Good x := by
  obtain ⟨⟨⟨hk0, hp0⟩, ⟨hk1, hp1⟩, ⟨hk2, hp2⟩, hk3, hp3⟩, -⟩ := hC
  unfold Good Near
  exact ⟨hI, by omega⟩

theorem stateIn_enc (x : St) : four.stateIn (enc x) = some (decide (C x)) := by
  show Model.allOf four (Model.env (enc x)) [fourCon0] = _
  simp only [Model.allOf, con_eq]
  by_cases h : C x <;> simp [h]

theorem inModel_enc (s : Val) (y : St) : four.inModel s (enc y) = some (decide (C y)) := by
  simp only [Model.inModel, stateIn_enc]
  by_cases h : C y <;> simp [h]
  rfl

theorem holds_enc (y : St) (h : Good y) : four.Holds (enc y) := by
  unfold Good at h
  intro φ hφ
  have hφ : φ ∈ [fourInv0, fourInv1, fourInv2, fourInv3] := hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · exact inv0_eq y h.1
  · exact inv1_eq y h.1 h.2
  · exact inv2_eq y h.1 h.2
  · exact inv3_eq y h.1

theorem next_enc {x : St} (hC : C x) (hI : I x) {s' : Val} (h : four.Next (enc x) s') :
    ∃ y ∈ succs x, s' = enc y := by
  have h : s' ∈ (four.evA (Model.env (enc x)) four.next).1 := h
  rw [next_eq x hC hI] at h
  exact (List.mem_map.1 h).imp fun y hy => ⟨hy.1, hy.2.symm⟩

theorem init_enc {s : Val} (h : four.Init s) : ∃ x ∈ inits, s = enc x := by
  rw [Model.Init, init_eq] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨x, hx, rfl⟩

/-- **The safety certificate of `four`**: the constraint and the inductive invariant
`type_ok`, `inv`, `qb`, at encoded states. -/
def cert : SafeCertC four where
  Inv := Inv
  global := by
    refine ⟨⟨fun φ hφ => ?_, by rw [init_eq], ?_⟩, fun s hs => ?_⟩
    · have hφ : φ ∈ [fourAssume0] := hφ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      subst hφ
      ev_four [fourAssume0]
    · refine ⟨enc (inits.head (by decide)), ?_⟩
      rw [Model.Init, init_eq]
      exact List.mem_map_of_mem (List.head_mem _)
    · obtain ⟨x, hx, rfl⟩ := init_enc hs
      simp [Model.InitOk, stateIn_enc, (init_inv x hx).1]
  init := fun s hs => by
    obtain ⟨x, hx, rfl⟩ := init_enc hs.1
    exact ⟨x, rfl, init_inv x hx⟩
  step := fun s s' hs hN => by
    obtain ⟨x, rfl, hC, hI⟩ := hs
    obtain ⟨y, hy, rfl⟩ := next_enc hC hI hN.1
    have hG := step_inv x hC hI y hy
    unfold Good at hG
    have hM := hN.2
    rw [inModel_enc] at hM
    exact ⟨y, rfl, by simpa using hM, hG.1⟩
  local_ := fun s hs => by
    obtain ⟨x, rfl, hC, hI⟩ := hs
    refine ⟨congrArg Prod.snd (next_eq x hC hI),
      holds_enc x (good_of x hC hI), fun h => absurd h (by decide), fun s' hN => ?_⟩
    obtain ⟨y, hy, rfl⟩ := next_enc hC hI hN
    refine ⟨by rw [inModel_enc]; simp, fun _ => holds_enc y (step_inv x hC hI y hy),
      fun _ φ hφ => absurd hφ List.not_mem_nil⟩

/-- **`ewd998.spock`'s `four` is safe under its constraint** (N = 4, 219 million states by
TLC's count), by an inductive invariant and no enumeration: at every state reachable in the
constrained system, `next` does not err under checked 64-bit integers, the invariants
`termination_detection`, `inv`, `type_ok` and the declared types hold, and every successor
`next` gives, in the model or not, has a constraint that evaluates and holds the invariants. -/
theorem ewd998Four : ElabSafeC Gen.ewd998 "four" := ⟨four, four_elab, cert.safeC⟩

/-! ### Negative test: the invariant without `qb` -/

/-- A state that holds the constraint, `type_ok` and `inv`, and not `qb`: the token is at node
1 with the least 64-bit sum, and node 1 has received one message more than it sent. -/
def cti : St :=
  { a0 := false, a1 := false, a2 := false, a3 := false, c0 := false, c1 := false, c2 := false,
    c3 := false, k0 := 1, k1 := -1, k2 := 0, k3 := 0, p0 := 0, p1 := 0, p2 := 0, p3 := 0,
    pos := 1, q := -9223372036854775808, tc := true }

/-- What `pass_token(1)` gives from `cti` over the mathematical integers. -/
def ctiNext : St := { cti with c1 := false, pos := 0, q := -9223372036854775809, tc := true }

theorem cti_weak : C cti ∧ posOk cti ∧ typeOk cti ∧ inv cti ∧ ¬ qb cti := by decide

theorem ctiNext_out : ctiNext ∈ succs cti ∧ inI64b ctiNext.q = false := by decide

theorem cti_errs : (four.evA (Model.env (enc cti)) four.next).2 = true := by decide

/-- **Without `qb` the invariant is not a certificate**: `cti` holds the rest of it, and
`next` errs there, on the overflow of `pass_token`'s sum. -/
theorem cti_not_local : ¬ four.LocalC (enc cti) := fun h => by
  have := h.1
  rw [cti_errs] at this
  cases this

end Pipeline.Proofs.Ewd998
