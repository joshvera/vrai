import Pipeline.Surface.Tr.Preservation.ScalarVerdict
import Certificate273.Bridge
import Lean.Meta.AppBuilder

/-! Experimental #273. The scalar export has exactly one field. Evidence lists its
integer values, independently of the checker report. Cert compares full IR values. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Certificate
open SpockIR (Ctx Val holds_iff)
open Pipeline.Lowering (IRReach IRSafe IRLocal)
open Export (context fixture state)

theorem raw_of_irReach {c : Ctx} {x : Val} (h : IRReach c x) : c.Reach x := by
  induction h with
  | init eq mem _ => exact .init eq mem
  | step _ eq mem _ ih => exact .step ih eq mem

/-- The reverse inclusion needs admission. Both the reset and the first
edge pass the scalar constraint, even when expansion at q would fail. -/
theorem admitted_iff {p : SpockIR.Program} {q : Int} {src : Source} {t : TFull}
    (h : Family p q src t) (x : Val) :
    IRReach (context p) x ↔ (context p).Reach x := by
  refine ⟨raw_of_irReach, fun raw => ?_⟩
  have start : IRReach (context p) (state 0) :=
    .init h.link.start (.head _) (h.link.all 0).1
  rcases (h.exported x).mp raw with rfl | rfl
  · exact start
  · exact .step start h.first.2.2.1 (.head _) h.first.2.2.2

/-- Reject errors and exclusions before the admitted-graph check. Deadlock
checking is on and there is no terminal exemption for this program. -/
def rowOK (c : Ctx) (n : Int) : Bool :=
  let x := state n
  i64 n && SpockIR.holds (c.stateIn x) && SpockIR.holds (c.predicate 1 x) &&
    (c.successors x).toOption.any fun ys =>
      !ys.isEmpty && ys.all fun y => SpockIR.holds (c.inModel x y)

def check (q : Int) (ns : List Int) : Bool :=
  let c := context (fixture q)
  i64 q && SpockIR.holds (c.stateIn (state 0)) && ns.all (rowOK c) &&
    Certificate273.closure c (ns.map state)

variable {q : Int} {ns : List Int}

theorem local_ok {n : Int} (ok : rowOK (context (fixture q)) n = true) :
    ∃ ys, (context (fixture q)).successors (state n) = .ok ys ∧
      IRLocal (context (fixture q)) (state n) ys := by
  simp only [rowOK, Bool.and_eq_true, holds_iff, Option.any_eq_true] at ok
  obtain ⟨⟨_, inv⟩, ys, out, quiet⟩ := ok
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, holds_iff] at quiet
  refine ⟨ys, ?_, ⟨?_, ?_⟩, fun _ empty => (quiet.1 empty).elim, ?_⟩
  · cases he : (context (fixture q)).successors (state n) <;>
      simp [he, Except.toOption] at out
    rw [out]
  · exact ⟨True.intro, True.intro⟩
  · intro f hf
    have : f = 1 := List.mem_singleton.mp hf
    exact this.symm ▸ inv
  · intro y hy
    have yes := quiet.2 y hy
    refine ⟨⟨true, yes⟩, ?_, fun _ f hf => ?_⟩
    · rw [yes]
      simp
    · exact nomatch (show f ∈ ([] : List SpockIR.FnId) from hf)

theorem parts (ok : check q ns = true) :
    ((i64 q = true ∧ (context (fixture q)).stateIn (state 0) = .ok true) ∧
      ∀ n ∈ ns, rowOK (context (fixture q)) n = true) ∧
    Certificate273.closure (context (fixture q)) (ns.map state) = true := by
  simpa only [check, Bool.and_eq_true, holds_iff, List.all_eq_true] using ok

theorem ir_sound (ok : check q ns = true) :
    (∀ x, IRReach (context (fixture q)) x → x ∈ ns.map state) ∧
      IRSafe (context (fixture q)) := by
  refine Certificate273.cover_sound (parts ok).2 (fun f hf => ?_) ?_ ?_
  · exact nomatch (show f ∈ ([] : List SpockIR.FnId) from hf)
  · have init := (parts ok).1.1.2
    refine ⟨_, Export.reset InputFile.demo.key q, ⟨_, .head _, init⟩, ?_⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨⟨true, init⟩, by rw [init]; simp⟩
  · intro x hx
    obtain ⟨n, mem, rfl⟩ := List.mem_map.mp hx
    exact local_ok ((parts ok).1.2 n mem)

/-- Nonvacuous source safety for the selected invariant in model demo. -/
def Named (q : Int) : Prop :=
    (∃ src, Valid (request q) "demo" src) ∧
    ∀ src, Valid (request q) "demo" src → src.invariant.path = ["S", "safe"] ∧
      ∀ r, sourceReach src r → predicate src.layout src.invariant r = some true

/-- Transfer the predicate supplied by the accepted cover at every admitted IR state. -/
theorem transfer (fit : i64 q = true) (safe : IRSafe (context (fixture q))) : Named q := by
  refine ⟨(valid_iff q).mpr fit, fun src valid => ?_⟩
  obtain ⟨t, h⟩ := family valid
  refine ⟨h.link.scalar.invariant, (h.named.1.trans h.named.2.2.symm).mpr ?_⟩
  intro x raw
  obtain ⟨_, _, facts⟩ := safe.local_ x ((admitted_iff h x).mpr raw)
  exact facts.holds.2 1 (.head _)

theorem named_source (ok : check q ns = true) : Named q :=
  transfer (parts ok).1.1.1 (ir_sound ok).2

/-- A failed check on one candidate alone would not rule out another. -/
theorem two_impossible (values : List Int) : check 2 values ≠ true := by
  intro ok
  obtain ⟨src, t, h⟩ := (supported 2).mpr (by decide)
  have reach := (admitted_iff h (state 2)).mpr ((h.exported _).mpr (.inr rfl))
  obtain ⟨_, _, facts⟩ := (ir_sound ok).2.local_ _ reach
  have bad : (context (Export.fixtureFor InputFile.demo.key 2)).predicate 1 (state 2) = .ok true :=
    facts.holds.2 1 (.head _)
  rw [Export.safe] at bad
  exact Bool.false_ne_true (Except.ok.inj bad)

/-- At zero reset and successor coincide. The same proof takes a singleton cover. -/
theorem zero : Named 0 := named_source (ns := [0]) (by decide +kernel)

-- Require the actual result heads and their specific proof arguments.
-- Definitional equality would identify arbitrary proofs of the same proposition.
run_cmd Lean.Elab.Command.liftTermElabM do
  for (name, head, dep) in [(``named_source, ``transfer, ``ir_sound),
      (``ir_sound, ``Certificate273.cover_sound, ``parts)] do
    let some body := (← Lean.getConstInfo name).value? (allowOpaque := true)
      | throwError "missing proof {name}"
    Lean.Meta.lambdaTelescope body fun args result => do
      let #[_, _, ok] := args | throwError "unexpected binders for {name}"
      let evidence ← Lean.Meta.mkAppM dep #[ok]
      let expected ← Lean.Meta.mkAppM ``And.right #[evidence]
      -- transfer's safety proof and cover_sound's closure proof both occupy slot 2.
      unless result.isAppOf head && result.getAppArgs[2]? == some expected do
        throwError "{name} must return {head} using {expected}"

#print axioms raw_of_irReach
#print axioms admitted_iff
#print axioms local_ok
#print axioms parts
#print axioms ir_sound
#print axioms transfer
#print axioms named_source
#print axioms two_impossible
#print axioms zero

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Certificate
