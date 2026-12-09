import Cert.Spock
/-!
Regression for vacuous passes (written by hand, not by `spockcert --lean`).

`prog` is a model that takes no step and declares weak fairness of `phantom`, an action that
is enabled at its one state and is not part of its `next`. No behavior of the model is fair,
so before `certify` tested machine closure (`LiveOracle.nonvacuous`, Closure.lean) the kernel
accepted `file` as a certificate that the model refines a spec that must tick forever, and
the theorem it gave was empty. `rejected` is that the kernel now refuses it, `rest_passes`
and `closure_test_fails` that the machine-closure test is what refuses it, and `not_closed`
that the model's fairness is indeed not machine closed.

`live` is the same model with `phantom` as its `next`: its fairness is machine closed, and
the kernel accepts its certificate (`live_check`).
-/
open SpockIR SpockCert LeslieSim

namespace Phantom

def eb (b : Bool) : Expr := .mk (.bool b) 0
def self : Expr := .mk (.local_ 0) 0
def notSelf : Expr := .mk (.unary .not self) 0
def L : Local := { name := "self", ty := 0 }
def fa (a : Nat) : Fairness :=
  { action := a, args := [], binders := [], locals := 0, strong := false, changes := none }

/-- The program, with the model's `next` action left open. -/
def progWith (next : Nat) : Program where
  tys := #[.bool]
  types := #[]
  consts := #[]
  fns := #[{ name := "map", params := 1, locals := [L], ret := 0, body := self, recursive := false }]
  actions := #[
    { name := "init", params := 0, locals := [], body := .yield (eb false) },       -- 0 model init
    { name := "next", params := 1, locals := [L], body := .stop },                   -- 1 no step
    { name := "phantom", params := 1, locals := [L], body := .yield notSelf },       -- 2 toggle
    { name := "sinit", params := 0, locals := [], body := .yield (eb false) },      -- 3 spec init
    { name := "tick", params := 1, locals := [L], body := .yield notSelf } ]         -- 4 spec next
  state := 0
  model := {
    name := "phantom", init := 0, next := next, hidden := [], log := none, assumptions := [],
    invariants := [], inductive_ := [], stepProperties := [], constraints := [],
    stepConstraints := [], properties := .null, fairness := .null, symmetry := [], view := none,
    deadlock := false, terminal := none,
    fair := [fa 2],                                   -- weakly_fair(phantom)
    refinements := [{ map := 0, init := 3, next := 4, fairness := [fa 4] }] }  -- WF(tick)

/-- `next` takes no step; `phantom` is fair and outside `next`. -/
def prog : Program := progWith 1

/-- One node (the state `false`), no edges; the ranking names the phantom helper. -/
def file : File where
  st := #[.bool false]
  rep := #[.bool false]
  ini := #[0]
  tgt := #[#[]]
  seg := #[#[]]
  wit := #[#[]]
  q := #[#[true]]
  levels := #[#[[(0, some 0)]]]
  depth := 1

/-- The kernel refuses the certificate. -/
theorem rejected : certifyIR prog 0 file = false := by decide +kernel

/-- Every part of `certify` but the non-vacuity test passes. -/
theorem rest_passes :
    (match World.ofIR prog 0 with
      | .ok w => !w.refused && w.total file && w.oracle.check (file.lcert w)
      | .error _ => false) = true := by decide +kernel

/-- The model has an initial state, and the machine-closure test is what fails. -/
theorem closure_test_fails :
    (match World.ofIR prog 0 with
      | .ok w => !w.initsL.isEmpty &&
          !(w.oracle.fgraph (file.lcert w)).mcB w.oracle.sf (List.finRange _)
      | .error _ => false) = true := by decide +kernel

/-- The model's fairness is not machine closed: its one behavior, which stutters at the
    initial state forever, is the only extension of its first state and is not fair
    (`certify_closure_iff`, the certificate's one node being its initial node). -/
theorem not_closed : ∃ w, World.ofIR prog 0 = .ok w ∧
    ¬ ∀ e₀, w.concrete.toSpec.safety_stutter e₀ → ∀ N,
      ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ w.concrete.toSpec.safety_stutter e ∧
        ∀ k, fairness (w.sf k) (w.H k) e := by
  have hrest := rest_passes
  have hfail := closure_test_fails
  revert hrest hfail
  cases World.ofIR prog 0 with
  | error _ => intro h; cases h
  | ok w =>
    intro hrest hfail
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrest hfail
    refine ⟨w, rfl, fun hmc => ?_⟩
    have hsize : (file.lcert w).size = 1 := rfl
    have h0 : 0 < w.initsL.length := by
      cases hl : w.initsL with
      | nil => rw [hl] at hfail; simp at hfail
      | cons _ _ => simp
    have hpass : (w.oracle.fgraph (file.lcert w)).mcB w.oracle.sf (List.finRange _) = true :=
      (certify_closure_iff w file hrest.2 fun n hn =>
        .init ⟨0, h0, by rw [hsize] at hn; show n = 0; omega⟩ hn).mpr hmc
    rw [hfail.2] at hpass
    cases hpass

/-- `phantom` is the model's `next`: the model toggles its state. -/
def live : Program := progWith 2

/-- Two nodes, `false` and `true`, an edge each way; every edge is a `tick` step. -/
def liveFile : File where
  st := #[.bool false, .bool true]
  rep := #[.bool false, .bool true]
  ini := #[0]
  tgt := #[#[1], #[0]]
  seg := #[#[[.bool false, .bool true]], #[[.bool true, .bool false]]]
  wit := #[#[#[0]], #[#[0]]]
  q := #[#[true, true]]
  levels := #[#[[(0, some 0)], [(0, some 0)]]]
  depth := 1

/-- The kernel accepts it. -/
theorem live_check : certifyIR live 0 liveFile = true := by decide +kernel

/-- Its theorem: every fair behavior refines the spec, every finite run extends to a fair
behavior, and a fair behavior exists. -/
theorem live_refines : type_of% (certifyIR_sound live_check) := certifyIR_sound live_check

end Phantom
