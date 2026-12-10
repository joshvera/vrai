/-
Examples for the non-vacuity check of `TlcCert.certify` (Explicit.lean), checked by the kernel.

- `toggle`: a certificate that passes, and the fair path `certify_nonvacuous` gives.
- `noInit`: a dump whose concrete graph has no initial node. The `LiveOracle` check passes
  the empty certificate for it, so before the non-vacuity check `certify` passed and
  `certify_sound` spoke of no path. `certify` now rejects it.
- `World.H_next`: why the phantom of a Spock model (`ci/vacuous/phantom.spock`: a fair action
  that is enabled and is no step of `next`) has no counterpart in a dump. A fairness instance
  of a dump is a set of labelled edges of the concrete graph, so its steps are steps of the
  graph. `phantom` is the nearest dump: a graph that never steps, with a fairness instance
  whose label no edge carries. The instance is never enabled, the stuttering path is fair, and
  the path does not refine the fair toggle: no certificate passes, by the `LiveOracle` check
  alone.
-/
import Cert.Explicit

namespace TlcCert

open LeslieSim

namespace ExplicitExamples

/-- Two nodes, an edge each way, both labelled `0`. -/
def G : EGraph := { init := #[0], succ := #[#[(1, 0)], #[(0, 0)]] }

/-- The toggle onto itself: the abstract step is weakly fair, and so is the concrete one. -/
def toggle : World :=
  { c := G, a := G, map := #[0, 1], spec := #[⟨[0], false⟩], helpers := #[⟨[0], false⟩] }

def toggleFile : File where
  st := #[0, 1]
  rep := #[0, 1]
  ini := #[0]
  tgt := #[#[1], #[0]]
  seg := #[#[[0, 1]], #[[1, 0]]]
  wit := #[#[#[0]], #[#[0]]]
  q := #[#[true, true]]
  levels := #[#[[(0, some 0)], [(0, some 0)]]]
  depth := 1

theorem toggle_pass : certify toggle toggleFile = true := by decide +kernel

/-- Some path of the toggle is fair and has the abstract path `certify_sound` promises. -/
theorem toggle_nonvacuous : type_of% (certify_nonvacuous toggle toggleFile toggle_pass) :=
  certify_nonvacuous toggle toggleFile toggle_pass

/-- The toggle's concrete graph with no initial node. -/
def noInit : World := { toggle with c := { G with init := #[] } }

/-- The certificate with no node. -/
def emptyFile : File where
  st := #[]
  rep := #[]
  ini := #[]
  tgt := #[]
  seg := #[]
  wit := #[]
  q := #[#[]]
  levels := #[#[]]
  depth := 0

/-- The `LiveOracle` check, which was all of `certify`, passes the empty certificate. -/
theorem noInit_check : noInit.oracle.check (emptyFile.lcert noInit) = true := by decide +kernel

/-- `noInit` has no path: `certify_sound` on it says nothing. -/
theorem noInit_vacuous : ¬ ∃ e, noInit.concrete.toSpec.safety_stutter e := by
  rintro ⟨e, he, -⟩
  have : e 0 ∈ ([] : List Nat) := he
  cases this

/-- `certify` rejects it, and every other certificate for it (`certify_init`). -/
theorem noInit_rejected : certify noInit emptyFile = false := by decide +kernel

theorem noInit_never_passes (F : File) : certify noInit F = false := by
  cases h : certify noInit F with
  | false => rfl
  | true => exact absurd rfl (certify_init noInit F h)

/-- A graph that never steps. -/
def still : EGraph := { init := #[0], succ := #[#[]] }

/-- The phantom as a dump: the concrete graph never steps and declares a weakly fair instance
    with label `0`, which no edge carries; the abstract toggle's step is weakly fair. -/
def phantom : World :=
  { c := still, a := G, map := #[0], spec := #[⟨[0], false⟩], helpers := #[⟨[0], false⟩] }

/-- The phantom's instance is never enabled, so its one path is fair: its fairness is machine
    closed, and the non-vacuity check passes on the one-node certificate graph. -/
def phantomFile : File where
  st := #[0]
  rep := #[0]
  ini := #[0]
  tgt := #[#[]]
  seg := #[#[]]
  wit := #[#[]]
  q := #[#[false]]
  levels := #[#[[]]]
  depth := 0

theorem phantom_closed :
    phantom.oracle.nonvacuous (phantomFile.lcert phantom) (List.finRange _) = true := by
  decide +kernel

/-- `mcB_of_check` on the toggle: the machine-closure test passes because the `LiveOracle`
    check does, with no run of the test. -/
theorem toggle_closed :
    (toggle.oracle.fgraph (toggleFile.lcert toggle)).mcB toggle.sf (List.finRange _) = true :=
  mcB_of_check toggle toggleFile (certify_check toggle_pass)

/-- `certify_iff` on the dump with no initial node: the empty certificate passes the
    `LiveOracle` check, so the missing initial node is the whole reason it is rejected. -/
theorem noInit_reason : noInit.oracle.check (emptyFile.lcert noInit) = true ∧
    noInit.c.init.size = 0 ∧ certify noInit emptyFile = false :=
  ⟨noInit_check, rfl, Bool.eq_false_iff.2 fun h => ((certify_iff _ _).1 h).2 rfl⟩

/-- So a pass on `phantom` would not be vacuous, and there is none: the stuttering path is
    fair and has no weakly fair abstract match, so a pass would contradict `certify_sound`. -/
theorem phantom_never_passes (F : File) : certify phantom F = false := by
  cases h : certify phantom F with
  | false => rfl
  | true =>
    exfalso
    have he : phantom.concrete.toSpec.safety_stutter (fun _ => (0 : Nat)) :=
      ⟨show (0 : Nat) ∈ phantom.c.init.toList by decide, always_action_iff.2 fun _ => Or.inr rfl⟩
    have hfair : ∀ k, fairness (phantom.sf k) (phantom.H k) (fun _ => (0 : Nat)) := by
      intro k
      have hk : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [phantom] at this; omega)
      subst hk
      show weak_fairness _ _
      refine wf_iff.2 fun t hen => ?_
      obtain ⟨b, hb⟩ := hen 0
      exact absurd (phantom.H_next _ hb) (by show ¬ b ∈ phantom.c.next 0; simp [phantom, still, EGraph.next, EGraph.out])
    obtain ⟨ea, -, ⟨g, hx⟩, hf⟩ := certify_sound phantom F h (fun _ => 0) he hfair
    have hea : ∀ n, ea n = 0 := by
      obtain ⟨h0, hinc, -, hmid⟩ := hx
      intro n
      have : ∃ k, g k ≤ n ∧ n < g (k + 1) := by
        induction n with
        | zero => exact ⟨0, by rw [h0]; exact Nat.le_refl 0, by have := hinc 0; omega⟩
        | succ n ih =>
          obtain ⟨k, h1, h2⟩ := ih
          by_cases h3 : n + 1 < g (k + 1)
          · exact ⟨k, by omega, h3⟩
          · exact ⟨k + 1, by omega, by have := hinc (k + 1); omega⟩
      obtain ⟨k, h1, h2⟩ := this
      rcases (hmid k n h1 h2).1 with h | h <;> exact h
    obtain ⟨t, ht⟩ := wf_iff.1 (hf ⟨0, by decide⟩).1 0
      (fun m => ⟨1, by rw [hea]; show phantom.a.angleB _ 0 1 = true; decide⟩)
    rw [hea, hea] at ht
    have hno : ¬ (phantom.a.angleB phantom.spec[(⟨0, by decide⟩ : phantom.I)].labels 0 0 = true) := by
      decide
    exact hno ht

end ExplicitExamples

end TlcCert
