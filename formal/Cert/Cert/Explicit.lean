/-
Certificates for refinements found by an explicit-state checker that dumps its state graphs,
such as TLC (`tlc/`, F0016): the `LiveOracle` of a pair of labelled graphs and a refinement
mapping, and `certify`, the same `LiveOracle.check` that `Spock.lean` runs, with its
soundness theorem `certify_sound`.

Trust. The specs here are *defined* by the dumped graphs: the concrete spec's behaviors are
the paths of the concrete graph, the abstract spec's those of the abstract graph, a fairness
instance is the set of edges carrying its label, and the mapping is the dumped node map.
That the graphs are the TLA+ specs' state graphs, that the labels mark the steps of the
fairness actions, and that the map is the refinement mapping is what the dumping checker
says, not what is proved: the dump is trusted, the status the `partial` evaluator has in
`Spock.lean`. Everything after the dump (segments, `Q` bits, rankings) is checked.

A pass is not vacuous: `certify` also runs the non-vacuity check that `SpockCert.certify`
runs (`LiveOracle.nonvacuous`, Closure.lean): the concrete graph has an initial node and its
fairness is machine closed on the certificate graph. So some path of the concrete graph, and
an extension of every finite path, satisfies the fairness hypothesis of `certify_sound`
(`certify_fair_extension`, `certify_nonvacuous`). Std only, Lean 4.36.
-/
import Cert.NodeCert
import Cert.LiveComplete
import Cert.Closure

namespace TlcCert

open LeslieSim

/-! ### Labelled graphs -/

/-- A state graph as dumped: initial nodes, and per node its out-edges `(target, label)`.
    Two labels on the same pair are two edges; self-loops are allowed (they are stutters). -/
structure EGraph where
  init : Array Nat
  succ : Array (Array (Nat × Nat))

namespace EGraph

variable (g : EGraph)

def out (s : Nat) : List (Nat × Nat) := (g.succ.getD s #[]).toList

/-- The steps of `s`: its targets, without duplicates and without `s` itself. -/
def next (s : Nat) : List Nat := ((g.out s).map (·.1)).eraseDups.filter (· ≠ s)

/-- `<A>`: an edge from `s` to `t ≠ s` labelled by one of `ls`. -/
def angleB (ls : List Nat) (s t : Nat) : Bool :=
  decide (t ≠ s) && (g.out s).any fun e => e.1 == t && ls.contains e.2

def enabledB (ls : List Nat) (s : Nat) : Bool :=
  (g.out s).any fun e => e.1 != s && ls.contains e.2

theorem enabledB_iff (ls : List Nat) (s : Nat) :
    g.enabledB ls s = true ↔ ∃ t, g.angleB ls s t = true := by
  simp only [enabledB, angleB, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨e, he, hne, hl⟩
    exact ⟨e.1, hne, e, he, rfl, hl⟩
  · rintro ⟨t, hne, e, he, rfl, hl⟩
    exact ⟨e, he, hne, hl⟩

end EGraph

/-- A fairness instance: the labels of its steps, and whether it is strongly fair. -/
structure Inst where
  labels : List Nat
  strong : Bool

/-- What the dump determines: both graphs, the mapping (concrete node to abstract node), and
    the fairness instances of the abstract spec (`ι`) and of the concrete one (`κ`). -/
structure World where
  c : EGraph
  a : EGraph
  map : Array Nat
  spec : Array Inst
  helpers : Array Inst

namespace World

variable (w : World)

def f (s : Nat) : Nat := w.map.getD s 0

abbrev I := Fin w.spec.size
abbrev K := Fin w.helpers.size

def A (i : w.I) : action Nat := fun a b => w.a.angleB w.spec[i].labels a b = true
def H (k : w.K) : action Nat := fun s s' => w.c.angleB w.helpers[k].labels s s' = true
def sf (k : w.K) : Bool := w.helpers[k].strong

def concrete : FairSpec Nat where
  init := fun s => s ∈ w.c.init.toList
  next := fun s s' => s' ∈ w.c.next s

def abstract : FairSpec Nat where
  init := fun a => a ∈ w.a.init.toList
  next := fun a b => b ∈ w.a.next a

def oracle : LiveOracle Nat Nat Nat w.I w.K where
  concrete := w.concrete
  abstract := w.abstract
  obs_c := w.f
  obs_a := id
  A := w.A
  inits := w.c.init.toList
  inits_complete := fun _ h => h
  succ := w.c.next
  succ_complete := fun _ _ h => h
  initB := fun a => w.a.init.toList.contains a
  initB_sound := fun _ h => List.elem_iff.1 h
  nextB := fun a b => (w.a.next a).contains b
  nextB_sound := fun _ _ h => List.elem_iff.1 h
  idx := List.finRange _
  idx_complete := List.mem_finRange
  AB := fun i a b => w.a.angleB w.spec[i].labels a b
  AB_sound := fun _ _ _ h => h
  enB := fun i a => w.a.enabledB w.spec[i].labels a
  enB_complete := fun _ _ ⟨b, hb⟩ => (w.a.enabledB_iff _ _).2 ⟨b, hb⟩
  H := w.H
  sf := w.sf
  HB := fun k s s' => w.c.angleB w.helpers[k].labels s s'
  HB_complete := fun _ _ _ h => h
  HenB := fun k s => w.c.enabledB w.helpers[k].labels s
  HenB_sound := fun _ _ h => (w.c.enabledB_iff _ _).1 h

end World

/-- A certificate aligned with a `World` by the loader, as `SpockCert.File` is: edges and
    initial states by their position in the oracle's `succ` and `inits`, fairness data by the
    World's spec instances. Node states and representatives are graph nodes. -/
structure File where
  st : Array Nat
  rep : Array Nat
  ini : Array Nat
  tgt : Array (Array Nat)
  seg : Array (Array (List Nat))
  wit : Array (Array (Array Nat))
  q : Array (Array Bool)
  levels : Array (Array (List (Nat × Option Nat)))
  depth : Nat

def File.lcert (w : World) (F : File) : LCert Nat Nat w.I w.K where
  size := F.st.size
  st := fun n => F.st.getD n 0
  rep := fun n => F.rep.getD n 0
  ini := fun k => F.ini.getD k F.st.size
  tgt := fun n k => (F.tgt.getD n #[]).getD k F.st.size
  seg := fun n k => (F.seg.getD n #[]).getD k []
  wit := fun i n k => ((F.wit.getD n #[]).getD k #[]).getD i.val 0
  q := fun i n => (F.q.getD i.val #[]).getD n false
  strong := fun i => w.spec[i].strong
  depth := F.depth
  lv := fun i n => ((F.levels.getD i.val #[]).getD n []).map fun (r, h) =>
    (r, h.bind fun h => if hh : h < w.helpers.size then some ⟨h, hh⟩ else none)

/-- The whole check: the `LiveOracle` check of the certificate, and the non-vacuity check
    (`LiveOracle.nonvacuous`, Closure.lean): the concrete graph has an initial node and its
    fairness is machine closed on the certificate graph, so that some path, and an extension
    of every finite path, satisfies the fairness hypothesis of `certify_sound`
    (`certify_fair_extension`, `certify_nonvacuous`). No totality side condition: every
    function of the oracle is total. -/
def certify (w : World) (F : File) : Bool :=
  w.oracle.check (F.lcert w) && w.oracle.nonvacuous (F.lcert w) (List.finRange _)

theorem certify_check {w : World} {F : File} (h : certify w F = true) :
    w.oracle.check (F.lcert w) = true := by
  simp only [certify, Bool.and_eq_true] at h
  exact h.1

theorem certify_nonvacuousB {w : World} {F : File} (h : certify w F = true) :
    w.oracle.nonvacuous (F.lcert w) (List.finRange _) = true := by
  simp only [certify, Bool.and_eq_true] at h
  exact h.2

/-- **Soundness of `certify`.** Every path of the concrete graph (`Init ∧ □[Next]`) in which
    each concrete fairness instance holds, weakly or strongly as declared, has a path of the
    abstract graph equal, up to stuttering, to its image under the mapping, in which each
    abstract fairness instance holds weakly, and strongly where declared. -/
theorem certify_sound (w : World) (F : File) (h : certify w F = true)
    (e : exec Nat) (he : w.concrete.toSpec.safety_stutter e)
    (hfair : ∀ k, fairness (w.sf k) (w.H k) e) :
    ∃ ea, w.abstract.toSpec.safety_stutter ea ∧
      (∃ g, StutterExpands g (fun n => ea n) (fun k => w.f (e k))) ∧
      ∀ i, weak_fairness (w.A i) ea ∧ (w.spec[i].strong = true → strong_fairness (w.A i) ea) :=
  w.oracle.refines (F.lcert w) (certify_check h) e he hfair

/-- The dump's tests are exact (`LiveOracle.Exact`): every enumerated initial state and step
    is one, and helper steps and enabledness are decided, not approximated. The Spock instance
    gets this only as far as the `partial` evaluator renders the IR. -/
theorem World.exact (w : World) : w.oracle.Exact where
  inits_sound := fun _ h => h
  succ_sound := fun _ _ h => h
  HB_sound := fun _ _ _ h => h
  HenB_complete := fun _ _ ⟨b, hb⟩ => (w.c.enabledB_iff _ _).2 ⟨b, hb⟩

/-- **Machine closure of the concrete graph, on a pass.** Every finite prefix of every path
    of the concrete graph (`Init ∧ □[Next]`) extends to a path in which each concrete
    fairness instance holds: the hypothesis of `certify_sound`. So fairness excludes no
    finite run, and `certify_sound` is not vacuous for any of them. -/
theorem certify_fair_extension (w : World) (F : File) (h : certify w F = true)
    (e₀ : exec Nat) (he₀ : w.concrete.toSpec.safety_stutter e₀) (N : Nat) :
    ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ w.concrete.toSpec.safety_stutter e ∧
      ∀ k, fairness (w.sf k) (w.H k) e := by
  have hnv := certify_nonvacuousB h
  simp only [LiveOracle.nonvacuous, Bool.and_eq_true] at hnv
  exact LiveOracle.fair_extension (LiveOracle.safeOK_of_check _ _ (certify_check h)) w.exact
    List.mem_finRange hnv.2 e₀ he₀ N

/-- **A pass is not vacuous.** Some path of the concrete graph satisfies the fairness
    hypothesis of `certify_sound`, and has the abstract path that `certify_sound` promises. -/
theorem certify_nonvacuous (w : World) (F : File) (h : certify w F = true) :
    ∃ e, w.concrete.toSpec.safety_stutter e ∧ (∀ k, fairness (w.sf k) (w.H k) e) ∧
      ∃ ea, w.abstract.toSpec.safety_stutter ea ∧
        (∃ g, StutterExpands g (fun n => ea n) (fun k => w.f (e k))) ∧
        ∀ i, weak_fairness (w.A i) ea ∧
          (w.spec[i].strong = true → strong_fairness (w.A i) ea) :=
  LiveOracle.refines_nonvacuous (certify_check h) w.exact List.mem_finRange
    (certify_nonvacuousB h)

/-- **The machine-closure test is exact for the dump, on a certificate that passes the
    reachability test** (`LiveOracle.reachable`). On a certificate whose `LiveOracle` check
    passes, the test passes iff every finite prefix of every path of the concrete graph
    extends to a path in which each concrete fairness instance holds. The dump's tests are
    exact (`World.exact`), so no hypothesis about an evaluator is left. -/
theorem certify_closure_iff_reachable (w : World) (F : File)
    (hc : w.oracle.check (F.lcert w) = true) (hr : w.oracle.reachable (F.lcert w) = true) :
    (w.oracle.fgraph (F.lcert w)).mcB w.sf (List.finRange _) = true ↔
      ∀ e₀, w.concrete.toSpec.safety_stutter e₀ → ∀ N,
        ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ w.concrete.toSpec.safety_stutter e ∧
          ∀ k, fairness (w.sf k) (w.H k) e :=
  LiveOracle.fair_extension_iff_reachable (LiveOracle.safeOK_of_check _ _ hc) w.exact
    List.mem_finRange hr

/-- **What `tlccert`'s "not machine closed" means.** The `LiveOracle` check and the
    reachability test pass and the machine-closure test fails: then some finite path of the
    concrete graph has no extension in which each concrete fairness instance holds. -/
theorem certify_not_closed (w : World) (F : File) (hc : w.oracle.check (F.lcert w) = true)
    (hr : w.oracle.reachable (F.lcert w) = true)
    (hmc : (w.oracle.fgraph (F.lcert w)).mcB w.sf (List.finRange _) = false) :
    ¬ ∀ e₀, w.concrete.toSpec.safety_stutter e₀ → ∀ N,
      ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ w.concrete.toSpec.safety_stutter e ∧
        ∀ k, fairness (w.sf k) (w.H k) e := fun h => by
  rw [(certify_closure_iff_reachable w F hc hr).mpr h] at hmc
  cases hmc

/-- **A dump with no initial node has no certificate.** Before the non-vacuity check, the
    empty certificate passed for it (`ExplicitExamples.noInit_check`), and `certify_sound`
    then spoke of no path at all. -/
theorem certify_init (w : World) (F : File) (h : certify w F = true) : w.c.init.size ≠ 0 := by
  have hnv := certify_nonvacuousB h
  simp only [LiveOracle.nonvacuous, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hnv
  intro h0
  exact hnv.1 (by simpa [World.oracle] using Array.eq_empty_of_size_eq_zero h0)

/-- **Completeness of the ranking rule on a dump.** Given a certificate whose safety part
    passes and whose nodes are all reachable, a ranking for abstract fairness instance `i`
    passes the graph check exactly when every fair concrete behavior, lifted to certificate
    nodes, has the lifted progress property of `i` (`LiveOracle.live_iff` at `World.exact`).
    Per instance and given `F`: not yet "the World refines ⇒ some certificate passes". -/
theorem live_iff (w : World) (F : File) (hs : w.oracle.safeOK (F.lcert w) = true)
    (i : w.I) (strong : Bool)
    (hreach : ∀ n, n < (F.lcert w).size →
      (w.oracle.graph (F.lcert w) i).Reach
        (fun n => ∃ k, k < w.oracle.inits.length ∧ n = (F.lcert w).ini k) n) :
    (∃ lv depth, (w.oracle.graph (F.lcert w) i).check w.oracle.sf strong lv depth = true) ↔
      ∀ e' : exec (LiveOracle.LSt Nat), (w.oracle.lspec (F.lcert w)).safety_stutter e' →
        (∀ k, fairness (w.oracle.sf k) (w.oracle.H k) (fun t => (e' t).s)) →
          w.oracle.LProp (F.lcert w) strong i e' :=
  LiveOracle.live_iff hs w.exact i strong hreach

end TlcCert
