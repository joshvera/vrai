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
`Spock.lean`. Everything after the dump (segments, `Q` bits, rankings) is checked. Std only,
Lean 4.36.
-/
import Cert.NodeCert
import Cert.LiveComplete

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

/-- The whole check. No totality side condition: every function of the oracle is total. -/
def certify (w : World) (F : File) : Bool := w.oracle.check (F.lcert w)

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
  w.oracle.refines (F.lcert w) h e he hfair

/-- The dump's tests are exact (`LiveOracle.Exact`): every enumerated initial state and step
    is one, and helper steps and enabledness are decided, not approximated. The Spock instance
    gets this only as far as the `partial` evaluator renders the IR. -/
theorem World.exact (w : World) : w.oracle.Exact where
  inits_sound := fun _ h => h
  succ_sound := fun _ _ h => h
  HB_sound := fun _ _ _ h => h
  HenB_complete := fun _ _ ⟨b, hb⟩ => (w.c.enabledB_iff _ _).2 ⟨b, hb⟩

/-- **Completeness of the ranking rule on a dump.** Given a certificate whose safety part
    passes and whose nodes are all reachable, a ranking for abstract fairness instance `i`
    passes the graph check exactly when every fair concrete behavior, lifted to certificate
    nodes, has the lifted progress property of `i` (`LiveOracle.live_iff` at `World.exact`).
    So a TLC refinement whose liveness holds on the dumped graphs always gets a certificate:
    `emit.py` failing to rank is a property of the graphs, not of the rule. -/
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
