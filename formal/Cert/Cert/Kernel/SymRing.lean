import Cert.SpockSymFair
/-!
# The fast mode on two models with a symmetry, checked by the kernel

`SymRing.ring`: two interchangeable processes pass a token, and each gets it infinitely often
(`WF(get p)` for both `p`). The quotient has one node, the holder `a`, and one edge to itself
through the exchange of `a` and `b`. `certifyQS` passes on it (`ring_check`, by
`decide +kernel`), so the fair refinement holds (`ring_refines`): `certifyQS_sound` is not
vacuous.

`SymRing.nl`: the holder never changes and a second field flips; the spec asks that each
process acquires the token (`WF(acq p)`), which every behavior violates for the process that
is not the holder. Every side check of `certifyQS` passes on the certificate `nlFile` and the
naive quotient rule, which reads instance `i` at the target of an edge as instance `i`,
accepts it (`nl_naive_accepts`). The annotated rule, which reads it as `π • i`, rejects it
(`nl_rejects`), and so does the full check of the unfolding (`nl_ucheck_rejects`). The Spock
form of `nlQ` (`Cert/Sym.lean`).
-/
open SpockIR SpockCert LeslieSim
namespace SymRing

def E (k : ExprKind) : Expr := .mk k 0

/-- `local 1 != local 0`. -/
def other : Expr := E (.binary .ne (E (.local_ 1)) (E (.local_ 0)))

/-- `WF(get(p))` for every process `p`. -/
def ringFair : Fairness := ⟨2, [E (.local_ 0)], [(0, .type 1)], 1, false, none⟩

/-- The state is the holder, a process. `next` passes the token to the other process;
    `get(p)` is the step that gives it to `p`. The model refines itself, fairness included. -/
def ring : Program where
  tys := #[.bool, .defn 0]
  types := #[⟨"Proc", .atoms ["a", "b"]⟩]
  consts := #[]
  fns := #[⟨"map", 1, [⟨"self", 1⟩], 1, E (.local_ 0), false⟩]
  actions := #[
    ⟨"init", 0, [⟨"p", 1⟩], .oneOf 0 (.type 1) (.yield (E (.local_ 0)))⟩,
    ⟨"next", 1, [⟨"self", 1⟩, ⟨"q", 1⟩], .oneOf 1 (.type 1) (.ite other (.yield (E (.local_ 1))) .stop)⟩,
    ⟨"get", 2, [⟨"self", 1⟩, ⟨"p", 1⟩], .ite other (.yield (E (.local_ 1))) .stop⟩]
  state := 0
  model := Model.mk "ring" 0 1 [] none [] [] [] [] [] [] .null .null [0] none false none
    [ringFair] [⟨0, 0, 1, [ringFair]⟩]

def a : Val := .atom 0 0
def b : Val := .atom 0 1

/-- The exchange of `a` and `b`: the group is the identity and this. -/
def swap : SpockCert.Renaming := [(0, [1, 0])]

/-- One node, the holder `a`; its one step, to `b`, is the node through the exchange. The
    second initial state is the node exchanged. Instance `1`, `get(b)`, is enabled at the
    node, and its edge is a `get(b)` step. -/
def ringFile : QFile where
  st := #[a]
  rep := #[a]
  ini := #[0, 0]
  tgt := #[#[0]]
  seg := #[#[[a, b]]]
  wit := #[#[#[0, 0]]]
  q := #[#[false], #[true]]
  levels := #[#[[]], #[[(0, some 1)]]]
  depth := 1
  grp := #[swap]
  ig := #[0, 1]
  pi := #[#[1]]

theorem ring_check : certifyQSIR ring 0 ringFile = true := by decide +kernel

/-- The fair refinement of the ring, from its one orbit representative. -/
theorem ring_refines : type_of% (certifyQSIR_sound ring_check) := certifyQSIR_sound ring_check

/-! ### The naive rule accepts a wrong certificate; the fast mode rejects it -/

/-- `WF(acq(p))` for every process `p`, and `WF(next)`. -/
def nlSpecFair : Fairness := ⟨2, [E (.local_ 0)], [(0, .type 1)], 1, false, none⟩
def nlFair : Fairness := ⟨1, [], [], 0, false, none⟩

/-- The state is `(holder, x)`, two processes. `next` sets `x` to the other process and
    keeps the holder; `acq(p)` gives the token to `p`, and is never a step of the model. -/
def nl : Program where
  tys := #[.bool, .defn 0, .tuple [1, 1]]
  types := #[⟨"Proc", .atoms ["a", "b"]⟩]
  consts := #[]
  fns := #[⟨"map", 1, [⟨"self", 2⟩], 2, E (.local_ 0), false⟩]
  actions := #[
    ⟨"init", 0, [⟨"p", 1⟩],
      .oneOf 0 (.type 1) (.yield (E (.tuple [E (.local_ 0), E (.local_ 0)])))⟩,
    ⟨"next", 1, [⟨"self", 2⟩, ⟨"q", 1⟩], .oneOf 1 (.type 1)
      (.ite (E (.binary .ne (E (.local_ 1)) (E (.component (E (.local_ 0)) 1))))
        (.yield (E (.tuple [E (.component (E (.local_ 0)) 0), E (.local_ 1)]))) .stop)⟩,
    ⟨"acq", 2, [⟨"self", 2⟩, ⟨"p", 1⟩],
      .ite (E (.binary .ne (E (.local_ 1)) (E (.component (E (.local_ 0)) 0))))
        (.yield (E (.tuple [E (.local_ 1), E (.component (E (.local_ 0)) 1)]))) .stop⟩]
  state := 0
  model := Model.mk "nl" 0 1 [] none [] [] [] [] [] [] .null .null [0] none false none
    [nlFair] [⟨0, 0, 1, [nlSpecFair]⟩]

def st (h x : Val) : Val := .tuple [h, x]

/-- Representatives `(a, a)` and `(b, a)`; both edges through the exchange. `Q` of `acq(a)`
    holds at the second node only, `Q` of `acq(b)` at the first only, so along an edge the
    naive rule never sees `Q` at both ends. -/
def nlFile : QFile where
  st := #[st a a, st b a]
  rep := #[st a a, st b a]
  ini := #[0, 0]
  tgt := #[#[1], #[0]]
  seg := #[#[[st a a, st a b]], #[[st b a, st b b]]]
  wit := #[#[#[0, 0]], #[#[0, 0]]]
  q := #[#[false, true], #[true, false]]
  levels := #[#[[(0, some 0)], [(0, some 0)]], #[[(0, some 0)], [(0, some 0)]]]
  depth := 1
  grp := #[swap]
  ig := #[0, 1]
  pi := #[#[1], #[1]]

/-- A Boolean of the World of `nl`. -/
def onNl (p : World → Bool) : Bool :=
  match World.ofIRQ nl 0 with
  | .ok w => p w
  | .error _ => false

/-- Every check of `certifyQS` beside the quotient rule passes on `nlFile`: the group, the
    fairness instances, and the evaluator under a symmetry on the certificate. -/
theorem nl_side_checks : onNl (fun w => !w.refused && nlFile.grpOK w.c &&
    nlFile.instsOK w.spec && nlFile.instsOK w.helpers && w.totalS nlFile) = true := by
  decide +kernel

/-- The naive rule (`Ren.ncheck`: instance `i` against instance `i`) accepts `nlFile`. -/
theorem nl_naive_accepts : onNl (fun w => (nlFile.renS w).ncheck (nlFile.qcert w)) = true := by
  decide +kernel

/-- The fast mode rejects it: with the side checks passing, by the annotated rule alone. -/
theorem nl_rejects : certifyQSIR nl 0 nlFile = false := by decide +kernel

/-- `nl` whose model also claims `WF(acq(p))`, which no behavior of the model satisfies (`acq` is
    never a step): every fair behavior refines anything, so a pass would say nothing. -/
def nlV : Program := { nl with
  model := Model.mk "nlV" 0 1 [] none [] [] [] [] [] [] .null .null [0] none false none
    [nlFair, nlSpecFair] [⟨0, 0, 1, [nlSpecFair]⟩] }

/-- Ranks that read the vacuous helper. -/
def nlVFile : QFile := { nlFile with
  levels := #[#[[], [(0, some 1)]], #[[(0, some 2)], []]] }

/-- Every other check passes on the vacuous model (review of PR 30) ... -/
theorem nlV_other_checks : (match World.ofIRQ nlV 0 with
    | .ok w => !w.refused && nlVFile.grpOK w.c && nlVFile.instsOK w.spec &&
        nlVFile.instsOK w.helpers && w.totalS nlVFile &&
        (nlVFile.renS w).qcheck (nlVFile.qcert w)
    | .error _ => false) = true := by decide +kernel

/-- ... and the machine-closure test rejects it. -/
theorem nlV_vacuous_rejects : certifyQSIR nlV 0 nlVFile = false := by decide +kernel

theorem nl_qcheck_rejects :
    onNl (fun w => (nlFile.renS w).qcheck (nlFile.qcert w)) = false := by decide +kernel

/-- And so does the full check of the orbit unfolding. -/
theorem nl_ucheck_rejects :
    onNl (fun w => (nlFile.renS w).ucheck (nlFile.qcert w)) = false := by decide +kernel

/-! ### Wrong certificates of the ring -/

/-- The edge through the identity: the successor `b` is not the node. -/
theorem ring_wrong_pi : certifyQSIR ring 0 { ringFile with pi := #[#[0]] } = false := by
  decide +kernel

/-- No ranking for `get(b)`, and its edge not marked as its step. -/
theorem ring_no_rank : certifyQSIR ring 0
    { ringFile with levels := #[#[[]], #[[]]] } = false := by decide +kernel

/-- A renaming the model's symmetry does not allow (of a type that is not permuted) fails
    `grpOK`, though no edge uses it. -/
theorem ring_bad_group : certifyQSIR ring 0
    { ringFile with grp := #[swap, [(1, [1, 0])]] } = false := by decide +kernel

end SymRing
