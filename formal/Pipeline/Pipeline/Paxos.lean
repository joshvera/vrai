import Pipeline.SymModel

/-!
# Paxos (Lamport, `tlaplus/Examples` Paxos.tla) in Typed TLA

`spock/specs/paxos.spock`, transcribed by hand. Typed TLA has no records, functions, or map
comprehensions, so:

* the state struct and the message records are right-nested pairs (`tup`, `fld`, `upd`);
* `Option<Value>` is a sum: `None` is `inl false`, `Some v` is `inr v`;
* `Acceptor` and `Value` are atoms of blocks 0 and 1, enumerated as literal sets; `QUORUMS` is
  a literal. With `Config.named` the three are the constants `Acceptor`, `Value` and `Quorums`
  instead (`symModel`), as a symmetry requires: it permutes the atoms, so no expression may
  name one;
* the spec's functions are inlined, each binding its parameters with `letIn` under names of
  its own (`vf.a`, ...), so arguments cannot be captured;
* map comprehensions over `Acceptor` unroll into `mapUpdate` chains (`mapOf` when named).

`symModel` carries the spec's `symmetry = [Acceptor, Value]`. Not transcribed: the refinement of
Voting.
-/

namespace Pipeline.Paxos

open TypedTLA

structure Config where
  acceptors : Nat
  values : Nat
  quorums : List (List Nat)
  maxBallot : Int
  /-- The type domains and `QUORUMS` are constants, not literals. -/
  named : Bool := false

def int (k : Int) : Expr := .intLit k
def v (x : String) : Expr := .var x
def self : Expr := v "self"
def neq (a b : Expr) : Expr := .not (.eq a b)
def ge (a b : Expr) : Expr := .le b a
def gt (a b : Expr) : Expr := .lt b a
def setOf : List Expr → Expr
  | [] => .setEmpty
  | e :: es => .setInsert e (setOf es)
def ands : List Expr → Expr
  | [] => .boolLit true
  | [e] => e
  | e :: es => .and e (ands es)

/-- A right-nested tuple. -/
def tup : List Expr → Expr
  | [] => .boolLit true
  | [e] => e
  | e :: es => .pair e (tup es)

/-- Field `i` of an `n`-tuple. -/
def fld : Nat → Nat → Expr → Expr
  | 0, 1, e => e
  | 0, _, e => .fst e
  | i + 1, n + 1, e => fld i n (.snd e)
  | _, 0, e => e

/-- The `n`-tuple `e` with field `i` replaced. -/
def upd (n i : Nat) (e new : Expr) : Expr :=
  tup ((List.range n).map fun j => if j = i then new else fld j n e)

def none_ : Expr := .inl (.boolLit false)
def some_ (e : Expr) : Expr := .inr e

-- State: max_bal, max_vbal, max_val, phase1a, phase1b, phase2a, phase2b.
def nS : Nat := 7
def maxBal (s : Expr) : Expr := fld 0 nS s
def maxVBal (s : Expr) : Expr := fld 1 nS s
def maxVal (s : Expr) : Expr := fld 2 nS s
def p1a (s : Expr) : Expr := fld 3 nS s
def p1b (s : Expr) : Expr := fld 4 nS s
def p2a (s : Expr) : Expr := fld 5 nS s
def p2b (s : Expr) : Expr := fld 6 nS s
def updS (fields : List (Nat × Expr)) (s : Expr) : Expr :=
  tup ((List.range nS).map fun j => match fields.lookup j with
    | some e => e
    | none => fld j nS s)

-- Phase1b { acc, bal, mbal, mval }, Phase2a { bal, val }, Phase2b { acc, bal, val }.
def m1b (acc bal mbal mval : Expr) : Expr := tup [acc, bal, mbal, mval]
def m1bAcc (m : Expr) : Expr := fld 0 4 m
def m1bBal (m : Expr) : Expr := fld 1 4 m
def m1bMBal (m : Expr) : Expr := fld 2 4 m
def m1bMVal (m : Expr) : Expr := fld 3 4 m
def m2a (bal val : Expr) : Expr := tup [bal, val]
def m2aBal (m : Expr) : Expr := fld 0 2 m
def m2aVal (m : Expr) : Expr := fld 1 2 m
def m2b (acc bal val : Expr) : Expr := tup [acc, bal, val]
def m2bAcc (m : Expr) : Expr := fld 0 3 m

variable (C : Config)

/-- The type domains and `QUORUMS`, as literals. Acceptors are block 0, values block 1. -/
def acceptorLit : Expr := setOf ((List.range C.acceptors).map fun a => .atomLit (atomOf 0 a))
def valueLit : Expr := setOf ((List.range C.values).map fun a => .atomLit (atomOf 1 a))
def quorumLit : Expr :=
  setOf (C.quorums.map fun q => setOf (q.map fun a => .atomLit (atomOf 0 a)))

def acceptorSet : Expr := if C.named then v "Acceptor" else acceptorLit C
def valueSet : Expr := if C.named then v "Value" else valueLit C
def quorumSet : Expr := if C.named then v "Quorums" else quorumLit C
def ballots : Expr := .rangeSet (int 0) (int C.maxBallot)

/-- `{ a -> e for a: Acceptor }`: unrolled, or `mapOf` over the constant. -/
def mapAll (e : Expr) : Expr :=
  if C.named then .mapOf "ma.a" (acceptorSet C) e
  else (List.range C.acceptors).foldl (fun m a => .mapUpdate m (.atomLit (atomOf 0 a)) e) .mapEmpty

def init : Action :=
  .ret (tup [mapAll C (int (-1)), mapAll C (int (-1)), mapAll C none_,
             .setEmpty, .setEmpty, .setEmpty, .setEmpty])

def phase1a (b : Expr) : Action :=
  .ret (updS [(3, .setUnion (p1a self) (setOf [b]))] self)

def phase1b (a : Expr) : Action :=
  .oneOf "p1b.b" (p1a self)
    (.req (gt (v "p1b.b") (.mapIdx (maxBal self) a))
      (.letAct "p1b.promise"
        (m1b a (v "p1b.b") (.mapIdx (maxVBal self) a) (.mapIdx (maxVal self) a))
        (.ret (updS [(0, .mapUpdate (maxBal self) a (v "p1b.b")),
                     (4, .setUnion (p1b self) (setOf [v "p1b.promise"]))] self))))

def phase2a (b val : Expr) : Action :=
  .req (.not (.existsIn "p2a.m" (p2a self) (.eq (m2aBal (v "p2a.m")) b)))
    (.oneOf "p2a.q" (quorumSet C)
      (.letAct "p2a.q1b"
        (.comp "p2a.m" (p1b self)
          (.and (.mem (m1bAcc (v "p2a.m")) (v "p2a.q")) (.eq (m1bBal (v "p2a.m")) b))
          (v "p2a.m"))
        (.letAct "p2a.q1bv"
          (.comp "p2a.m" (v "p2a.q1b") (ge (m1bMBal (v "p2a.m")) (int 0)) (v "p2a.m"))
          (.req (.forallIn "p2a.a" (v "p2a.q")
                  (.existsIn "p2a.m" (v "p2a.q1b") (.eq (m1bAcc (v "p2a.m")) (v "p2a.a"))))
            (.req (.or (.eq (v "p2a.q1bv") .setEmpty)
                    (.existsIn "p2a.m" (v "p2a.q1bv")
                      (.and (.eq (m1bMVal (v "p2a.m")) (some_ val))
                        (.forallIn "p2a.mm" (v "p2a.q1bv")
                          (ge (m1bMBal (v "p2a.m")) (m1bMBal (v "p2a.mm")))))))
              (.ret (updS [(5, .setUnion (p2a self) (setOf [m2a b val]))] self)))))))

def phase2b (a : Expr) : Action :=
  .oneOf "p2b.m" (p2a self)
    (.req (ge (m2aBal (v "p2b.m")) (.mapIdx (maxBal self) a))
      (.ret (updS [(0, .mapUpdate (maxBal self) a (m2aBal (v "p2b.m"))),
                   (1, .mapUpdate (maxVBal self) a (m2aBal (v "p2b.m"))),
                   (2, .mapUpdate (maxVal self) a (some_ (m2aVal (v "p2b.m")))),
                   (6, .setUnion (p2b self)
                        (setOf [m2b a (m2aBal (v "p2b.m")) (m2aVal (v "p2b.m"))]))] self)))

def next : Action :=
  .any [
    .oneOf "n.b" (ballots C)
      (.any [phase1a (v "n.b"), .oneOf "n.v" (valueSet C) (phase2a C (v "n.b") (v "n.v"))]),
    .oneOf "n.a" (acceptorSet C) (.any [phase1b (v "n.a"), phase2b (v "n.a")])]

-- The spec's functions, inlined; each binds its parameters under names of its own.
def votedFor (a b val : Expr) : Expr :=
  .mem (m2b a b val) (p2b self)

def didNotVoteAt (a b : Expr) : Expr :=
  .letIn "dnv.a" a (.letIn "dnv.b" b
    (.forallIn "dnv.v" (valueSet C) (.not (votedFor (v "dnv.a") (v "dnv.b") (v "dnv.v")))))

def cannotVoteAt (a b : Expr) : Expr :=
  .letIn "cva.a" a (.letIn "cva.b" b
    (.and (gt (.mapIdx (maxBal self) (v "cva.a")) (v "cva.b"))
      (didNotVoteAt C (v "cva.a") (v "cva.b"))))

def noneOtherChoosableAt (b val : Expr) : Expr :=
  .letIn "noc.b" b (.letIn "noc.v" val
    (.existsIn "noc.q" (quorumSet C)
      (.forallIn "noc.a" (v "noc.q")
        (.or (votedFor (v "noc.a") (v "noc.b") (v "noc.v"))
          (cannotVoteAt C (v "noc.a") (v "noc.b"))))))

/-- `all c in 0..b`: `0..b` is exclusive. -/
def safeAt (b val : Expr) : Expr :=
  .letIn "sa.b" b (.letIn "sa.v" val
    (.forallIn "sa.c" (.rangeSet (int 0) (.sub (v "sa.b") (int 1)))
      (noneOtherChoosableAt C (v "sa.c") (v "sa.v"))))

def showsSafeAt (q b val : Expr) : Expr :=
  .letIn "ssa.q" q (.letIn "ssa.b" b (.letIn "ssa.v" val
    (.and (.forallIn "ssa.a" (v "ssa.q") (ge (.mapIdx (maxBal self) (v "ssa.a")) (v "ssa.b")))
      (.existsIn "ssa.c" (.rangeSet (int (-1)) (.sub (v "ssa.b") (int 1)))
        (.and (.imp (neq (v "ssa.c") (int (-1)))
                (.existsIn "ssa.a" (v "ssa.q") (votedFor (v "ssa.a") (v "ssa.c") (v "ssa.v"))))
          (.forallIn "ssa.d" (.rangeSet (.add (v "ssa.c") (int 1)) (.sub (v "ssa.b") (int 1)))
            (.forallIn "ssa.a" (v "ssa.q") (didNotVoteAt C (v "ssa.a") (v "ssa.d")))))))))

def inv1 : Expr :=
  .forallIn "a" (acceptorSet C) (ge (.mapIdx (maxBal self) (v "a")) (.mapIdx (maxVBal self) (v "a")))

def inv2 : Expr :=
  .forallIn "a" (acceptorSet C)
    (.matchSum (.mapIdx (maxVal self) (v "a"))
      "_" (.eq (.mapIdx (maxVBal self) (v "a")) (int (-1)))
      "val" (.and (neq (.mapIdx (maxVBal self) (v "a")) (int (-1)))
        (votedFor (v "a") (.mapIdx (maxVBal self) (v "a")) (v "val"))))

def inv3 : Expr :=
  .and
    (.forallIn "m" (p1b self)
      (.and (ge (.mapIdx (maxBal self) (m1bAcc (v "m"))) (m1bBal (v "m")))
        (.imp (ge (m1bMBal (v "m")) (int 0))
          (.matchSum (m1bMVal (v "m"))
            "_" (.boolLit false)
            "val" (votedFor (m1bAcc (v "m")) (m1bMBal (v "m")) (v "val"))))))
    (.forallIn "m" (p2a self)
      (.and (.existsIn "q" (quorumSet C) (showsSafeAt C (v "q") (m2aBal (v "m")) (m2aVal (v "m"))))
        (.forallIn "mm" (p2a self)
          (.imp (.eq (m2aBal (v "mm")) (m2aBal (v "m"))) (.eq (m2aVal (v "mm")) (m2aVal (v "m")))))))

def inv5 : Expr :=
  .forallIn "m" (p2b self)
    (.and (ge (.mapIdx (maxVBal self) (m2bAcc (v "m"))) (fld 1 3 (v "m")))
      (.mem (m2a (fld 1 3 (v "m")) (fld 2 3 (v "m"))) (p2a self)))

def inv4 : Expr :=
  .and
    (.forallIn "a" (acceptorSet C) (.forallIn "b" (ballots C) (.forallIn "val" (valueSet C)
      (.imp (votedFor (v "a") (v "b") (v "val")) (safeAt C (v "b") (v "val"))))))
    (.forallIn "a1" (acceptorSet C) (.forallIn "a2" (acceptorSet C) (.forallIn "b" (ballots C)
      (.forallIn "v1" (valueSet C) (.forallIn "v2" (valueSet C)
        (.imp (.and (votedFor (v "a1") (v "b") (v "v1")) (votedFor (v "a2") (v "b") (v "v2")))
          (.eq (v "v1") (v "v2"))))))))

/-- `quorum_assumption`: every two quorums share an acceptor. -/
def quorumAssumption : Expr :=
  .forallIn "q1" (quorumSet C) (.forallIn "q2" (quorumSet C)
    (.not (.eq (.setInter (v "q1") (v "q2")) .setEmpty)))

/-- Deadlock is checked (spock's default; `paxos.spock` does not turn it off). -/
def model : Model where
  assumes := [quorumAssumption C]
  init := init C
  next := next C
  invs := [inv1 C, inv2 C, inv3 C, inv4 C, inv5]

/-- spock's `one_acceptor`. -/
def oneAcceptor : Config := { acceptors := 1, values := 1, quorums := [[0]], maxBallot := 1 }
/-- spock's `three_acceptors` (PaxosHowToWinATuringAward's MCPaxosTiny). -/
def threeAcceptors : Config :=
  { acceptors := 3, values := 2, quorums := [[0, 1], [0, 2], [1, 2]], maxBallot := 1 }
/-- spock's `three_ballots` (MCPaxosSmall). -/
def threeBallots : Config := { threeAcceptors with maxBallot := 2 }

/-- **The model under its symmetry** (`symmetry = [Acceptor, Value]`): the domains and the
quorums are constants, and both atom blocks are permuted. -/
def symModel (C : Config) : SymModel where
  model := model { C with named := true }
  consts := [("Acceptor", acceptorLit C), ("Value", valueLit C), ("Quorums", quorumLit C)]
  sym := [(0, C.acceptors), (1, C.values)]

end Pipeline.Paxos
