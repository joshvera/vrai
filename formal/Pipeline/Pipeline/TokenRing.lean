import Pipeline.Model

/-!
# Dijkstra's token ring (EWD426) in Typed TLA

`spock/specs/token_ring.spock`, transcribed by hand: `n` nodes `0..n` (exclusive), counters
`0..m` (exclusive), state the map `c`. `init` picks every map from nodes to counters (spock's
`one_of(maps(0..N, 0..M))`, written as one `oneOf` per node). `next` is node 0's
`create_token` or some node `i ≥ 1`'s `pass_token`.

Invariants: `type_ok` (the declared types: the map's domain is the nodes and every counter
is in range) and `some_token`, that some node holds the token (node 0 when `c[0] = c[n-1]`,
node `i ≥ 1` when `c[i] ≠ c[i-1]`). `some_token` holds of every map on the nodes, whatever its
counters (`Proofs.Nonvacuity.TokenRing.someToken3_tautology`), and `init` is every typed
state, so the safety verdicts (`Proofs.tokenRing33` ...) say only that `next` keeps the
counters in range: a ring whose `next` jumps anywhere passes them too
(`Proofs.Nonvacuity.TokenRing.havoc33_safe`). The content is the liveness property
`◇□unique_token` under `WF(next)` (`Proofs.tokenRingStab33`), which that ring fails
(`havoc33_notStab`).
-/

namespace Pipeline.TokenRing

open TypedTLA

def self : Expr := .var "self"
def int (k : Int) : Expr := .intLit k
def c (i : Expr) : Expr := .mapIdx self i
def neq (a b : Expr) : Expr := .not (.eq a b)
/-- `lo..hi`, exclusive. -/
def range (lo hi : Int) : Expr := .rangeSet (int lo) (int (hi - 1))

/-- One `oneOf` per node, then the map. -/
def initFrom (n m : Nat) : Nat → Expr → Action
  | 0, acc => .ret acc
  | k + 1, acc =>
    let i := n - (k + 1)
    let x := s!"x{i}"
    .oneOf x (range 0 m) (initFrom n m k (.mapUpdate acc (int i) (.var x)))

def init (n m : Nat) : Action := initFrom n m n .mapEmpty

/-- Node 0 takes its predecessor's counter plus one. -/
def bump (n m : Nat) : Action :=
  .ret (.mapUpdate self (int 0) (.mod (.add (c (int (n - 1))) (int 1)) (int m)))

/-- Node 0 holds the token. -/
def atZero (n : Nat) : Expr := .eq (c (int 0)) (c (int (n - 1)))

def createToken (n m : Nat) : Action := .req (atZero n) (bump n m)

def passToken (n : Nat) : Action :=
  .oneOf "i" (range 1 n)
    (.req (.and (neq (.var "i") (int 0)) (neq (c (.var "i")) (c (.sub (.var "i") (int 1)))))
      (.ret (.mapUpdate self (.var "i") (c (.sub (.var "i") (int 1))))))

def next (n m : Nat) : Action := .any [createToken n m, passToken n]

def typeOk (n m : Nat) : Expr :=
  .and (.eq (.mapDom self) (range 0 n))
    (.forallIn "j" (range 0 n) (.mem (c (.var "j")) (range 0 m)))

def someToken (n : Nat) : Expr :=
  .or (atZero n)
    (.existsIn "i" (range 1 n) (neq (c (.var "i")) (c (.sub (.var "i") (int 1)))))

/-- `unique_token`: the counters before some `i` equal `c[0]`, those from `i` on are one less. -/
def uniqueToken (n m : Nat) : Expr :=
  .existsIn "i" (range 0 (n + 1))
    (.and (.forallIn "j" (.rangeSet (int 0) (.sub (.var "i") (int 1))) (.eq (c (.var "j")) (c (int 0))))
      (.forallIn "j" (.rangeSet (.var "i") (int (n - 1)))
        (.eq (c (.var "j")) (.mod (.sub (.add (c (int 0)) (int m)) (int 1)) (int m)))))

/-- `n_assumption`, `m_assumption`, `nm_assumption`. -/
def assumptions (n m : Nat) : List Expr :=
  [.le (int 1) (int n), .le (int 1) (int m), .le (int n) (.add (int m) (int 1))]

/-- `model six` sets `deadlock = false`. -/
def model (n m : Nat) : Model where
  assumes := assumptions n m
  deadlock := false
  init := init n m
  next := next n m
  invs := [typeOk n m, someToken n]

end Pipeline.TokenRing
