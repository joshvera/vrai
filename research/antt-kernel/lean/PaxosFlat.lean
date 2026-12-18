/-!
Proxy benchmark: Lamport's Paxos (`tlaplus/Examples` Paxos.tla, as in vrai's `Pipeline/Paxos.lean`)
as a flat explicit-state checker over `Nat` and `List`, with structural recursion only, so that
both Lean's kernel (`decide +kernel`) and AnTT (through the Lean-to-AnTT translator) can evaluate it.

Ballots and `maxBal` are shifted by one (`0` is `-1`). Values `v` are `0 .. V-1`; `maxVal` is
`0` for None and `v+1` for Some v. Message sets are sorted, duplicate-free `List Nat`, each message
packed in radix `R`.
-/
namespace PaxosFlat

def R : Nat := 8

structure Cfg where
  acc : Nat
  vals : Nat
  quorums : List (List Nat)
  maxBallot : Nat   -- ballots 0 .. maxBallot
  /-- The 2a guard "no 2a for this ballot yet"; `false` only in the broken twin. -/
  guard2a : Bool := true

/-- State: maxBal, maxVBal, maxVal (one entry per acceptor), then p1a, p1b, p2a, p2b. -/
abbrev St := List (List Nat)

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

def setAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n+1, v => x :: setAt xs n v

def getAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n+1 => getAt xs n

def pack4 (a b c d : Nat) : Nat := ((a * R + b) * R + c) * R + d
def pack3 (a b c : Nat) : Nat := (a * R + b) * R + c
def pack2 (a b : Nat) : Nat := a * R + b

def mk (mb mvb mv p1a p1b p2a p2b : List Nat) : St := [mb, mvb, mv, p1a, p1b, p2a, p2b]
def fieldOf (s : St) (i : Nat) : List Nat := (s.drop i).headD []

def init (C : Cfg) : St :=
  mk (List.replicate C.acc 0) (List.replicate C.acc 0) (List.replicate C.acc 0) [] [] [] []

def range (n : Nat) : List Nat := List.range n

/-- Phase1a(b): send 1a for ballot b (b is shifted: 1..maxBallot+1). -/
def phase1a (s : St) (b : Nat) : St :=
  mk (fieldOf s 0) (fieldOf s 1) (fieldOf s 2) (insertSorted b (fieldOf s 3)) (fieldOf s 4) (fieldOf s 5) (fieldOf s 6)

def phase1b (s : St) (a : Nat) : List St :=
  (fieldOf s 3).filterMap fun b =>
    if b > getAt (fieldOf s 0) a then
      some (mk (setAt (fieldOf s 0) a b) (fieldOf s 1) (fieldOf s 2) (fieldOf s 3)
        (insertSorted (pack4 a b (getAt (fieldOf s 1) a) (getAt (fieldOf s 2) a)) (fieldOf s 4))
        (fieldOf s 5) (fieldOf s 6))
    else none

def unpack4 (m : Nat) : Nat × Nat × Nat × Nat :=
  (m / (R*R*R), (m / (R*R)) % R, (m / R) % R, m % R)

def p1bAt (s : St) (b : Nat) (q : List Nat) : List (Nat × Nat × Nat) :=
  (fieldOf s 4).filterMap fun m =>
    let (a, mb, vb, vv) := unpack4 m
    if mb == b && q.contains a then some (a, vb, vv) else none

def phase2aOk (s : St) (b v : Nat) (q : List Nat) : Bool :=
  let ms := p1bAt s b q
  q.all (fun a => ms.any (fun m => m.1 == a)) &&
  (ms.all (fun m => m.2.1 == 0) ||
    ms.any (fun m => m.2.2 == v + 1 && ms.all (fun mm => m.2.1 ≥ mm.2.1)))

def phase2a (C : Cfg) (s : St) (b v : Nat) : List St :=
  if C.guard2a && (fieldOf s 5).any (fun m => m / R == b) then []
  else if C.quorums.any (fun q => phase2aOk s b v q) then
    [mk (fieldOf s 0) (fieldOf s 1) (fieldOf s 2) (fieldOf s 3) (fieldOf s 4)
      (insertSorted (pack2 b v) (fieldOf s 5)) (fieldOf s 6)]
  else []

def phase2b (s : St) (a : Nat) : List St :=
  (fieldOf s 5).filterMap fun m =>
    let b := m / R; let v := m % R
    if b ≥ getAt (fieldOf s 0) a then
      some (mk (setAt (fieldOf s 0) a b) (setAt (fieldOf s 1) a b) (setAt (fieldOf s 2) a (v + 1))
        (fieldOf s 3) (fieldOf s 4) (fieldOf s 5) (insertSorted (pack3 a b v) (fieldOf s 6)))
    else none

def ballots (C : Cfg) : List Nat := (range (C.maxBallot + 1)).map (· + 1)

def next (C : Cfg) (s : St) : List St :=
  (ballots C).map (phase1a s) ++
  (range C.acc).flatMap (phase1b s) ++
  (ballots C).flatMap (fun b => (range C.vals).flatMap (fun v => phase2a C s b v)) ++
  (range C.acc).flatMap (phase2b s)

/-- Agreement on votes: two 2b messages of one ballot carry one value; and each 2b is backed by a 2a. -/
def inv (s : St) : Bool :=
  let p2b := fieldOf s 6
  p2b.all (fun m => p2b.all (fun m' => !(((m / R) % R == (m' / R) % R)) || m % R == m' % R)) &&
  p2b.all (fun m => (fieldOf s 5).contains (((m / R) % R) * R + m % R))

/-- Seen set: an unbalanced binary search tree keyed by lexicographic order on `List Nat`s. -/
inductive Tree where
  | leaf
  | node (l : Tree) (k : St) (r : Tree)

def cmpL : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | x :: xs, y :: ys => if x < y then .lt else if y < x then .gt else cmpL xs ys

def cmpS : St → St → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | x :: xs, y :: ys => match cmpL x y with
    | .eq => cmpS xs ys
    | o => o

def Tree.mem (k : St) : Tree → Bool
  | .leaf => false
  | .node l k' r => match cmpS k k' with
    | .lt => l.mem k
    | .gt => r.mem k
    | .eq => true

def Tree.insert (k : St) : Tree → Tree
  | .leaf => .node .leaf k .leaf
  | .node l k' r => match cmpS k k' with
    | .lt => .node (l.insert k) k' r
    | .gt => .node l k' (r.insert k)
    | .eq => .node l k' r

def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

/-- One level: add the unseen successors of `frontier`; `none` if a state breaks `inv`. -/
def step (C : Cfg) (seen : Tree) (frontier : List St) : Option (Tree × List St) :=
  frontier.foldl (fun acc s => match acc with
    | none => none
    | some (t, nf) =>
      if !inv s then none else
      some ((next C s).foldl (fun (t, nf) s' => if t.mem s' then (t, nf) else (t.insert s', s' :: nf)) (t, nf)))
    (some (seen, []))

/-- Breadth-first search with `fuel` levels. `some n`: all `n` states reached satisfy `inv` and
the search closed (an empty frontier); `none`: a violation, or fuel ran out. -/
def search (C : Cfg) : Nat → Tree → List St → Option Nat
  | _, t, [] => some t.size
  | 0, _, _ => none
  | fuel+1, t, fr => match step C t fr with
    | none => none
    | some (t', fr') => search C fuel t' fr'

def check (C : Cfg) (fuel : Nat := 100) : Option Nat :=
  search C fuel (Tree.leaf.insert (init C)) [init C]

def oneAcceptor : Cfg := { acc := 1, vals := 1, quorums := [[0]], maxBallot := 1 }
def c2 : Cfg := { acc := 2, vals := 1, quorums := [[0, 1]], maxBallot := 1 }
def c3 : Cfg := { acc := 2, vals := 2, quorums := [[0, 1]], maxBallot := 1 }
def c3b : Cfg := { acc := 2, vals := 2, quorums := [[0, 1]], maxBallot := 2 }
def threeAcceptors : Cfg := { acc := 3, vals := 2, quorums := [[0, 1], [0, 2], [1, 2]], maxBallot := 1 }
def threeBallots : Cfg := { threeAcceptors with maxBallot := 2 }
/-- Broken twin of `c3`: without the "one 2a per ballot" guard, two acceptors can vote for two
values in one ballot, which `inv` refutes only after a full 1a/1b/2a/2a/2b/2b round. -/
def broken : Cfg := { c3 with guard2a := false }

end PaxosFlat
