import Pipeline

/-! Distinct states and generated transitions of each hand-translated model, and of each model
`elabModel` makes from a `.spock` file's syntax tree, to compare with `spock check` on the
source spec, and the same on orbit representatives. Exits non-zero on any difference. -/

open Pipeline TypedTLA

/-- An elaborated model; a rejected one has no states, so its counts differ. -/
def elabd (file : Surface.File) (name : String) : Model :=
  match Surface.elabModel file name with
  | .ok M => M
  | .error _ => { init := .any [], next := .any [], invs := [] }

def expected : List (String × Model × Nat × Nat) :=
  [("token_ring 3x3", TokenRing.model 3 3, 27, 72),
   ("token_ring 4x4", TokenRing.model 4 4, 256, 896),
   ("token_ring 5x5", TokenRing.model 5 5, 3125, 13750),
   ("paxos one_acceptor", Paxos.model Paxos.oneAcceptor, 25, 82),
   ("paxos three_acceptors", Paxos.model Paxos.threeAcceptors, 3921, 23467),
   ("token_ring.spock six", elabd Surface.Gen.tokenRing "six", 46656, 248832),
   ("paxos.spock one_acceptor", elabd Surface.Gen.paxos "one_acceptor", 25, 82),
   ("paxos.spock three_acceptors", elabd Surface.Gen.paxos "three_acceptors", 3921, 23467),
   ("lost_update.spock one_proc", elabd Surface.Gen.lostUpdate "one_proc", 3, 3)]

/-- Models with constraints: the states of the model and the generated transitions, those the
constraints exclude among them, as `spock check` counts them (`countsC`). -/
def expectedC : List (String × Model × Nat × Nat) :=
  [("fifo.spock three_messages", elabd Surface.Gen.fifo "three_messages", 3864, 9660),
   ("tcp.spock two_peers", elabd Surface.Gen.tcp "two_peers", 1182, 6322),
   ("hour_clock.spock hc2", elabd Surface.Gen.hourClock "hc2", 12, 24),
   ("dining_philosophers.spock five", elabd Surface.Gen.diningPhilosophers "five", 58, 174),
   ("majority.spock three_values", elabd Surface.Gen.majority "three_values", 2733, 3459)]

/-- Representatives and generated transitions of a model under its symmetry. -/
def symCounts (S : SymModel) : Option (Nat × Nat) := do
  let c ← IR.lowerSym S 32
  let tbls := IR.groupTables S.sym
  let reps := (IR.searchSym c tbls 1000).toList
  let gen := reps.foldl (fun n x => n + ((c.successorsS x).toOption.getD []).length) 0
  return (reps.length, gen + (c.initStatesS.toOption.getD []).length)

/-- `spock check` with `symmetry = [Acceptor, Value]`: `one_acceptor` declares it;
`three_acceptors` does not, and its counts are those of the spec with that line added. -/
def expectedSym : List (String × SymModel × Nat × Nat) :=
  [("paxos one_acceptor, symmetry", Paxos.symModel Paxos.oneAcceptor, 25, 82),
   ("paxos three_acceptors, symmetry added", Paxos.symModel Paxos.threeAcceptors, 443, 2682)]

/-- Representatives of a `.spock` refinement's model under its declared symmetry
(the last four lines of `ci/refines_expected.txt`), with spock's count of the quotient's representatives. -/
def expectedRefineSym : List (String × Surface.E IR.SymRefine × Nat) :=
  let german := [("german_control", Surface.Gen.germanControl),
    ("german_cmp_with_mutex", Surface.Gen.germanCmpWithMutex)]
  [("paxos.spock one_acceptor", Surface.elabRefineSym Surface.Gen.paxos
      [("voting", Surface.Gen.voting)] "one_acceptor", 25),
   ("voting.spock three_acceptors", Surface.elabRefineSym Surface.Gen.voting
      [("consensus", Surface.Gen.consensus)] "three_acceptors", 77),
   ("german_control.spock two_nodes",
      Surface.elabRefineSym Surface.Gen.germanControl german "two_nodes", 735),
   ("german_data.spock two_nodes",
      Surface.elabRefineSym Surface.Gen.germanData german "two_nodes", 852)]

def main : IO UInt32 := do
  let mut bad := 0
  for (name, M, d, g) in expected do
    match counts M with
    | .error e => IO.println s!"{name}: {e}"; bad := bad + 1
    | .ok (d', g') =>
      IO.println s!"{name}: {d'} distinct, {g'} generated (spock {d}/{g})"
      if d ≠ d' || g ≠ g' then bad := bad + 1
  for (name, M, d, g) in expectedC do
    match countsC M with
    | .error e => IO.println s!"{name}: {e}"; bad := bad + 1
    | .ok (d', g') =>
      IO.println s!"{name}: {d'} states of the model, {g'} generated (spock {d}/{g})"
      if d ≠ d' || g ≠ g' then bad := bad + 1
  for (name, S, d, g) in expectedSym do
    match symCounts S with
    | none => IO.println s!"{name}: not lowered"; bad := bad + 1
    | some (d', g') =>
      IO.println s!"{name}: {d'} representatives, {g'} generated (spock {d}/{g})"
      if d ≠ d' || g ≠ g' then bad := bad + 1
  for (name, r, d) in expectedRefineSym do
    match r with
    | .error e => IO.println s!"{name}: {e}"; bad := bad + 1
    | .ok S =>
      let d' := IR.refineRepCount S (frame := Surface.symFrame)
      IO.println s!"{name}: {d'} representatives (spock {d})"
      if d ≠ d' then bad := bad + 1
  return bad
