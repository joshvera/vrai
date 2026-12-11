import Pipeline
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.TokenRing
import Pipeline.Surface.GenG.Paxos
import Pipeline.Surface.GenG.LostUpdate
import Pipeline.Surface.GenG.Fifo
import Pipeline.Surface.GenG.Tcp
import Pipeline.Surface.GenG.HourClock
import Pipeline.Surface.GenG.DiningPhilosophers
import Pipeline.Surface.GenG.Majority
import Pipeline.Surface.GenG.Voting
import Pipeline.Surface.GenG.GermanControl
import Pipeline.Surface.GenG.GermanData

/-! Distinct states and generated transitions of each hand-translated model, and of each model
the typed translator makes from a `.spock` file's source graph (`Surface/GenG`), against `spock check` on the source spec,
and the same on orbit representatives. spock's counts are not in this file: `ci/counts_spock.py`
runs the in-tree `spock check --json` and writes them to the JSON-lines file given as the
argument, keyed by the names below. Exits non-zero on any difference or missing key. -/

open Pipeline TypedTLA

/-- A translated model; a rejected one has no states, so its counts differ. -/
def elabd (graph : String) (name : String) : Model :=
  match (Surface.Tr.Frontend.ofJson graph).meaning name with
  | .ok r => r.model
  | .error _ => { init := .any [], next := .any [], invs := [] }

def expected : List (String × Model) :=
  [("token_ring 3x3", TokenRing.model 3 3),
   ("token_ring 4x4", TokenRing.model 4 4),
   ("token_ring 5x5", TokenRing.model 5 5),
   ("paxos one_acceptor", Paxos.model Paxos.oneAcceptor),
   ("paxos three_acceptors", Paxos.model Paxos.threeAcceptors),
   ("token_ring.spock six", elabd Surface.GenG.tokenRing "six"),
   ("paxos.spock one_acceptor", elabd Surface.GenG.paxos "one_acceptor"),
   ("paxos.spock three_acceptors", elabd Surface.GenG.paxos "three_acceptors"),
   ("lost_update.spock one_proc", elabd Surface.GenG.lostUpdate "one_proc")]

/-- Models with constraints: the states of the model and the generated transitions, those the
constraints exclude among them, as `spock check` counts them (`countsC`). -/
def expectedC : List (String × Model) :=
  [("fifo.spock three_messages", elabd Surface.GenG.fifo "three_messages"),
   ("tcp.spock two_peers", elabd Surface.GenG.tcp "two_peers"),
   ("hour_clock.spock hc2", elabd Surface.GenG.hourClock "hc2"),
   ("dining_philosophers.spock five", elabd Surface.GenG.diningPhilosophers "five"),
   ("majority.spock three_values", elabd Surface.GenG.majority "three_values")]

/-- Representatives and generated transitions of a model under its symmetry. -/
def symCounts (S : SymModel) : Option (Nat × Nat) := do
  let c ← IR.lowerSym S 32
  let tbls := IR.groupTables S.sym
  let reps := (IR.searchSym c tbls 1000).toList
  let gen := reps.foldl (fun n x => n + ((c.successorsS x).toOption.getD []).length) 0
  return (reps.length, gen + (c.initStatesS.toOption.getD []).length)

/-- `spock check` with `symmetry = [Acceptor, Value]`: `one_acceptor` declares it;
`three_acceptors` does not, and `ci/counts_spock.py` checks a copy of the spec with that line
added. -/
def expectedSym : List (String × SymModel) :=
  [("paxos one_acceptor, symmetry", Paxos.symModel Paxos.oneAcceptor),
   ("paxos three_acceptors, symmetry added", Paxos.symModel Paxos.threeAcceptors)]

/-- Representatives of a `.spock` refinement's model under its declared symmetry
(the last four lines of `ci/refines_expected.txt`), against spock's count of the quotient's
representatives. -/
def expectedRefineSym : List (String × Surface.E IR.SymRefine) :=
  let sym (g : String) (m : String) := (Surface.Tr.Frontend.ofJson g).symRefined m 0
  [("paxos.spock one_acceptor, symmetry", sym Surface.GenG.paxos "one_acceptor"),
   ("voting.spock three_acceptors, symmetry", sym Surface.GenG.voting "three_acceptors"),
   ("german_control.spock two_nodes, symmetry", sym Surface.GenG.germanControl "two_nodes"),
   ("german_data.spock two_nodes, symmetry", sym Surface.GenG.germanData "two_nodes")]

/-- spock's distinct states and generated transitions by key, from `ci/counts_spock.py`. -/
def readSpock (path : System.FilePath) : IO (List (String × Nat × Nat)) := do
  let lines := (← IO.FS.lines path).toList.filter (· ≠ "")
  lines.mapM fun l => do
    match Lean.Json.parse l >>= fun j => do
        return (← j.getObjValAs? String "key", ← j.getObjValAs? Nat "distinct",
          ← j.getObjValAs? Nat "generated") with
    | .ok e => pure e
    | .error e => throw (IO.userError s!"{path}: {e}")

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: counts.lean SPOCK_COUNTS.jsonl"; return 2
  let spock ← readSpock path
  let mut bad := 0
  -- Each comparison: Lean's counts (or why there are none) against spock's for the key.
  let mut rows : List (String × String × Except String (Nat × Option Nat)) := []
  for (name, M) in expected do
    rows := rows ++ [(name, "distinct", (counts M).map fun (d, g) => (d, some g))]
  for (name, M) in expectedC do
    rows := rows ++ [(name, "states of the model", (countsC M).map fun (d, g) => (d, some g))]
  for (name, S) in expectedSym do
    rows := rows ++ [(name, "representatives",
      match symCounts S with
      | none => .error "not lowered"
      | some (d, g) => .ok (d, some g))]
  for (name, r) in expectedRefineSym do
    rows := rows ++ [(name, "representatives",
      r.map fun S => (IR.refineRepCount S (frame := Surface.symFrame), none))]
  for (name, what, lean) in rows do
    match spock.lookup name, lean with
    | none, _ => IO.println s!"{name}: no spock count"; bad := bad + 1
    | _, .error e => IO.println s!"{name}: {e}"; bad := bad + 1
    | some (d, g), .ok (d', g') =>
      let gen := match g' with
        | some g' => s!", {g'} generated (spock {d}/{g})"
        | none => s!" (spock {d})"
      IO.println s!"{name}: {d'} {what}{gen}"
      if d ≠ d' || g'.any (· ≠ g) then bad := bad + 1
  if rows.length ≠ spock.length then
    IO.println s!"{spock.length} spock counts for {rows.length} comparisons"; bad := bad + 1
  return bad
