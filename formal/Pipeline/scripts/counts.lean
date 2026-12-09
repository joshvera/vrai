import Pipeline

/-! Distinct states and generated transitions of each hand-translated model, to compare with
`spock check` on the source spec, and the same on orbit representatives. Exits non-zero on any
difference. -/

open Pipeline TypedTLA

def counts (M : Model) : Except String (Nat × Nat) := do
  let S ← search M
  let gen := S.foldl (fun n s => n + (evA (Model.env s) M.next).1.length) 0
  return (S.length, gen + (evA (fun _ => none) M.init).1.length)

def expected : List (String × Model × Nat × Nat) :=
  [("token_ring 3x3", TokenRing.model 3 3, 27, 72),
   ("token_ring 4x4", TokenRing.model 4 4, 256, 896),
   ("token_ring 5x5", TokenRing.model 5 5, 3125, 13750),
   ("paxos one_acceptor", Paxos.model Paxos.oneAcceptor, 25, 82),
   ("paxos three_acceptors", Paxos.model Paxos.threeAcceptors, 3921, 23467)]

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

def main : IO UInt32 := do
  let mut bad := 0
  for (name, M, d, g) in expected do
    match counts M with
    | .error e => IO.println s!"{name}: {e}"; bad := bad + 1
    | .ok (d', g') =>
      IO.println s!"{name}: {d'} distinct, {g'} generated (spock {d}/{g})"
      if d ≠ d' || g ≠ g' then bad := bad + 1
  for (name, S, d, g) in expectedSym do
    match symCounts S with
    | none => IO.println s!"{name}: not lowered"; bad := bad + 1
    | some (d', g') =>
      IO.println s!"{name}: {d'} representatives, {g'} generated (spock {d}/{g})"
      if d ≠ d' || g ≠ g' then bad := bad + 1
  return bad
