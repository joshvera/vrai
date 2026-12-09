import Pipeline

/-! Distinct states and generated transitions of each hand-translated model, and of each model
`elabModel` makes from a `.spock` file's syntax tree, to compare with `spock check` on the
source spec. Exits non-zero on any difference. -/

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

def main : IO UInt32 := do
  let mut bad := 0
  for (name, M, d, g) in expected do
    match counts M with
    | .error e => IO.println s!"{name}: {e}"; bad := bad + 1
    | .ok (d', g') =>
      IO.println s!"{name}: {d'} distinct, {g'} generated (spock {d}/{g})"
      if d ≠ d' || g ≠ g' then bad := bad + 1
  return bad
