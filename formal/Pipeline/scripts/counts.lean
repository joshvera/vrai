import Pipeline

/-! Distinct states and generated transitions of each hand-translated model, to compare with
`spock check` on the source spec. Exits non-zero on any difference. -/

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

def main : IO UInt32 := do
  let mut bad := 0
  for (name, M, d, g) in expected do
    match counts M with
    | .error e => IO.println s!"{name}: {e}"; bad := bad + 1
    | .ok (d', g') =>
      IO.println s!"{name}: {d'} distinct, {g'} generated (spock {d}/{g})"
      if d ≠ d' || g ≠ g' then bad := bad + 1
  return bad
