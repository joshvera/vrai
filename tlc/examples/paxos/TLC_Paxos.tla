---- MODULE TLC_Paxos ----
\* Concrete side of Paxos => Voting (tlc/dump.py): Paxos's V instance (votes, maxBal, and the
\* constants of the same names), applied to the abstract wrapper's state. Spec has no
\* fairness. Without MCPaxos's symmetry: the graph is the spec's.
EXTENDS Paxos
CONSTANTS a1, a2, a3, v1, v2, MaxBallot
MCAcceptor == {a1, a2, a3}
MCValue == {v1, v2}
MCQuorum == {{a1, a2}, {a1, a3}, {a2, a3}}
MCBallot == 0..MaxBallot
Abs == INSTANCE TLC_Voting
Alias == [a |-> Abs!AbsState]
Refines == Abs!Spec
====
