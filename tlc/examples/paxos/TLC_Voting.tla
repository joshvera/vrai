---- MODULE TLC_Voting ----
\* Abstract side of Paxos => Voting, and concrete side of Voting => Consensus (tlc/dump.py).
\* Spec has no fairness.
EXTENDS Voting
CONSTANTS a1, a2, a3, v1, v2, MaxBallot
MCAcceptor == {a1, a2, a3}
MCValue == {v1, v2}
MCQuorum == {{a1, a2}, {a1, a3}, {a2, a3}}
MCBallot == 0..MaxBallot
AbsState == [votes |-> votes, maxBal |-> maxBal]
Alias == [a |-> AbsState]
Cons == INSTANCE TLC_Consensus
ConsAlias == [a |-> Cons!AbsState]
ConsRefines == Cons!Spec
====
