---- MODULE TLC_Consensus ----
\* Abstract side of Voting => Consensus (tlc/dump.py). Spec has no fairness.
EXTENDS Consensus
CONSTANTS v1, v2
MCValue == {v1, v2}
AbsState == [chosen |-> chosen]
Alias == [a |-> AbsState]
====
