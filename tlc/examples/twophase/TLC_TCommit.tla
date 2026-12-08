---- MODULE TLC_TCommit ----
\* Abstract side of TwoPhase => TCommit (tlc/dump.py). TCSpec has no fairness.
EXTENDS TCommit
AbsState == [rmState |-> rmState]
Alias == [a |-> AbsState]
====
