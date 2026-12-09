---- MODULE TLC_Lock ----
\* Abstract side of Peterson => Lock (tlc/dump.py). Spec has no fairness.
EXTENDS Lock
AbsState == [pc |-> pc, lock |-> lock]
Alias == [a |-> AbsState]
====
