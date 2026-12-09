---- MODULE TLC_Barrier ----
\* Abstract side of Barriers => Barrier (tlc/dump.py). Spec has no fairness.
EXTENDS Barrier
AbsState == [pc |-> pc]
Alias == [a |-> AbsState]
====
