---- MODULE TLC_TwoPhase ----
\* Concrete side of TwoPhase => TCommit (tlc/dump.py): TwoPhase's TC instance, applied to the
\* abstract wrapper's state. TPSpec has no fairness.
EXTENDS TwoPhase
Abs == INSTANCE TLC_TCommit
Alias == [a |-> Abs!AbsState]
Refines == Abs!TCSpec
====
