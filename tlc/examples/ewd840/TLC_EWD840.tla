---- MODULE TLC_EWD840 ----
\* Concrete side of EWD840 => SyncTerminationDetection (tlc/dump.py). The fairness of Spec is
\* derived (tlc/fairness.py); Alias prints each state's image under the mapping,
\* the INSTANCE of EWD840's TD (same substitution) applied to the abstract wrapper's state.
EXTENDS EWD840
Abs == INSTANCE TLC_SyncTD
Alias == [a |-> Abs!AbsState]
Refines == Abs!Spec
====
