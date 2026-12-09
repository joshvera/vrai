---- MODULE TLC_EWD840 ----
\* Concrete side of EWD840 => SyncTerminationDetection (tlc/dump.py). Fair_* label the steps
\* of each fairness condition of Spec; Alias prints each state's image under the mapping,
\* the INSTANCE of EWD840's TD (same substitution) applied to the abstract wrapper's state.
EXTENDS EWD840
Fair_System == Next /\ System
NextL == Fair_System \/ Next
SpecL == Init /\ [][NextL]_vars
Abs == INSTANCE TLC_SyncTD
Alias == [a |-> Abs!AbsState]
Refines == Abs!Spec
====
