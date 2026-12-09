---- MODULE TLC_Scheduling ----
\* Concrete side of SchedulingAllocator => SimpleAllocator (tlc/dump.py), the refinement
\* AllocatorRefinement checks. Its fairness is Liveness (derived: tlc/fairness.py).
EXTENDS SchedulingAllocator
Abs == INSTANCE TLC_Simple
Alias == [a |-> Abs!AbsState]
Refines == Abs!SimpleAllocator
====
