---- MODULE TLC_Scheduling ----
\* Concrete side of SchedulingAllocator => SimpleAllocator (tlc/dump.py), the refinement
\* AllocatorRefinement checks. Fair_* label the steps of each condition of Liveness.
EXTENDS SchedulingAllocator
Fair_Return(c) == Next /\ (unsat[c] = {} /\ Return(c, alloc[c]))
Fair_Allocate(c) == Next /\ (\E S \in SUBSET Resources : Allocate(c, S))
Fair_Schedule == Next /\ Schedule
NextL == (\E c \in Clients : Fair_Return(c) \/ Fair_Allocate(c)) \/ Fair_Schedule \/ Next
SpecL == Init /\ [][NextL]_vars
Abs == INSTANCE TLC_Simple
Alias == [a |-> Abs!AbsState]
Refines == Abs!SimpleAllocator
====
