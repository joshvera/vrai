---- MODULE TLC_Simple ----
\* Abstract side of SchedulingAllocator => SimpleAllocator (tlc/dump.py): WF of Return,
\* SF of Allocate, per client.
EXTENDS SimpleAllocator
Fair_Return(c) == Next /\ Return(c, alloc[c])
Fair_Allocate(c) == Next /\ (\E S \in SUBSET Resources : Allocate(c, S))
NextL == (\E c \in Clients : Fair_Return(c) \/ Fair_Allocate(c)) \/ Next
SpecL == Init /\ [][NextL]_vars
AbsState == [unsat |-> unsat, alloc |-> alloc]
Alias == [a |-> AbsState]
====
