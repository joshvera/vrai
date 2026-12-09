---- MODULE TLC_Simple ----
\* Abstract side of SchedulingAllocator => SimpleAllocator (tlc/dump.py): WF of Return,
\* SF of Allocate, per client.
EXTENDS SimpleAllocator
AbsState == [unsat |-> unsat, alloc |-> alloc]
Alias == [a |-> AbsState]
====
