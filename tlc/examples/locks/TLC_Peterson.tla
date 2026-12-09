---- MODULE TLC_Peterson ----
\* Concrete side of Peterson => Lock (tlc/dump.py): Peterson's L instance, applied to the
\* abstract wrapper's state. Spec has no fairness.
EXTENDS Peterson
Abs == INSTANCE TLC_Lock
     WITH pc <- [p \in ProcSet |-> pc_translation(pc[p])],
     lock <- lock_translation
Alias == [a |-> Abs!AbsState]
Refines == Abs!Spec
====
