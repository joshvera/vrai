---- MODULE TLC_Barriers ----
\* Concrete side of Barriers => Barrier (tlc/dump.py): Barriers's B instance, applied to the
\* abstract wrapper's state. Spec has no fairness.
EXTENDS Barriers
Abs == INSTANCE TLC_Barrier WITH pc <- [p \in ProcSet |-> pc_translation(p)]
Alias == [a |-> Abs!AbsState]
Refines == Abs!Spec
====
