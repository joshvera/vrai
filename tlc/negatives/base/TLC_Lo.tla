---- MODULE TLC_Lo ----
EXTENDS Lo
Abs == INSTANCE TLC_Hi
Alias == [a |-> Abs!AbsState]
Refines == Abs!Spec
====
