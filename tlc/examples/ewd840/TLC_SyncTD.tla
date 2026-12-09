---- MODULE TLC_SyncTD ----
\* Abstract side of EWD840 => SyncTerminationDetection (tlc/dump.py).
EXTENDS SyncTerminationDetection
Fair_Detect == Next /\ DetectTermination
NextL == Fair_Detect \/ Next
SpecL == Init /\ [][NextL]_vars
AbsState == [active |-> active, terminationDetected |-> terminationDetected]
Alias == [a |-> AbsState]
====
