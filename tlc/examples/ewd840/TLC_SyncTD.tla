---- MODULE TLC_SyncTD ----
\* Abstract side of EWD840 => SyncTerminationDetection (tlc/dump.py).
EXTENDS SyncTerminationDetection
AbsState == [active |-> active, terminationDetected |-> terminationDetected]
Alias == [a |-> AbsState]
====
