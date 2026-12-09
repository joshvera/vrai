---- MODULE TLC_LiveIM ----
\* Abstract side of LiveWriteThroughCache => LiveInternalMemory (tlc/dump.py): LISpec, whose
\* fairness is Liveness2, WF_vars(Do(p) \/ Rsp(p)) for each p.
EXTENDS MCLiveInternalMemory
AbsState == [memInt |-> memInt, mem |-> mem, ctl |-> ctl, buf |-> buf]
Alias == [a |-> AbsState]
====
