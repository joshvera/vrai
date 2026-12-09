---- MODULE TLC_LiveWTC ----
\* Concrete side of LiveWriteThroughCache => LiveInternalMemory (tlc/dump.py), the refinement
\* MCLiveWriteThroughCache checks as LM_Inner_LISpec. The fairness conditions of LSpec are
\* derived (tlc/fairness.py); Alias applies MCLiveWriteThroughCache's mapping (omem, octl, obuf).
EXTENDS MCLiveWriteThroughCache
Abs == INSTANCE TLC_LiveIM WITH mem <- omem, ctl <- octl, buf <- obuf
Alias == [a |-> Abs!AbsState]
Refines == Abs!LISpec
LivenessWeak == /\ \A p \in Proc : WF_vars(Rsp(p) \/ DoRd(p)) /\ WF_vars(RdMiss(p) \/ DoWr(p))
                /\ WF_vars((QCond /\ MemQWr) \/ MemQRd)
LSpecWeak == Spec /\ LivenessWeak
====
