---- MODULE TLC_LiveWTC ----
\* Concrete side of LiveWriteThroughCache => LiveInternalMemory (tlc/dump.py), the refinement
\* MCLiveWriteThroughCache checks as LM_Inner_LISpec. Fair_* label the steps of each fairness
\* condition of LSpec; Alias applies MCLiveWriteThroughCache's mapping (omem, octl, obuf).
EXTENDS MCLiveWriteThroughCache
Fair_RspDoRd(p) == Next /\ (Rsp(p) \/ DoRd(p))
Fair_RdMissDoWr(p) == Next /\ (RdMiss(p) \/ DoWr(p))
Fair_MemQ == Next /\ ((QCond /\ MemQWr) \/ MemQRd)
NextL == (\E p \in Proc : Fair_RspDoRd(p) \/ Fair_RdMissDoWr(p)) \/ Fair_MemQ \/ Next
SpecL == Init /\ [][NextL]_vars
Abs == INSTANCE TLC_LiveIM WITH mem <- omem, ctl <- octl, buf <- obuf
Alias == [a |-> Abs!AbsState]
Refines == Abs!LISpec
LivenessWeak == /\ \A p \in Proc : WF_vars(Rsp(p) \/ DoRd(p)) /\ WF_vars(RdMiss(p) \/ DoWr(p))
                /\ WF_vars((QCond /\ MemQWr) \/ MemQRd)
LSpecWeak == Spec /\ LivenessWeak
====
