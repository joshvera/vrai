---- MODULE TLC_TwoPhaseBug ----
\* A buggy TwoPhase for the safety negative (tlc/run.sh): the TM commits once two resource
\* managers have prepared, not all of them. It does not refine TCommit.
EXTENDS TwoPhase, FiniteSets, Naturals
TMCommitBug ==
  /\ tmState = "init"
  /\ Cardinality(tmPrepared) >= 2
  /\ tmState' = "committed"
  /\ msgs' = msgs \cup {[type |-> "Commit"]}
  /\ UNCHANGED <<rmState, tmPrepared>>
NextBug ==
  \/ TMCommitBug \/ TMAbort
  \/ \E rm \in RM :
       TMRcvPrepared(rm) \/ RMPrepare(rm) \/ RMChooseToAbort(rm)
         \/ RMRcvCommitMsg(rm) \/ RMRcvAbortMsg(rm)
SpecBug == TPInit /\ [][NextBug]_<<rmState, tmState, tmPrepared, msgs>>
Abs == INSTANCE TLC_TCommit
Alias == [a |-> Abs!AbsState]
Refines == Abs!TCSpec
====
