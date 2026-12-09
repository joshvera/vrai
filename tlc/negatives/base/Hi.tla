---- MODULE Hi ----
\* Fixture for tlc/fairness_negatives.py: the abstract side, x alone.
VARIABLE x
Init == x = 0
T(v) == x' = v
Next == \E v \in {0, 1} : T(v)
Spec == /\ Init
        /\ [][Next]_x
        /\ \A v \in {0, 1} : WF_x(/\ T(v)
                                  /\ x # v)
====
