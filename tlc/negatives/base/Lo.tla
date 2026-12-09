---- MODULE Lo ----
\* Fixture for tlc/fairness_negatives.py: two variables, fairness under a quantifier with
\* two bound variables, an action with a LET over several lines, a subscript written out.
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Set(p, q) == LET s == p + q IN
               /\ x' = s % 2
               /\ y' = y
Flip == /\ y' = 1 - y
        /\ x' = x
Next == Flip \/ \E p, q \in {0, 1} : Set(p, q)
Fairness == /\ \A p, q \in {0, 1} : WF_vars(Set(p, q))
            /\ SF_<<y, x>>(Flip)
Spec == Init /\ [][Next]_vars /\ Fairness
====
