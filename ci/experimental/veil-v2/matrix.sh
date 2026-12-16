if grep -nE "declaration uses .sorry.|sorryAx" build.log; then exit 1; fi
grep -o "depends on axioms: \[.*\]" build.log | sort | uniq -c
if grep -o "depends on axioms: \[.*\]" build.log | grep -vE "^depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$"; then exit 1; fi
grep -q "depends on axioms" build.log
