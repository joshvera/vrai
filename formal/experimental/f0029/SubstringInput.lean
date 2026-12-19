import CohortPrepared

namespace F0029.Cohort.Substring
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def small : Checked least_circular_substring "small" :=
  (produce least_circular_substring "small").get (by decide +kernel)
def medium : Checked least_circular_substring "medium" :=
  (produce least_circular_substring "medium").get (by decide +kernel)

theorem small_prepared : Prepared small ["CHAR_SET_SIZE","MAX_STRING_LENGTH","NIL"]
    [] ["type_invariant","correctness"] 1 true := prepare _ (by decide +kernel)

theorem medium_prepared : Prepared medium ["CHAR_SET_SIZE","MAX_STRING_LENGTH","NIL"]
    [] ["type_invariant","correctness"] 1 true := prepare _ (by decide +kernel)

#print axioms small_prepared
#print axioms medium_prepared
#print axioms window_eq
#print axioms ValueIn.complete
#print axioms ValueIn.typed
#print axioms ValueIn.preserves
end F0029.Cohort.Substring
