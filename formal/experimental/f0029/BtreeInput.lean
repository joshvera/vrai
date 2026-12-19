import CohortPrepared
import Stores

namespace F0029.Cohort.Btree
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

def tree : Checked btree "mc" :=
  (produce btree "mc").get (by decide +kernel)

theorem prepared : Prepared tree ["MAX_KEY","MAX_NODE","MAX_OCCUPANCY"]
    ["max_occupancy_permits_splitting","node_pool_is_non_empty","key_domain_is_non_empty"]
    ["inners_must_have_last","leaves_cant_have_last","key_order_preserved",
      "keys_in_leaves_are_unique","free_nodes_remain"] 1 true :=
  prepare _ (by decide +kernel)

theorem initial : tree.model.Global ∧ ∀ v, tree.model.Init v → tree.model.Local v :=
  Stores.startsWell_sound (by decide +kernel)

#print axioms prepared
#print axioms initial
end F0029.Cohort.Btree
