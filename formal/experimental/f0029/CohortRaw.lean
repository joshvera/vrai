import CohortInputs
import SurfaceQuote
namespace F0029.Cohort
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

elab "fifo_graph%" : term => quoteGraph CohortInputs.fifo
def fifo : Surface.Graph := fifo_graph%
elab "hanoi_graph%" : term => quoteGraph CohortInputs.hanoi
def hanoi : Surface.Graph := hanoi_graph%
elab "least_circular_substring_graph%" : term => quoteGraph CohortInputs.least_circular_substring
def least_circular_substring : Surface.Graph := least_circular_substring_graph%
elab "missionaries_and_cannibals_graph%" : term => quoteGraph CohortInputs.missionaries_and_cannibals
def missionaries_and_cannibals : Surface.Graph := missionaries_and_cannibals_graph%
elab "bakery_graph%" : term => quoteGraph CohortInputs.bakery
def bakery : Surface.Graph := bakery_graph%
elab "bosco_graph%" : term => quoteGraph CohortInputs.bosco
def bosco : Surface.Graph := bosco_graph%
elab "btree_graph%" : term => quoteGraph CohortInputs.btree
def btree : Surface.Graph := btree_graph%
elab "chameneos_graph%" : term => quoteGraph CohortInputs.chameneos
def chameneos : Surface.Graph := chameneos_graph%
elab "consensus_graph%" : term => quoteGraph CohortInputs.consensus
def consensus : Surface.Graph := consensus_graph%
elab "dining_philosophers_graph%" : term => quoteGraph CohortInputs.dining_philosophers
def dining_philosophers : Surface.Graph := dining_philosophers_graph%
elab "ewd840_graph%" : term => quoteGraph CohortInputs.ewd840
def ewd840 : Surface.Graph := ewd840_graph%
elab "game_of_life_graph%" : term => quoteGraph CohortInputs.game_of_life
def game_of_life : Surface.Graph := game_of_life_graph%
elab "nbacc_ray97_graph%" : term => quoteGraph CohortInputs.nbacc_ray97
def nbacc_ray97 : Surface.Graph := nbacc_ray97_graph%
elab "queens_graph%" : term => quoteGraph CohortInputs.queens
def queens : Surface.Graph := queens_graph%
elab "simple_graph%" : term => quoteGraph CohortInputs.simple
def simple : Surface.Graph := simple_graph%
elab "simple_regular_graph%" : term => quoteGraph CohortInputs.simple_regular
def simple_regular : Surface.Graph := simple_regular_graph%
def additions : List (Surface.Graph × String) := [
  (fifo,"three_messages"),
  (hanoi,"five_disks"),
  (hanoi,"three_disks"),
  (least_circular_substring,"small"),
  (least_circular_substring,"medium"),
  (missionaries_and_cannibals,"three_each"),
  (bakery,"two_procs"),
  (bosco,"four"),
  (btree,"mc"),
  (chameneos,"four"),
  (consensus,"inductive"),
  (dining_philosophers,"anim"),
  (ewd840,"json"),
  (game_of_life,"four_by_four"),
  (nbacc_ray97,"two"),
  (queens,"four"),
  (simple,"five"),
  (simple_regular,"eight")]
end F0029.Cohort
