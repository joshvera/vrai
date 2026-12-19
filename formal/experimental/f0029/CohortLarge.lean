import CohortPrepared

namespace F0029.Cohort
open Machine
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def forks : Checked dining_philosophers "anim" :=
  (produce dining_philosophers "anim").get (by decide +kernel)

theorem forks_prepared : Prepared forks
    ["N"] ["n_is_pos_nat","forks_distinct","forks_covered"] [] 1 true :=
  prepare _ (by decide +kernel)

#print axioms forks_prepared

def ring : Checked simple "five" :=
  (produce simple "five").get (by decide +kernel)

theorem ring_prepared : Prepared ring
    ["N"] ["n_assump"] ["p_correct","inv"] 1 true :=
  prepare _ (by decide +kernel)

#print axioms ring_prepared

def regular : Checked simple_regular "eight" :=
  (produce simple_regular "eight").get (by decide +kernel)

theorem regular_prepared : Prepared regular
    ["N"] ["n_assump"] ["p_correct","type_ok","inv"] 1 true :=
  prepare _ (by decide +kernel)

#print axioms regular_prepared

def grid : Checked game_of_life "four_by_four" :=
  (produce game_of_life "four_by_four").get (by decide +kernel)

theorem grid_prepared : Prepared grid
    ["N"] ["n_is_natural"] [] 1 true :=
  prepare _ (by decide +kernel)

#print axioms grid_prepared

def nbacc : Checked nbacc_ray97 "two" :=
  (produce nbacc_ray97 "two").get (by decide +kernel)

theorem nbacc_prepared : Prepared nbacc
    ["N","PROCS"] ["n_is_natural"] [] 1 true :=
  prepare _ (by decide +kernel)

#print axioms nbacc_prepared

def byzantine : Checked bosco "four" :=
  (produce bosco "four").get (by decide +kernel)

theorem byzantine_prepared : Prepared byzantine
    ["N","T","F","CORR","BYZ_MSGS","MORE_N_PLUS_3T_DIV_2","MORE_N_MINUS_T_DIV_2"] ["constants_are_natural","resilience","thresholds"] ["lemma3_0","lemma3_1","lemma4_0","lemma4_1"] 1 true :=
  prepare _ (by decide +kernel)

#print axioms byzantine_prepared

def tickets : Checked bakery "two_procs" :=
  (produce bakery "two_procs").get (by decide +kernel)

theorem tickets_prepared : Prepared tickets
    ["N","MAX_NAT"] ["n_is_natural","max_nat_is_natural"] ["mutual_exclusion","iinv"] 1 false :=
  prepare _ (by decide +kernel)

#print axioms tickets_prepared

end F0029.Cohort
