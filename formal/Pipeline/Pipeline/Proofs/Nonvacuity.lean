import Pipeline.Surface.ElabSym
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.Paxos
import Pipeline.Surface.GenG.LostUpdate
import Pipeline.Surface.GenG.TokenRing
import Pipeline.Surface.GenG.TokenRingBump
import Pipeline.Surface.GenG.DiningPhilosophers
import Pipeline.Surface.GenG.Consensus
import Pipeline.Surface.GenG.Majority
import Pipeline.Surface.GenG.HourClock
import Pipeline.Surface.GenG.ResetCause
import Pipeline.Surface.GenG.SnapshotOrder
import Pipeline.Surface.GenG.SeatReservations
import Pipeline.Surface.GenG.Fifo
import Pipeline.Surface.GenG.Tcp
import Pipeline.Surface.GenG.IncrementLocked
import Pipeline.Surface.Gen.IncrementAbstract
import Pipeline.Surface.Gen.IncrementRacy
import Pipeline.Surface.GenG.IncrementSeq
import Pipeline.Surface.GenG.Peterson
import Pipeline.Surface.Gen.Peterson
import Pipeline.Surface.Gen.Lock
import Pipeline.Surface.GenG.LockHs
import Pipeline.Surface.GenG.Voting
import Pipeline.Surface.GenG.EffectsTokenRing
import Pipeline.Surface.GenG.Gate
import Pipeline.Surface.Gen.GateSpec
import Pipeline.Surface.GenG.Phantom
import Pipeline.Surface.Gen.TickSpec
import Pipeline.Surface.GenG.Ewd840
import Pipeline.Surface.Gen.SyncTerminationDetection
import Pipeline.Surface.GenG.PcrProduct
import Pipeline.Surface.GenG.PcrStages
import Pipeline.Surface.Gen.PcrStages
import Pipeline.Surface.Gen.PcrClean
import Pipeline.Surface.GenG.VoucherTransaction
import Pipeline.Surface.GenG.Barriers
import Pipeline.Surface.GenG.GermanControl
import Pipeline.Surface.Gen.GermanControl
import Pipeline.Surface.GenG.GermanData
import Pipeline.Surface.Gen.GermanCmpWithMutex
import Pipeline.Surface.GenG.WriteThroughCache
import Pipeline.Surface.Gen.InternalMemory
import Pipeline.Surface.GenG.SchedulingAllocator
import Pipeline.Surface.Gen.SchedulingAllocator
import Pipeline.Surface.Gen.SimpleAllocator
import Pipeline.Surface.GenG.AllocatorImplementation
import Pipeline.Surface.GenG.Tlcmc
import Pipeline.Surface.GenG.VoteProof
import Pipeline.Surface.GenG.ParReach
import Pipeline.Surface.GenG.Overflow

/-!
# Nonvacuity checks for the Pipeline's positive verdicts

Each check is a `Bool` about the model `elabModel`/`elabRefine` gives, decided by
`native_decide`. None is needed for soundness; each fails if a verdict becomes vacuous:

* `nonvacSafe M`: more than one reachable state (under the constraints); every invariant,
  every step property and the terminal predicate is `false` at some state near the
  reachable set (a one-point mutant or a field crossover of a reachable state, typed or
  not); every fairness action takes a state-changing step at some reachable state.
* `nonvacRefine M A f`: `nonvacSafe M`, the mapping takes more than one value on the
  reachable states, and every fairness condition of the spec is enabled at some image.

`List.all` over an empty list is `true`: a model with no invariants passes the invariant
clause, so `invCount` is stated beside it.
-/

namespace Pipeline.Proofs.Nonvacuity

open Pipeline Pipeline.Surface TypedTLA

instance : Inhabited Action := ⟨.any []⟩

def veq (a b : Val) : Bool := Val.cmp a b == .eq

def dedup (l : List Val) : List Val :=
  let t : Std.TreeSet Val compare := l.foldl (·.insert ·) {}
  t.toList

/-- One-point mutants of a value. -/
partial def mutants : Val → List Val
  | .bool b => [.bool (!b)]
  | .int n => [.int (n + 1), .int (n - 1), .int 0, .int (-1)]
  | .atom a => [.atom (a + 1)] ++ (if a > 0 then [.atom (a - 1)] else [])
  | .pair a b => (mutants a).map (.pair · b) ++ (mutants b).map (.pair a ·)
  | .inl v => [.inr v, .inr (.bool false)] ++ (mutants v).map .inl
  | .inr v => [.inl v, .inl (.bool false)] ++ (mutants v).map .inr
  | .set es =>
      (List.range es.length).map (fun i => Val.set (es.eraseIdx i)) ++
      (List.range es.length).flatMap (fun i => (mutants es[i]!).map fun e => Val.set (dedup (es.set i e))) ++
      (match es with | e :: _ => (mutants e).map fun e' => Val.set (dedup (e' :: es)) | [] => []) ++
      ((List.range 6).map fun a => Val.set (dedup (Val.atom a :: es))) ++
      ((List.range 6).map fun a => Val.set (dedup (Val.atom (16 + a) :: es)))
  | .map kvs =>
      ((List.range kvs.length).flatMap fun i =>
        let (k, v) := kvs[i]!
        (mutants v).map fun v' => Val.map (kvs.set i (k, v'))) ++
      ((List.range kvs.length).flatMap fun i => (List.range kvs.length).filterMap fun j =>
        if i == j then none else some (Val.map (kvs.set i (kvs[i]!.1, kvs[j]!.2)))) ++
      (List.range kvs.length).map (fun i => Val.map (kvs.eraseIdx i)) ++
      (match kvs.getLast? with
       | some (k, v) => (mutants k).map fun k' => Val.map (kvs ++ [(k', v)])
       | none => [])
  | .seq es =>
      (if es.isEmpty then [] else [Val.seq es.dropLast]) ++
      (match es with | e :: _ => [Val.seq (es ++ [e])] | [] => []) ++
      (List.range es.length).flatMap (fun i => (mutants es[i]!).map fun e => Val.seq (es.set i e))
  | v => [v]

/-- Crossover of two records laid out as right-nested pairs: take each component from `b`. -/
partial def cross : Val → Val → List Val
  | .pair a1 a2, .pair b1 b2 => [.pair b1 a2] ++ (cross a2 b2).map (.pair a1 ·)
  | _, _ => []

def isFalse (r : EvalRes) : Bool := match r with
  | .ok (.bool false) => true
  | _ => false
def isTrue' (r : EvalRes) : Bool := match r with
  | .ok (.bool true) => true
  | _ => false

def take' (n : Nat) (l : List Val) : List Val := l.take n

/-- Candidate states near the reachable set. -/
def near (S : List Val) : List Val :=
  let k := max 1 (S.length / 400)
  let base := (S.zipIdx.filter fun (_, i) => i % k == 0).map (·.1) |>.take 400
  let ms := base.flatMap mutants
  let arr := base.toArray
  let pairs := (List.range (min 200 arr.size)).flatMap fun i =>
    let j := (i * 7919 + 13) % arr.size
    cross arr[i]! arr[j]!
  ms ++ pairs

/-- Paths to the `.ret` leaves of an action through its `any` branches. -/
partial def paths : Action → List (List Nat)
  | .ret _ => [[]]
  | .letAct _ _ a | .req _ a | .oneOf _ _ a => paths a
  | .any bs => (List.range bs.length).flatMap fun i => (paths bs[i]!).map (i :: ·)

partial def restrict : Action → List Nat → Action
  | .ret e, _ => .ret e
  | .letAct x e a, p => .letAct x e (restrict a p)
  | .req c a, p => .req c (restrict a p)
  | .oneOf x d a, p => .oneOf x d (restrict a p)
  | .any bs, i :: p => .any (match bs[i]? with | some b => [restrict b p] | none => [])
  | .any _, [] => .any []

def moves (M : Model) (a : Action) (s : Val) : Bool :=
  (M.evA (Model.env s) a).1.any fun t => !veq t s


def isFalseR (r : EvalRes) : Bool := match r with
  | .ok (.bool false) => true
  | _ => false

def statesOf (M : Model) : List Val := match searchC M with
  | .ok S => S
  | .error _ => []

def invsFalsifiable (M : Model) (S : List Val) : Bool :=
  let cand := near S
  M.invs.all fun φ => cand.any fun s => isFalseR (M.ev (Model.env s) φ)

def stepPropsFalsifiable (M : Model) (S : List Val) : Bool :=
  let ts := S.take 200 ++ near (S.take 50)
  M.stepProps.all fun φ => (S.take 200).any fun s => ts.any fun t =>
    !veq s t && isFalseR (M.ev (Model.env2 s t) φ)

def terminalFalsifiable (M : Model) (S : List Val) : Bool :=
  match M.terminal with
  | some t => (near S).any fun s => isFalseR (M.ev (Model.env s) t)
  | none => true

/-- The fairness conditions that take no state-changing step at any reachable state. -/
def deadFair (M : Model) (S : List Val) : List Nat :=
  (M.fairness.zipIdx.filter fun (f, _) => !S.any (moves M f.act)).map (·.2)

def nonvacSafe (M : Model) : Bool :=
  let S := statesOf M
  S.length > 1 && invsFalsifiable M S && stepPropsFalsifiable M S && terminalFalsifiable M S &&
    (deadFair M S).isEmpty

def images (M : Model) (f : TypedTLA.Expr) (S : List Val) : List Val :=
  dedup (S.filterMap fun s => match M.ev (Model.env s) f with
    | .ok v => some v
    | .err => none)

def nonvacRefine (M A : Model) (f : TypedTLA.Expr) : Bool :=
  let S := statesOf M
  let I := images M f S
  nonvacSafe M && I.length > 1 && A.fairness.all fun b => I.any (moves A b.act)

def invCount (M : Model) : Nat := M.invs.length + M.stepProps.length + M.terminal.toList.length

/-! ## The safety verdicts -/

theorem paxosOneAcceptor_nonvac : checkElab (Tr.Frontend.ofJson GenG.paxos) "one_acceptor" nonvacSafe = true := by native_decide
theorem paxosThreeAcceptors_nonvac : checkElab (Tr.Frontend.ofJson GenG.paxos) "three_acceptors" nonvacSafe = true := by native_decide
theorem lostUpdateOneProc_nonvac : checkElab (Tr.Frontend.ofJson GenG.lostUpdate) "one_proc" nonvacSafe = true := by native_decide
theorem consensusInductive_nonvac : checkElab (Tr.Frontend.ofJson GenG.consensus) "inductive" nonvacSafe = true := by native_decide
theorem diningPhilosophersFive_nonvac : checkElab (Tr.Frontend.ofJson GenG.diningPhilosophers) "five" nonvacSafe = true := by native_decide
theorem tokenRingSix_nonvac : checkElab (Tr.Frontend.ofJson GenG.tokenRing) "six" nonvacSafe = true := by native_decide
theorem majorityThreeValues_nonvac : checkElab (Tr.Frontend.ofJson GenG.majority) "three_values" nonvacSafe = true := by native_decide
theorem hourClockHc2_nonvac : checkElab (Tr.Frontend.ofJson GenG.hourClock) "hc2" nonvacSafe = true := by native_decide
theorem resetCauseOneReader_nonvac :
    checkElab (Tr.Frontend.ofJson GenG.resetCause) "one_reader" (fun M => nonvacSafe M && invCount M == 1) = true := by native_decide
theorem snapshotOrderTwoViews_nonvac : checkElab (Tr.Frontend.ofJson GenG.snapshotOrder) "two_views" nonvacSafe = true := by native_decide
theorem seatReservations_nonvac :
    checkElab (Tr.Frontend.ofJson GenG.seatReservations) "first_booking_wins" (fun M => nonvacSafe M && invCount M == 1) = true := by
  native_decide
theorem fifoThreeMessages_nonvac : checkElab (Tr.Frontend.ofJson GenG.fifo) "three_messages" nonvacSafe = true := by native_decide
theorem tcpTwoPeers_nonvac : checkElab (Tr.Frontend.ofJson GenG.tcp) "two_peers" nonvacSafe = true := by native_decide
theorem overflowBounded_nonvac : checkElab (Tr.Frontend.ofJson GenG.overflow) "bounded" nonvacSafe = true := by native_decide
theorem tokenRingBumpThree_nonvac : checkElab (Tr.Frontend.ofJson GenG.tokenRingBump) "three" nonvacSafe = true := by native_decide

/-! ## The refinement verdicts -/

def gateDeps : List (String × File) := [("gate_spec", Gen.gateSpec)]
def tickDeps : List (String × File) := [("tick_spec", Gen.tickSpec)]
def incrementDeps : List (String × File) :=
  [("increment_abstract", Gen.incrementAbstract), ("increment_racy", Gen.incrementRacy)]
def lockHsDeps : List (String × File) := [("lock", Gen.lock), ("peterson", Gen.peterson)]
def pcrDeps : List (String × File) := [("pcr_stages", Gen.pcrStages), ("pcr_clean", Gen.pcrClean)]
def germanDeps : List (String × File) :=
  [("german_control", Gen.germanControl), ("german_cmp_with_mutex", Gen.germanCmpWithMutex)]
def memoryDeps : List (String × File) := [("internal_memory", Gen.internalMemory)]
def allocatorDeps : List (String × File) :=
  [("scheduling_allocator", Gen.schedulingAllocator), ("simple_allocator", Gen.simpleAllocator)]
def ewdDeps : List (String × File) := [("sync_termination_detection", Gen.syncTerminationDetection)]

theorem incrementLocked0_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.incrementLocked) "two_threads" 0 nonvacRefine = true := by native_decide
theorem incrementLocked1_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.incrementLocked) "two_threads" 1 nonvacRefine = true := by native_decide
theorem incrementSeq0_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.incrementSeq) "seq_threads" 0 nonvacRefine = true := by native_decide
theorem incrementSeq1_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.incrementSeq) "seq_threads" 1 nonvacRefine = true := by native_decide
theorem peterson_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.peterson) "two_procs" 0 nonvacRefine = true := by native_decide
theorem lockHs0_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.lockHs) "two_procs" 0 nonvacRefine = true := by native_decide
theorem lockHs1_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.lockHs) "two_procs" 1 nonvacRefine = true := by native_decide
theorem paxosOneVoting_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.paxos) "one_acceptor" 0 nonvacRefine = true := by native_decide
theorem effectsTokenRingLive_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.effectsTokenRing) "live" 0 nonvacRefine = true := by native_decide
theorem gateFair_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.gate) "fair" 0 nonvacRefine = true := by native_decide
theorem phantomToggles_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.phantom) "toggles" 0 nonvacRefine = true := by native_decide
theorem ewd840_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.ewd840) "ring_of_3" 0 nonvacRefine = true := by native_decide
theorem pcrProduct_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.pcrProduct) "five" 0 nonvacRefine = true := by native_decide
theorem pcrStages_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.pcrStages) "five" 0 nonvacRefine = true := by native_decide
theorem paxosThreeVoting_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.paxos) "three_acceptors" 0 nonvacRefine = true := by native_decide
theorem votingThreeBallots_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.voting) "three_ballots" 0 nonvacRefine = true := by native_decide
theorem votingThreeAcceptors_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.voting) "three_acceptors" 0 nonvacRefine = true := by native_decide
theorem voucherIssue_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.voucherTransaction) "issue" 0 nonvacRefine = true := by native_decide
theorem barriersSix_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.barriers) "six" 0 nonvacRefine = true := by native_decide
theorem germanControl_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.germanControl) "two_nodes" 0 nonvacRefine = true := by native_decide
theorem germanData_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.germanData) "two_nodes" 0 nonvacRefine = true := by native_decide
theorem writeThroughTwo_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.writeThroughCache) "two_procs" 0 nonvacRefine = true := by native_decide
theorem writeThroughLive0_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.writeThroughCache) "live" 0 nonvacRefine = true := by native_decide
theorem writeThroughLive1_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.writeThroughCache) "live" 1 nonvacRefine = true := by native_decide
theorem schedulingAllocator_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.schedulingAllocator) "refinement" 0 nonvacRefine = true := by native_decide
theorem tlcmc_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.tlcmc) "graph_7" 0 nonvacRefine = true := by native_decide
theorem voteProof_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.voteProof) "three_acceptors" 0 nonvacRefine = true := by native_decide
theorem parReach_nonvac : checkElabRefine (Tr.Frontend.ofJson GenG.parReach) "mc" 0 nonvacRefine = true := by native_decide

/-! ## Where a clause fails -/

/-- **9 of `allocator_implementation` `three_clients`' 43 weak-fairness conditions are never
enabled**: `r_req`, `r_alloc` and `r_ret` of a message with the empty resource set, for each of
the 3 clients. Their `WF` holds of every behaviour. The other 34 take a step somewhere. -/
theorem allocatorDeadFairness :
    checkElabRefine (Tr.Frontend.ofJson GenG.allocatorImplementation) "three_clients" 0
      (fun M _ _ => M.fairness.length == 43 &&
        deadFair M (statesOf M) == [7, 11, 15, 19, 23, 27, 31, 35, 39]) = true := by native_decide

/-- The rest of `nonvacRefine` holds of it. -/
theorem allocatorRest_nonvac :
    checkElabRefine (Tr.Frontend.ofJson GenG.allocatorImplementation) "three_clients" 0
      (fun M A f => nonvacRefine { M with fairness := [] } A f) = true := by native_decide

/-- The fairness conditions none of whose steps is a step of `next` at any reachable state. -/
def untaken (M : Model) (S : List Val) : List Nat :=
  (M.fairness.zipIdx.filter fun (f, _) => !S.any fun s =>
    let nx := (M.evA (Model.env s) M.next).1
    (M.evA (Model.env s) f.act).1.any fun t => !veq t s && nx.any (veq t)).map (·.2)

/-- `phantom` `avoids`: its one fairness action (`ghost`, strongly fair) is enabled at a
reachable state and is never a step of `next`, by design (`phantomAvoids` is the exact
machine-closure test's positive example). Every other refinement verdict has `untaken = []`. -/
theorem phantomAvoids_untaken :
    checkElabRefine (Tr.Frontend.ofJson GenG.phantom) "avoids" 0
      (fun M _ _ => deadFair M (statesOf M) == [] && untaken M (statesOf M) == [0]) = true := by
  native_decide

end Pipeline.Proofs.Nonvacuity
