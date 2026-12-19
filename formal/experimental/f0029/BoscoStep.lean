import CohortLarge
import MapWitness
import Pipeline.SymEval
import SourceBool

/- One turn chooses a correct process and a subset of undelivered messages.
Split those two choices off before analyzing the local decisions. The two
kernel equations below check the entire ordered outcome including faults. -/
namespace F0029.Cohort.Bosco
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

abbrev Msgs := List Val
def procs : List Val := [.int 1, .int 2, .int 3]
def echo (b : Bool) : Val := if b then .inr (.bool false) else .inl (.bool false)
def msg (p : Val) (b : Bool) := Val.pair p (echo b)
def faulty := [msg (.int 4) false, msg (.int 4) true]

structure World where
  pc : Val → Val
  inbox : Val → Msgs
  sent : Msgs

def enc (s : World) := Val.pair (.map (procs.map fun p => (p,s.pc p)))
  (.pair (.map (procs.map fun p => (p,.set (s.inbox p)))) (.set s.sent))
def pending (s : World) (p : Val) :=
  canonSet ((canonSet (s.sent ++ faulty)).filter fun m => decide (m ∉ s.inbox p))
def deliveries (s : World) (p : Val) :=
  sortVals (powersetVals (canonSet (pending s p)))

def deliver (s : World) (p new : Val) : Outcomes :=
  match byzantine.source.plan.next with
  | .over i _ (.call _ a _ _ (.call _ b _ _ (.letVal u _ (.over n _ body)))) =>
    let ρ := (((Source.bind (enc s)).extend i p).extend a p).extend b p
    body.run byzantine.source.size ((ρ.extend u (.set (pending s p))).extend n new)
  | _ => ([],true)

theorem next_eq (s : World) :
    byzantine.source.successors (enc s) =
      collect (fun p => collect (deliver s p) (deliveries s p)) procs := by kernel_rfl

-- Constructors 0 to 7 are V0, V1, S0, S1, D0, D1, U0 and U1.
def rights : Nat → Val → Val
  | 0, v => v
  | k+1, v => .inr (rights k v)
def tag (k : Nat) := rights k (if k = 7 then .bool false else .inl (.bool false))

-- Retain each action's ordered guards, including both guards on the
-- underlying consensus paths. 'deliver_eq' checks that evaluating these
-- on a one-entry receiver gives the same outcomes for each real process.
def rules : Step → List (List Machine.Term)
  | .either a b => rules a ++ rules b
  | .letVal _ _ b | .call _ _ _ _ b => rules b
  | .require e b => (rules b).map (e :: ·)
  | _ => [[]]

def tests := match byzantine.source.plan.next with
  | .over _ _ (.call _ _ _ _ (.call _ _ _ _ (.letVal _ _ (.over _ _ (.letVal _ _ b))))) =>
    rules b
  | _ => []

def test (q : Val) (ms : Msgs) (i j : Nat) : EvalRes :=
  let v := Val.pair (.map [(.int 1,q)]) (.pair (.map [(.int 1,.set ms)]) (.set []))
  match tests[i]?.bind (·[j]?) with
  | some e => e.eval byzantine.source.size ((Source.bind v).extend "p" (.int 1))
  | none => .err

def put {α : Type} (f : Val → α) (p : Val) (a : α) (i : Val) :=
  if p = i then a else f i

def received (s : World) (p : Val) (ms : Msgs) : World :=
  {s with inbox := put s.inbox p (canonSet (s.inbox p ++ ms))}
def go (s : World) (p q : Val) : World := {s with pc := put s.pc p q}
def send (s : World) (p : Val) (b : Bool) : World :=
  {go s p (if b then tag 3 else tag 2) with sent := canonSet (s.sent ++ [msg p b])}

-- Keep the selection inside the update until the guard is known.
def fallbackB (s : World) (p : Val) (b : Bool) : Outcomes :=
  let ρ := (((Source.bind (enc s)).extend "p" p).extend "u0" (tag 6)).extend "u1" (tag 7)
  let pc := Machine.Term.left (.name "self")
  let t := Machine.Term.select (.flag b) (.name "u0") (.name "u1")
  let body := Step.give (.join (.update pc (.name "p") t) (.right (.name "self")))
  body.run 0 ρ

def fallback (s : World) (p : Val) := fallbackB s p (decide (s.pc p = tag 2))

def dispatch (s : World) (p : Val) : Outcomes :=
  let t := test (s.pc p) (s.inbox p)
  let ret := fun st => ([enc st],false)
  together (reqR (t 0 0) (ret (send s p false))) <|
  together (reqR (t 1 0) (ret (send s p true))) <|
  together (reqR (t 2 0) (ret (go s p (tag 4)))) <|
  together (reqR (t 3 0) (ret (go s p (tag 5)))) <|
  together (reqR (t 4 0) (reqR (t 4 1) (ret (go s p (tag 6))))) <|
  together (reqR (t 5 0) (reqR (t 5 1) (ret (go s p (tag 7))))) <|
  together (reqR (t 6 0) (reqR (t 6 1) (fallback s p))) (ret s)

theorem fallback_eq (s : World) {p : Val} (hp : p ∈ procs) (b : Bool) :
    fallbackB s p b = ([enc (go s p (if b then tag 6 else tag 7))],false) := by
  simp only [procs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl <;> cases b <;> kernel_rfl

theorem deliver_eq (s : World) {p : Val} (hp : p ∈ procs) (ms : Msgs) :
    deliver s p (.set ms) = dispatch (received s p ms) p := by
  simp only [procs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl <;> kernel_rfl

#print axioms next_eq
#print axioms deliver_eq
end F0029.Cohort.Bosco
