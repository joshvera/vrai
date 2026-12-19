import Stores
import SourceBool
import Pipeline.SymEval

/- The small request has two keys, two values and three IDs. Represent
total tables by functions and keep the actual set lists. No restriction
on stored values is needed to prove the lifecycle predicate. -/
namespace F0029.Stores.Snapshot
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def keys : List Val := [.atom 0,.atom 1]
def vals : List Val := [.atom 0,.atom 1]
def ids : List Val := [.atom 0,.atom 1,.atom 2]
def missing := Val.inl (.bool false)
abbrev Table := Val → Val
structure World where
  store : Table
  tx : List Val
  snap : Val → Table
  written : Val → List Val
  missed : Val → List Val

def tab (ks : List Val) (f : Table) := Val.map (ks.map fun k => (k,f k))
def enc (s : World) :=
  Val.pair (tab keys s.store) (.pair (.set s.tx)
    (.pair (tab ids (fun t => tab keys (s.snap t)))
      (.pair (tab ids (fun t => .set (s.written t))) (tab ids (fun t => .set (s.missed t))))))

def empty : Table := fun _ => missing
def start : World := ⟨empty,[],fun _ => empty,fun _ => [],fun _ => []⟩

theorem initial : transactions.source.initial = ([enc start],false) := by kernel_rfl

def put {α : Type} (f : Val → α) (k : Val) (a : α) (i : Val) :=
  if k = i then a else f i

def beginTx (s : World) (t : Val) : World :=
  {s with tx := canonSet (s.tx ++ [t]), snap := put s.snap t s.store}

def write (s : World) (t k v : Val) : World :=
  {s with snap := put s.snap t (put (s.snap t) k v),
          written := put s.written t (canonSet (s.written t ++ [k]))}

def remaining (s : World) (t : Val) :=
  canonSet (s.tx.filter fun u => decide (u ∉ [t]))

def rollback (s : World) (t : Val) : World :=
  ⟨s.store,remaining s t,put s.snap t empty,put s.written t [],put s.missed t []⟩

def merge (s : World) (t k : Val) :=
  if k ∈ s.written t then s.snap t k else s.store k

def notify (s : World) (t u : Val) :=
  if u ∈ remaining s t then canonSet (s.missed u ++ s.written t) else []

def commit (s : World) (t : Val) : World :=
  {rollback s t with store := merge s t, missed := notify s t}

def openOne (s : World) (t : Val) : Outcomes :=
  reqR (notR (.ok (.bool (decide (t ∈ s.tx))))) ([enc (beginTx s t)],false)

def active (s : World) (t : Val) : Outcomes :=
  match transactions.source.plan.next with
  | .either _ (.over x _ body) => body.run transactions.source.size ((Source.bind (enc s)).extend x t)
  | _ => ([],true)

theorem next_eq (s : World) :
    transactions.source.successors (enc s) =
      together (collect (openOne s) ids) (collect (active s) (sortVals s.tx)) := by kernel_rfl

def tabR (ks : List Val) (f : Val → EvalRes) : EvalRes :=
  match rows f ks with
  | some kvs => .ok (.map (sortEntries kvs))
  | none => .err

def merged (s : World) (t : Val) := tabR keys fun k =>
  iteR (.ok (.bool (decide (k ∈ s.written t)))) (.ok (s.snap t k)) (.ok (s.store k))

def notified (s : World) (t : Val) := tabR ids fun u =>
  iteR (.ok (.bool (decide (u ∈ remaining s t))))
    (.ok (.set (canonSet (s.missed u ++ s.written t)))) (.ok (.set []))

def applyCommit (s : World) (t : Val) : Outcomes :=
  let r := rollback s t
  retR (pairR (merged s t) (pairR (.ok (.set r.tx))
    (pairR (.ok (tab ids fun u => tab keys (r.snap u)))
      (pairR (.ok (tab ids fun u => .set (r.written u))) (notified s t)))))

def vacant (ks : List Val) := EvalRes.ok (.bool (decide (Val.int (canonSet ks).length = .int 0)))
def conflictFree (s : World) (t : Val) :=
  vacant (canonSet ((s.missed t).filter fun k => decide (k ∈ s.written t)))
def same (v w : Val) := EvalRes.ok (.bool (decide (v = w)))

def actions (s : World) (t : Val) : Outcomes :=
  let save := fun k v => ([enc (write s t k v)],false)
  let absent := fun k => same (s.snap t k) missing
  together (collect (fun k => collect (fun v =>
    reqR (absent k) (save k (.inr v))) vals) keys) <|
  together (collect (fun k => collect (fun v =>
    reqR (andR (notR (absent k)) (notR (same (s.snap t k) (.inr v)))) (save k (.inr v))) vals) keys) <|
  together (collect (fun k => reqR (notR (absent k)) (save k missing)) keys) <|
  together ([enc (rollback s t)],false) (reqR (conflictFree s t) (applyCommit s t))

theorem active_eq (s : World) {t} (ht : t ∈ ids) : active s t = actions s t := by
  simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> kernel_rfl

end F0029.Stores.Snapshot
