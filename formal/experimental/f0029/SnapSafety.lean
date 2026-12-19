import SnapInvariant

namespace F0029.Stores.Snapshot
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def checkOpen (s : World) (t : Val) : EvalRes :=
  match transactions.source.checks with
  | [.conj (.all x _ body) _] => body.eval transactions.source.size ((Source.bind (enc s)).extend x t)
  | _ => .err

def checkKey (s : World) (t k : Val) :=
  impR (andR (notR (same (s.store k) (s.snap t k)))
    (notR (.ok (.bool (decide (k ∈ s.written t))))))
    (.ok (.bool (decide (k ∈ s.missed t))))

def checkClean (s : World) (t : Val) :=
  orR (.ok (.bool (decide (t ∈ s.tx))))
    (andR (andR (same (tab keys (s.snap t)) (tab keys empty))
      (vacant (s.written t))) (vacant (s.missed t)))

theorem checks (s : World) : transactions.source.observations (enc s) =
    [andR (every (checkOpen s) (sortVals s.tx)) (every (checkClean s) ids)] := by kernel_rfl

theorem checkOpen_eq (s : World) {t} (ht : t ∈ ids) :
    checkOpen s t = every (checkKey s t) keys := by
  simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> kernel_rfl

theorem observed {s : World} (h : Inv s) :
    transactions.source.observations (enc s) = [.ok (.bool true)] := by
  have a : every (checkOpen s) (sortVals s.tx) = .ok (.bool true) := by
    apply every_true
    intro t ht
    have on := mem_sortVals.mp ht
    rw [checkOpen_eq s (h.domain t on)]
    apply every_true
    intro k hk
    by_cases e : s.store k = s.snap t k
    · simp [checkKey,same,e,notR,andR,impR]
    by_cases w : k ∈ s.written t
    · simp [checkKey,same,e,w,notR,andR,impR]
    simp [checkKey,same,e,w,h.tracked t on k hk e w,notR,andR,impR]
  have b : every (checkClean s) ids = .ok (.bool true) := by
    apply every_true
    intro t ht
    by_cases on : t ∈ s.tx
    · simp [checkClean,on,orR]
    obtain ⟨eq,w,m⟩ := h.clean t ht on
    simp [checkClean,on,eq,w,m,same,orR,andR,vacant]
    <;> decide
  rw [checks,a,b]
  rfl

theorem reachable {v : Val} (h : Reachable transactions.source.starts transactions.source.follows v) :
    Valid v := by
  induction h with
  | init hi =>
    rw [Source.starts,initial] at hi
    exact ⟨start,inv_start,List.mem_singleton.mp hi⟩
  | step _ next ih =>
    rcases next with move | rfl
    · obtain ⟨s,inv,rfl⟩ := ih
      exact (closure inv).2 _ move
    · exact ih

theorem source_safe : transactions.source.safe := by
  have no : transactions.source.assumptions = [] := by kernel_rfl
  refine ⟨by simp [no],by rw [initial],⟨enc start,by simp [Source.starts,initial]⟩,?_⟩
  intro v reach
  obtain ⟨s,h,rfl⟩ := reachable reach
  exact ⟨(closure h).1,by simp [observed h],fun _ => progress h⟩

theorem snapshot_safe : Translated transactions
    [("Key",["k1","k2"]),("Val",["v1","v2"]),("TxId",["t1","t2","t3"])]
    [("State","tx_lifecycle")] ∧ Safe transactions.model ∧ transactions.source.safe :=
  ⟨small,transactions.safe_iff.mpr source_safe,source_safe⟩

#print axioms checks
#print axioms observed
#print axioms reachable
#print axioms snapshot_safe
end F0029.Stores.Snapshot
