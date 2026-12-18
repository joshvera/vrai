import Pipeline.Surface.Tr.Whole.Records.BodyRecordModel

/-! F0019, #440. Protect both branches of a name lookup at the same
recorded body and the same source occurrence. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {g : Graph} {model : String} {st : St} {w : History g model st}
  {rs : BodyLimits.RequestRoots st} {i : Nat} {q : BodyHistory.Block} {sp : Span}

/-- The ordinary and specialized tables differ only in the owner of
the address. The input state fixes the mode for either check. -/
def KeepsName (q : BodyHistory.Block) (sp : Span) : Prop :=
  ∀ (k : FocusAt true), (k.key = (ordinaryName q.start.cur sp).key ∨
    k.key = (specializedName q q.start.cur sp).key) →
    ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
      State k q.start → State k z

/-- Use the job at this index for the ordinary fallback too. A queued
job still needs the occurrence charge to exclude direct writers. -/
theorem recordedAbsent (selected : BodyLimits.roots st = .ok rs) (pos : At w i q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) (keep : KeepsName q sp) :
    st.monoRes.get? (q.key,q.start.cur,sp.lo,sp.hi) = none ∧
    st.resAt.get? (q.start.cur,sp.lo,sp.hi) = none := by
  refine ⟨specializedAbsent selected pos (keep _ (.inr rfl)),?_⟩
  obtain ⟨v,idx,hit⟩ := Option.bind_eq_some_iff.mp pos.position
  obtain ⟨p⟩ := phases w
  have unit := (BodyExpr.Registry.blockMode hit).1
  rw [unit]
  apply ordinaryAbsent p selected (List.mem_of_getElem? idx) hit cost
  intro _
  exact keep _ (.inl (by rw [unit]; rfl))

open BodyLayout
open BodyStmt (Suffixes)
open _root_.Surface.Check (V)

variable {d n : Nat} {b a z : St} {ss prior : List SStmt} {stmt : SStmt} {tail : SExpr}
  {ret : Check.Ty} {out : Option V} {k : FocusAt true}

private theorem nameGrowth : ByRole.Grows sp (suffixSites n ss tail) .resolution :=
  ByRole.Grows.seq (ByRole.growsList fun _ => ByRole.growsStmt) ByRole.growsVisit

private theorem afterSteps (trace : Suffixes d ret tail z true out b ss)
    (apart : ByRole.Apart k.key.span (suffixSites n ss tail) .resolution)
    (h : State k b) : State k z := by
  induction ss generalizing b with
  | nil =>
    rw [suffixNil] at apart
    cases trace with
    | action run => exact ((Slots.step d).stepAt _ _ (child.expr fun _ => apart) h run).1
  | cons stmt rest ih =>
    rw [suffixCons] at apart
    obtain ⟨first,last⟩ := apart.seq ByRole.growsStmt nameGrowth
    cases trace with
    | cons run _ more =>
      exact ih more last ((Slots.step d).stepStmtAt _ (child.stmt fun _ => first) h run).1

/-- A statement at the selected checker input spends one resolution
occurrence. Its proof can use the resulting bound inside the statement. -/
structure NameHead (d : Nat) (b : St) (stmt : SStmt) (sp : Span) : Prop where
  cost : ∀ n, ByRole.Cost sp (statements n stmt) 1 .resolution
  keep : ∀ {k : FocusAt true} {n t}, k.key.span = sp →
    State k b → ByRole.Room sp (statements n stmt) 1 .resolution →
    (Check.stepStmtAt d stmt).run b = .ok ((),t) → State k t

theorem NameHead.costSuffix (site : NameHead d a stmt sp) :
    ByRole.Cost sp (suffixSites n (prior ++ stmt :: ss) tail) 1 .resolution := by
  induction prior with
  | nil =>
    rw [List.nil_append,suffixCons]
    exact ByRole.Cost.seq (site.cost _) nameGrowth
  | cons _ _ ih =>
    rw [List.cons_append,suffixCons]
    exact ByRole.Cost.seq ByRole.growsStmt ih

/-- Match the checker prefix by determinism, spending the occurrence
only at the selected head. Later statements and the tail are disjoint. -/
theorem NameHead.suffix (site : NameHead d a stmt k.key.span)
    (pre : TailSlot.Prefix d true a b prior) (h : State k b)
    (room : ByRole.Room k.key.span (suffixSites n (prior ++ stmt :: ss) tail) 1 .resolution)
    (trace : Suffixes d ret tail z true out b (prior ++ stmt :: ss)) : State k z := by
  induction pre with
  | here =>
    rw [List.nil_append,suffixCons] at room
    obtain ⟨node,last⟩ := room.split (site.cost _) nameGrowth
    cases trace with
    | cons actual _ rest =>
      exact afterSteps rest (last.none nameGrowth) (site.keep rfl h node actual)
  | next first _ ih =>
    rw [List.cons_append,suffixCons] at room
    obtain ⟨front,rest⟩ := room.split ByRole.growsStmt site.costSuffix
    have saved := ((Slots.step d).stepStmtAt _ (child.stmt (d := n)
      fun _ => front.none ByRole.growsStmt) h first).1
    cases trace with
    | cons check _ more =>
      rw [first] at check
      cases check
      exact ih saved rest more

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
