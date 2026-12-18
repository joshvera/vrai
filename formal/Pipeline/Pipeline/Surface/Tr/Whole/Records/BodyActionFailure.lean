import Pipeline.Surface.Tr.Whole.Records.BodySiteFailure
import Pipeline.Surface.Tr.Whole.Records.BodyStmtCalls

/-! F0019, #440. A call at an action tail checks dispatch before
following the receiver or arguments. A collision points at the lookup
site. An inlining failure points at the member or the entire call. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory.Index (Good recorded)
open BodyLimits (ScanCx Problem roots splitRun layout)
open BodyLimits.Failure (visit CallForm Collision boundKey inlineCall inlineAction actionBody)

variable {c : ScanCx} {e : Expr} {s pos : Span} {recv : Option Expr} {args : List Arg}
  {key : String} {f : FnItem} {u n d : Nat} {ps : List Check.Ty} {t : Check.Ty}
  {tag : BodyLimits.Tag} {p : Problem} {g : Graph} {m : String}

/-- Each of these conditions independently precludes successful inlining. -/
inductive InlineIssue (a : Cx) (fuel : Nat) (k : String) (fn : FnItem)
    (self : Option Expr) (params : List Check.Ty) (result : Check.Ty) : BodyLimits.Tag → Prop where
  | spent (noneLeft : fuel = 0) : InlineIssue a fuel k fn self params result .bodyFuel
  | receiver (bad : (self.isSome != fn.selfParam.isSome) = true) :
      InlineIssue a fuel k fn self params result .receiverForm
  | nat (bad : (result == .nat) = true) :
      InlineIssue a fuel k fn self params result .natActionResult
  | shape (mem : ty ∈ result :: params) (why : Diagnosis a.st ty (.limit reason)) :
      InlineIssue a fuel k fn self params result reason
  | cycle (active : ((a.recs.lookup k).isSome || a.active.contains k) = true) :
      InlineIssue a fuel k fn self params result .actionCycle

theorem InlineIssue.rejects (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (.action ps t))
    (why : InlineIssue c n key f recv ps t tag) :
    inlineCall d c n pos key recv args ≠ .ok () := by
  intro pass
  rw [inlineAction item sig] at pass
  obtain ⟨_,room,rest⟩ := splitRun pass
  dsimp only at rest
  split at rest
  · obtain ⟨_,bad,_⟩ := splitRun rest; contradiction
  rename_i form
  split at rest
  · obtain ⟨_,bad,_⟩ := splitRun rest; contradiction
  rename_i pureResult
  obtain ⟨_,shapes,rest⟩ := splitRun rest
  cases why with
  | cycle active =>
    split at rest
    · obtain ⟨_,_,rest⟩ := splitRun rest
      simp only [active,↓reduceIte] at rest
      contradiction
    simp only [active,↓reduceIte] at rest
    contradiction
  | spent zero => rw [zero] at room; contradiction
  | shape mem why =>
    have pass := BodyLimits.eachScan shapes _ mem
    simp only [layout,why.missing,Option.isNone_none,↓reduceIte] at pass
    obtain ⟨_,_,bad⟩ := splitRun pass
    contradiction
  | _ => contradiction

inductive InlineRest (depth : Nat) (a : ScanCx) (fuel : Nat) (k : String) (fn : FnItem)
    (home : Nat) (self : Option Expr) (actual : List Arg) (params : List Check.Ty)
    (err : Problem) : Prop where
  | receiver (has : self = some x) (bad : visit depth a (fuel-1) (.value x) = .error err)
  | body (bad : actionBody depth a fuel k fn home actual params = .error err)

theorem inlineFailure (hc : Check.checkModel g m true = .ok c.st)
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (.action ps t))
    (bad : inlineCall d c n pos key recv args = .error p) :
    (Located c pos p ∧ ∃ t', p.kind = .limit t' ∧ InlineIssue c n key f recv ps t t') ∨
      InlineRest d c n key f u recv args ps p := by
  rw [inlineAction item sig] at bad
  rcases failedBind bad with spent | ⟨_,_,rest⟩
  · unfold BodyLimits.budget at spent
    split at spent <;> try contradiction
    rename_i zero
    cases spent
    exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.spent (eq_of_beq zero)⟩
  dsimp only at rest
  split at rest
  · cases rest
    exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.receiver (by assumption)⟩
  split at rest
  · cases rest
    exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.nat (by assumption)⟩
  rcases failedBind rest with shapes | ⟨_,_,rest⟩
  · obtain ⟨ty,mem,fail⟩ := failedEach shapes
    obtain ⟨loc,why⟩ := layoutFailure fail
    rcases why.kinds with missing | ⟨reason,eq,_⟩
    · rw [missing] at why
      rcases why with fault | ⟨bad,_⟩
      · obtain ⟨history⟩ := BodyHistory.checkedHistory hc
        have inv := recorded history
        have good := Good.action (Good.unsome (Good.rewrite sig (inv.callables key)))
        apply False.elim
        refine fault.allocated inv.types ?_ rfl
        rcases List.mem_cons.mp mem with rfl | tail
        · exact good.2
        exact good.1 _ tail
      contradiction
    rw [eq] at why
    exact .inl ⟨loc,_,eq,.shape mem why⟩
  cases recv with
  | some x =>
    rcases failedBind rest with fail | ⟨_,_,rest⟩
    · exact .inr (.receiver rfl fail)
    split at rest
    · cases rest
      exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.cycle (by assumption)⟩
    exact .inr (.body rest)
  | none =>
    dsimp only at rest
    split at rest
    · cases rest
      exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.cycle (by assumption)⟩
    exact .inr (.body rest)

inductive DispatchIssue (a : Cx) (fuel : Nat) (x : Expr) : Span → BodyLimits.Tag → Prop where
  | conflict (form : CallForm x atCall self actual) (bad : Collision a x loc) :
      DispatchIssue a fuel x loc .siteConflict
  | inline (form : CallForm x atCall self actual) (hit : boundKey a x = some k)
      (item : a.st.fnDefs.get? k = some (fn,home))
      (sig : a.st.callables.get? k = some (.action params result))
      (why : InlineIssue a fuel k fn self params result reason) :
      DispatchIssue a fuel x atCall reason

theorem DispatchIssue.rejects (why : DispatchIssue c n e s tag) :
    visit (d+1) c (n+1) (.action e) ≠ .ok () := by
  intro ok
  cases why with
  | conflict form bad =>
    rcases form.dispatch (d := d) (n := n) (c := c) with ⟨clean,_⟩ | ⟨_,_,_,run⟩
    · exact clean _ bad
    rw [run] at ok; contradiction
  | inline form hit item sig why =>
    rcases form.dispatch (d := d) (n := n) (c := c) with ⟨_,run⟩ | ⟨_,_,_,run⟩
    · rw [run,hit] at ok
      exact why.rejects item sig ok
    rw [run] at ok; contradiction

inductive DispatchRest (depth : Nat) (a : ScanCx) (fuel : Nat) (x : Expr)
    (err : Problem) : Prop where
  | value (miss : boundKey a x = none ∧ ∀ s, ¬ Collision a x s)
      (bad : visit depth a fuel (.value x) = .error err)
  | inline (form : CallForm x atCall self actual)
      (hit : boundKey a x = some k ∧ ∀ s, ¬ Collision a x s)
      (item : a.st.fnDefs.get? k = some (fn,home))
      (sig : a.st.callables.get? k = some (.action params result))
      (more : InlineRest depth a fuel k fn home self actual params err)

theorem boundSignature (hit : boundKey c e = some key) :
    ∃ ps t, c.st.callables.get? key = some (.action ps t) := by
  unfold boundKey at hit
  cases h : BodyLimits.Failure.keySite e <;> simp only [h,Bind.bind,Option.bind] at hit
  · contradiction
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases hit
  exact ⟨_,_,by assumption⟩

theorem dispatchFailure {rs} (hc : Check.checkModel g m true = .ok c.st)
    (selected : roots c.st = .ok rs) (form : CallForm e pos recv args)
    (bad : visit (d+1) c (n+1) (.action e) = .error p) :
    (∃ loc reason, Located c loc p ∧ p.kind = .limit reason ∧ DispatchIssue c n e loc reason) ∨
      DispatchRest d c n e p := by
  rcases form.dispatch (d := d) (n := n) (c := c) with ⟨clean,run⟩ | ⟨_,_,clash,run⟩
  · rw [run] at bad
    split at bad
    · rename_i k hit
      obtain ⟨params,result,sig⟩ := boundSignature hit
      obtain ⟨fn,home,item,_⟩ := BodyStmt.Calls.declarationAt (k := k) (sig := ⟨params,true,result⟩)
        ⟨g,m,hc⟩ selected (by rw [sig]; rfl)
      rcases inlineFailure hc item sig bad with ⟨loc,reason,kind,why⟩ | more
      · exact .inl ⟨_,_,loc,kind,.inline form hit item sig why⟩
      exact .inr (.inline form ⟨hit,clean⟩ item sig more)
    exact .inr (.value ⟨by assumption,clean⟩ bad)
  rw [run] at bad
  cases bad
  exact .inl ⟨_,_,⟨rfl,rfl,rfl⟩,rfl,.conflict form clash⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
