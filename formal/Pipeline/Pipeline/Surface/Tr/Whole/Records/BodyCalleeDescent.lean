import Pipeline.Surface.Tr.Whole.Records.BodyReplayPredicate
import Pipeline.Surface.Tr.Whole.Records.BodyCallPath

/-! F0019, #440. Restart a recursive path at the committed visit for
the callee. A retry may have replaced both the signature and the owner. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory (History At)
open BodyLimits (ScanCx Problem roots directValue)

variable {g : Graph} {m : String} {st : Check.St} {rs : BodyLimits.RequestRoots st}
  {c : ScanCx} {n i j : Nat} {mode : Bool} {ss : List Stmt} {e : Expr} {sp : Span}
  {leaf : Child} {err : Problem}

/-- The nominal Result loop checks a different expression at a propagating let.
Keep the actual loop witness and its position for subsequent slot proofs. -/
def RecordedResult (g : Graph) (m : String) (c : ScanCx) (b : Block) : Prop :=
  ∃ w : History g m c.st, ∃ i q, At w i q ∧ q.key = c.key ∧ q.start.cur = c.unit ∧
    q.item.body = b ∧ BodyStmt.ResultTrace q

theorem Requirements.CallTarget.trace
    (target : Requirements.CallTarget st (.job c n (.block mode (.mk ss e sp))))
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs) :
    c.st = st ∧ ((∃ f : FnItem, f.body = .mk ss e sp ∧ RecordedSuffix g m c f mode ss e) ∨
      (mode = false ∧ RecordedResult g m c (.mk ss e sp))) := by
  obtain ⟨rfl,f,ps,r,item,call,body⟩ := target
  refine ⟨rfl,?_⟩
  have sig : BodyHistory.signature (c.st.callables.get? c.key) = some ⟨ps,mode,r⟩ := by
    rw [call]; cases mode <;> rfl
  by_cases regular : ∀ id, mode = false → r = .def_ id → Check.hasTryLet ss = false
  · exact .inl ⟨f,body,recordedCall (c := c) hc selected item sig regular body⟩
  simp only [Classical.not_forall,Bool.not_eq_false] at regular
  obtain ⟨id,rfl,rfl,has⟩ := regular
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  obtain ⟨idx,q,visit,key⟩ := BodyHistory.callableCoverage w selected sig
  have decl := BodyHistory.declarationPreservation selected visit
  rw [key] at decl
  obtain ⟨fn,unit⟩ := Prod.mk.inj (Option.some.inj (decl.item.symm.trans item))
  have same := Option.some.inj (decl.callable.symm.trans sig)
  have shape := (congrArg FnItem.body fn).trans body
  refine .inr ⟨rfl,w,idx,q,visit,key,unit,shape,?_⟩
  have pure : q.sig.action = false := congrArg BodyHistory.Signature.action same
  have nominal : q.sig.result = .def_ id := congrArg BodyHistory.Signature.result same
  obtain ⟨z,run⟩ := visit.checked
  simp only [pure,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨v,run⟩ := run
  apply BodyStmt.traceResult (v := v) (z := z) (BodyStmt.plainAt visit) pure nominal shape has
  simpa only [shape,Check.fnBlock,nominal] using run

/-- Guard and pure let paths continue in the recorded operand. Only
an action let can lead to a draw or a bound action dispatch. -/
theorem StatementSlot.Checked.descend {stmt req child} {selectedRoots : BodyLimits.RequestRoots c.st}
    (checked : StatementSlot.Checked c mode stmt)
    (selected : roots c.st = .ok selectedRoots)
    (plan : Requirements.StatementPlan c n mode stmt req) (need : req.needs child)
    (path : ChildPath i child j leaf) (gap : Frontier err j leaf) :
    (mode = true ∧ ∃ p ann x sp, stmt = .let_ p ann x sp ∧ StatementSlot.Remaining c x) ∨
      ∃ x fuel, ValueRecording c x ∧ ChildPath i (.job c fuel (.value x)) j leaf := by
  cases plan with
  | guard =>
    cases need
    obtain ⟨_,rest⟩ := Operand.expected path gap
    exact .inr ⟨_,_,checked.guard,rest⟩
  | tested =>
    rcases need with eq | ⟨_,_,bad⟩
    · cases eq
      exact .inr ⟨_,_,checked.matching,path⟩
    unfold Requirements.observed at bad
    split at bad <;> exact False.elim bad
  | rejected => exact False.elim need
  | let_ ready fit how =>
    cases mode with
    | false => exact .inr (checked.valueLet.follow (.let_ ready fit how) need path gap)
    | true =>
      rcases checked.stepPath selected ready how need path gap with pending | ⟨_,hit,more⟩
      · exact .inl ⟨rfl,_,_,_,_,rfl,pending⟩
      exact .inr ⟨_,_,hit,more⟩

/-- The recursive block either enters a recorded value under the new
key or needs one of the non-value checker rules below. -/
inductive CallRest (g : Graph) (m : String) (c : ScanCx) (i j : Nat)
    (leaf : Child) : Prop where
  | result {b fuel k child} (seen : RecordedResult g m c b)
      (edge : ChildEdge i (.job c fuel (.block false b)) k child)
      (path : ChildPath k child j leaf) : CallRest g m c i j leaf
  | statement {before p ann x sp after tail site n req k child} {f : FnItem}
      (shape : f.body = Block.mk (before ++ .let_ p ann x sp :: after) tail site)
      (seen : RecordedSuffix g m c f true (before ++ .let_ p ann x sp :: after) tail)
      (pending : StatementSlot.Remaining c x)
      (lt : k < i) (plan : Requirements.StatementPlan c n true (.let_ p ann x sp) req)
      (need : req.needs child) (path : ChildPath k child j leaf) : CallRest g m c i j leaf
  | action {xs tail site n k} {f : FnItem} (shape : f.body = Block.mk xs tail site)
      (seen : RecordedSuffix g m c f true xs tail) (other : directValue tail.k = false)
      (lt : k < i) (path : ChildPath k (.job c n (.action tail)) j leaf) :
      CallRest g m c i j leaf

theorem Requirements.CallTarget.descend {b : Block}
    (target : Requirements.CallTarget st (.job c n (.block mode b)))
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (path : ChildPath i (.job c n (.block mode b)) j leaf) (gap : Frontier err j leaf) :
    c.st = st ∧ (CallRest g m c i j leaf ∨
      ∃ w : History g m st, ∃ idx q k fuel x, At w idx q ∧ q.key = c.key ∧ k < i ∧
        ValueRecording c x ∧ ChildPath k (.job c fuel (.value x)) j leaf) := by
  obtain ⟨xs,tail,site⟩ := b
  obtain ⟨rfl,visit⟩ := target.trace hc selected
  refine ⟨rfl,?_⟩
  rcases visit with ⟨f,body,seen⟩ | ⟨rfl,seen⟩
  · cases path with
    | here => exact (target.noFrontier hc selected gap).elim
    | down edge rest =>
      cases edge with
      | statement plan need _ =>
        rcases (seen.statement selected body).descend selected plan need rest gap with
          ⟨rfl,_,_,_,_,rfl,pending⟩ | ⟨_,_,val,more⟩
        · exact .inl (.statement body seen pending (Nat.lt_succ_self _) plan need rest)
        obtain ⟨w,idx,q,_,_,_,_,atQ,key,_⟩ := seen
        exact .inr ⟨w,idx,q,_,_,_,atQ,key,Nat.lt_succ_self _,val,more⟩
      | tail =>
        by_cases plain : mode = true → directValue tail.k = true
        · have val := seen.valueRecording selected body plain
          obtain ⟨w,idx,q,_,_,_,_,atQ,key,_⟩ := seen
          right
          cases mode with
          | false => exact ⟨w,idx,q,_,_,_,atQ,key,Nat.lt_succ_self _,val,rest⟩
          | true =>
            obtain ⟨_,_,rfl,_,more⟩ := ChildPath.directResult (plain rfl) rest gap
            exact ⟨w,idx,q,_,_,_,atQ,key,Nat.lt_succ_of_lt (Nat.lt_succ_self _),val,more⟩
        cases mode with
        | false => exact False.elim (plain (by intro h; contradiction))
        | true => exact .inl (.action body seen (Bool.eq_false_iff.mpr (fun h => plain (fun _ => h)))
            (Nat.lt_succ_self _) rest)
  · cases path with
    | here => exact False.elim (target.pure hc selected gap)
    | down edge rest => exact .inl (.result seen edge rest)

namespace ValueRecording

/-- Calls and assignments may alternate. The final lookup or bound keeps
the committed owner of its own frame, even after crossing several calls. -/
inductive AfterReturns (g : Graph) (m : String) (st : Check.St) (cap j : Nat)
    (leaf : Child) : Prop where
  | lookup {w : History g m st} {idx q kind sp n} {a : ScanCx}
      (caller : At w idx q) (state : a.st = st) (key : a.key = q.key)
      (ok : ValueRecording a (.mk kind sp)) (same : leaf = .job a n (.value (.mk kind sp)))
      (notLength : ¬ MethodVisit.Length kind) (notPredicate : ¬ ActionPredicate.Form kind)
      (form : CompoundForm kind) : AfterReturns g m st cap j leaf
  | callee {a : ScanCx} {k} (lt : k < cap) (state : a.st = st)
      (rest : CallRest g m a k j leaf) : AfterReturns g m st cap j leaf
  | bound {w : History g m st} {idx q} {a : ScanCx} {k code u x adj fuel}
      (caller : At w idx q) (lt : k < cap) (state : a.st = st) (key : a.key = q.key)
      (stored : st.boundExprs.get? code = some (x,u,adj))
      (path : ChildPath k (.job (endpoint a code u) fuel (.value x)) j leaf) :
      AfterReturns g m st cap j leaf

theorem throughReturns {w : History g m st} {idx q}
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (caller : At w idx q) (state : c.st = st) (key : c.key = q.key)
    (ok : ValueRecording c e) (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    AfterReturns g m st i j leaf := by
  suffices ∀ cap, i ≤ cap → AfterReturns g m st cap j leaf from this i (Nat.le_refl _)
  intro cap le
  induction i using Nat.strongRecOn generalizing w idx q c n e with
  | ind i ih =>
    cases ok.constantDescent hc selected caller state key path gap bad with
    | lookup home owner hit eq len pred form => exact .lookup caller home owner hit eq len pred form
    | bound lt home owner stored more =>
      exact .bound caller (Nat.lt_of_lt_of_le lt le) home owner stored more
    | callee lt target more =>
      obtain ⟨home,rest⟩ := target.descend hc selected more gap
      rcases rest with stop | ⟨next,k,b,depth,_,_,visited,owner,down,hit,tail⟩
      · exact .callee (Nat.lt_of_lt_of_le lt le) home stop
      have smaller := Nat.lt_trans down lt
      exact ih depth smaller visited home owner.symm hit tail (Nat.le_trans (Nat.le_of_lt smaller) le)

end ValueRecording

/-- A path checked twice can leave its receiver only by following a
constant. Resume ordinary descent in the assignment's own source unit. -/
theorem StatementSlot.Replayed.throughConstants {w : History g m st} {idx q kind pos}
    (twice : StatementSlot.Replayed c (.mk kind sp)) (form : PathVisit.Form kind pos)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (caller : At w idx q) (state : c.st = st) (key : c.key = q.key)
    (path : ChildPath i (.job c n (.value (.mk kind sp))) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ∃ k, k < i ∧ ValueRecording.AfterReturns g m st k j leaf := by
  subst st
  obtain ⟨_,k,_,_,home,owner,lt,ok,tail⟩ := twice.pathChild form hc selected caller key path gap bad
  exact ⟨k,lt,ok.throughReturns hc selected caller home owner tail gap bad⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
