import Pipeline.Surface.Tr.Whole.Records.BodyBinderChildren
import Pipeline.Surface.Tr.Whole.Records.BodyTypedChain
import Pipeline.Surface.Tr.Whole.Records.BodyMemberSlots
import Pipeline.Surface.Tr.Whole.Records.BodySingleSlots

/-! F0019, #440. Reduce missing-record paths through checked operands
and conditional branches, including match scrutinees. Keep the remaining
path to the original error. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory
open BodyLimits (ScanCx Problem)

namespace Operand
variable {b a z : St} {l r e : Expr} {sp : Span} {d : Nat} {c : ScanCx}

theorem recordedPair {v w left right}
    (reg : Region c b z e false) (pair : Pair l r e)
    (first : (Check.exprAt d l left).run b = .ok (v,a))
    (last : (Check.exprAt d r right).run a = .ok (w,z))
    (good : Index.Good (Index.extent b) left)
    (dest : Index.Good (Index.extent a) right) :
    ValueRecording c l ∧ ValueRecording c r := by
  obtain ⟨one,two⟩ := reg.split pair (interval first good) (interval last dest)
  exact ⟨one.checked first good,two.checked last dest⟩

theorem rangePair {closed} (ok : ValueRecording c (.mk (.range l r closed) sp)) :
    ValueRecording c l ∧ ValueRecording c r := by
  obtain ⟨_,_,_,_,_,body,_,reg⟩ := Region.body ok
  obtain ⟨_,_,_,first,last⟩ := rangeVisits body
  exact recordedPair reg .range first last (Index.Good.some (Index.Nominal.scalar (by trivial)))
    (Index.Good.some (Index.Nominal.scalar (by trivial)))

theorem indexExpected {base : Check.V} {t k} (valid : Index.State (Index.extent b) b)
    (first : (Check.exprAt d l none).run b = .ok (base,a)) (domain : BodyExpr.Domain t base.ty k) :
    Index.Good (Index.extent a) (some k) := by
  have key : Index.Good (Index.extent a) base.ty :=
    ((Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) valid first).2.2
  apply Index.Good.some
  generalize eq : base.ty = t at key domain
  cases domain with
  | seq => exact Index.Nominal.scalar (by trivial)
  | map => exact (Index.Good.mapTy key).1

theorem indexPair (ok : ValueRecording c (.mk (.index l r) sp)) :
    ValueRecording c l ∧ ValueRecording c r := by
  obtain ⟨d,_,_,_,_,body,_,reg⟩ := Region.body ok
  obtain ⟨base,a,k,_,first,domain,last⟩ := BodyExpr.indexRun body
  apply recordedPair reg .index first last Index.Good.none
  exact indexExpected reg.valid first domain

end Operand

namespace ValueRecording
variable {g : Graph} {m : String} {c : ScanCx} {e : Expr} {i n j : Nat}
  {leaf : Child} {p : Problem}

/-- The next recursive case must have a smaller scanner depth. In
particular the expected-type edge alone would not justify recursion. -/
inductive Paired : ExprKind → Prop where
  | logic (op : BodyExpr.Logical o) : Paired (.binary o l r)
  | direct (ordinary : Operand.Direct o l) : Paired (.binary o l r)
  | chain (kind : Operand.Chain.Typed o) : Paired (.binary o l r)
  | arithmetic (kind : BodyExpr.Arithmetic o) (same : BodyExpr.sameLeft o l = true) :
      Paired (.binary o l r)
  | index : Paired (.index l r)
  | range : Paired (.range l r closed)

theorem Paired.binary {op l r} (other : op ≠ .in_) : Paired (.binary op l r) := by
  have arith : ∀ o, BodyExpr.Arithmetic o → Paired (.binary o l r) := by
    intro o kind
    by_cases same : BodyExpr.sameLeft o l = true
    · exact .arithmetic kind same
    · cases kind <;> exact .direct (Bool.eq_false_iff.mpr same)
  cases op with
  | in_ => contradiction
  | implies | and | or => exact .logic (by simp [BodyExpr.Logical])
  | add | mul | div | rem => exact arith _ (by constructor)
  | sub | union | intersect | concat => exact .chain (by constructor)
  | eq | ne | lt | le | gt | ge | xor | shl | shr => exact .direct trivial

theorem paired {kind sp} (ok : ValueRecording c (.mk kind sp)) (form : Paired kind)
    (path : ChildPath i (.job c n (.value (.mk kind sp))) j leaf)
    (gap : Frontier p j leaf) :
    ∃ k f y, k < i ∧ ValueRecording c y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  cases form with
  | logic logic => exact ok.logical logic path gap
  | arithmetic kind same => exact ok.arithmetic kind same path gap
  | chain kind => exact Operand.Chain.throughChain kind ok path gap
  | direct ordinary =>
    obtain ⟨left,right⟩ := ok.binary ordinary
    obtain ⟨k,rfl,steps⟩ := Operand.binaryStep ordinary.other path gap
    rcases steps with ⟨_,tail⟩ | ⟨_,tail⟩
    · exact ⟨k,_,_,Nat.lt_succ_self _,left,tail⟩
    · exact ⟨k,_,_,Nat.lt_succ_self _,right,tail⟩
  | index | range =>
    obtain ⟨left,right⟩ := (by first | exact Operand.indexPair ok | exact Operand.rangePair ok :
      ValueRecording c _ ∧ ValueRecording c _)
    obtain ⟨k,rfl,steps⟩ := Operand.twoStep (by constructor) ⟨_,_,rfl⟩ path gap
    rcases steps with ⟨_,tail⟩ | ⟨_,tail⟩
    · exact ⟨k,_,_,Nat.lt_succ_self _,left,tail⟩
    · exact ⟨k,_,_,Nat.lt_succ_self _,right,tail⟩

theorem lookup {kind sp} (ok : ValueRecording c (.mk kind sp))
    (hc : Check.checkModel g m true = .ok c.st)
    (gap : Frontier p i (.job c n (.value (.mk kind sp))))
    (bad : Child.run i (.job c n (.value (.mk kind sp))) = .error p) :
    CompoundForm kind := by
  have stuck := gap
  cases gap with
  | path form missing loc why => exact False.elim (form.remaining ok hc bad missing why)
  | compound form => exact form
  | record _ _ why =>
    exact (RecordVisit.noDeclarationGap ok.rootSlot (RecordVisit.remaining ok.rootSlot why)).elim
  | emptyType => exact False.elim (ok.checkedValue.noLiteral stuck)
  | nonValue form => exact False.elim (ok.checkedValue.isValue form)
  | missing _ _ why => cases why <;> exact False.elim (ok.scrutinee.2 stuck)

/-- Action predicates use actionCallAt for the first argument. -/
inductive Named : ExprKind → Prop where
  | ordinary {p : _root_.Surface.Path} (enabled : Check.pathText p ≠ "enabled")
      (steps : Check.pathText p ≠ "steps_to") : Named (.call (.mk (.path p) sp) args)
  | specialized {p : _root_.Surface.Path} : Named (.call (.mk (.genericPath p ts (some mem)) sp) args)

theorem Named.children {kind sp k child} (named : Named kind)
    (ok : ValueRecording c (.mk kind sp))
    (edge : ChildEdge i (.job c n (.value (.mk kind sp))) k child) :
    ∃ p args, i = k+1 ∧ Requirements.NamedChild c p args child ∧
      ∀ {name x}, Arg.mk name x ∈ args → ValueRecording c x := by
  cases named with
  | ordinary enabled steps =>
    obtain ⟨lt,need⟩ := Arguments.edgeOf enabled steps edge
    exact ⟨_,_,lt,need,fun hit => Arguments.namedArgument ok enabled steps hit⟩
  | specialized =>
    obtain ⟨lt,need⟩ := Specialized.edgeOf ok.rootSlot edge
    exact ⟨_,_,lt,need,fun hit => Specialized.argument ok hit⟩

theorem callBodyForm {f args s d b w z v}
    (body : (Check.exprBodyAt d (.mk (.call f args) s) w).run b = .ok (v,z))
    (plain : ¬ ActionPredicate.Form (.call f args)) : Named (.call f args) := by
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    cases d with
    | zero => rw [Check.callExprAt] at body; contradiction
    | succ d =>
      rw [Check.callExprAt.eq_def] at body
      dsimp only at body
      split at body
      · rename_i eq
        cases f
        cases eq
        exact .specialized
      split at body
      · rename_i eq
        cases f
        cases eq
        exact .ordinary (fun h => plain (.predicate (.inl h))) (fun h => plain (.predicate (.inr h)))
      contradiction

theorem callForm {f args s d b w z} (run : ValueRun d b (.mk (.call f args) s) w z)
    (plain : ¬ ActionPredicate.Form (.call f args)) : Named (.call f args) := by
  obtain ⟨_,_,body,_⟩ := run.body
  exact callBodyForm body plain

theorem resolvedName {f args s} (ok : ResolutionRoot c (.mk (.call f args) s))
    (plain : ¬ ActionPredicate.Form (.call f args)) : Named (.call f args) := by
  obtain ⟨d,_,_,_,run,_⟩ := ok
  exact callForm run plain

theorem namedOrPredicate {f args s} (ok : RootRecording c (.mk (.call f args) s))
    (plain : ¬ ActionPredicate.Form (.call f args)) : Named (.call f args) :=
  resolvedName ok.resolution plain

/-- Keep the actual unresolved suffix, including the child's exact
context. Only a compound form can still fail locally.
The depth bound permits restarting descent at a checked callee. -/
inductive Remaining (c : ScanCx) (cap j : Nat) (leaf : Child) : Prop where
  | lookup {kind sp n} (ok : ValueRecording c (.mk kind sp))
      (same : leaf = .job c n (.value (.mk kind sp)))
      (notLength : ¬ MethodVisit.Length kind)
      (notPredicate : ¬ ActionPredicate.Form kind)
      (form : CompoundForm kind) :
      Remaining c cap j leaf
  | callee {a : ScanCx} {n mode block k} (lt : k < cap)
      (target : Requirements.CallTarget c.st (.job a n (.block mode block)))
      (path : ChildPath k (.job a n (.block mode block)) j leaf) : Remaining c cap j leaf
  | bound {k key u e adj fuel} (lt : k < cap)
      (stored : c.st.boundExprs.get? key = some (e,u,adj))
      (path : ChildPath k (.job (endpoint c key u) fuel (.value e)) j leaf) : Remaining c cap j leaf
  | constant {k kind sp pos fuel child} (lt : k < cap)
      (ok : ValueRecording c (.mk kind sp)) (form : PathVisit.Form kind pos)
      (edge : PathVisit.Edge c fuel sp pos child)
      (path : ChildPath k child j leaf) : Remaining c cap j leaf

theorem memberChild {cap : Nat} {x y sp k child} (ok : ValueRecording c (.mk (.binary .in_ x y) sp))
    (edge : ChildEdge i (.job c n (.value (.mk (.binary .in_ x y) sp))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier p j leaf)
    (ih : ∀ {f e}, k < i → ValueRecording c e →
      ChildPath k (.job c f (.value e)) j leaf → Remaining c cap j leaf) : Remaining c cap j leaf := by
  obtain ⟨rfl,step⟩ := MemberVisit.edgeOf edge
  obtain ⟨lhs,rhs⟩ := ok.membership
  have source := MemberVisit.source (x := x) rhs
  clear edge
  generalize MemberVisit.right c x y = plan at step source
  have next : ∀ {e f}, ValueRecording c e → ChildPath k (.expected c f e) j leaf →
      Remaining c cap j leaf := by
    intro e f hit tail
    obtain ⟨_,rest⟩ := Operand.expected tail gap
    exact ih (Nat.lt_succ_self _) hit rest
  cases step with
  | left => exact next lhs path
  | lower => cases source with | range hit => exact next (Operand.rangePair hit).1 path
  | upper => cases source with | range hit => exact next (Operand.rangePair hit).2 path
  | @operand flag _ =>
    cases source with
    | operand hit =>
      cases flag
      · exact ih (Nat.lt_succ_self _) hit path
      · exact next hit path
  | entry row =>
    cases source with
    | literal hit =>
      obtain ⟨_,_,item,rest⟩ := CollectionLiteral.itemRecording hit row path gap
      exact ih (Nat.lt_succ_self _) item rest

theorem descend {rs} (ok : ValueRecording c e) (hc : Check.checkModel g m true = .ok c.st)
    (selected : BodyLimits.roots c.st = .ok rs)
    (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier p j leaf) (bad : leaf.run j = .error p) :
    Remaining c i j leaf := by
  suffices ∀ cap, i ≤ cap → Remaining c cap j leaf from this i (Nat.le_refl _)
  intro cap le
  induction i using Nat.strongRecOn generalizing n e with
  | ind i ih =>
    have next : ∀ {k f y}, k < i → ValueRecording c y →
        ChildPath k (.job c f (.value y)) j leaf → Remaining c cap j leaf :=
      fun lt hit tail => ih _ lt hit tail (Nat.le_trans (Nat.le_of_lt lt) le)
    obtain ⟨kind,sp⟩ := e
    by_cases pair : Paired kind
    · obtain ⟨_,_,_,lt,child,rest⟩ := ok.paired pair path gap
      exact next lt child rest
    by_cases conditional : Conditions.Form kind
    · obtain ⟨_,lt,hit⟩ := Conditions.reduce conditional ok path gap
      cases hit with
      | value child tail => exact next lt child tail
      | block body tail =>
        obtain ⟨_,_,_,less,hit,rest⟩ := body.descend tail gap
        exact next (Nat.lt_trans less lt) hit rest
    by_cases length : MethodVisit.Length kind
    · cases length with
      | range len =>
        obtain ⟨lo,hi⟩ := Operand.rangePair (MethodVisit.receiver ok)
        obtain ⟨_,_,lt,tail⟩ := MethodVisit.lengthPath len path gap
        exact tail.elim (next lt lo) (next lt hi)
    by_cases predicate : ActionPredicate.Form kind
    · obtain ⟨_,_,_,lt,step⟩ := ActionPredicate.reduce predicate ok path gap
      rcases step with ⟨origin,run,tail⟩ | ⟨hit,tail⟩
      · obtain ⟨_,_,_,rfl,rfl,edge,rest⟩ := run.dispatch tail gap
        have smaller := Nat.lt_of_succ_lt lt
        have below := Nat.lt_of_lt_of_le smaller le
        rcases run.follow edge rest gap with ⟨miss,_⟩ | ⟨_,_,val,more⟩ | ⟨_,_,_,target,more⟩
        · exact (origin.noFallback selected miss).elim
        · exact next smaller val more
        exact .callee below target more
      exact next lt hit tail
    cases path with
    | here => exact .lookup ok rfl length predicate (ok.lookup hc gap bad)
    | @down _ _ k child _ _ edge rest =>
      by_cases branch : ∃ x xs, kind = .match_ x xs
      · obtain ⟨x,xs,rfl⟩ := branch
        obtain ⟨depth,child⟩ := MatchSlot.source (act := false) edge
        cases depth
        rcases child with ⟨_,rfl⟩ | ⟨_,_,_,_,hit,rfl⟩
        · exact next (Nat.lt_succ_self _) ok.scrutinee.1 rest
        obtain ⟨_,tail⟩ := Operand.expected rest gap
        exact next (Nat.lt_succ_self _) (ValueArms.recorded ok hit) tail
      by_cases form : ValueOperands.Form kind
      · cases form with
        | digits =>
          obtain ⟨_,h⟩ := Operand.edgeOf .digits edge
          cases h
        | index => exact False.elim (pair .index)
        | range => exact False.elim (pair .range)
        | binary other => exact False.elim (pair (.binary other))
        | projection | unary =>
          obtain ⟨_,_,lt,hit,tail⟩ :=
            Operand.Single.step (by constructor) ok (.down edge rest) gap
          exact next lt hit tail
      by_cases member : ∃ l r, kind = .binary .in_ l r
      · obtain ⟨l,r,rfl⟩ := member
        exact memberChild ok edge rest gap next
      by_cases literal : ∃ a : CollectionLiteral, kind = a.kind
      · obtain ⟨rfl,_,rfl,entry⟩ := CollectionLiteral.fromEdge literal edge
        obtain ⟨_,_,item,tail⟩ := CollectionLiteral.itemRecording ok entry rest gap
        exact next (Nat.lt_succ_self _) item tail
      by_cases record : ∃ p ts rows base, kind = .struct p ts rows base
      · obtain ⟨_,_,_,_,rfl⟩ := record
        obtain ⟨rfl,step⟩ := RecordVisit.edgeOf edge
        obtain ⟨_,_,hit,tail⟩ := RecordVisit.descend ok step rest gap
        exact next (Nat.lt_succ_self _) hit tail
      by_cases field : ∃ x f, kind = .field x f
      · obtain ⟨x,f,rfl⟩ := field
        obtain ⟨rfl,step⟩ := FieldVisit.edgeOf edge
        have receiver := FieldVisit.receiver ok
        cases step with
        | direct =>
          obtain ⟨_,tail⟩ := Operand.expected rest gap
          exact next (Nat.lt_succ_self _) receiver tail
        | receiver => exact next (Nat.lt_succ_self _) receiver rest
        | body _ target => exact .callee (Nat.lt_of_succ_le le) target rest
      by_cases method : ∃ x f args, kind = .method x f args
      · obtain ⟨x,f,args,rfl⟩ := method
        obtain ⟨rfl,need⟩ := MethodVisit.edgeOf edge
        cases Requirements.methodChildren need with
        | receiver => exact next (Nat.lt_succ_self _) (MethodVisit.receiver ok) rest
        | lower range len | upper range len =>
          cases x
          cases range
          exact False.elim (length (.range len))
        | actual hit =>
          obtain ⟨_,_,_,arg,tail⟩ := hit.value rest gap
          exact next (Nat.lt_succ_self _) (Arguments.methodArgument ok arg) tail
        | body _ target => exact .callee (Nat.lt_of_succ_le le) target rest
      by_cases call : ∃ f args, kind = .call f args
      · obtain ⟨_,_,rfl⟩ := call
        obtain ⟨_,_,rfl,step,recorded⟩ := (namedOrPredicate ok.rootSlot predicate).children ok edge
        cases step with
        | actual hit =>
          obtain ⟨_,_,_,arg,tail⟩ := hit.value rest gap
          exact next (Nat.lt_succ_self _) (recorded arg) tail
        | value arg => exact next (Nat.lt_succ_self _) (recorded arg) rest
        | body _ target => exact .callee (Nat.lt_of_succ_le le) target rest
      cases edge with
      | branch h =>
        cases h with
        | block => exact False.elim (conditional .block)
        | test | yes | no => exact False.elim (conditional .branch)
        | scrutinee | selected => exact False.elim (branch ⟨_,_,rfl⟩)
      | entry => exact False.elim (literal ⟨_,rfl⟩)
      | operand f => exact False.elim (form f)
      | member => exact False.elim (member ⟨_,_,rfl⟩)
      | record => exact False.elim (record ⟨_,_,_,_,rfl⟩)
      | path f h => exact .constant (Nat.lt_of_succ_le le) ok f h rest
      | compound f need =>
        cases Requirements.binderChild f need field method call with
        | value hit => exact next (Nat.lt_succ_self _) (hit.recorded ok) rest
        | item hit member => exact next (Nat.lt_succ_self _) (Operand.seqItem (hit.recorded ok) member) rest
        | expected hit =>
          obtain ⟨_,tail⟩ := Operand.expected rest gap
          exact next (Nat.lt_succ_self _) (hit.recorded ok) tail
        | block block =>
          obtain ⟨_,_,_,less,hit,tail⟩ := Conditions.BlockRecording.descend (block.recorded ok) rest gap
          exact next (Nat.lt_trans less (Nat.lt_succ_self _)) hit tail
        | bound stored => exact .bound (Nat.lt_of_succ_le le) stored rest

end ValueRecording

variable {g : Graph} {m : String} {st : Check.St} {w : History g m st}
  {rs : BodyLimits.RequestRoots st} {c : ScanCx}
  {i j n : Nat} {child leaf : Child} {err : Problem} {sp pos : Span}

/-- A missing recording cannot stop at the destination wrappers.
The scanner uses the assignment unit and retains the caller's key. -/
theorem PathVisit.Edge.constantChild {source : String}
    (edge : PathVisit.Edge c n sp pos child)
    (selected : BodyLimits.roots st = .ok rs) (history : History g m st)
    (state : c.st = st) (key : c.key = source)
    (path : ChildPath i child j leaf) (gap : Frontier err j leaf) :
    ∃ a : ScanCx, ∃ fuel x, a.st = st ∧ a.key = source ∧ ValueRecording a x ∧
      ChildPath i (.job a fuel (.value x)) j leaf := by
  cases edge with
  | @constant k row x ty _ found assigned _ =>
    obtain ⟨phase⟩ := phases history
    rw [state] at found
    obtain ⟨v⟩ := ConstantRows.committed phase found assigned
    cases path with
    | here => cases gap
    | down edge path =>
      cases edge
      obtain ⟨_,tail⟩ := Operand.expected path gap
      exact ⟨home c k row,_,x,state,key,
        v.recording (c := home c k row) selected assigned state rfl,tail⟩

namespace ValueRecording

/-- The first unresolved lookup, callee or bound after following all
constant definitions. A lookup can now be in a different unit. -/
inductive AfterConstants (st : Check.St) (owner : String) (cap j : Nat) (leaf : Child) : Prop where
  | lookup {a : ScanCx} {kind sp n} (state : a.st = st) (key : a.key = owner)
      (ok : ValueRecording a (.mk kind sp)) (same : leaf = .job a n (.value (.mk kind sp)))
      (notLength : ¬ MethodVisit.Length kind) (notPredicate : ¬ ActionPredicate.Form kind)
      (form : CompoundForm kind) : AfterConstants st owner cap j leaf
  | callee {a : ScanCx} {n mode block k} (lt : k < cap)
      (target : Requirements.CallTarget st (.job a n (.block mode block)))
      (path : ChildPath k (.job a n (.block mode block)) j leaf) : AfterConstants st owner cap j leaf
  | bound {a : ScanCx} {k code u e adj fuel} (lt : k < cap) (state : a.st = st) (key : a.key = owner)
      (stored : st.boundExprs.get? code = some (e,u,adj))
      (path : ChildPath k (.job (endpoint a code u) fuel (.value e)) j leaf) :
      AfterConstants st owner cap j leaf

/-- Follow arbitrary chains of constant reads, including forward
references. Each path edge spends one unit of scanner depth before
the argument and expected-type wrappers, which spend none. -/
theorem constantDescent {source : String} {e}
    (hc : Check.checkModel g m true = .ok st) (selected : BodyLimits.roots st = .ok rs)
    (history : History g m st)
    (state : c.st = st) (key : c.key = source)
    (ok : ValueRecording c e) (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    AfterConstants st source i j leaf := by
  suffices ∀ cap, i ≤ cap → AfterConstants st source cap j leaf from this i (Nat.le_refl _)
  intro cap le
  induction i using Nat.strongRecOn generalizing c n e with
  | ind i ih =>
    have rest : Remaining c i j leaf := by
      subst st
      exact ok.descend hc selected path gap bad
    cases rest with
    | lookup hit same len pred form => exact .lookup state key hit same len pred form
    | callee lt target path =>
      rw [state] at target
      exact .callee (Nat.lt_of_lt_of_le lt le) target path
    | bound lt stored path =>
      rw [state] at stored
      exact .bound (Nat.lt_of_lt_of_le lt le) state key stored path
    | constant lt _ _ edge path =>
      obtain ⟨_,_,_,same,owner,hit,tail⟩ :=
        edge.constantChild selected history state key path gap
      exact ih _ lt same owner hit tail (Nat.le_trans (Nat.le_of_lt lt) le)

end ValueRecording

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
