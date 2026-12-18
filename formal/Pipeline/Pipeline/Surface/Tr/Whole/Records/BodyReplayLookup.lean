import Pipeline.Surface.Tr.Whole.Records.BodyBinderLookup
import Pipeline.Surface.Tr.Whole.Records.BodyReplayBinder

/-! F0019, #440. Isolate a missing lookup at a repeated expression.
A type-domain edge switches to the bound writer even when reached
from a receiver checked twice in another callable. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Problem)
variable {g : Graph} {m : String} {c : ScanCx} {kind : ExprKind} {s : Span}
  {i j n : Nat} {child leaf : Child} {err : Problem}

theorem ChildPath.depthLE (path : ChildPath i child j leaf) : j ≤ i := by
  induction path with
  | here => exact Nat.le_refl _
  | down edge _ ih => exact Nat.le_trans ih (by cases edge <;> simp)

/-- Keep the exact requirement and its reported location. The two
special forms have only child edges after successful checking. -/
structure CompoundLookup (c : ScanCx) (n : Nat) (kind : ExprKind) (s : Span) (err : Problem) : Prop where
  root : RootRecording c (.mk kind s)
  form : CompoundForm kind
  notLength : ¬ MethodVisit.Length kind
  notPredicate : ¬ ActionPredicate.Form kind
  missing : ∃ pos, Located c pos err ∧ (Requirements.forValue c n s kind).issue pos .missingRecord

theorem StatementSlot.Replayed.lookup (twice : StatementSlot.Replayed c (.mk kind s))
    (hc : Check.checkModel g m true = .ok c.st)
    (gap : Frontier err i (.job c n (.value (.mk kind s))))
    (bad : Child.run i (.job c n (.value (.mk kind s))) = .error err) :
    CompoundLookup c n kind s err := by
  have root := twice.rootAtFrontier hc gap bad
  have short : ¬ MethodVisit.Length kind := by
    intro len
    cases len with
    | range name =>
      obtain ⟨_,_,lt,lower | upper⟩ := MethodVisit.lengthPath name .here gap
      · exact Nat.not_lt_of_ge lower.depthLE lt
      exact Nat.not_lt_of_ge upper.depthLE lt
  have plain : ¬ ActionPredicate.Form kind := by
    intro pred
    obtain ⟨_,_,_,lt,step⟩ := twice.predicate root pred .here gap
    rcases step with ⟨_,_,path⟩ | ⟨_,path⟩ <;> exact Nat.not_lt_of_ge path.depthLE lt
  have stuck := gap
  cases gap with
  | compound form _ loc why => exact ⟨root,form,short,plain,_,loc,why⟩
  | path form miss _ why => exact False.elim (twice.pathRemaining form hc bad miss why)
  | record _ _ why =>
    exact (RecordVisit.noDeclarationGap root (RecordVisit.remaining root why)).elim
  | emptyType => exact False.elim (root.checkedValue.noLiteral stuck)
  | nonValue form => exact False.elim (root.checkedValue.isValue form)
  | missing _ _ why => cases why <;> exact False.elim (twice.scrutinee.2 hc stuck bad)

/-- An integer has no recursive value edge and no missing-record
requirement. This also excludes folded exclusive endpoints. -/
theorem ChildPath.nonliteral {e : Expr}
    (path : ChildPath i (.job c n (.value e)) j leaf) (gap : Frontier err j leaf) :
    ∀ k pos, e ≠ .mk (.int k) pos := by
  rintro k pos rfl
  cases path with
  | here =>
    generalize eq : ExprKind.int k = form at gap
    cases gap with
    | compound other | nonValue other | path other | missing _ _ other =>
      cases other <;> contradiction
    | emptyType =>
      rename_i lit _ _ _
      cases lit with
      | values shape => cases shape <;> contradiction
      | pairs => contradiction
    | record => contradiction
  | down edge _ =>
    generalize eq : ExprKind.int k = form at edge
    cases edge with
    | branch other | path other | compound other | operand other =>
      cases other <;> contradiction
    | entry =>
      rename_i lit _
      cases lit with
      | values shape => cases shape <;> contradiction
      | pairs => contradiction
    | member | record => contradiction

/-- The unit, resolution owner, substitution and Self type come from
the first writer of this key. They can all differ from the caller. -/
def CheckedEndpoint (a : ScanCx) (e : Expr) : Prop :=
  ∃ d b v z, BodyHistory.Stable b a.st ∧ b.cur = a.unit ∧
    BodyHistory.Pass.modeBits a.st = BodyHistory.Pass.modeBits b ∧
    (Check.exprAt d e (some .int)).run {b with body := Check.freshBody (.const false)} = .ok (v,z) ∧
    a.key = (if z.inMono || z.synthetic then z.within.getD "" else "") ∧
    a.source.get = some {a.st with tySubst := z.tySubst, selfTy? := z.selfTy?}

theorem ChildPath.boundSource {key u e adj}
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j leaf)
    (hc : Check.checkModel g m true = .ok c.st)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (gap : Frontier err j leaf) : CheckedEndpoint (endpoint c key u) e := by
  obtain ⟨d,b,v,z,name,start,unit,flags,run,scope⟩ :=
    (endpointSource hc stored).computed (path.nonliteral gap)
  refine ⟨d,b,v,z,start,unit,flags,run,?_⟩
  simp only [endpoint,Check.St.boundOwner,Check.St.boundContext,scope,Check.St.boundInfo]
  exact ⟨rfl,rfl⟩

inductive LookupSource (c : ScanCx) (loc : Span) : ExprKind → Prop where
  | field {f : Ident} (gap : Requirements.CallGap c f.span loc) : LookupSource c loc (.field x f)
  | method {f : Ident} (gap : Requirements.CallGap c f.span loc) :
      LookupSource c loc (.method x f args)
  | call {p : _root_.Surface.Path} {x : Expr} (head : (∃ sp, x = .mk (.path p) sp) ∨
      ∃ sp ts mem, x = .mk (.genericPath p ts (some mem)) sp)
      (gap : Requirements.CallGap c p.span loc) : LookupSource c loc (.call x args)
  | setOf (gap : Requirements.BinderGap c bs loc) : LookupSource c loc (.setOf x bs filter)
  | seqOf (gap : Requirements.BinderGap c bs loc) : LookupSource c loc (.seqOf x bs filter)
  | mapOf (gap : Requirements.BinderGap c bs loc) : LookupSource c loc (.mapOf key x bs)
  | quant (gap : Requirements.BinderGap c bs loc) : LookupSource c loc (.quant q bs body)

theorem CompoundLookup.source (lookup : CompoundLookup c n kind s err) :
    ∃ loc, Located c loc err ∧ LookupSource c loc kind := by
  obtain ⟨root,form,_,plain,loc,address,issue⟩ := lookup
  refine ⟨loc,address,?_⟩
  cases form with
  | field => exact .field (Requirements.fieldGap issue)
  | method => exact .method (Requirements.methodGap issue)
  | call =>
    cases ValueRecording.namedOrPredicate root plain with
    | ordinary => exact .call (.inl ⟨_,rfl⟩) (Requirements.callGap (.inl ⟨_,rfl⟩) issue)
    | specialized => exact .call (.inr ⟨_,_,_,rfl⟩) (Requirements.callGap (.inr ⟨_,_,_,rfl⟩) issue)
  | setOf => exact .setOf (Requirements.projectGap (s := s) (seq := false) issue)
  | seqOf => exact .seqOf (Requirements.projectGap (s := s) (seq := true) issue)
  | mapOf => exact .mapOf (Requirements.mapGap issue)
  | quant => exact .quant (Requirements.quantGap issue)

/-- A repeated binder either keeps both visits or switches to a
checked expression in the range declaration's own environment. -/
theorem StatementSlot.Replayed.binderFailure {e} (twice : StatementSlot.Replayed c e)
    (hc : Check.checkModel g m true = .ok c.st)
    (route : Requirements.BinderChild c e child)
    (path : ChildPath i child j leaf) (gap : Frontier err j leaf) :
    (∃ k fuel x, k ≤ i ∧ StatementSlot.Replayed c x ∧ ChildPath k (.job c fuel (.value x)) j leaf) ∨
      ∃ key u x adj fuel, c.st.boundExprs.get? key = some (x,u,adj) ∧
        CheckedEndpoint (endpoint c key u) x ∧
        ChildPath i (.job (endpoint c key u) fuel (.value x)) j leaf := by
  rcases twice.binderPath hc route path gap with next | ⟨_,_,_,_,_,stored,tail⟩
  · exact .inl next
  exact .inr ⟨_,_,_,_,_,stored,tail.boundSource hc stored gap,tail⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
