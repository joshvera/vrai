import Pipeline.Surface.Tr.FragmentMathCheck

/-! # Experimental F0019 / #248, reading scoped operands in source order -/

namespace Pipeline.Surface.Tr.Fragment.BlockMath
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody

open Capture (at_int)

/-- Every first value starts in the parameter context. The continuation
can refer to the resulting integer but cannot see the value's binders. -/
inductive Term (cx : Cx) : SExpr → Tm .empty (Pipeline.Model.selfTy .int) .int → Prop where
  | base {e t} (term : GroupedTerm e t) : Term cx e t
  | add {l r x y} (sp) (a : Term cx l x) (b : Term cx r y) :
      Term cx (.mk (.binary .add l r) sp) (.add x y)
  | sub {l r x y} (sp) (a : Term cx l x) (b : Term cx r y) :
      Term cx (.mk (.binary .sub l r) sp) (.sub x y)
  | block (b : Sequential.Binding) {ss e t q} (body sp : Span) (init : Term cx b.value t)
      (rest : Nested.Ordered (LocalRef.env b.binder.text cx) (cx.bind b.binder.text) ss e
        (τ := .int) q) :
      Term cx (.mk (.block (.mk (b.stmt :: ss) e body)) sp) (.letIn (cx.name b.binder.text) t q)

variable {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st last : St}
  {v : Writes} {i c : Nat} {e : SExpr} {outer : Span}
  {ps qs : TypeWrites} {xs : LocalWrites}

theorem Typed.translate (ok : Typed s h e ps qs xs i) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (loc : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) ps ∨
      (∃ op, leftChain op e = true) ∧ Reads id (NamedLt.bound h last) qs)
    (names : Names (NamedLt.bound h last) xs)
    (fuel : Nat) (depth : 3 * i ≤ fuel) :
    let cx := NamedLt.bound h last
    ∃ t, Term cx e t ∧ tr fuel .empty (Pipeline.Model.selfTy .int) cx e = .ok ⟨.int,t⟩ := by
  have no : NamedLt.Plain (NamedLt.bound h last).st := by
    rw [show (NamedLt.bound h last).st = last from (Witness.Action.context_frame true h last).1]
    exact plain
  induction ok generalizing fuel with
  | base tree small input =>
    obtain ⟨_,term,run⟩ := grouped_translate tree plain scalar input loc safe
      saved names fuel depth
    exact ⟨_,.base term,run⟩
  | @block b ss e ps qs xs i v c body sp _ rest ih =>
    obtain types | ⟨⟨_,bad⟩,_⟩ := saved
    case inr => contradiction
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨_,_,sub,_,inside⟩ := loc.suffix
    have scope := loc.span.trans sub
    obtain ⟨l,_,r,_,tail⟩ := binding_at (b := b) inside
    obtain ⟨later,first⟩ := List.forall_mem_append.mp names
    have saved := (List.forall_mem_append.mp (List.forall_mem_cons.mp types).2).2
    obtain ⟨_,term,run⟩ := ih (raiseLoc scope l) (.inl saved) first j (by omega)
    have empty : Visible [] (Pipeline.Model.selfTy .int) (NamedLt.bound h last) := by simp [Visible]
    obtain ⟨_,order,after⟩ := rest.translate (empty.push b.binder.text) no (scope.trans r)
      tail safe later (j+1) (by omega)
    refine ⟨_,.block b body sp term order,?_⟩
    rw [tr,no.want,trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,after]
    rfl
  | @pair l r ls rs lf rf xs ys a b op sp arith single left right il ir
  | @more l r ls rs lf rf xs ys a b op sp arith single left right il ir =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨u,v⟩ := operands loc
    have splitReads :
        (Reads id (NamedLt.bound h last) ls ∨
          (∃ k, leftChain k l = true) ∧ Reads id (NamedLt.bound h last) lf) ∧
        Reads id (NamedLt.bound h last) rs := by
      have hit := saved.imp_right And.right
      first
      | obtain ⟨sl,sr⟩ := pair_reads hit
        exact ⟨.inl sl,sr⟩
      | obtain ⟨sr,sl⟩ := List.forall_mem_append.mp
          (hit.elim (fun ok => (List.forall_mem_cons.mp ok).2) (fun x => x))
        exact ⟨.inr ⟨⟨op,single⟩,sl⟩,sr⟩
    have locals : Names (NamedLt.bound h last) xs ∧ Names (NamedLt.bound h last) ys := by
      first | exact Mixed.separate names | exact (List.forall_mem_append.mp names).symm
    obtain ⟨y,ty,rhs⟩ := ir v (.inl splitReads.2) locals.2 d (by omega)
    rcases arith with rfl | rfl
    · obtain ⟨x,tx,lhs⟩ := il u splitReads.1 locals.1 d (by omega)
      refine ⟨Tm.add x y,.add _ tx ty,?_⟩
      rw [tr,no.want]
      change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .add l r = _
      rw [trBinary]
      simp only [safe _ (within u),safe _ (within v),at_int d lhs,at_int d rhs]
      rfl
    · obtain ⟨x,tx,lhs⟩ := il u splitReads.1 locals.1 (d+1) (by omega)
      refine ⟨Tm.sub x y,.sub _ tx ty,?_⟩
      rw [tr,no.want]
      change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .sub l r = _
      rw [trBinary]
      simp only [safe _ (within u),safe _ (within v),lhs,Bind.bind,Except.bind,at_int d rhs]
      rfl

theorem predicate (f : Sequential.Form) (tree : Tree f.first.value ps qs xs i)
    (more : Nested.Tree true [f.first.binder.text] f.rest f.test v c) (budget : Budget s h)
    (shape : h.2.body = f.body) (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finishParams (v.types ++ ps) (v.names ++ xs) id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    let cx := NamedLt.bound h last
    let x := f.first.binder.text
    ∃ t q, Term cx f.first.value t ∧
      Nested.Ordered (LocalRef.env x cx) (cx.bind x) f.rest f.test (τ := .bool) q ∧
      statePredFn last .int (fun _ => none) (h.2,0,headerKey h) =
        .ok (Tm.letIn (cx.name x) t q) := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨_,provided⟩ := inputs f tree more shape input placed sig
  obtain ⟨loc,r,sub,_,scope⟩ := f.locations shape placed
  obtain ⟨label,fields,_⟩ := scalar.layout
  obtain ⟨first,resolved,lim⟩ := provided label fields
  specialize lim budget
  obtain ⟨bounds,paths⟩ := ranges f tree more shape placed
  have safe := fun p => written_no_bv bounds ready body plain scalar (p := p)
  have types := (written_types bounds ready body).1
  obtain ⟨hit,names⟩ := List.forall_mem_append.mp (written_names paths ready body).1
  obtain ⟨t,ordered,init⟩ := first.translate plain scalar loc safe
    (.inl (List.forall_mem_append.mp types).2) names 997 (by omega)
  have no : NamedLt.Plain (NamedLt.bound h last).st := by
    rw [show (NamedLt.bound h last).st = last from (Witness.Action.context_frame true h last).1]
    exact plain
  have empty : Visible [] (Pipeline.Model.selfTy .int) (NamedLt.bound h last) := by simp [Visible]
  obtain ⟨q,order,tail⟩ := resolved.translate (empty.push f.first.binder.text) no sub scope safe hit
    998 (by omega)
  have count : h.2.selfParam.toList.length + h.2.params.length = 1 := by
    have params := sig.2.2
    unfold Params at params
    split at params
    · rename_i absent empty
      simp [parameterTypes, absent, empty] at arity
    · rename_i self empty
      rw [self, empty]; rfl
    · rename_i _ _ _ absent one
      rw [absent, one]; rfl
    · contradiction
  have checked : (NamedLt.context h last).checkedState h.2 = .ok (NamedLt.bound h last) := by
    simp only [Cx.checkedState,NamedLt.context,plain.effects]; rfl
  unfold NamedLt.context at checked
  refine ⟨t,q,ordered,order,?_⟩
  simp only [statePredFn,count,beq_self_eq_true,↓reduceIte,shape,Sequential.Form.body,checked,Bind.bind,Except.bind]
  change trBlockAt 1000 .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .bool
    (f.first.stmt :: f.rest) f.test = _
  rw [trBlockAt,trBlock.eq_def]
  simp only [Sequential.Binding.stmt,trLetValue,init,Bind.bind,Except.bind,tail]
  rfl

end Pipeline.Surface.Tr.Fragment.BlockMath
