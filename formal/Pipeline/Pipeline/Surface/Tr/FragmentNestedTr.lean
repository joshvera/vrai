import Pipeline.Surface.Tr.FragmentNestedCheck

/-! # Experimental F0019 / #248, translating inner scopes and their continuations -/

namespace Pipeline.Surface.Tr.Fragment.Nested
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody

variable {cx : Cx} {Γ : TyEnv} {ns : List String} {ss : List SStmt} {e : SExpr} {w : Writes}
  {c a d : Nat} {outer p : Span} {pred : Bool}

/-- Inner binders are confined to the value term. The body sees its
own result binder over the original context and type environment. -/
inductive Ordered : (Γ : TyEnv) → Cx → List SStmt → SExpr → {τ : TypedTLA.Ty} →
    Tm .empty Γ τ → Prop where
  | test {Γ cx e t} (cmp : Sequential.Comparison Γ cx e t) : Ordered Γ cx [] e t
  | value {Γ cx e t} (tree : Sequential.Term Γ cx e t) : Ordered Γ cx [] e t
  | step (b : Sequential.Binding) {Γ cx ss e i τ t}
      (init : Sequential.Term Γ cx b.value i)
      (rest : Ordered (Γ.extend (cx.name b.binder.text) .int) (cx.bind b.binder.text) ss e (τ := τ) t) :
      Ordered Γ cx (b.stmt :: ss) e (.letIn (cx.name b.binder.text) i t)
  | inner (b : Sequential.Binding) {Γ cx ss e i τ t stmt more tail block sp}
      (shape : b.value = .mk (.block (.mk (stmt :: more) tail block)) sp)
      (init : Ordered Γ cx (stmt :: more) tail (τ := .int) i)
      (rest : Ordered (Γ.extend (cx.name b.binder.text) .int) (cx.bind b.binder.text) ss e (τ := τ) t) :
      Ordered Γ cx (b.stmt :: ss) e (.letIn (cx.name b.binder.text) i t)

def output (pred : Bool) : TypedTLA.Ty := if pred then .bool else .int

theorem Checked.translate (ok : Checked pred ns ss e w c) (visible : Visible ns Γ cx)
    (plain : NamedLt.Plain cx.st) (sub : Syntax.Inside outer p) (loc : Syntax.SuffixAt d p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (names : Names cx w.names)
    (fuel : Nat) (depth : c + 50 ≤ fuel) :
    ∃ t, Ordered Γ cx ss e (τ := output pred) t ∧
      trBlock fuel .empty Γ cx ss e = .ok ⟨output pred,t⟩ := by
  induction ok generalizing Γ cx p d fuel with
  | test cmp small hit =>
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨t,order,run⟩ := comparison cmp visible plain (raiseLoc sub loc.nil) safe ⟨hit,names⟩ j
      (by omega)
    refine ⟨t,.test order,?_⟩
    rw [trBlock.eq_def]
    exact run
  | value tree small hit =>
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨t,order,run⟩ := Sequential.translate tree visible plain (raiseLoc sub loc.nil)
      safe ⟨hit,names⟩ j (by omega)
    refine ⟨t,.value order,?_⟩
    rw [trBlock.eq_def]
    exact run
  | @step b pred ns ss e u v flat n c tree small hit _ ih =>
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,_,inside,_,r⟩ := binding_at (b := b) loc
    obtain ⟨rest,init⟩ := List.forall_mem_append.mp names
    obtain ⟨i,term,run⟩ := Sequential.translate tree visible plain (raiseLoc sub l) safe
      ⟨hit,init⟩ j (by omega)
    obtain ⟨t,order,tail⟩ := ih (visible.push b.binder.text) plain (sub.trans inside) r safe rest (j+1)
      (by omega)
    refine ⟨_,.step b term order,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,tail]
    rfl
  | @inner b pred ns ss e u v i c stmt more tail block sp shape _ _ ii ir =>
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨l,_,inside,_,r⟩ := binding_at (b := b) loc
    rw [shape] at l
    obtain ⟨_,_,span,_,body⟩ := l.suffix
    obtain ⟨rest,init⟩ := List.forall_mem_append.mp names
    obtain ⟨t,term,run⟩ := ii visible plain (sub.trans (l.span.trans span)) body safe init j (by omega)
    have value : tr (j+1) .empty Γ cx b.value = .ok ⟨.int,t⟩ := by
      rw [shape,tr,plain.want]
      exact run
    obtain ⟨q,order,after⟩ := ir (visible.push b.binder.text) plain (sub.trans inside) r safe rest
      (j+2) (by omega)
    refine ⟨_,.inner b shape term order,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,value,Bind.bind,Except.bind,after]
    rfl

variable (f : Sequential.Form) {s : Schema} {h : Header} {hs : List Header} {id : Nat}
  {st last : St} {ps qs : TypeWrites} {xs : LocalWrites}

theorem predicate (tree : GroupedOperand f.first.value ps qs xs a)
    (more : Tree true [f.first.binder.text] f.rest f.test w c) (budget : Budget s h)
    (shape : h.2.body = f.body) (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finishParams (w.types ++ ps) (w.names ++ xs) id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    let c := NamedLt.bound h last
    let x := f.first.binder.text
    ∃ t q, GroupedTerm f.first.value t ∧
      Ordered (LocalRef.env x c) (c.bind x) f.rest f.test (τ := .bool) q ∧
      statePredFn last .int (fun _ => none) (h.2,0,headerKey h) =
        .ok (Tm.letIn (c.name x) t q) := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨a,depth,provided⟩ := inputs f tree more shape input placed sig
  obtain ⟨loc,r,sub,_,scope⟩ := f.locations shape placed
  obtain ⟨label,fields,_⟩ := scalar.layout
  obtain ⟨resolved,lim⟩ := provided label fields
  specialize lim budget
  obtain ⟨ranges,paths⟩ := ranges f tree more shape placed
  have safe := fun p => written_no_bv ranges ready body plain scalar (p := p)
  have types := (written_types ranges ready body).1
  obtain ⟨hit,names⟩ := List.forall_mem_append.mp (written_names paths ready body).1
  obtain ⟨t,ordered,init⟩ := grouped_translate tree plain scalar a loc safe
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

end Pipeline.Surface.Tr.Fragment.Nested
