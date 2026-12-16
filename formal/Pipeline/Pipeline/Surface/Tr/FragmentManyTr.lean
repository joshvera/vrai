import Pipeline.Surface.Tr.FragmentManyCheck

/-! # Experimental F0019 / #248, translation through inner statement lists -/

namespace Pipeline.Surface.Tr.Fragment.Many
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open Capture (at_int)

variable {s : Schema} {h : Header} {hs : List Header} {id n i : Nat} {st last : St}
  {ps qs : TypeWrites} {xs : LocalWrites} {w u v flat : Writes} {ns : List String}
  {ss : List SStmt} {l r e : SExpr} {p outer : Span} {cx : Cx} {Γ : TyEnv}

open Scope (VisibleAt Seen Available resolved origin)

variable {k : Option (List SStmt)}

/-- All subterms read the final recordings. Only the remaining statements
and tail see the extension of the current lexical environment. -/
theorem Layer.translate (tree : Layer (resolved s h) k ns e w flat n) {id : Nat} :
    Cases k (∀ {Γ cx}, VisibleAt h ns Γ cx → NamedLt.Plain cx.st → Scalar s id cx.st →
      Syntax.Located outer e → (∀ p, Syntax.Inside outer p → bvAt cx p = none) →
      Available id cx e w flat → ∀ fuel, 3 * n ≤ fuel →
      ∃ t : Tm .empty Γ .int, tr fuel .empty Γ cx e = .ok ⟨.int,t⟩)
    (fun ss => ∀ {Γ cx}, VisibleAt h ns Γ cx → NamedLt.Plain cx.st → Scalar s id cx.st →
      ∀ {d p}, Syntax.Inside outer p → Syntax.SuffixAt d p ss e →
      (∀ p, Syntax.Inside outer p → bvAt cx p = none) → Seen id cx w →
      ∀ fuel, 3 * n + 1 ≤ fuel →
      ∃ t : Tm .empty Γ .int, trBlock fuel .empty Γ cx ss e = .ok ⟨.int,t⟩) := by
  induction tree with
  | base old =>
    intro Γ cx env plain scalar ok safe saved fuel depth
    exact old.translate env plain scalar ok safe saved fuel depth
  | block body sp _ ih =>
    intro Γ cx env plain scalar ok safe saved fuel depth
    obtain seen | ⟨⟨_,bad⟩,_⟩ := saved
    case inr => contradiction
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨_,_,sub,_,inside⟩ := ok.suffix
    obtain ⟨x,visited⟩ := ih env plain scalar (ok.span.trans sub) inside safe seen.tail j (by omega)
    refine ⟨x,?_⟩
    rw [tr,plain.want]
    exact visited
  | last _ _ ih =>
    intro Γ cx env plain scalar d p sub loc safe saved fuel depth
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨x,run⟩ := ih env plain scalar (raiseLoc sub loc.nil) safe (.inl saved) j (by omega)
    refine ⟨x,?_⟩
    rw [trBlock.eq_def]
    exact run
  | step b _ _ _ il ir =>
    intro Γ cx env plain scalar d p sub loc safe saved fuel depth
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,_,inside,_,r⟩ := binding_at (b := b) loc
    obtain ⟨i,run⟩ := il env plain scalar (raiseLoc sub l) safe (.inl saved.seq.1) j (by omega)
    obtain ⟨t,tail⟩ := ir (env.push b.binder.text) plain scalar (sub.trans inside) r safe
      saved.seq.2 (j+1) (by omega)
    refine ⟨Tm.letIn (cx.name b.binder.text) i t,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,tail]
    rfl
  | @pair _ l r u v lf rf a b op sp arith single left right il ir
  | @more _ l r u v lf rf a b op sp arith single left right il ir =>
    intro Γ cx env plain scalar ok safe saved fuel depth
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨a,b⟩ := operands ok
    have hits : Available id cx l u lf ∧ Seen id cx v := by
      first
      | have both : Seen id cx u ∧ Seen id cx v := by
          rcases saved with all | ⟨_,flat⟩
          · exact all.tail.pair
          · unfold first at flat
            split at flat
            · exact flat.seq
            · exact flat.pair
        exact ⟨.inl both.1,both.2⟩
      | have both : Seen id cx (lf.thenWrite v) := saved.elim (fun h => h.tail) And.right
        exact ⟨.inr ⟨⟨_,single⟩,both.seq.1⟩,both.seq.2⟩
    obtain ⟨j,rhs⟩ := ir env plain scalar b safe (.inl hits.2) d (by omega)
    rcases arith with rfl | rfl
    · obtain ⟨i,lhs⟩ := il env plain scalar a safe hits.1 d (by omega)
      refine ⟨Tm.add i j,?_⟩
      rw [tr,plain.want]
      change trBinary (d+2) .empty Γ cx .add l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),at_int d lhs,at_int d rhs]
      rfl
    · obtain ⟨i,lhs⟩ := il env plain scalar a safe hits.1 (d+1) (by omega)
      refine ⟨Tm.sub i j,?_⟩
      rw [tr,plain.want]
      change trBinary (d+2) .empty Γ cx .sub l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),lhs,Bind.bind,Except.bind,at_int d rhs]
      rfl

theorem Test.translate (test : Test ns (resolved s h) e w n)
    (env : VisibleAt h ns Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (ok : Syntax.Located outer e) (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (saved : Seen id cx w) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, tr fuel .empty Γ cx e = .ok ⟨.bool,t⟩ := by
  cases test with
  | @compare l r u v lf rf a b op sp cmp left right =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨a,b⟩ := operands ok
    obtain ⟨hl,hr⟩ := saved.tail.pair
    obtain ⟨j,rhs⟩ := right.translate env plain scalar b safe (.inl hr) d (by omega)
    rcases cmp with rfl | ⟨rfl,_⟩
    · obtain ⟨i,lhs⟩ := left.translate env plain scalar a safe (.inl hl) d (by omega)
      refine ⟨Tm.lt i j,?_⟩
      rw [tr,plain.want]
      change trBinary (d+2) .empty Γ cx .lt l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),at_int d lhs,at_int d rhs]
      rfl
    · obtain ⟨i,lhs⟩ := left.translate env plain scalar a safe (.inl hl) (d+1) (by omega)
      refine ⟨Tm.eq i j,?_⟩
      rw [tr,plain.want]
      change trBinary (d+2) .empty Γ cx .eq l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),lhs,Bind.bind,Except.bind,at_int d rhs]
      rfl

theorem Checked.translate (ok : Checked s h ns ss e w n)
    (env : VisibleAt h ns Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (sub : Syntax.Inside outer p) (loc : Syntax.Suffix p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx w)
    (fuel : Nat) (depth : 3 * n + 1 ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, trBlock fuel .empty Γ cx ss e = .ok ⟨.bool,t⟩ := by
  induction ok generalizing Γ cx p fuel with
  | done test =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨t,run⟩ := test.translate env plain scalar (raiseLoc sub loc.nil) safe saved d (by omega)
    refine ⟨t,?_⟩
    rw [trBlock.eq_def]
    exact run
  | step b tree _ ih =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,q,inside,_,r⟩ := binding_location (b := b) loc
    obtain ⟨i,run⟩ := tree.translate env plain scalar (raiseLoc sub l) safe (.inl saved.seq.1)
      d (by omega)
    obtain ⟨t,tail⟩ := ih (env.push b.binder.text) plain scalar (sub.trans inside) r safe
      saved.seq.2 (d+1) (by omega)
    refine ⟨Tm.letIn (cx.name b.binder.text) i t,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,tail]
    rfl

theorem predicate (f : Sequential.Form) (tree : BlockMath.Tree f.first.value ps qs xs i)
    (more : Tree [f.first.binder.text] f.rest f.test v) (budget : Budget s h)
    (shape : h.2.body = f.body) (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finishParams (v.types ++ ps) (v.names ++ xs) id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨_,provided⟩ := inputs f tree more shape input placed sig
  obtain ⟨loc,r,sub,_,scope⟩ := f.locations shape placed
  obtain ⟨label,fields,_⟩ := scalar.layout
  obtain ⟨first,_,rest,lim⟩ := provided label fields
  specialize lim budget
  obtain ⟨bounds,paths⟩ := ranges f tree more shape placed
  have safe := fun p => written_no_bv bounds ready body plain scalar (p := p)
  obtain ⟨keep,types⟩ := List.forall_mem_append.mp (written_types bounds ready body).1
  obtain ⟨hit,names⟩ := List.forall_mem_append.mp (written_names paths ready body).1
  obtain ⟨t,_,init⟩ := first.translate plain scalar loc safe (.inl types) names 997 (by omega)
  have state : (NamedLt.bound h last).st = last := (Witness.Action.context_frame true h last).1
  obtain ⟨q,tail⟩ := rest.translate ((origin h last).push f.first.binder.text)
    (show NamedLt.Plain (NamedLt.bound h last).st by rw [state]; exact plain)
    (show Scalar s id (NamedLt.bound h last).st by rw [state]; exact scalar)
    sub scope safe ⟨keep,hit⟩ 998 (by omega)
  let c := NamedLt.bound h last
  let x := f.first.binder.text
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
  refine ⟨Tm.letIn (c.name x) t q,?_⟩
  simp only [statePredFn,count,beq_self_eq_true,↓reduceIte,shape,Sequential.Form.body,checked,Bind.bind,Except.bind]
  change trBlockAt 1000 .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .bool
    (f.first.stmt :: f.rest) f.test = _
  rw [trBlockAt,trBlock.eq_def]
  simp only [Sequential.Binding.stmt,trLetValue,init,Bind.bind,Except.bind,tail]
  rfl

end Pipeline.Surface.Tr.Fragment.Many
