import Pipeline.Surface.Tr.FragmentScopeCheck

/-! # Experimental F0019 / #248, translating mixed operands under earlier bindings -/

namespace Pipeline.Surface.Tr.Fragment.Scope
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open Capture (at_int)

variable {s : Schema} {h : Header} {hs : List Header} {id n i : Nat} {st last : St}
  {ps qs : TypeWrites} {xs : LocalWrites} {w u v flat : Writes} {ns : List String}
  {ss : List SStmt} {l r e : SExpr} {p outer : Span} {cx : Cx} {Γ : TyEnv}

/-- A local shadows a named parameter, but not the state variable
to which a still accessible parameter or receiver translates. -/
structure VisibleAt (h : Header) (ns : List String) (Γ : TyEnv) (cx : Cx) : Prop where
  locals : Visible ns Γ cx
  state : Γ "self" = some .int
  receiver : h.2.selfParam.isSome = true → cx.self = some "self"
  param : ∀ x, x ∉ ns → h.2.selfParam = none → ∀ y ty pos,
    h.2.params = [.mk y ty pos] → x = y.text → cx.locals.lookup x = some "self"

theorem origin (h : Header) (last : St) :
    VisibleAt h [] (Pipeline.Model.selfTy .int) (NamedLt.bound h last) := by
  refine ⟨by simp [Visible],rfl,?_,?_⟩
  · intro has
    obtain ⟨_,present⟩ := Option.isSome_iff_exists.mp has
    simp [NamedLt.bound,Cx.bindState,present]
  · intro x _ absent y ty pos one same
    simp [NamedLt.bound,Cx.bindState,Cx.bindVar,absent,one,same]

theorem VisibleAt.push (env : VisibleAt h ns Γ cx) (x : String) :
    VisibleAt h (x :: ns) (Γ.extend (cx.name x) .int) (cx.bind x) := by
  refine ⟨env.locals.push x,?_,env.receiver,?_⟩
  · simp [TyEnv.extend,env.state]
  · intro y missing absent z ty pos one same
    obtain ⟨ne,free⟩ := not_or.mp (mt List.mem_cons.mpr missing)
    simp only [Cx.bind,Cx.bindVar,List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
    exact env.param y free absent z ty pos one same

def Seen (id : Nat) (cx : Cx) (w : Writes) :=
  Reads id cx w.types ∧ Names cx w.names

theorem Seen.seq (seen : Seen id cx (u.thenWrite v)) : Seen id cx u ∧ Seen id cx v := by
  obtain ⟨a,b⟩ := List.forall_mem_append.mp seen.1
  obtain ⟨c,d⟩ := List.forall_mem_append.mp seen.2
  exact ⟨⟨b,d⟩,a,c⟩

theorem Seen.pair (seen : Seen id cx (visits l r u v)) : Seen id cx u ∧ Seen id cx v := by
  unfold visits at seen
  split at seen
  · exact seen.seq.symm
  · exact seen.seq

theorem Seen.tail {sp k} (seen : Seen id cx (w.mark sp k)) : Seen id cx w :=
  ⟨(List.forall_mem_cons.mp seen.1).2,seen.2⟩

theorem VisibleAt.base (env : VisibleAt h ns Γ cx) {ref : FieldCopy.Base}
    (valid : BaseOK h ref) (free : ∀ z ∈ ref.paths, z.2 ∉ ns)
    (plain : NamedLt.Plain cx.st) (names : Names cx ref.paths) (d : Nat) (base : Span) :
    tr (d+2) .empty Γ cx (.mk ref.kind base) =
      .ok ⟨.int,⟨.var "self",.var env.state⟩⟩ := by
  have varOk : Tm.var (Φ := .empty) (Γ := Γ) "self" =
      .ok ⟨.int,⟨.var "self",.var env.state⟩⟩ := by
    unfold Tm.var
    split <;> rename_i he <;> rw [env.state] at he
    · cases he; rfl
    · contradiction
  cases ref with
  | receiver =>
    rw [FieldCopy.Base.kind,tr,plain.want]
    simp only [env.receiver valid]
    exact varOk
  | named use path =>
    obtain ⟨absent,x,ty,pos,one,same⟩ := valid
    have res : cx.res path = .ok (.local_ use.text) := by
      have hit : cx.resAtRec cx.unit path = some (.local_ use.text) := names _ (.head _)
      rw [Cx.res,hit]; rfl
    have found := env.param use.text (free _ (.head _)) absent x ty pos one same
    rw [FieldCopy.Base.kind,tr,plain.want]
    simp only [trPath,Bind.bind,Except.bind,res,found]
    exact varOk

/-- A flattened left prefix omits its binary span, but not the base
type of any projection. Both the reads and the names may be reordered. -/
def Available (id : Nat) (cx : Cx) (e : SExpr) (w flat : Writes) :=
  Seen id cx w ∨ (∃ op, leftChain op e = true) ∧ Seen id cx flat

theorem Number.translate (tree : Number (resolved s h ns) e w flat n)
    (env : VisibleAt h ns Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (ok : Syntax.Located outer e) (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (saved : Available id cx e w flat) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty Γ .int, tr fuel .empty Γ cx e = .ok ⟨.int,t⟩ := by
  induction tree generalizing fuel with
  | use r mem =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨found,ty⟩ := env.locals r.use.text mem
    obtain hit | ⟨⟨_,bad⟩,_⟩ := saved
    · exact ⟨_,Sequential.read r d plain hit.2 found ty⟩
    · contradiction
  | lit v sp =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    refine ⟨Tm.intLit v,?_⟩
    rw [tr,plain.want]
    simp only [safe _ ok.span]
    rfl
  | negative v p sp =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    refine ⟨Tm.intLit (-v),?_⟩
    rw [tr,plain.want]
    simp only [safe _ ok.span]
    rfl
  | field ref base f sp hit =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+4 := ⟨fuel-4,by omega⟩
    obtain ⟨valid,slot⟩ := hit.1.field ok scalar
    have layout : Witness.Action.FieldLayout id cx s.state f.text := ⟨plain,slot⟩
    obtain seen | ⟨⟨_,bad⟩,_⟩ := saved
    · exact ⟨_,Witness.Action.project_field (d+2) sp layout rfl
        (seen.1 _ (.tail _ (.head _))) (env.base valid hit.2 plain seen.2 d base)⟩
    · contradiction
  | @pair l r u v lf rf a b op sp arith single left right il ir
  | @more l r u v lf rf a b op sp arith single left right il ir =>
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
    obtain ⟨j,rhs⟩ := ir b (.inl hits.2) d (by omega)
    rcases arith with rfl | rfl
    · obtain ⟨i,lhs⟩ := il a hits.1 d (by omega)
      refine ⟨Tm.add i j,?_⟩
      rw [tr,plain.want]
      change trBinary (d+2) .empty Γ cx .add l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),at_int d lhs,at_int d rhs]
      rfl
    · obtain ⟨i,lhs⟩ := il a hits.1 (d+1) (by omega)
      refine ⟨Tm.sub i j,?_⟩
      rw [tr,plain.want]
      change trBinary (d+2) .empty Γ cx .sub l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),lhs,Bind.bind,Except.bind,at_int d rhs]
      rfl

theorem Test.translate (test : Test ns (resolved s h ns) e w n)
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

theorem Checked.translateAt {level : Nat} (ok : Checked s h ns ss e w)
    (env : VisibleAt h ns Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (sub : Syntax.Inside outer p) (loc : Syntax.SuffixAt level p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx w)
    (fuel : Nat) (depth : ss.length + 50 ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, trBlock fuel .empty Γ cx ss e = .ok ⟨.bool,t⟩ := by
  induction ok generalizing Γ cx p fuel with
  | done test small =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨t,run⟩ := test.translate env plain scalar (raiseLoc sub loc.nil) safe saved d (by omega)
    refine ⟨t,?_⟩
    rw [trBlock.eq_def]
    exact run
  | step b tree small _ ih =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,q,inside,_,r⟩ := binding_at (b := b) loc
    obtain ⟨i,run⟩ := tree.translate env plain scalar (raiseLoc sub l) safe (.inl saved.seq.1)
      d (by omega)
    obtain ⟨t,tail⟩ := ih (env.push b.binder.text) plain scalar (sub.trans inside) r safe
      saved.seq.2 (d+1) (by simp only [List.length_cons] at depth; omega)
    refine ⟨Tm.letIn (cx.name b.binder.text) i t,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,tail]
    rfl

theorem Checked.translate (ok : Checked s h ns ss e w)
    (env : VisibleAt h ns Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (sub : Syntax.Inside outer p) (loc : Syntax.Suffix p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx w)
    (fuel : Nat) (depth : ss.length + 50 ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, trBlock fuel .empty Γ cx ss e = .ok ⟨.bool,t⟩ :=
  ok.translateAt env plain scalar sub loc safe saved fuel depth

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
  obtain ⟨first,rest,lim⟩ := provided label fields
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

end Pipeline.Surface.Tr.Fragment.Scope
