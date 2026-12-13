import Pipeline.Surface.Tr.FragmentSeqCheck

/-! # Experimental F0019 / #248, translating sequential integer bindings -/

namespace Pipeline.Surface.Tr.Fragment.Sequential
open _root_.Surface _root_.Surface.Check TypedTLA Mixed CoveredBody
open Capture (at_int)
open LocalTail

variable {l r e : SExpr} {w u v lf rf : Writes} {n a b : Nat} {x : String} {cx : Cx}
  {outer p : Span} {ns : List String} {Γ : TyEnv}


/-- A name may have several bindings. All visible occurrences of an
integer name translate to the same variable in the current environment. -/
def Visible (ns : List String) (Γ : TyEnv) (cx : Cx) :=
  ∀ y ∈ ns, cx.locals.lookup y = some (cx.name y) ∧ Γ (cx.name y) = some .int

theorem Visible.push (a : Visible ns Γ cx) (z : String) :
    Visible (z :: ns) (Γ.extend (cx.name z) .int) (cx.bind z) := by
  intro y mem
  change ((z,cx.name z) :: cx.locals).lookup y = some (cx.name y) ∧
    Γ.extend (cx.name z) .int (cx.name y) = some .int
  by_cases eq : y = z
  · simp [eq,TyEnv.extend]
  · obtain ⟨found,ty⟩ := a y ((List.mem_cons.mp mem).resolve_left eq)
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,found,TyEnv.extend,ty]

private theorem read (r : LocalRef) (d : Nat) (plain : NamedLt.Plain cx.st)
    (hit : Names cx r.names) (found : cx.locals.lookup r.use.text = some (cx.name r.use.text))
    (ty : Γ (cx.name r.use.text) = some .int) :
    tr (d+2) .empty Γ cx r.name = .ok ⟨.int,⟨.var (cx.name r.use.text),.var ty⟩⟩ := by
  have res : cx.res r.path = .ok (.local_ r.use.text) := by
    have atRes : cx.resAtRec cx.unit r.path = some (.local_ r.use.text) := hit _ (.head _)
    rw [Cx.res,atRes]
    rfl
  rw [LocalRef.name,tr,plain.want]
  simp only [trPath,Bind.bind,Except.bind,res,found]
  unfold Tm.var
  split <;> rename_i he <;> rw [ty] at he
  · cases he; rfl
  · contradiction

/-- The expression on the left remains the minuend even if the right
was checked first or the checker omitted an intermediate write. -/
inductive Term (Γ : TyEnv) (cx : Cx) : SExpr → Tm .empty Γ .int → Prop where
  | use (p : LocalRef) (hit : Γ (cx.name p.use.text) = some .int) :
      Term Γ cx p.name ⟨.var (cx.name p.use.text),.var hit⟩
  | lit (v : Int) (sp : Span) : Term Γ cx (.mk (.int v) sp) (.intLit v)
  | negative (v : Int) (p sp : Span) :
      Term Γ cx (.mk (.unary .neg (.mk (.int v) p)) sp) (.intLit (-v))
  | add {l r i j} (sp) (left : Term Γ cx l i) (right : Term Γ cx r j) :
      Term Γ cx (.mk (.binary .add l r) sp) (.add i j)
  | sub {l r i j} (sp) (left : Term Γ cx l i) (right : Term Γ cx r j) :
      Term Γ cx (.mk (.binary .sub l r) sp) (.sub i j)

inductive Comparison (Γ : TyEnv) (cx : Cx) : SExpr → Tm .empty Γ .bool → Prop where
  | lt {l r i j} (sp) (left : Term Γ cx l i) (right : Term Γ cx r j) :
      Comparison Γ cx (.mk (.binary .lt l r) sp) (.lt i j)
  | eq {l r i j} (sp) (left : Term Γ cx l i) (right : Term Γ cx r j) :
      Comparison Γ cx (.mk (.binary .eq l r) sp) (.eq i j)

def Access (ns : List String) (cx : Cx) (w : Writes) := Known ns w ∧ Names cx w.names

private theorem seq (hit : Access ns cx (u.thenWrite v)) : Access ns cx u ∧ Access ns cx v := by
  obtain ⟨a,b⟩ := List.forall_mem_append.mp hit.1
  obtain ⟨c,d⟩ := List.forall_mem_append.mp hit.2
  exact ⟨⟨b,d⟩,a,c⟩

private theorem separate (hit : Access ns cx (visits l r u v)) : Access ns cx u ∧ Access ns cx v := by
  unfold visits at hit
  split at hit
  · exact (seq hit).symm
  · exact seq hit

/-- The lookup facts for a flattened prefix can be used for its
unflattened AST. No assumption about the relative order of paths. -/
theorem direct (tree : Operand e w lf n) {op} (same : leftChain op e = true)
    (hit : Access ns cx lf) : Access ns cx w := by
  cases tree with
  | use | lit | negative => contradiction
  | more => exact hit
  | pair =>
    unfold first at hit
    split at hit
    · change Access _ _ (visits _ _ _ _)
      unfold visits
      split
      · obtain ⟨a,b⟩ := seq hit
        exact ⟨List.forall_mem_append.mpr ⟨a.1,b.1⟩,List.forall_mem_append.mpr ⟨a.2,b.2⟩⟩
      · exact hit
    · exact hit

theorem translate (tree : Operand e w lf n) (visible : Visible ns Γ cx)
    (plain : NamedLt.Plain cx.st) (ok : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (hit : Access ns cx w) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t, Term Γ cx e t ∧ tr fuel .empty Γ cx e = .ok ⟨.int,t⟩ := by
  induction tree generalizing fuel with
  | use p =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨found,ty⟩ := visible p.use.text (hit.1 _ (.head _))
    exact ⟨_,.use p ty,read p d plain hit.2 found ty⟩
  | lit v sp =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    refine ⟨_,.lit _ _,?_⟩
    rw [tr,plain.want]
    simp only [safe _ ok.span]
    rfl
  | negative v p sp =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    refine ⟨_,.negative _ _ _,?_⟩
    rw [tr,plain.want]
    simp only [safe _ ok.span]
    rfl
  | @pair l r u v lf rf a b op sp arith single left right il ir
  | @more l r u v lf rf a b op sp arith single left right il ir =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨a,b⟩ := operands ok
    have hits : Access ns cx u ∧ Access ns cx v := by
      first
      | exact separate (l := l) (r := r) hit
      | have lr := seq (u := lf) (v := v) hit
        exact ⟨direct left single lr.1,lr.2⟩
    obtain ⟨j,tj,rhs⟩ := ir b hits.2 d (by omega)
    rcases arith with rfl | rfl
    · obtain ⟨i,ti,lhs⟩ := il a hits.1 d (by omega)
      refine ⟨_,.add _ ti tj,?_⟩
      rw [tr,plain.want]
      change trBinary (d+2) .empty Γ cx .add l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),at_int d lhs,at_int d rhs]
      rfl
    · obtain ⟨i,ti,lhs⟩ := il a hits.1 (d+1) (by omega)
      refine ⟨_,.sub _ ti tj,?_⟩
      rw [tr,plain.want]
      change trBinary (d+2) .empty Γ cx .sub l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),lhs,Bind.bind,Except.bind,at_int d rhs]
      rfl

theorem comparison (test : Test x e w n) (visible : Visible ns Γ cx)
    (plain : NamedLt.Plain cx.st) (ok : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (hit : Access ns cx w) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t, Comparison Γ cx e t ∧ tr fuel .empty Γ cx e = .ok ⟨.bool,t⟩ := by
  cases test with
  | @compare l r u v lf rf a b op sp cmp left right =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨a,b⟩ := operands ok
    obtain ⟨hl,hr⟩ := separate (l := l) (r := r) (u := u) (v := v) hit
    obtain ⟨j,tj,rhs⟩ := translate right visible plain b safe hr d (by omega)
    rcases cmp with rfl | ⟨rfl,_⟩
    · obtain ⟨i,ti,lhs⟩ := translate left visible plain a safe hl d (by omega)
      refine ⟨_,.lt _ ti tj,?_⟩
      rw [tr,plain.want]
      change trBinary (d+2) .empty Γ cx .lt l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),at_int d lhs,at_int d rhs]
      rfl
    · obtain ⟨i,ti,lhs⟩ := translate left visible plain a safe hl (d+1) (by omega)
      refine ⟨_,.eq _ ti tj,?_⟩
      rw [tr,plain.want]
      change trBinary (d+2) .empty Γ cx .eq l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),lhs,Bind.bind,Except.bind,at_int d rhs]
      rfl

/-- Each value is translated before the new binding is visible.
Shadowing changes the body environment but never the initializer. -/
inductive BlockTerm : (Γ : TyEnv) → Cx → List SStmt → SExpr → Tm .empty Γ .bool → Prop where
  | done {Γ cx e t} (cmp : Comparison Γ cx e t) : BlockTerm Γ cx [] e t
  | step (b : Binding) {Γ cx ss e i t} (init : Term Γ cx b.value i)
      (rest : BlockTerm (Γ.extend (cx.name b.binder.text) .int) (cx.bind b.binder.text) ss e t) :
      BlockTerm Γ cx (b.stmt :: ss) e (.letIn (cx.name b.binder.text) i t)

private theorem raiseLoc (inside : Syntax.Inside outer p) (loc : Syntax.Located p e) :
    Syntax.Located outer e := by
  obtain ⟨d,q,hit,sub⟩ := loc
  exact ⟨d,q,hit,inside.trans sub⟩

theorem Resolved.translate {ss} (ok : Resolved ns ss e w) (visible : Visible ns Γ cx)
    (plain : NamedLt.Plain cx.st) (sub : Syntax.Inside outer p) (loc : Syntax.Suffix p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (names : Names cx w.names)
    (fuel : Nat) (depth : ss.length + 50 ≤ fuel) :
    ∃ t, BlockTerm Γ cx ss e t ∧ trBlock fuel .empty Γ cx ss e = .ok ⟨.bool,t⟩ := by
  induction ok generalizing Γ cx p fuel with
  | done test small hit =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨t,order,run⟩ := comparison test visible plain (raiseLoc sub loc.nil) safe ⟨hit,names⟩ d
      (by omega)
    refine ⟨t,.done order,?_⟩
    rw [trBlock.eq_def]
    exact run
  | @step b ns ss e u v flat n tree small hit _ ih =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,q,inside,_,r⟩ := binding_location (b := b) loc
    obtain ⟨rest,init⟩ := List.forall_mem_append.mp names
    obtain ⟨i,term,run⟩ := Sequential.translate tree visible plain (raiseLoc sub l) safe
      ⟨hit,init⟩ d (by omega)
    obtain ⟨t,order,tail⟩ := ih (visible.push b.binder.text) plain (sub.trans inside) r safe rest (d+1)
      (by simp only [List.length_cons] at depth; omega)
    refine ⟨_,.step b term order,?_⟩
    rw [trBlock.eq_def]
    simp only [Binding.stmt,trLetValue,run,Bind.bind,Except.bind,tail]
    rfl

namespace Form
variable (f : Form) {s : Schema} {h : Header} {hs : List Header} {id : Nat}
  {st last : St} {ps qs : TypeWrites} {xs : LocalWrites}

theorem predicate (tree : GroupedOperand f.first.value ps qs xs a)
    (more : More [f.first.binder.text] f.rest f.test w) (len : f.rest.length ≤ 256)
    (shape : h.2.body = f.body) (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finishParams (w.types ++ ps) (w.names ++ xs) id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    let c := NamedLt.bound h last
    let x := f.first.binder.text
    ∃ t q, GroupedTerm f.first.value t ∧
      BlockTerm (LocalRef.env x c) (c.bind x) f.rest f.test q ∧
      statePredFn last .int (fun _ => none) (h.2,0,headerKey h) =
        .ok (Tm.letIn (c.name x) t q) := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨a,depth,_,resolved⟩ := f.inputs tree more shape input placed sig
  obtain ⟨loc,r,sub,_,scope⟩ := f.locations shape placed
  obtain ⟨label,fields,_⟩ := scalar.layout
  specialize resolved label fields
  obtain ⟨ranges,paths⟩ := f.ranges tree more shape placed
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
  simp only [statePredFn,count,beq_self_eq_true,↓reduceIte,shape,Form.body,checked,Bind.bind,Except.bind]
  change trBlockAt 1000 .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .bool
    (f.first.stmt :: f.rest) f.test = _
  rw [trBlockAt,trBlock.eq_def]
  simp only [Binding.stmt,trLetValue,init,Bind.bind,Except.bind,tail]
  rfl

end Form
end Pipeline.Surface.Tr.Fragment.Sequential
