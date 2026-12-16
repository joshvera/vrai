import Pipeline.Surface.Tr.FragmentMixedCheck

/-! # Experimental F0019 / #248, exact mixed writes and translator reads -/

namespace Pipeline.Surface.Tr.Fragment.Mixed
open _root_.Surface _root_.Surface.Check CoveredBody

variable {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st last : St}
  {e : _root_.Surface.Expr} {ps qs : TypeWrites} {n : Nat} {outer : Span}

variable {xs : LocalWrites}

def LocalRange (outer : Span) (xs : LocalWrites) : Prop :=
  (∀ w ∈ xs, Syntax.Inside outer w.1) ∧ xs.Pairwise (fun a b => a.1 ≠ b.1)

theorem local_join {x y : Span} {xs ys}
    (left : Syntax.Inside outer x) (right : Syntax.Inside outer y) (sep : x.hi ≤ y.lo)
    (a : LocalRange x xs) (b : LocalRange y ys) :
    LocalRange outer (ys ++ xs) ∧ LocalRange outer (xs ++ ys) := by
  have ne : ∀ w ∈ ys, ∀ v ∈ xs, w.1 ≠ v.1 := by
    intro w i v j eq
    obtain ⟨u,m,z⟩ := b.1 w i
    obtain ⟨p,q,t⟩ := a.1 v j
    rw [eq] at u m z
    omega
  have l : ∀ w ∈ xs, Syntax.Inside outer w.1 := fun w i => left.trans (a.1 w i)
  have r : ∀ w ∈ ys, Syntax.Inside outer w.1 := fun w i => right.trans (b.1 w i)
  exact ⟨⟨List.forall_mem_append.mpr ⟨r,l⟩,List.pairwise_append.mpr ⟨b.2,a.2,ne⟩⟩,
    List.forall_mem_append.mpr ⟨l,r⟩,List.pairwise_append.mpr
      ⟨a.2,b.2,fun v i w j => Ne.symm (ne w j v i)⟩⟩

theorem operand_locals (tree : ArithOperand e ps qs xs n) (loc : Syntax.Located outer e) :
    LocalRange outer xs := by
  induction tree generalizing outer with
  | lit | negative => simp [LocalRange]
  | field ref =>
    cases ref with
    | receiver => simp [LocalRange,FieldCopy.Base.paths]
    | named use path =>
      exact ⟨List.forall_mem_singleton.mpr loc.projection.1.pathSpan,List.pairwise_singleton _ _⟩
  | @pair l r _ _ _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨left,right,_,sep,_⟩ := loc.binary
    have both := local_join left.span right.span sep (il left.tight) (ir right.tight)
    unfold orderedPair
    split <;> first | exact both.2 | exact both.1
  | @more l r _ _ _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨left,right,_,sep,_⟩ := loc.binary
    exact (local_join left.span right.span sep (il left.tight) (ir right.tight)).1

theorem grouped_locals (tree : GroupedOperand e ps qs xs n) (loc : Syntax.Located outer e) :
    LocalRange outer xs := by
  induction tree generalizing outer with
  | plain a => exact operand_locals a loc
  | @group e _ _ _ _ _ _ _ ih => cases e; exact ih loc.group
  | @pair l r _ _ _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨left,right,_,sep,_⟩ := loc.binary
    have both := local_join left.span right.span sep (il left.tight) (ir right.tight)
    unfold orderedPair
    split <;> first | exact both.2 | exact both.1
  | @more l r _ _ _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨left,right,_,sep,_⟩ := loc.binary
    exact (local_join left.span right.span sep (il left.tight) (ir right.tight)).1

theorem int_locals (tree : IntOperand e ps xs n) (loc : Syntax.Located outer e) :
    LocalRange outer xs := by
  obtain ⟨_,a⟩ := tree.arith
  exact operand_locals a loc

theorem group_locals (tree : GroupedFormula e ps qs xs n) (loc : Syntax.Located outer e) :
    LocalRange outer xs := by
  induction tree generalizing outer with
  | lit => simp [LocalRange]
  | @test l r _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨left,right,_,sep,_⟩ := loc.binary
    have both := local_join left.span right.span sep (grouped_locals il left.tight) (grouped_locals ir right.tight)
    unfold orderedPair
    split <;> first | exact both.2 | exact both.1
  | @neg e _ _ _ _ _ _ ih => cases e; exact ih loc.unary
  | @group e _ _ _ _ _ _ _ ih => cases e; exact ih loc.group
  | @equal l r _ _ _ _ _ _ _ _ _ _ _ il ir
  | @conj l r _ _ _ _ _ _ _ _ _ _ _ il ir =>
    cases l; cases r
    obtain ⟨left,right,_,sep,_⟩ := loc.binary
    exact (local_join left.span right.span sep (il left.tight) (ir right.tight)).1

theorem arith_locals (tree : ArithFormula e ps qs xs n) (loc : Syntax.Located outer e) :
    LocalRange outer xs := by
  exact group_locals tree.grouped loc

theorem numeric_locals (tree : NumericFormula e ps qs xs n) (loc : Syntax.Located outer e) :
    LocalRange outer xs := by
  exact arith_locals tree.arith loc

theorem local_positions (tree : ParamFormula e ps qs xs n) (loc : Syntax.Located outer e) :
    (∀ w ∈ xs, Syntax.Inside outer w.1) ∧ xs.Pairwise (fun a b => a.1 ≠ b.1) := by
  exact numeric_locals tree.numeric loc

def finishParams (ps : TypeWrites) (xs : LocalWrites) (id : Nat) (h : Header) (st : St) : St :=
  {leaveBody st (write id (headerKey h) (enterBody id h st) ps xs) with cur := 0}

theorem group_inside (tree : GroupedFormula e ps qs xs n) (loc : Syntax.Located outer e) :
    ∀ w ∈ ps, Syntax.Inside outer w.1 := by
  have sub := (group_positions tree loc).1
  cases e
  exact fun w m => loc.span.trans (sub.inside w m)

theorem arith_inside (tree : ArithFormula e ps qs xs n) (loc : Syntax.Located outer e) :
    ∀ w ∈ ps, Syntax.Inside outer w.1 := by
  exact group_inside tree.grouped loc

theorem numeric_inside (tree : NumericFormula e ps qs xs n) (loc : Syntax.Located outer e) :
    ∀ w ∈ ps, Syntax.Inside outer w.1 := by
  exact arith_inside tree.arith loc

theorem param_inside (tree : ParamFormula e ps qs xs n) (loc : Syntax.Located outer e) :
    ∀ w ∈ ps, Syntax.Inside outer w.1 := by
  exact numeric_inside tree.numeric loc

theorem written_suffix (ready : LoopReady s id (h :: hs) st)
    (ins : ∀ w ∈ ps, Syntax.Inside h.2.span w.1)
    (paths : ∀ w ∈ xs, Syntax.Inside h.2.span w.1) :
    LoopReady s id hs (finishParams ps xs id h st) := by
  apply ready.written_tail
  intro start
  induction ps with
  | nil =>
    induction xs with
    | nil => exact start
    | cons w xs ih =>
      obtain ⟨p,rest⟩ := List.forall_mem_cons.mp paths
      exact (ih rest).save_local p.2.1
        (fun k m => Nat.le_trans p.2.2 ((List.pairwise_cons.mp ready.ordered).1 k m))
        (headerKey h) w.2
  | cons w ps ih =>
    obtain ⟨p,rest⟩ := List.forall_mem_cons.mp ins
    exact (ih rest).save_type p.2.1
      (fun k m => Nat.le_trans p.2.2 ((List.pairwise_cons.mp ready.ordered).1 k m))
      (headerKey h) (w.2.ty id)

theorem group_advance (tree : GroupedFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (finishParams ps xs id h st) ∧
    LoopReady s id hs (finishParams ps xs id h st) := by
  obtain ⟨placed,input,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨a,small⟩ := group_inputs tree shape input placed sig
  have loc := placed.tail shape
  have ins := group_inside tree loc
  let t := enterBody id h st
  have slots : Scoped s h id t ps xs :=
    ⟨⟨⟨scalar.layout,scalar.concrete⟩, fun has => .self has (by simp [t,enterBody,bodyContext,has]),
      (group_positions tree loc).1.unique,fun w m => ready.fresh (.head _) (ins w m)⟩,by
        intro w _ absent x ty pos one same
        simp [t,enterBody,bodyContext,formalNames,absent,one,same]⟩
  constructor
  · have run : (checkBody id h.2).run t = .ok ((), write id (headerKey h) t ps xs) := by
      simp only [checkBody, a.2.2.1, Check.block, shape, StateT.run_bind]
      rw [show checkDepth = 99996 + 3 + 1 from rfl, slots.group outer
        (fun u r => ((group_runs tree small loc a).1 (d := 99996) r (by omega) (.inr rfl)).1)]
      rfl
    rw [bodyLoop_cons ready.scope sig hit, run]
    rfl
  · exact written_suffix ready ins (group_locals tree loc).1

theorem arith_advance (tree : ArithFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (finishParams ps xs id h st) ∧
    LoopReady s id hs (finishParams ps xs id h st) := by
  exact group_advance tree.grouped shape ready scalar ds

theorem numeric_advance (tree : NumericFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (finishParams ps xs id h st) ∧
    LoopReady s id hs (finishParams ps xs id h st) := by
  exact arith_advance tree.arith shape ready scalar ds

theorem param_advance (tree : ParamFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (finishParams ps xs id h st) ∧
    LoopReady s id hs (finishParams ps xs id h st) := by
  exact numeric_advance tree.numeric shape ready scalar ds

theorem written_keeps (ins : ∀ w ∈ ps, Syntax.Inside h.2.span w.1)
    (paths : ∀ w ∈ xs, Syntax.Inside h.2.span w.1)
    (id : Nat) (st : St) {cut : Nat} (late : cut ≤ h.2.span.lo) :
    Earlier cut st (finishParams ps xs id h st) := by
  apply Earlier.leave
  induction ps with
  | nil =>
    induction xs with
    | nil => exact Earlier.enter cut id h st
    | cons w xs ih =>
      obtain ⟨p,rest⟩ := List.forall_mem_cons.mp paths
      exact (ih rest).save_local (Nat.le_trans late p.1) (headerKey h) w.2
  | cons w ps ih =>
    obtain ⟨p,rest⟩ := List.forall_mem_cons.mp ins
    exact (ih rest).save_type (Nat.le_trans late p.1) (headerKey h) (w.2.ty id)

theorem group_keeps (tree : GroupedFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (placed : Syntax.Placed h.2) (id : Nat) (st : St) {cut : Nat} (late : cut ≤ h.2.span.lo) :
    Earlier cut st (finishParams ps xs id h st) := by
  exact written_keeps (group_inside tree (placed.tail shape)) (group_locals tree (placed.tail shape)).1 id st late

theorem arith_keeps (tree : ArithFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (placed : Syntax.Placed h.2) (id : Nat) (st : St) {cut : Nat} (late : cut ≤ h.2.span.lo) :
    Earlier cut st (finishParams ps xs id h st) := by
  exact group_keeps tree.grouped shape placed id st late

theorem numeric_keeps (tree : NumericFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (placed : Syntax.Placed h.2) (id : Nat) (st : St) {cut : Nat} (late : cut ≤ h.2.span.lo) :
    Earlier cut st (finishParams ps xs id h st) := by
  exact arith_keeps tree.arith shape placed id st late

theorem param_keeps (tree : ParamFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (placed : Syntax.Placed h.2) (id : Nat) (st : St) {cut : Nat} (late : cut ≤ h.2.span.lo) :
    Earlier cut st (finishParams ps xs id h st) := by
  exact numeric_keeps tree.numeric shape placed id st late

def finish (ps : TypeWrites) (id : Nat) (h : Header) (st : St) : St :=
  finishParams ps [] id h st

theorem inside (tree : Mixed e ps qs n) (loc : Syntax.Located outer e) :
    ∀ w ∈ ps, Syntax.Inside outer w.1 :=
  param_inside tree.params loc

theorem advance (tree : Mixed e ps qs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (finish ps id h st) ∧
    LoopReady s id hs (finish ps id h st) :=
  param_advance tree.params shape ready scalar ds

theorem keeps (tree : Mixed e ps qs n) (shape : h.2.body = .mk [] e outer)
    (placed : Syntax.Placed h.2) (id : Nat) (st : St) {cut : Nat} (late : cut ≤ h.2.span.lo) :
    Earlier cut st (finish ps id h st) :=
  param_keeps tree.params shape placed id st late

private theorem tables {key w} (fresh : FreshType st key w.1) (distinct : Distinct ps)
    (mem : w ∈ ps) (id : Nat) :
    let t := save id key st ps
    t.monoTy.get? (key,st.cur,w.1.lo,w.1.hi) =
      (if st.synthetic then some (w.2.ty id) else none) ∧
    t.tyAt.get? (st.cur,w.1.lo,w.1.hi) =
      (if st.synthetic then none else some (w.2.ty id)) := by
  induction ps with
  | nil => contradiction
  | cons q ps ih =>
    obtain ⟨ne,tail⟩ := List.pairwise_cons.mp distinct
    obtain ⟨unit,syn,_⟩ := frame id key st ps
    change let t := saveType (save id key st ps) key q.1 (q.2.ty id)
           t.monoTy.get? _ = _ ∧ t.tyAt.get? _ = _
    rcases List.mem_cons.mp mem with rfl | later
    · have f := untouched fresh ne id
      have a := f.instanceKey
      have b := f.span
      rw [unit] at a b
      cases mode : st.synthetic <;>
        simp only [saveType, syn, unit, mode, Bool.false_eq_true, ↓reduceIte, a, b,
          Std.HashMap.get?_insert, beq_self_eq_true, and_self]
    · have diff : ¬ (q.1.lo = w.1.lo ∧ q.1.hi = w.1.hi) := by
        rintro ⟨a,b⟩
        apply ne w later
        generalize q.1 = u at *
        generalize w.1 = v at *
        cases u; cases v; simp_all
      obtain ⟨a,b⟩ := ih tail later
      cases mode : st.synthetic <;>
        simp only [saveType,syn,unit,mode, Bool.false_eq_true,↓reduceIte,
          Std.HashMap.get?_insert,beq_iff_eq,Prod.mk.injEq,diff,and_false,a,b,and_self]

def Reads (id : Nat) (cx : Cx) (ps : TypeWrites) : Prop :=
  ∀ w ∈ ps, cx.tyAtRec cx.unit w.1 = some (w.2.ty id)

theorem written_types (ranges : Range h.2.span ps)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finishParams ps xs id h st) last) :
    let cx := NamedLt.bound h last
    Reads id cx ps ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ ps, p ≠ w.1) →
      cx.tyAtRec cx.unit p = none := by
  let cx := NamedLt.bound h last
  have state : cx.st = last := (Witness.Action.context_frame true h last).1
  have unit : cx.unit = 0 := (Witness.Action.context_frame true h last).2
  have key : cx.key = headerKey h := Inventory.context_key true h last
  have read {p} (inside : Syntax.Inside h.2.span p) :
      cx.tyAtRec cx.unit p = {cx with st := finishParams ps xs id h st}.tyAtRec 0 p := by
    have eq := body.ty inside cx
    rw [show {cx with st := last} = cx by rw [← state]] at eq
    exact (congrArg (fun u => cx.tyAtRec u p) unit).trans eq
  have cur : (enterBody id h st).cur = 0 := ready.scope.plain.cur
  constructor
  · intro w m
    have ins := ranges.inside w m
    obtain ⟨a,b⟩ := tables (ready.fresh (.head _) ins) ranges.unique m id
    rw [cur] at a b
    rw [read ins]
    obtain ⟨_,_,_,ty,mono⟩ := local_frame (headerKey h) (save id (headerKey h) (enterBody id h st) ps) xs
    simp only [Cx.tyAtRec,key,finishParams,leaveBody,← commute,ty,mono,a,b]
    split <;> rfl
  · intro p ins sep
    have fr := untouched (ready.fresh (.head _) ins) sep id
    have a := fr.instanceKey
    have b := fr.span
    rw [(frame _ _ _ _).1,cur] at a b
    rw [read ins]
    obtain ⟨_,_,_,ty,mono⟩ := local_frame (headerKey h) (save id (headerKey h) (enterBody id h st) ps) xs
    simp only [Cx.tyAtRec,key,finishParams,leaveBody,← commute,ty,mono,a,b,Option.orElse_none]

theorem group_types (tree : GroupedFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finishParams ps xs id h st) last) :
    let cx := NamedLt.bound h last
    Reads id cx ps ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ ps, p ≠ w.1) →
      cx.tyAtRec cx.unit p = none := by
  have loc := (ready.inputs h (.head _)).1.tail shape
  exact written_types ⟨group_inside tree loc,(group_positions tree loc).1.unique⟩ ready body

theorem arith_types (tree : ArithFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finishParams ps xs id h st) last) :
    let cx := NamedLt.bound h last
    Reads id cx ps ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ ps, p ≠ w.1) →
      cx.tyAtRec cx.unit p = none := by
  exact group_types tree.grouped shape ready body

theorem numeric_types (tree : NumericFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finishParams ps xs id h st) last) :
    let cx := NamedLt.bound h last
    Reads id cx ps ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ ps, p ≠ w.1) →
      cx.tyAtRec cx.unit p = none := by
  exact arith_types tree.arith shape ready body

theorem param_types (tree : ParamFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finishParams ps xs id h st) last) :
    let cx := NamedLt.bound h last
    Reads id cx ps ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ ps, p ≠ w.1) →
      cx.tyAtRec cx.unit p = none := by
  exact numeric_types tree.numeric shape ready body

theorem reads (tree : Mixed e ps qs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finish ps id h st) last) :
    let cx := NamedLt.bound h last
    Reads id cx ps ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ ps, p ≠ w.1) →
      cx.tyAtRec cx.unit p = none :=
  param_types tree.params shape ready body

end Pipeline.Surface.Tr.Fragment.Mixed
