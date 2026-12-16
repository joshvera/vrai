import Pipeline.Surface.Tr.FragmentWrapped

/-! # Experimental F0019 / #248, probe results and visit order under grouping -/

namespace Pipeline.Surface.Tr.Fragment.Wrapped
open _root_.Surface _root_.Surface.Check Mixed LocalTail
open Scope (access)
open Lookup (Slots Present Run Flat)

variable {l r e : SExpr} {w u v lf rf : Writes} {n a b d id depth : Nat}
  {s : Schema} {h : Header} {st : St} {ns : List String}

/-- A group forwards the context question, but is not itself a literal.
Both probes are read-only, before either operand starts writing. -/
theorem Trace.probeAt (tree : Trace s h ns depth e w lf n)
    (present : Present (access h ns) id st w) (enough : depth ≤ d) :
    (needsContextAt d e).run st = .ok (Fragment.needsContext depth e,st) ∧
      untypedLiteral e = literalForm e := by
  induction tree generalizing d with
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ => exact ⟨(ih present (by omega)).1,rfl⟩
  | pair | more => cases d <;> first | contradiction | exact ⟨rfl,rfl⟩
  | base old =>
    cases d with
    | zero => contradiction
    | succ =>
      have probe := old.probe present
      cases old with
      | base a =>
        cases a with
        | base b =>
          cases b with
          | base c =>
            cases c with
            | base leaf => cases leaf <;> exact probe
            | _ => exact probe
          | _ => exact probe
        | _ => exact probe
      | _ => exact probe

variable {req : Lookup.Requirement}

def Probe (req : Lookup.Requirement) (depth : Nat) (e : SExpr) (w : Writes) :=
  ∀ {st id}, Present req id st w →
    (needsContextAt checkDepth e).run st = .ok (Fragment.needsContext depth e,st) ∧
      untypedLiteral e = literalForm e

theorem Trace.probe (tree : Trace s h ns depth e w lf n) (enough : depth ≤ 16) :
    Probe (access h ns) depth e w :=
  fun present => tree.probeAt present (by unfold checkDepth; omega)

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

abbrev RunIf := Lookup.RunIf

/-- Both context probes see the incoming scopes. Deferral infers both
operands, reversal checks the left against the right, and the forward
case delegates to pairRhsAt. Every branch returns source order. -/
theorem check_pairIf {P : St → Prop}
    (frame : ∀ {st}, P st → ∀ id key ps xs, P (write id key st ps xs))
    (left : Probe req depth l u) (right : Probe req depth r v)
    (il : RunIf P req s h l u a) (ir : RunIf P req s h r v b)
    (slots : Slots req s h id st (order depth l r u v))
    (inv : P st) (fuel : 6 * max a b ≤ d) :
    let w := order depth l r u v
    ∃ i j k m, (pairAt (d+4) l r).run st =
      .ok (({ty := .int,lit := i,negLit := j},{ty := .int,lit := k,negLit := m}),
        write id (headerKey h) st w.types w.names) := by
  have both : Present req id st u ∧ Present req id st v := by
    have pr := slots.2
    unfold order at pr
    split at pr
    · exact List.forall_mem_append.mp pr
    · exact (List.forall_mem_append.mp pr).symm
  obtain ⟨lc,ll⟩ := left both.1
  obtain ⟨rc,rl⟩ := right both.2
  dsimp only
  rw [pairAt]
  simp only [Check.needsContext,StateT.run_bind,rc,ok_bind,ll,rl]
  unfold order at slots ⊢
  by_cases flip : (literalForm l && !literalForm r && !Fragment.needsContext depth r) = true
  · simp only [flip,Bool.true_or,↓reduceIte] at slots ⊢
    obtain ⟨sr,sl⟩ := slots.seq
    obtain ⟨k,m,rhs,_⟩ := ir (d := d) sr inv (by omega) (.inl rfl)
    obtain ⟨i,j,lhs,_⟩ := il (d := d) sl (frame inv _ _ _ _) (by omega) (.inl rfl)
    exact ⟨i,j,k,m,by simp only [StateT.run_bind,rhs,ok_bind,isBv,Bool.false_eq_true,
      ↓reduceIte,lhs,Mixed.checked,Writes.thenWrite,write_append]⟩
  simp only [flip,Bool.false_or,Bool.false_eq_true,↓reduceIte,StateT.run_bind,lc,rc,ok_bind] at slots ⊢
  by_cases rev : (Fragment.needsContext depth l && !Fragment.needsContext depth r) = true
  · simp only [rev,↓reduceIte] at slots ⊢
    obtain ⟨sr,sl⟩ := slots.seq
    obtain ⟨k,m,rhs,_⟩ := ir (d := d) sr inv (by omega) (.inl rfl)
    obtain ⟨i,j,lhs,_⟩ := il (d := d) sl (frame inv _ _ _ _) (by omega) (.inr rfl)
    refine ⟨i,j,k,m,?_⟩
    simp only [StateT.run_bind,rhs,ok_bind,lhs,Writes.thenWrite,write_append]
    rfl
  · simp only [rev,Bool.false_eq_true,↓reduceIte] at slots ⊢
    obtain ⟨sl,sr⟩ := slots.seq
    obtain ⟨i,j,lhs,_⟩ := il (d := d) sl inv (by omega) (.inl rfl)
    obtain ⟨k,m,_,rhs⟩ := ir (d := d) sr (frame inv _ _ _ _) (by omega) (.inr rfl)
    refine ⟨i,j,k,m,?_⟩
    simp only [StateT.run_bind,lhs,ok_bind]
    rw [pairRhsAt]
    have sib : siblingTy .int = .int := by rw [siblingTy.eq_def]
    simp only [sib,StateT.run_bind,rhs,ok_bind,Mixed.checked,Writes.thenWrite,write_append]

theorem check_pair (left : Probe req depth l u) (right : Probe req depth r v)
    (il : Run req s h l u a) (ir : Run req s h r v b) (slots : Slots req s h id st (order depth l r u v))
    (fuel : 6 * max a b ≤ d) :
    let w := order depth l r u v
    ∃ i j k m, (pairAt (d+4) l r).run st =
      .ok (({ty := .int,lit := i,negLit := j},{ty := .int,lit := k,negLit := m}),
        write id (headerKey h) st w.types w.names) :=
  check_pairIf (P := fun _ => True) (fun _ _ _ _ _ => trivial) left right
    (fun slots _ => il slots) (fun slots _ => ir slots) slots trivial fuel

theorem arithmeticIf {P : St → Prop}
    (keep : ∀ {st}, P st → ∀ id key ps xs, P (write id key st ps xs))
    {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
    (left : Probe req depth l u) (right : Probe req depth r v)
    (il : RunIf P req s h l u a) (ir : RunIf P req s h r v b) :
    RunIf P req s h (.mk (.binary op l r) sp) ((order depth l r u v).mark sp .number) (max a b + 1) := by
  intro st id d want slots inv fuel context
  obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
  obtain ⟨_,_,_,_,pair⟩ := check_pairIf (d := d) keep left right il ir slots.mark.2 inv (by omega)
  refine ⟨none,none,fresh_int_step slots.mark.1 (by simp [Expr.k]) context ?_⟩
  rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
  simp only [Expr.k]
  have different : (match l.k with | .binary k _ _ => k == op | _ => false) = false := by
    cases l with | mk k _ => cases k <;> exact single
  rcases arith with rfl | rfl <;> rw [binaryAt.eq_def] <;> dsimp only
  all_goals
    rw [ite_eq_right]
    case hnc => exact fun eq => Bool.noConfusion (different.symm.trans eq)
    rw [defaultBinaryAt.eq_def]
    rcases context with rfl | rfl <;>
      simp only [Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,isSetOrSeq,
        Bool.and_false,Bool.false_eq_true,↓reduceIte,StateT.run_bind,pair,ok_bind] <;>
      rw [binaryValuesAt] <;> rfl

theorem arithmetic {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
    (left : Probe req depth l u) (right : Probe req depth r v)
    (il : Run req s h l u a) (ir : Run req s h r v b) :
    Run req s h (.mk (.binary op l r) sp) ((order depth l r u v).mark sp .number) (max a b + 1) :=
  fun slots => arithmeticIf (P := fun _ => True) (fun _ _ _ _ _ => trivial) sp arith single
    left right (fun slots _ => il slots) (fun slots _ => ir slots) slots trivial

theorem first_flatIf {P : St → Prop}
    (keep : ∀ {st}, P st → ∀ id key ps xs, P (write id key st ps xs))
    {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
    (left : Probe req depth l u) (right : Probe req depth r v)
    (il : RunIf P req s h l u a) (ir : RunIf P req s h r v b) :
    Lookup.FlatIf P req s h (.mk (.binary op l r) sp) (start depth op l r u v) (max a b + 1) := by
  intro k choice matchOp st id d slots inv fuel tail
  obtain rfl := same_op choice arith matchOp
  rw [push_operand arith,chain_start single]
  rcases arith with rfl | rfl
  · change Slots req s h id st (u.thenWrite v) at slots
    obtain ⟨sl,sr⟩ := slots.seq
    obtain ⟨_,_,lhs,_⟩ := il (d := d+2) sl inv (by omega) (.inl rfl)
    obtain ⟨_,_,rhs,_⟩ := ir (d := d+2) sr (keep inv _ _ _ _) (by omega) (.inr rfl)
    change _ = (arithRest .add d tail).run
      (write id (headerKey h) st (v.types ++ u.types) (v.names ++ u.names))
    rw [Mixed.write_append]
    exact sum_start tail lhs rhs
  · obtain ⟨_,_,_,_,pair⟩ := check_pairIf (d := d) keep left right il ir slots inv (by omega)
    exact diff_start tail pair

theorem first_flat {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
    (left : Probe req depth l u) (right : Probe req depth r v)
    (il : Run req s h l u a) (ir : Run req s h r v b) :
    Flat req s h (.mk (.binary op l r) sp) (start depth op l r u v) (max a b + 1) :=
  fun {_} k eq {_ _ _} slots => first_flatIf (P := fun _ => True) (fun _ _ _ _ _ => trivial) sp arith single
    left right (fun slots _ => il slots) (fun slots _ => ir slots) k eq slots trivial

theorem compare {op : _root_.Surface.BinaryOp} (sp : Span) (cmp : op = .lt ∨ op = .eq)
    (left : Probe req depth l u) (right : Probe req depth r v)
    (il : Run req s h l u a) (ir : Run req s h r v b)
    (slots : Slots req s h id st ((order depth l r u v).mark sp .flag)) (fuel : 6 * (max a b + 1) ≤ d) :
    (exprAt (d+3) (.mk (.binary op l r) sp) (some .bool)).run st =
      .ok ({ty := .bool},write id (headerKey h) st ((order depth l r u v).mark sp .flag).types
        (order depth l r u v).names) := by
  obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
  obtain ⟨_,_,_,_,pair⟩ := check_pair (d := d) left right il ir
    slots.mark.2 (by omega)
  refine (fresh_bool_step slots.mark.1 (by simp [Expr.k]) (.inr rfl) ?_).1
  rw [exprBodyAt.eq_def]
  simp only [Expr.k]
  rcases cmp with rfl | rfl <;> simp only [binaryAt.eq_def, defaultBinaryAt.eq_def]
  all_goals
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte,StateT.run_bind,pair,ok_bind]
    rw [binaryValuesAt]
    rfl

end Pipeline.Surface.Tr.Fragment.Wrapped
