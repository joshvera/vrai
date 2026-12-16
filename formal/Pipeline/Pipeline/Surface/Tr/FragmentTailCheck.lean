import Pipeline.Surface.Tr.FragmentTailRanges

/-! # Experimental F0019 / #248, local expression checks in either visit order -/

namespace Pipeline.Surface.Tr.Fragment.LocalTail
open _root_.Surface _root_.Surface.Check Mixed

variable {l r e : SExpr} {w u v lf rf : Writes} {n a b d id : Nat}
  {s : Schema} {h : Header} {st : St}

def Present (st : St) (w : Writes) :=
  ∀ p ∈ w.names, (st.body.scopes.findSome? fun sc => sc.lookup p.2) = some (.int,.none)

def Slots (s : Schema) (h : Header) (id : Nat) (st : St) (w : Writes) :=
  Ready s h id st w.types ∧ Present st w

theorem Slots.mark {p k} (a : Slots s h id st (w.mark p k)) :
    FreshType (write id (headerKey h) st w.types w.names) (headerKey h) p ∧ Slots s h id st w :=
  ⟨(a.1.locals w.names).cons.1,a.1.cons.2,a.2⟩

theorem Slots.seq (a : Slots s h id st (u.thenWrite v)) :
    Slots s h id st u ∧ Slots s h id (write id (headerKey h) st u.types u.names) v := by
  obtain ⟨r,l⟩ := List.forall_mem_append.mp a.2
  refine ⟨⟨a.1.append.1,l⟩,(a.1.locals u.names).append.2,?_⟩
  unfold Present write
  rw [(frame _ _ _ _).2.2.2.2,(local_frame _ _ _).2.2.1]
  exact r

theorem Operand.probe (tree : Operand e w lf n) (present : Present st w) :
    (needsContextAt checkDepth e).run st = .ok (context e,st) ∧ untypedLiteral e = literalForm e := by
  cases tree with
  | use p => exact ⟨p.context (present _ (.head _)),rfl⟩
  | _ => exact ⟨rfl,rfl⟩

def Run (s : Schema) (h : Header) (e : SExpr) (w : Writes) (n : Nat) :=
  ∀ {st id d want}, Slots s h id st w → 6 * n ≤ d →
    (want = none ∨ want = some Check.Ty.int) → ∃ lit negLit,
      (exprAt (d+3) e want).run st =
        .ok ({ty := .int, lit, negLit},write id (headerKey h) st w.types w.names) ∧
      (exprInnerAt (d+2) e want).run st =
        .ok ({ty := .int, lit, negLit},write id (headerKey h) st w.types w.names)

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

/-- A prefix consumes just its own leaves and returns the Int accumulator
to the same continuation. No intermediate binary span is recorded. -/
def Flat (s : Schema) (h : Header) (e : _root_.Surface.Expr)
    (w : Writes) (n : Nat) : Prop :=
  ∀ {op : _root_.Surface.BinaryOp}, (op = .add ∨ op = .sub) → leftChain op e = true →
    ∀ {st id d}, Slots s h id st w → 6 * n ≤ d+6 → ∀ tail,
      (arithScan op d (chain.go op e tail)).run st =
        (arithRest op d tail).run (write id (headerKey h) st w.types w.names)

/- Arithmetic depends on the lookup for each recorded path. A caller
can supply the integer-only rule or distinguish locals from a state
parameter. The rule sees the body, which recording writes preserve. -/
namespace Lookup

abbrev Requirement := Nat → Check.Body → String → Prop
variable {req : Requirement}

def Present (req : Requirement) (id : Nat) (st : St) (w : Writes) :=
  ∀ p ∈ w.names, req id st.body p.2

def Slots (req : Requirement) (s : Schema) (h : Header) (id : Nat) (st : St) (w : Writes) :=
  Ready s h id st w.types ∧ Present req id st w

theorem Slots.mark {p k} (a : Slots req s h id st (w.mark p k)) :
    FreshType (write id (headerKey h) st w.types w.names) (headerKey h) p ∧ Slots req s h id st w :=
  ⟨(a.1.locals w.names).cons.1,a.1.cons.2,a.2⟩

theorem Slots.seq (a : Slots req s h id st (u.thenWrite v)) :
    Slots req s h id st u ∧ Slots req s h id (write id (headerKey h) st u.types u.names) v := by
  obtain ⟨r,l⟩ := List.forall_mem_append.mp a.2
  refine ⟨⟨a.1.append.1,l⟩,(a.1.locals u.names).append.2,?_⟩
  unfold Present write
  rw [(frame _ _ _ _).2.2.2.2,(local_frame _ _ _).2.2.1]
  exact r

def Run (req : Requirement) (s : Schema) (h : Header) (e : SExpr) (w : Writes) (n : Nat) :=
  ∀ {st id d want}, Slots req s h id st w → 6 * n ≤ d →
    (want = none ∨ want = some Check.Ty.int) → ∃ lit negLit,
      (exprAt (d+3) e want).run st =
        .ok ({ty := .int, lit, negLit},write id (headerKey h) st w.types w.names) ∧
      (exprInnerAt (d+2) e want).run st =
        .ok ({ty := .int, lit, negLit},write id (headerKey h) st w.types w.names)

def Probe (req : Requirement) (e : SExpr) (w : Writes) :=
  ∀ {st id}, Present req id st w →
    (needsContextAt checkDepth e).run st = .ok (context e,st) ∧ untypedLiteral e = literalForm e

/-- Both context probes see the incoming scopes. Deferral infers both
operands, reversal checks the left against the right, and the forward
case delegates to pairRhsAt. Every branch returns source order. -/
theorem check_pair (left : Probe req l u) (right : Probe req r v)
    (il : Run req s h l u a) (ir : Run req s h r v b) (slots : Slots req s h id st (visits l r u v))
    (fuel : 6 * max a b ≤ d) :
    let w := visits l r u v
    ∃ i j k m, (pairAt (d+4) l r).run st =
      .ok (({ty := .int,lit := i,negLit := j},{ty := .int,lit := k,negLit := m}),
        write id (headerKey h) st w.types w.names) := by
  have both : Present req id st u ∧ Present req id st v := by
    have pr := slots.2
    unfold visits at pr
    split at pr
    · exact List.forall_mem_append.mp pr
    · exact (List.forall_mem_append.mp pr).symm
  obtain ⟨lc,ll⟩ := left both.1
  obtain ⟨rc,rl⟩ := right both.2
  dsimp only
  rw [pairAt]
  simp only [Check.needsContext,StateT.run_bind,rc,ok_bind,ll,rl]
  unfold visits defer reverseVisit at slots ⊢
  by_cases flip : (literalForm l && !literalForm r && !context r) = true
  · simp only [flip,Bool.true_or,↓reduceIte] at slots ⊢
    obtain ⟨sr,sl⟩ := slots.seq
    obtain ⟨k,m,rhs,_⟩ := ir (d := d) sr (by omega) (.inl rfl)
    obtain ⟨i,j,lhs,_⟩ := il (d := d) sl (by omega) (.inl rfl)
    exact ⟨i,j,k,m,by simp only [StateT.run_bind,rhs,ok_bind,isBv,Bool.false_eq_true,
      ↓reduceIte,lhs,Mixed.checked,Writes.thenWrite,write_append]⟩
  simp only [flip,Bool.false_or,Bool.false_eq_true,↓reduceIte,StateT.run_bind,lc,rc,ok_bind] at slots ⊢
  by_cases rev : (context l && !context r) = true
  · simp only [rev,↓reduceIte] at slots ⊢
    obtain ⟨sr,sl⟩ := slots.seq
    obtain ⟨k,m,rhs,_⟩ := ir (d := d) sr (by omega) (.inl rfl)
    obtain ⟨i,j,lhs,_⟩ := il (d := d) sl (by omega) (.inr rfl)
    refine ⟨i,j,k,m,?_⟩
    simp only [StateT.run_bind,rhs,ok_bind,lhs,Writes.thenWrite,write_append]
    rfl
  · simp only [rev,Bool.false_eq_true,↓reduceIte] at slots ⊢
    obtain ⟨sl,sr⟩ := slots.seq
    obtain ⟨i,j,lhs,_⟩ := il (d := d) sl (by omega) (.inl rfl)
    obtain ⟨k,m,_,rhs⟩ := ir (d := d) sr (by omega) (.inr rfl)
    refine ⟨i,j,k,m,?_⟩
    simp only [StateT.run_bind,lhs,ok_bind]
    rw [pairRhsAt]
    have sib : siblingTy .int = .int := by rw [siblingTy.eq_def]
    simp only [sib,StateT.run_bind,rhs,ok_bind,Mixed.checked,Writes.thenWrite,write_append]

theorem arithmetic {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
    (left : Probe req l u) (right : Probe req r v)
    (il : Run req s h l u a) (ir : Run req s h r v b) :
    Run req s h (.mk (.binary op l r) sp) ((visits l r u v).mark sp .number) (max a b + 1) := by
  intro st id d want slots fuel context
  obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
  obtain ⟨_,_,_,_,pair⟩ := check_pair (d := d) left right il ir slots.mark.2 (by omega)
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

/-- A prefix consumes just its own leaves and returns the Int accumulator
to the same continuation. No intermediate binary span is recorded. -/
def Flat (req : Requirement) (s : Schema) (h : Header) (e : _root_.Surface.Expr)
    (w : Writes) (n : Nat) : Prop :=
  ∀ {op : _root_.Surface.BinaryOp}, (op = .add ∨ op = .sub) → leftChain op e = true →
    ∀ {st id d}, Slots req s h id st w → 6 * n ≤ d+6 → ∀ tail,
      (arithScan op d (chain.go op e tail)).run st =
        (arithRest op d tail).run (write id (headerKey h) st w.types w.names)

/-- Invariant required on entry to each arithmetic operand. The
flattened visit may omit the intermediate binary root. -/
def RunIf (P : St → Prop) (req : Requirement) (s : Schema) (h : Header)
    (e : SExpr) (w : Writes) (n : Nat) :=
  ∀ {st id d want}, Slots req s h id st w → P st → 6 * n ≤ d →
    (want = none ∨ want = some Check.Ty.int) → ∃ lit negLit,
      (exprAt (d+3) e want).run st =
        .ok ({ty := .int, lit, negLit},write id (headerKey h) st w.types w.names) ∧
      (exprInnerAt (d+2) e want).run st =
        .ok ({ty := .int, lit, negLit},write id (headerKey h) st w.types w.names)

def FlatIf (P : St → Prop) (req : Requirement) (s : Schema) (h : Header) (e : _root_.Surface.Expr)
    (w : Writes) (n : Nat) : Prop :=
  ∀ {op : _root_.Surface.BinaryOp}, (op = .add ∨ op = .sub) → leftChain op e = true →
    ∀ {st id d}, Slots req s h id st w → P st → 6 * n ≤ d+6 → ∀ tail,
      (arithScan op d (chain.go op e tail)).run st =
        (arithRest op d tail).run (write id (headerKey h) st w.types w.names)

theorem first_flat {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
    (left : Probe req l u) (right : Probe req r v)
    (il : Run req s h l u a) (ir : Run req s h r v b) :
    Flat req s h (.mk (.binary op l r) sp) (first op l r u v) (max a b + 1) := by
  intro k choice matchOp st id d slots depth tail
  obtain rfl := same_op choice arith matchOp
  rw [push_operand arith,chain_start single]
  rcases arith with rfl | rfl
  · change Slots req s h id st (u.thenWrite v) at slots
    obtain ⟨sl,sr⟩ := slots.seq
    obtain ⟨_,_,lhs,_⟩ := il (d := d+2) sl (by omega) (.inl rfl)
    obtain ⟨_,_,rhs,_⟩ := ir (d := d+2) sr (by omega) (.inr rfl)
    change _ = (arithRest .add d tail).run
      (write id (headerKey h) st (v.types ++ u.types) (v.names ++ u.names))
    rw [Mixed.write_append]
    exact sum_start tail lhs rhs
  · obtain ⟨_,_,_,_,pair⟩ := check_pair (d := d) left right il ir slots (by omega)
    exact diff_start tail pair

theorem more_flatIf {P : St → Prop}
    (keep : ∀ {st}, P st → ∀ id key ps xs, P (write id key st ps xs))
    {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
    (il : FlatIf P req s h l lf a) (ir : RunIf P req s h r v b) :
    FlatIf P req s h (.mk (.binary op l r) sp) (lf.thenWrite v) (max a b + 1) := by
  intro k choice matchOp st id d slots inv depth tail
  obtain rfl := same_op choice arith matchOp
  obtain ⟨sl,sr⟩ := slots.seq
  rw [push_operand arith,il arith same sl inv (by omega),Writes.thenWrite,write_append]
  rcases arith with rfl | rfl
  · obtain ⟨_,_,rhs,_⟩ := ir (d := d+2) sr (keep inv _ _ _ _) (by omega) (.inr rfl)
    exact sum_next tail rhs
  · obtain ⟨c,f,_,rhs⟩ := ir (d := d+1) sr (keep inv _ _ _ _) (by omega) (.inr rfl)
    apply diff_next (c := c) (f := f)
    rw [pairRhsAt]
    have sib : siblingTy .int = .int := by rw [siblingTy.eq_def]
    simp only [sib,StateT.run_bind,rhs,ok_bind,Mixed.checked]

theorem more_flat {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
    (il : Flat req s h l lf a) (ir : Run req s h r v b) :
    Flat req s h (.mk (.binary op l r) sp) (lf.thenWrite v) (max a b + 1) :=
  fun {_} k eq {_ _ _} slots => more_flatIf (P := fun _ => True) (fun _ _ _ _ _ => trivial) sp arith same
    (fun {_} k eq {_ _ _} slots _ => il k eq slots) (fun slots _ => ir slots)
    k eq slots trivial

theorem longerIf {P : St → Prop} {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
    (flat : FlatIf P req s h (.mk (.binary op l r) sp) w (n+1)) :
    RunIf P req s h (.mk (.binary op l r) sp) (w.mark sp .number) (n+1) := by
  intro st id d want slots inv fuel context
  obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
  have hit : (op == op) = true := by rcases arith with rfl | rfl <;> rfl
  have run := flat (d := d) arith hit slots.mark.2 inv fuel []
  rw [push_operand arith] at run
  exact ⟨none,none,fresh_int_step slots.mark.1 (by simp [Expr.k]) context
    (arith_body arith same context run)⟩

theorem longer {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
    (flat : Flat req s h (.mk (.binary op l r) sp) w (n+1)) :
    Run req s h (.mk (.binary op l r) sp) (w.mark sp .number) (n+1) :=
  fun slots => longerIf (P := fun _ => True) sp arith same
    (fun {_} k eq {_ _ _} slots _ => flat k eq slots) slots trivial

theorem compare {op : _root_.Surface.BinaryOp} (sp : Span) (cmp : op = .lt ∨ op = .eq)
    (left : Probe req l u) (right : Probe req r v)
    (il : Run req s h l u a) (ir : Run req s h r v b)
    (slots : Slots req s h id st ((visits l r u v).mark sp .flag)) (fuel : 6 * (max a b + 1) ≤ d) :
    (exprAt (d+3) (.mk (.binary op l r) sp) (some .bool)).run st =
      .ok ({ty := .bool},write id (headerKey h) st ((visits l r u v).mark sp .flag).types
        (visits l r u v).names) := by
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

end Lookup

private def integer : Lookup.Requirement :=
  fun _ body x => (body.scopes.findSome? fun sc => sc.lookup x) = some (.int,.none)

private theorem intProbe {e w flat n} (tree : Operand e w flat n) : Lookup.Probe integer e w :=
  fun present => tree.probe present

theorem check_pair (left : Operand l u lf a) (right : Operand r v rf b)
    (il : Run s h l u a) (ir : Run s h r v b) (slots : Slots s h id st (visits l r u v))
    (fuel : 6 * max a b ≤ d) :
    let w := visits l r u v
    ∃ i j k m, (pairAt (d+4) l r).run st =
      .ok (({ty := .int,lit := i,negLit := j},{ty := .int,lit := k,negLit := m}),
        write id (headerKey h) st w.types w.names) := by
  exact Lookup.check_pair (intProbe left) (intProbe right) il ir slots fuel

theorem more_flat {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
    (il : Flat s h l lf a) (ir : Run s h r v b) :
    Flat s h (.mk (.binary op l r) sp) (lf.thenWrite v) (max a b + 1) := by
  exact Lookup.more_flat (req := integer) sp arith same il ir

theorem Operand.runs (tree : Operand e w lf n) : Run s h e w n ∧ Flat s h e lf n := by
  induction tree with
  | use p =>
    refine ⟨?_,fun _ bad => by contradiction⟩
    intro st id d want slots fuel ctx
    obtain ⟨d,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
    exact ⟨none,none,p.read_int d (slots.2 _ (.head _)) slots.1.cons.1 ctx⟩
  | lit k sp =>
    refine ⟨?_,fun _ bad => by contradiction⟩
    intro st id d want slots fuel ctx
    exact Mixed.number k sp ⟨slots.1,by simp⟩ fuel ctx
  | negative k p sp =>
    refine ⟨?_,fun _ bad => by contradiction⟩
    intro st id d want slots fuel ctx
    exact Mixed.negative k p sp ⟨slots.1,by simp⟩ fuel ctx
  | pair sp arith single left right il ir =>
    exact ⟨Lookup.arithmetic sp arith single (intProbe left) (intProbe right) il.1 ir.1,
      Lookup.first_flat sp arith single (intProbe left) (intProbe right) il.1 ir.1⟩
  | more sp arith same _ _ il ir =>
    refine ⟨Lookup.longer (req := integer) sp arith same ?_,?_⟩ <;> exact more_flat sp arith same il.2 ir.1

theorem Test.run {x} (test : Test x e w n) (slots : Slots s h id st w) (fuel : 6 * n ≤ d) :
    (exprAt (d+3) e (some .bool)).run st =
      .ok ({ty := .bool},write id (headerKey h) st w.types w.names) := by
  cases test with
  | compare sp cmp left right =>
    exact Lookup.compare sp (cmp.imp_right And.left) (intProbe left) (intProbe right)
      left.runs.1 right.runs.1 slots fuel

end Pipeline.Surface.Tr.Fragment.LocalTail
