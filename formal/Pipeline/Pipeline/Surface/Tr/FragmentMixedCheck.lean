import Pipeline.Surface.Tr.FragmentIntCheck

/-! # Experimental F0019 / #248, mixed predicates at both checker entry points -/

namespace Pipeline.Surface.Tr.Fragment.Mixed
open _root_.Surface _root_.Surface.Check
open BoolFormula (scan rest Operands rest_cons equality_of_checks)

variable {s : Schema} {h : Header} {e : _root_.Surface.Expr} {ps qs : TypeWrites} {n : Nat}

variable {xs ys : LocalWrites}

theorem group_context_free (tree : GroupedFormula e ps qs xs n) {d : Nat} (depth : n ≤ d) (st : St) :
    (needsContextAt d e).run st = .ok (false, st) := by
  induction tree generalizing d with
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d => exact ih (Nat.le_of_succ_le_succ depth)
  | _ => cases d <;> first | contradiction | rfl

theorem arith_context_free (tree : ArithFormula e ps qs xs n) {d : Nat} (depth : n ≤ d) (st : St) :
    (needsContextAt d e).run st = .ok (false, st) := by
  exact group_context_free tree.grouped depth st

theorem numeric_context_free (tree : NumericFormula e ps qs xs n) {d : Nat} (depth : n ≤ d) (st : St) :
    (needsContextAt d e).run st = .ok (false, st) := by
  exact arith_context_free tree.arith depth st

theorem param_context_free (tree : ParamFormula e ps qs xs n) {d : Nat} (depth : n ≤ d) (st : St) :
    (needsContextAt d e).run st = .ok (false, st) := by
  exact numeric_context_free tree.numeric depth st

theorem context_free (tree : Mixed e ps qs n) {d : Nat} (depth : n ≤ d) (st : St) :
    (needsContextAt d e).run st = .ok (false, st) :=
  param_context_free tree.params depth st

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem step {d k sp want st key id} {ps : TypeWrites}
    (fr : FreshType (write id key st ps xs) key sp) (plain : ∀ x, k ≠ .set [x])
    (context : want = none ∨ want = some Check.Ty.bool)
    (run : (exprBodyAt (d+1) (.mk k sp) want).run st =
      .ok ({ty := .bool}, write id key st ps xs)) :
    (exprAt (d+3) (.mk k sp) want).run st =
      .ok ({ty := .bool}, write id key st ((sp,.flag)::ps) xs) ∧
    (exprInnerAt (d+2) (.mk k sp) want).run st =
      .ok ({ty := .bool}, write id key st ((sp,.flag)::ps) xs) :=
  fresh_bool_step fr plain context run

/-- The equality is for every continuation, so it can consume another
right operand without rebuilding or reassociating the checker term. -/
def Flat (s : Schema) (h : Header) (e : _root_.Surface.Expr) (qs : TypeWrites) (n : Nat) : Prop :=
  ∀ {st id d}, Ready s h id st qs → 6 * n ≤ d → ∀ tail,
    (scan (d+3) (chain.go .and e tail)).run st =
      (rest (d+3) tail).run (save id (headerKey h) st qs)

def Direct (s : Schema) (h : Header) (e : _root_.Surface.Expr) (ps : TypeWrites) (n : Nat) : Prop :=
  ∀ {st id d want}, Ready s h id st ps → 6 * n ≤ d →
    (want = none ∨ want = some Check.Ty.bool) →
    (exprAt (d+3) e want).run st = .ok ({ty := .bool}, save id (headerKey h) st ps) ∧
    (exprInnerAt (d+2) e want).run st = .ok ({ty := .bool}, save id (headerKey h) st ps)

def ParamFlat (s : Schema) (h : Header) (e : _root_.Surface.Expr) (qs : TypeWrites)
    (xs : LocalWrites) (n : Nat) : Prop :=
  ∀ {st id d}, Scoped s h id st qs xs → 6 * n ≤ d → ∀ tail,
    (scan (d+3) (chain.go .and e tail)).run st =
      (rest (d+3) tail).run (write id (headerKey h) st qs xs)

def ParamDirect (s : Schema) (h : Header) (e : _root_.Surface.Expr) (ps : TypeWrites)
    (xs : LocalWrites) (n : Nat) : Prop :=
  ∀ {st id d want}, Scoped s h id st ps xs → 6 * n ≤ d →
    (want = none ∨ want = some Check.Ty.bool) →
    (exprAt (d+3) e want).run st = .ok ({ty := .bool}, write id (headerKey h) st ps xs) ∧
    (exprInnerAt (d+2) e want).run st = .ok ({ty := .bool}, write id (headerKey h) st ps xs)

private theorem direct_iff : ParamDirect s h e ps [] n ↔ Direct s h e ps n :=
  ⟨fun run _ _ _ _ a => run ⟨a, by simp⟩, fun run _ _ _ _ a => run a.1⟩

private theorem flat_iff : ParamFlat s h e qs [] n ↔ Flat s h e qs n :=
  ⟨fun run _ _ _ a => run ⟨a, by simp⟩, fun run _ _ _ a => run a.1⟩

private theorem terminal {e ps n} (stop : ∀ tail, chain.go .and e tail = (e,tail))
    (direct : ParamDirect s h e ps xs n) : ParamDirect s h e ps xs n ∧ ParamFlat s h e ps xs n := by
  refine ⟨direct, ?_⟩
  intro st id d slots fuel tail
  rw [stop, scan, StateT.run_bind, (direct slots fuel (.inr rfl)).1, ok_bind]

theorem param_scan_conj {l r lf rs a b} (left : ParamFlat s h l lf xs a) (right : ParamDirect s h r rs ys b)
    (sp : Span) {st id d} (slots : Scoped s h id st (rs ++ lf) (ys ++ xs))
    (fuel : 6 * max a b ≤ d) (tail : Operands) :
    (scan (d+3) (chain.go .and (.mk (.binary .and l r) sp) tail)).run st =
      (rest (d+3) tail).run (write id (headerKey h) st (rs ++ lf) (ys ++ xs)) := by
  obtain ⟨sl,sr⟩ := slots.append
  have run := (right (d := d) sr (by omega) (.inr rfl)).1
  rw [chain.go.eq_def]
  change (scan (d+3) (chain.go .and l ((r,sp)::tail))).run st = _
  rw [left sl (by omega), rest_cons sp tail run]
  rw [write_append]

private theorem and_body {l r lf rs a b} (left : ParamFlat s h l lf xs a) (right : ParamDirect s h r rs ys b)
    (sp : Span) {st id d want} (slots : Scoped s h id st (rs ++ lf) (ys ++ xs))
    (fuel : 6 * max a b ≤ d) (context : want = none ∨ want = some Check.Ty.bool) :
    (exprBodyAt (d+5) (.mk (.binary .and l r) sp) want).run st =
      .ok ({ty := .bool}, write id (headerKey h) st (rs ++ lf) (ys ++ xs)) := by
  have run := param_scan_conj left right sp slots fuel []
  rw [chain.go.eq_def] at run
  rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
  simp only [Expr.k]
  rw [binaryAt] <;> try solve | simp
  exact run

theorem param_conjunction {l r lf rs a b} (left : ParamFlat s h l lf xs a)
    (right : ParamDirect s h r rs ys b) (sp : Span) :
    ParamDirect s h (.mk (.binary .and l r) sp) ((sp,.flag) :: (rs ++ lf)) (ys ++ xs) (max a b + 1) ∧
    ParamFlat s h (.mk (.binary .and l r) sp) (rs ++ lf) (ys ++ xs) (max a b + 1) := by
  constructor
  · intro st id d want slots fuel context
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4, by omega⟩
    obtain ⟨here,sub⟩ := slots.cons
    exact step here (by simp) context (and_body left right sp sub (by omega) context)
  · intro st id d slots fuel tail
    exact param_scan_conj left right sp slots (by omega) tail

theorem scan_conj {l r lf rs a b} (left : Flat s h l lf a) (right : Direct s h r rs b)
    (sp : Span) {st id d} (slots : Ready s h id st (rs ++ lf))
    (fuel : 6 * max a b ≤ d) (tail : Operands) :
    (scan (d+3) (chain.go .and (.mk (.binary .and l r) sp) tail)).run st =
      (rest (d+3) tail).run (save id (headerKey h) st (rs ++ lf)) :=
  param_scan_conj (flat_iff.mpr left) (direct_iff.mpr right) sp ⟨slots,by simp⟩ fuel tail

theorem conjunction {l r lf rs a b} (left : Flat s h l lf a) (right : Direct s h r rs b) (sp : Span) :
    Direct s h (.mk (.binary .and l r) sp) ((sp,.flag) :: (rs ++ lf)) (max a b + 1) ∧
    Flat s h (.mk (.binary .and l r) sp) (rs ++ lf) (max a b + 1) := by
  have both := param_conjunction (flat_iff.mpr left) (direct_iff.mpr right) sp
  exact ⟨direct_iff.mp both.1,flat_iff.mp both.2⟩

theorem scalar_fields {r : FieldLt} (lookup : s.fields.lookup r.field.text = some .int)
    (size : s.fields.length = 1) : s.fields = [(r.field.text,.int)] := by
  obtain ⟨⟨label, ty⟩, eq⟩ := List.length_eq_one_iff.mp size
  rw [eq, List.lookup_cons] at lookup
  split at lookup
  · rename_i key
    cases lookup
    rw [eq, beq_iff_eq.mp key]
  · contradiction

/-- exprAt and exprInnerAt agree. Flattened conjunctions omit inner
Boolean writes. Six layers per level suffice through pairRhsAt. -/
theorem group_runs (tree : GroupedFormula e ps qs xs n) (small : n ≤ 16) :
    ∀ {outer}, Syntax.Located outer e → Input s h e → ParamDirect s h e ps xs n ∧ ParamFlat s h e qs xs n := by
  induction tree with
  | lit b sp =>
    intro outer loc input
    apply terminal (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel context
    apply step slots.cons.1 (by simp) context
    rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
    rfl
  | @test l r _ _ _ _ _ _ _ _ _ sp cmp left right =>
    intro outer loc input
    cases l; cases r
    obtain ⟨a,b⟩ := input.split_pair (grouped_closed left)
    apply terminal (by intro tail; rcases cmp with rfl | rfl <;> rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel context
    obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
    obtain ⟨here,rest⟩ := slots.cons
    exact step here (by simp) context (group_test_body sp cmp left right (by omega)
      (grouped_runs left (by omega) loc.binary.1 a) (grouped_runs right (by omega) loc.binary.2.1 b) rest (by omega))
  | neg sp _ ih =>
    intro outer loc input
    apply terminal (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel context
    obtain ⟨d,rfl⟩ : ∃ j, d = j+3 := ⟨d-3, by omega⟩
    obtain ⟨here,rest⟩ := slots.cons
    apply step here (by simp) context
    have sub := ((ih (by omega) loc.unary input.neg).1 (d := d) rest (by omega) (.inl rfl)).1
    rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
    simp only [Expr.k, show (_root_.Surface.UnaryOp.not == .neg) = false by decide,
      Bool.false_eq_true, ↓reduceIte, StateT.run_bind, sub, ok_bind, expectTy,
      bool_refl.2, isBv]
    rfl
  | group sp outer _ ih =>
    intro _ loc input
    apply terminal (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel context
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4, by omega⟩
    obtain ⟨here,rest⟩ := slots.cons
    apply step here (by simp) context
    rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
    simp only [Expr.k]
    exact rest.group outer (fun _ h => ((ih (by omega) loc.group input.group).1 (d := d) h (by omega) context).1)
  | @equal l r ls rs lf rf xs ys a b sp left right il ir =>
    intro outer loc input
    cases l; cases r
    obtain ⟨a,b⟩ := input.split_pair (group_closed left)
    apply terminal (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel context
    obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6, by omega⟩
    obtain ⟨here,rest⟩ := slots.cons
    obtain ⟨sl,sr⟩ := rest.append
    have first := ((il (by omega) loc.binary.1 a).1 (d := d) sl (by omega) (.inl rfl)).1
    have second := ((ir (by omega) loc.binary.2.1 b).1 (d := d) sr
      (by omega) (.inr rfl)).2
    apply step here (by simp) context
    have run := equality_of_checks sp context (by cases left <;> rfl)
      (group_context_free left (by unfold checkDepth; omega) st)
      (group_context_free right (by unfold checkDepth; omega) st) first second
    simpa only [write_append] using run
  | @conj l r _ _ _ _ _ _ _ _ sp left right il ir =>
    intro outer loc input
    cases l; cases r
    obtain ⟨a,b⟩ := input.split_pair (group_closed left)
    exact param_conjunction (il (by omega) loc.binary.1 a).2 (ir (by omega) loc.binary.2.1 b).1 sp

theorem arith_runs (tree : ArithFormula e ps qs xs n) (small : n ≤ 16) :
    ∀ {outer}, Syntax.Located outer e → Input s h e → ParamDirect s h e ps xs n ∧ ParamFlat s h e qs xs n := by
  exact group_runs tree.grouped small

theorem numeric_runs (tree : NumericFormula e ps qs xs n) (small : n ≤ 16) :
    ∀ {outer}, Syntax.Located outer e → Input s h e → ParamDirect s h e ps xs n ∧ ParamFlat s h e qs xs n := by
  exact arith_runs tree.arith small

theorem param_runs (tree : ParamFormula e ps qs xs n) (small : n ≤ 16) :
    ∀ {outer}, Syntax.Located outer e → Input s h e → ParamDirect s h e ps xs n ∧ ParamFlat s h e qs xs n := by
  exact numeric_runs tree.numeric small

theorem runs (tree : Mixed e ps qs n) (small : n ≤ 16) :
    ∀ {outer}, Syntax.Located outer e → Input s h e → Direct s h e ps n ∧ Flat s h e qs n := by
  intro outer loc input
  have both := param_runs tree.params small loc input
  exact ⟨direct_iff.mp both.1,flat_iff.mp both.2⟩

end Pipeline.Surface.Tr.Fragment.Mixed
