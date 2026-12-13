import Pipeline.Surface.Tr.FragmentMixedWrites

/-! # Experimental F0019 / #248, mixed predicates at both checker entry points -/

namespace Pipeline.Surface.Tr.Fragment.Mixed
open _root_.Surface _root_.Surface.Check
open BoolFormula (scan rest Operands rest_cons equality_of_checks)

variable {s : Schema} {h : Header} {e : _root_.Surface.Expr} {ps qs : TypeWrites} {n : Nat}

theorem context_free (tree : Mixed e ps qs n) {d : Nat} (depth : n ≤ d) (st : St) :
    (needsContextAt d e).run st = .ok (false, st) := by
  induction tree generalizing d with
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d => exact ih (Nat.le_of_succ_le_succ depth)
  | _ => cases d <;> first | contradiction | rfl

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem step {d k sp want st key id} {xs : TypeWrites}
    (fr : FreshType (save id key st xs) key sp) (plain : ∀ x, k ≠ .set [x])
    (context : want = none ∨ want = some Check.Ty.bool)
    (run : (exprBodyAt (d+1) (.mk k sp) want).run st =
      .ok ({ty := .bool}, save id key st xs)) :
    (exprAt (d+3) (.mk k sp) want).run st =
      .ok ({ty := .bool}, save id key st ((sp,.flag)::xs)) ∧
    (exprInnerAt (d+2) (.mk k sp) want).run st =
      .ok ({ty := .bool}, save id key st ((sp,.flag)::xs)) :=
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

private theorem terminal {e ps n} (stop : ∀ tail, chain.go .and e tail = (e,tail))
    (direct : Direct s h e ps n) : Direct s h e ps n ∧ Flat s h e ps n := by
  refine ⟨direct, ?_⟩
  intro st id d slots fuel tail
  rw [stop, scan, StateT.run_bind, (direct slots fuel (.inr rfl)).1, ok_bind]

theorem scan_conj {l r lf rs a b} (left : Flat s h l lf a) (right : Direct s h r rs b)
    (sp : Span) {st id d} (slots : Ready s h id st (rs ++ lf))
    (fuel : 6 * max a b ≤ d) (tail : Operands) :
    (scan (d+3) (chain.go .and (.mk (.binary .and l r) sp) tail)).run st =
      (rest (d+3) tail).run (save id (headerKey h) st (rs ++ lf)) := by
  obtain ⟨sl,sr⟩ := slots.append
  have run := (right (d := d) sr (by omega) (.inr rfl)).1
  rw [chain.go.eq_def]
  change (scan (d+3) (chain.go .and l ((r,sp)::tail))).run st = _
  rw [left sl (by omega), rest_cons sp tail run]
  simp only [save, List.foldr_append]

private theorem and_body {l r lf rs a b} (left : Flat s h l lf a) (right : Direct s h r rs b)
    (sp : Span) {st id d want} (slots : Ready s h id st (rs ++ lf))
    (fuel : 6 * max a b ≤ d) (context : want = none ∨ want = some Check.Ty.bool) :
    (exprBodyAt (d+5) (.mk (.binary .and l r) sp) want).run st =
      .ok ({ty := .bool}, save id (headerKey h) st (rs ++ lf)) := by
  have run := scan_conj left right sp slots fuel []
  rw [chain.go.eq_def] at run
  rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
  simp only [Expr.k]
  rw [binaryAt] <;> try solve | simp
  exact run

theorem conjunction {l r lf rs a b} (left : Flat s h l lf a) (right : Direct s h r rs b) (sp : Span) :
    Direct s h (.mk (.binary .and l r) sp) ((sp,.flag) :: (rs ++ lf)) (max a b + 1) ∧
    Flat s h (.mk (.binary .and l r) sp) (rs ++ lf) (max a b + 1) := by
  constructor
  · intro st id d want slots fuel context
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4, by omega⟩
    obtain ⟨here,sub⟩ := slots.cons
    exact step here (by simp) context (and_body left right sp sub (by omega) context)
  · intro st id d slots fuel tail
    exact scan_conj left right sp slots (by omega) tail

private theorem receiver {r : FieldLt} {outer} (input : Input s h (r.term .selfValue))
    (loc : Syntax.Located outer (r.term .selfValue)) : Direct s h (r.term .selfValue) r.marks 3 := by
  intro st id d want slots fuel context
  obtain ⟨d,rfl⟩ : ∃ j, d = j+10 := ⟨d-10, by omega⟩
  have a := input.receiver
  obtain ⟨_,fields,_⟩ := slots.scalar.layout
  have slot := slots.scalar.slot (a.fields (by rw [fields]; rfl))
  unfold FieldLt.term at loc
  obtain ⟨l,right,lo,sep,hi⟩ := loc.binary
  have lt := Nat.lt_of_le_of_lt sep right.span.2.1
  have pos : r.Slots st (headerKey h) :=
    ⟨slots.fresh _ (.tail _ (.tail _ (.tail _ (.head _)))),
      slots.fresh _ (.tail _ (.tail _ (.head _))), slots.fresh _ (.tail _ (.head _)),
      slots.fresh _ (.head _), l.projection.2, lt, Nat.lt_of_lt_of_le lt hi,
      Nat.lt_of_le_of_lt lo (Nat.lt_of_lt_of_le l.span.2.1 sep)⟩
  have body := r.comparison_body d (want := want) (slots.self a.self) slot (by simp) pos
  exact fresh_bool_step (slots.cons.1) (by simp [FieldLt.term,Expr.k]) context body

/-- Both entry points produce the same trace. Six extra layers per
level suffice even when the checker descends through pairRhsAt. -/
theorem runs (tree : Mixed e ps qs n) (small : n ≤ 16) :
    ∀ {outer}, Syntax.Located outer e → Input s h e → Direct s h e ps n ∧ Flat s h e qs n := by
  induction tree with
  | lit b sp =>
    intro outer loc input
    apply terminal (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel context
    apply step slots.cons.1 (by simp) context
    rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
    rfl
  | lt r =>
    intro outer loc input
    exact terminal (by intro tail; unfold FieldLt.term; rw [chain.go.eq_def] <;> rfl)
      (receiver input loc)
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
  | @equal l r ls rs lf rf a b sp left right il ir =>
    intro outer loc input
    cases l; cases r
    obtain ⟨a,b⟩ := input.pair left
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
      (left.context_free (by unfold checkDepth; omega) st)
      (right.context_free (by unfold checkDepth; omega) st) first second
    simpa only [save, List.foldr_append] using run
  | @conj l r _ _ _ _ _ _ sp left right il ir =>
    intro outer loc input
    cases l; cases r
    obtain ⟨a,b⟩ := input.pair left
    exact conjunction (il (by omega) loc.binary.1 a).2 (ir (by omega) loc.binary.2.1 b).1 sp

end Pipeline.Surface.Tr.Fragment.Mixed
