import Pipeline.Surface.Tr.FragmentGuardSequence

/-!
# Experimental F0019 / #248, coverage by selected source bodies

The reader checks that every callable is requested. Recover the actual
declarations using unique paths, including when a single predicate fills
both slots. Coverage can then be stated on the independent reader's result
without specifying file order, owners, or any checker or scanner output.
-/

namespace Pipeline.Surface.Tr.Fragment.Reuse
open _root_.Surface

variable {g : Graph} {m : String} {src : Source} {f : SourceFile}

/-- The last guard of the independent request reader rules out unused callables. -/
private theorem exhaustive {fs sp mo q} (ok : requests fs sp mo = some q) :
    ∀ b ∈ fs, b.path ∈ [q.1.init.path, q.1.next.path,
      q.1.constraint.path, q.1.invariant.path] := by
  unfold requests at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at ok
  obtain ⟨_, _, more⟩ := ok
  split at more <;> try contradiction
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at more
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, all, rfl⟩ := more
  unfold guard at all
  split at all <;> try contradiction
  rename_i pass
  exact fun b mem => List.contains_iff_mem.mp (List.all_eq_true.mp pass b mem)

private theorem requested (v : Valid g m src) (hf : g.files = [f]) :
    ∀ h ∈ f.ast.items.flatMap headers, headerPath h ∈
      [src.init.path, src.next.path, src.constraint.path, src.invariant.path] := by
  have readOk := v.1
  unfold read at readOk
  rw [hf] at readOk
  dsimp only at readOk
  split at readOk <;> try contradiction
  split at readOk <;> try contradiction
  split at readOk <;> try contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at readOk
  obtain ⟨_, _, _, _, _, _, q, req, _, _, rfl⟩ := readOk
  intro h mem
  apply exhaustive (fs := f.ast.items.flatMap Positions.bindings) req ⟨headerPath h, h.2⟩
  obtain ⟨item, here, inside⟩ := List.mem_flatMap.mp mem
  refine List.mem_flatMap.mpr ⟨item, here, ?_⟩
  cases item <;> simp only [headers, List.mem_nil_iff, List.mem_singleton] at inside <;>
    try contradiction
  · obtain ⟨method, found, rfl⟩ := List.mem_map.mp inside
    exact List.mem_map_of_mem found
  · subst h
    exact .head _

private theorem by_path {hs : List Header} (unique : (hs.map headerKey).Nodup)
    {a b : Header} (left : a ∈ hs) (right : b ∈ hs)
    (same : headerPath a = headerPath b) : a = b := by
  have key (h : Header) : String.intercalate "::" (headerPath h) = headerKey h := by
    obtain ⟨_|o,_⟩ := h <;> simp [headerPath,headerKey]
  have eq : headerKey a = headerKey b := by rw [← key, same, key]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp left
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp right
  have ij : i = j := unique.getElem_inj (hi := by simpa) (hj := by simpa) |>.mp (by simpa)
  subst j
  rfl

/-- These are the actual source headers, including owner spans. There is
no distinctness requirement between the two predicate references. -/
theorem selected_headers (v : Valid g m src) :
    ∃ f i n c a, g.files = [f] ∧
      (n, src.next.decl) ∈ f.ast.items.flatMap headers ∧
      headerPath (n, src.next.decl) = src.next.path ∧
      Inventory.Kinds src.toRequests ∧
      ∀ h ∈ f.ast.items.flatMap headers,
        h = (i, src.init.decl) ∨ h = (n, src.next.decl) ∨
        h = (c, src.constraint.decl) ∨ h = (a, src.invariant.decl) := by
  obtain ⟨f, hf, _⟩ := wellFormed_file v.2.1
  obtain ⟨mo, sp, model, spec, _⟩ := request_paths v hf
  have chosen := Inventory.targets v hf model spec
  obtain ⟨i, mi, pi⟩ := chosen.init.header
  obtain ⟨n, mn, pn⟩ := chosen.next.header
  obtain ⟨c, mc, pc⟩ := chosen.allow.header
  obtain ⟨a, ma, pa⟩ := chosen.safe.header
  refine ⟨f, i, n, c, a, hf, mn, pn, chosen.kinds, ?_⟩
  intro h mem
  have unique := (signature_inputs v hf).unique
  have paths := requested v hf h mem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at paths
  rcases paths with path | path | path | path
  · exact .inl (by_path unique mem mi (path.trans pi.symm))
  · exact .inr (.inl (by_path unique mem mn (path.trans pn.symm)))
  · exact .inr (.inr (.inl (by_path unique mem mc (path.trans pc.symm))))
  · exact .inr (.inr (.inr (by_path unique mem ma (path.trans pa.symm))))

/-- Independent syntax of the selected initial action. -/
def Initialization (b : _root_.Surface.Block) : Prop :=
  (∃ (r : IntRecord) (sp : Span), b = .mk [] r.term sp) ∨
  (∃ (r : LocalRecord) (sp : Span), b = r.body sp)

/-- Constant Boolean nests and comparisons on a named state parameter. -/
def Predicate (b : _root_.Surface.Block) : Prop :=
  (∃ e outer ps, b = .mk [] e outer ∧ BoolNest e ps) ∨
  (∃ (r : NamedLt) (sp : Span), b = .mk [] (r.term r.kind) sp)

open DualTail (Context Kind push)
open Annotated.ArithmeticCoverage (Atom Annotation typed_atoms)

/-- Boolean depth through empty groups, negation, conjunction and equality. Count both
children of an equality before knowing their sorts. Numeric comparison
operands keep their independent arithmetic budgets. -/
def layers : SExpr → Nat
  | .mk (.unary .not e) _ | .mk (.block (.mk [] e _)) _ => layers e + 1
  | .mk (.binary .and l r) _ | .mk (.binary .eq l r) _ => max (layers l) (layers r) + 1
  | _ => 1

/-- The layer condition follows from independent expression inference.
No checker, scanner or translation result is needed to count the layers. -/
theorem layers_bound {s method d env action want e t}
    (ok : expr s method d env action want e = some t) : layers e ≤ d := by
  induction d generalizing e action want t with
  | zero => contradiction
  | succ d ih =>
    rw [layers.eq_def]
    split
    · rw [expr] at ok
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
      obtain ⟨_,child,_⟩ := ok
      exact Nat.succ_le_succ (ih child)
    · rw [expr] at ok
      simp only [block, List.forIn_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.bind_some, pure, Option.some.injEq] at ok
      obtain ⟨_,⟨_,child,_⟩,_⟩ := ok
      exact Nat.succ_le_succ (ih child)
    · rw [expr] at ok
      simp only [show (_root_.Surface.BinaryOp.and == .eq) = false from rfl, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at ok
      obtain ⟨_,left,_,right,_⟩ := ok
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih left, ih right⟩)
    · rw [expr] at ok
      dsimp only at ok
      split at ok <;>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
      · obtain ⟨_,right,_,left,_⟩ := ok
        exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih left, ih right⟩)
      · obtain ⟨_,left,_,right,_⟩ := ok
        exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih left, ih right⟩)
    · exact Nat.succ_le_succ (Nat.zero_le _)

/-- A scalar initializer or guard. A comparison's operands each have
the remaining fifteen levels of the independent expression budget. -/
inductive Scalar (ρ : Context) : Kind → SExpr → Prop where
  | flag {e} (leaf : Atom ρ .flag e) : Scalar ρ .flag e
  | number {e} (tree : Annotated.ArithmeticCoverage.Tree Atom ρ 16 e) : Scalar ρ .num e
  | compare {op : _root_.Surface.BinaryOp} {l r} (sp : Span)
      (kind : op = .lt ∨ op = .eq)
      (left : Annotated.ArithmeticCoverage.Tree Atom ρ 15 l)
      (right : Annotated.ArithmeticCoverage.Tree Atom ρ 15 r) :
      Scalar ρ .flag (.mk (.binary op l r) sp)
  | neg {e} (sp : Span) (inner : Scalar ρ .flag e) (room : layers e < 16) :
      Scalar ρ .flag (.mk (.unary .not e) sp)
  | group {e} (body sp : Span) (inner : Scalar ρ .flag e) (room : layers e < 16) :
      Scalar ρ .flag (.mk (.block (.mk [] e body)) sp)
  | conj {l r} (sp : Span) (left : Scalar ρ .flag l) (right : Scalar ρ .flag r)
      (room : max (layers l) (layers r) < 16) :
      Scalar ρ .flag (.mk (.binary .and l r) sp)
  | equal {l r} (sp : Span) (left : Scalar ρ .flag l) (right : Scalar ρ .flag r)
      (room : max (layers l) (layers r) < 16) :
      Scalar ρ .flag (.mk (.binary .eq l r) sp)

/-- Independent typing discharges the extra layer for an initializer or
guard. This also works for operands already under a smaller allowance. -/
theorem Scalar.neg_of_expr {ρ e sp s method d env action want t} (inner : Scalar ρ .flag e)
    (typed : expr s method d env action want (.mk (.unary .not e) sp) = some t)
    (depth : d ≤ 16) : Scalar ρ .flag (.mk (.unary .not e) sp) := by
  have room := Nat.le_trans (layers_bound typed) depth
  rw [layers] at room
  exact .neg sp inner room

/-- An empty block passes its incoming scope and expectation to the tail. -/
theorem Scalar.group_of_expr {ρ e body sp s method d env action want t}
    (inner : Scalar ρ .flag e)
    (typed : expr s method d env action want (.mk (.block (.mk [] e body)) sp) = some t)
    (depth : d ≤ 16) : Scalar ρ .flag (.mk (.block (.mk [] e body)) sp) := by
  have room := Nat.le_trans (layers_bound typed) depth
  rw [layers] at room
  exact .group body sp inner room

/-- The two children share one smaller source budget. -/
theorem Scalar.conj_of_expr {ρ l r sp s method d env action want t}
    (left : Scalar ρ .flag l) (right : Scalar ρ .flag r)
    (typed : expr s method d env action want (.mk (.binary .and l r) sp) = some t)
    (depth : d ≤ 16) : Scalar ρ .flag (.mk (.binary .and l r) sp) := by
  have room := Nat.le_trans (layers_bound typed) depth
  rw [layers] at room
  exact .conj sp left right room

/-- Independent equality inference may visit either child first. -/
theorem Scalar.equal_of_expr {ρ l r sp s method d env action want t}
    (left : Scalar ρ .flag l) (right : Scalar ρ .flag r)
    (typed : expr s method d env action want (.mk (.binary .eq l r) sp) = some t)
    (depth : d ≤ 16) : Scalar ρ .flag (.mk (.binary .eq l r) sp) := by
  have room := Nat.le_trans (layers_bound typed) depth
  rw [layers] at room
  exact .equal sp left right room

private theorem prior_marks {num enabled pick d ρ e a u}
    (child : Annotated.operatorsBy num enabled pick d ρ e = some a)
    (old : Sorted.logicAt true true Sorted.bindings d ρ e = some u) : u = a := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [Annotated.operatorsBy] at child
    simpa only [old, Option.some.injEq] using child

/-- Both routes through the operator picker retain the child's actual
writes, even when the earlier logic pass recognized the child. -/
theorem operators_neg {num enabled pick d ρ e a} (sp : Span)
    (child : Annotated.operatorsBy num enabled pick d ρ e = some a) :
    Annotated.operatorsBy num enabled pick (d+1) ρ (.mk (.unary .not e) sp) =
      some (Sorted.flagInfo (a.marks.mark sp .flag) (a.height+1)) := by
  rw [Annotated.operatorsBy]
  dsimp only
  rw [Sorted.logicAt]
  dsimp only
  cases old : Sorted.logicAt true true Sorted.bindings d ρ e with
  | none => simp [child]
  | some u =>
    obtain rfl := prior_marks child old
    rfl

/-- The picker handles an empty block and negation identically. Grouping
uses the full child marks and adds just the outer expression span. -/
theorem operators_group {num enabled pick d ρ e a} (body sp : Span)
    (child : Annotated.operatorsBy num enabled pick d ρ e = some a) :
    Annotated.operatorsBy num enabled pick (d+1) ρ (.mk (.block (.mk [] e body)) sp) =
      some (Sorted.flagInfo (a.marks.mark sp .flag) (a.height+1)) :=
  operators_neg sp child

/-- A left conjunction contributes its flattened operands. A right
conjunction keeps its own root. Only the full trace adds this root. -/
theorem operators_conj {num enabled pick d ρ l r a b} (sp : Span)
    (left : Annotated.operatorsBy num enabled pick d ρ l = some a)
    (right : Annotated.operatorsBy num enabled pick d ρ r = some b) :
    Annotated.operatorsBy num enabled pick (d+1) ρ (.mk (.binary .and l r) sp) =
      let chain := a.flat.thenWrite b.marks
      some ⟨chain.mark sp .flag, chain, max a.height b.height + 1⟩ := by
  rw [Annotated.operatorsBy]
  dsimp only
  rw [Sorted.logicAt]
  dsimp only
  cases first : Sorted.logicAt true true Sorted.bindings d ρ l with
  | none => simp [left,right]
  | some u =>
    cases second : Sorted.logicAt true true Sorted.bindings d ρ r with
    | none => simp [left,right]
    | some v =>
      obtain rfl := prior_marks left first
      obtain rfl := prior_marks right second
      rfl

/-- In an arbitrary context a name can appear in both sort lists. The
successful operator scan ensures there is still depth at the reference
after peeling empty groups. Numeric depth decreases independently. -/
private theorem Scalar.number_miss {num enabled pick ρ e d a} (form : Scalar ρ .flag e)
    (hit : Annotated.operatorsBy num enabled pick d ρ e = some a)
    (miss : Sorted.logicAt true true Sorted.bindings d ρ e = none) (k : Nat) :
    Sorted.bindings.number k ρ e = none := by
  induction d generalizing e a k with
  | zero => contradiction
  | succ d ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases form with
      | flag leaf =>
        cases leaf with
        | bool => rfl
        | flagRef _ _ _ found =>
          simp only [Sorted.logicAt, Sorted.formula, found, ↓reduceIte] at miss
          contradiction
      | compare _ kind _ _ => rcases kind with rfl | rfl <;> rfl
      | neg | conj | equal => rfl
      | @group t body sp inner _ =>
        cases old : Sorted.logicAt true true Sorted.bindings d ρ t with
        | some u => simp [Sorted.logicAt,old] at miss
        | none =>
          rw [Annotated.operatorsBy] at hit
          simp only [miss, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hit
          obtain ⟨_,child,_⟩ := hit
          simp only [Sorted.Initializers.number, Sorted.Initializers.walk, ih inner child old k,
            Option.map_none]

/-- Equality keeps a prior Boolean pair, otherwise a successful numeric
pair takes priority over retrying the operands as scoped Booleans.
Both Boolean routes use the full child traces in contextual order. -/
theorem operators_equal_choice {num enabled pick d ρ l r a b} (sp : Span)
    (left : Annotated.operatorsBy num enabled pick d ρ l = some a)
    (right : Annotated.operatorsBy num enabled pick d ρ r = some b) :
    Annotated.operatorsBy num enabled pick (d+1) ρ (.mk (.binary .eq l r) sp) =
      let ordered := Sorted.flagInfo ((Wrapped.order 16 l r a.marks b.marks).mark sp .flag)
        (max a.height b.height + 1)
      some (match Sorted.logicAt true true Sorted.bindings d ρ l,
                  Sorted.logicAt true true Sorted.bindings d ρ r with
        | some _, some _ => ordered
        | _, _ => (Sorted.numericPair Sorted.bindings ρ sp l r).getD ordered) := by
  rw [Annotated.operatorsBy]
  dsimp only
  rw [Sorted.logicAt]
  dsimp only
  cases first : Sorted.logicAt true true Sorted.bindings d ρ l with
  | none =>
    cases Sorted.numericPair Sorted.bindings ρ sp l r <;> simp [left,right]
  | some u =>
    cases second : Sorted.logicAt true true Sorted.bindings d ρ r with
    | none =>
      cases Sorted.numericPair Sorted.bindings ρ sp l r <;> simp [left,right]
    | some v =>
      obtain rfl := prior_marks left first
      obtain rfl := prior_marks right second
      rfl

/-- Boolean equality combines the complete traces of both operands in
the selected order, including a contextual right-first visit. -/
theorem operators_equal {num enabled pick d ρ l r a b} (sp : Span)
    (lhs : Scalar ρ .flag l) (rhs : Scalar ρ .flag r)
    (left : Annotated.operatorsBy num enabled pick d ρ l = some a)
    (right : Annotated.operatorsBy num enabled pick d ρ r = some b) :
    Annotated.operatorsBy num enabled pick (d+1) ρ (.mk (.binary .eq l r) sp) =
      some (Sorted.flagInfo ((Wrapped.order 16 l r a.marks b.marks).mark sp .flag)
        (max a.height b.height + 1)) := by
  rw [operators_equal_choice sp left right]
  cases first : Sorted.logicAt true true Sorted.bindings d ρ l with
  | none => simp [Sorted.numericPair,lhs.number_miss left first 15]
  | some u =>
    cases second : Sorted.logicAt true true Sorted.bindings d ρ r with
    | none => simp [Sorted.numericPair,rhs.number_miss right second 15]
    | some => rfl

/-- Keep the arithmetic and binding pickers fixed as Boolean depth
decreases. A comparison can therefore use the same operand proof at
any positive remaining depth. -/
theorem Scalar.operators {ρ e d} (form : Scalar ρ .flag e)
    (room : layers e ≤ d) (n : Nat) :
    ∃ a, Annotated.operatorsBy (Annotated.arithmetic (Annotated.typedPick n) 15)
      true (Annotated.typedPick n) d ρ e = some a := by
  induction d generalizing e with
  | zero =>
    rw [layers.eq_def] at room
    split at room <;> omega
  | succ d ih =>
    cases form with
    | flag leaf =>
      cases leaf with
      | bool => exact ⟨_,rfl⟩
      | flagRef _ _ _ found =>
        simp only [Annotated.operatorsBy,Sorted.logicAt,Sorted.formula,found,↓reduceIte]
        exact ⟨_,rfl⟩
    | compare sp kind left right => exact left.operators sp kind right (typed_atoms n)
    | neg sp inner _ =>
      rw [layers] at room
      obtain ⟨_,child⟩ := ih inner (Nat.le_of_succ_le_succ room)
      exact ⟨_,operators_neg sp child⟩
    | group body sp inner _ =>
      rw [layers] at room
      obtain ⟨_,child⟩ := ih inner (Nat.le_of_succ_le_succ room)
      exact ⟨_,operators_group body sp child⟩
    | conj sp left right _ =>
      rw [layers] at room
      obtain ⟨hl,hr⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ room)
      obtain ⟨_,a⟩ := ih left hl
      obtain ⟨_,b⟩ := ih right hr
      exact ⟨_,operators_conj sp a b⟩
    | equal sp left right _ =>
      rw [layers] at room
      obtain ⟨hl,hr⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ room)
      obtain ⟨_,a⟩ := ih left hl
      obtain ⟨_,b⟩ := ih right hr
      exact ⟨_,operators_equal sp left right a b⟩

/-- A nonempty Boolean block uses the same expression allowance for
every initializer and the tail. Each initializer reads the old scope. -/
inductive FlagBody (P : Context → Kind → SExpr → Prop) :
    Context → List SStmt → SExpr → Prop where
  | done {ρ e} (tail : P ρ .flag e) : FlagBody P ρ [] e
  | step (b : Sequential.Binding) {ρ j ann ss e}
      (note : Annotation j ann) (value : P ρ j b.value)
      (rest : FlagBody P (push ρ b.binder.text j) ss e) :
      FlagBody P ρ (Annotated.stmt b ann :: ss) e

mutual
  /-- A Boolean operator can combine scalar expressions and locally scoped
  blocks. Each operand is classified in the same incoming context. -/
  inductive FlagOperand (P : Context → Kind → SExpr → Prop) (ρ : Context) : SExpr → Prop where
    | scalar {e} (value : Scalar ρ .flag e) : FlagOperand P ρ e
    | scopedBlock {e} (value : FlagBlock P ρ e) : FlagOperand P ρ e

  inductive FlagBlock (P : Context → Kind → SExpr → Prop) (ρ : Context) : SExpr → Prop where
    | block {b ss e} (body sp : Span) (line : FlagBody P ρ (b :: ss) e) :
        FlagBlock P ρ (.mk (.block (.mk (b :: ss) e body)) sp)
    | compare {op : _root_.Surface.BinaryOp} {l r} (sp : Span)
        (kind : op = .lt ∨ op = .eq)
        (left : Annotated.ArithmeticCoverage.Tree P ρ 15 l)
        (right : Annotated.ArithmeticCoverage.Tree P ρ 15 r) :
        FlagBlock P ρ (.mk (.binary op l r) sp)
    | neg {e} (sp : Span) (inner : FlagBlock P ρ e) (room : layers e < 16) :
        FlagBlock P ρ (.mk (.unary .not e) sp)
    | group {e} (body sp : Span) (inner : FlagBlock P ρ e) (room : layers e < 16) :
        FlagBlock P ρ (.mk (.block (.mk [] e body)) sp)
    | conj {l r} (sp : Span)
        (left : FlagOperand P ρ l)
        (right : FlagOperand P ρ r)
        (room : max (layers l) (layers r) < 16) :
        FlagBlock P ρ (.mk (.binary .and l r) sp)
    | equal {l r} (sp : Span)
        (left : FlagOperand P ρ l)
        (right : FlagOperand P ρ r)
        (room : max (layers l) (layers r) < 16) :
        FlagBlock P ρ (.mk (.binary .eq l r) sp)
end

/-- Source inference accounts for the outer operator. The block's local
expressions keep their own allowance, regardless of the prefix length. -/
theorem FlagBlock.neg_of_expr {P ρ e sp s method d env action want t}
    (inner : FlagBlock P ρ e)
    (typed : expr s method d env action want (.mk (.unary .not e) sp) = some t)
    (depth : d ≤ 16) : FlagBlock P ρ (.mk (.unary .not e) sp) := by
  have room := Nat.le_trans (layers_bound typed) depth
  rw [layers] at room
  exact .neg sp inner room

/-- An empty group spends an operator layer but no binding layer.
The enclosed computation starts and finishes in the incoming context. -/
theorem FlagBlock.group_of_expr {P ρ e body sp s method d env action want t}
    (inner : FlagBlock P ρ e)
    (typed : expr s method d env action want (.mk (.block (.mk [] e body)) sp) = some t)
    (depth : d ≤ 16) : FlagBlock P ρ (.mk (.block (.mk [] e body)) sp) := by
  have room := Nat.le_trans (layers_bound typed) depth
  rw [layers] at room
  exact .group body sp inner room

/-- Siblings share the incoming context. Source inference gives each
operand the smaller operator allowance, including a flattened left chain. -/
theorem FlagBlock.conj_of_expr {P ρ l r sp s method d env action want t}
    (left : FlagOperand P ρ l)
    (right : FlagOperand P ρ r)
    (typed : expr s method d env action want (.mk (.binary .and l r) sp) = some t)
    (depth : d ≤ 16) : FlagBlock P ρ (.mk (.binary .and l r) sp) := by
  have room := Nat.le_trans (layers_bound typed) depth
  rw [layers] at room
  exact .conj sp left right room

/-- Independent equality inference supplies the same depth bound
regardless of which operand needs a contextual type. -/
theorem FlagBlock.equal_of_expr {P ρ l r sp s method d env action want t}
    (left : FlagOperand P ρ l)
    (right : FlagOperand P ρ r)
    (typed : expr s method d env action want (.mk (.binary .eq l r) sp) = some t)
    (depth : d ≤ 16) : FlagBlock P ρ (.mk (.binary .eq l r) sp) := by
  have room := Nat.le_trans (layers_bound typed) depth
  rw [layers] at room
  exact .equal sp left right room

/-- A nonempty block spends one picker layer, regardless of the number
of bindings. Both sorts use the same smaller language for every initializer
and for the exit. Scalar trees remain available at every positive layer. -/
def Inside : Nat → Context → Kind → SExpr → Prop
  | 0 => Atom
  | n+1 => fun ρ j e => Scalar ρ j e ∨ match j with
      | .flag => FlagBlock (Inside n) ρ e
      | .num => Annotated.ArithmeticCoverage.Tree (Inside n) ρ 16 e

/-- Empty block receivers preserve the implicit state and lexical scope. -/
inductive SelfGroups : SExpr → Prop where
  | leaf (base : Span) : SelfGroups (.mk .selfValue base)
  | group {inner} (body sp : Span) (inside : SelfGroups inner) :
      SelfGroups (.mk (.block (.mk [] inner body)) sp)

/-- Recover the ordered block and expression spans directly from syntax.
The layer count includes the final self read. -/
private theorem SelfGroups.spine {e} (form : SelfGroups e) :
    ∃ base gs, e = ActionScope.wrapSelf base gs ∧ layers e = gs.length + 1 := by
  induction form with
  | leaf base => exact ⟨base,[],rfl,rfl⟩
  | group body sp _ ih =>
    obtain ⟨base,gs,rfl,count⟩ := ih
    exact ⟨base,(body,sp)::gs,rfl,by rw [layers,count,List.length_cons]⟩

/-- Scalar bindings and guards can alternate. Each initializer reads the
incoming scope, while only the suffix sees the new sort of the binder. -/
inductive Sequence : Context → List SStmt → Prop where
  | done {ρ} : Sequence ρ []
  | bind (b : Sequential.Binding) {ρ j ann ss}
      (safe : b.binder.text ≠ "self") (note : Annotation j ann)
      (value : Scalar ρ j b.value) (rest : Sequence (push ρ b.binder.text j) ss) :
      Sequence ρ (Annotated.stmt b ann :: ss)
  | guard {ρ e ss} (sp : Span) (test : Scalar ρ .flag e) (rest : Sequence ρ ss) :
      Sequence ρ (.require e sp :: ss)
  | bindBlock (b : Sequential.Binding) {ρ ann ss}
      (safe : b.binder.text ≠ "self") (note : Annotation .flag ann)
      (value : FlagBlock (Inside 15) ρ b.value) (rest : Sequence (push ρ b.binder.text .flag) ss) :
      Sequence ρ (Annotated.stmt b ann :: ss)
  | bindNumeric (b : Sequential.Binding) {ρ ann ss first more tail body sp}
      (safe : b.binder.text ≠ "self") (note : Annotation .num ann)
      (shape : b.value = .mk (.block (.mk (first :: more) tail body)) sp)
      (line : Annotated.ArithmeticCoverage.Body (Inside 15) ρ (first :: more) tail)
      (rest : Sequence (push ρ b.binder.text .num) ss) :
      Sequence ρ (Annotated.stmt b ann :: ss)
  | bindArithmetic (b : Sequential.Binding) {ρ ann ss}
      (safe : b.binder.text ≠ "self") (note : Annotation .num ann)
      (tree : Annotated.ArithmeticCoverage.Tree (Inside 15) ρ 16 b.value)
      (rest : Sequence (push ρ b.binder.text .num) ss) :
      Sequence ρ (Annotated.stmt b ann :: ss)
  | guardBlock {ρ e ss} (sp : Span) (test : FlagBlock (Inside 15) ρ e) (rest : Sequence ρ ss) :
      Sequence ρ (.require e sp :: ss)
  | project {ρ ann ss} (x : Ident) (lhs pat base : Span) (field : Ident) (proj pos : Span)
      (safe : x.text ≠ "self") (note : Annotation .num ann)
      (rest : Sequence (push ρ x.text .num) ss) :
      Sequence ρ (Annotated.stmt ⟨x,lhs,pat,.mk (.field (.mk .selfValue base) field) proj,pos⟩ ann :: ss)
  | grouped {ρ ann ss inner} (x : Ident) (lhs pat body group : Span) (field : Ident)
      (proj pos : Span) (safe : x.text ≠ "self") (note : Annotation .num ann)
      (inside : SelfGroups inner) (room : layers inner ≤ 16)
      (rest : Sequence (push ρ x.text .num) ss) :
      Sequence ρ (Annotated.stmt ⟨x,lhs,pat,
        .mk (.field (.mk (.block (.mk [] inner body)) group) field) proj,pos⟩ ann :: ss)

private theorem scalar_input (s : Schema) (h : Header) (n : Nat) {ρ j e} (form : Scalar ρ j e) :
    ActionScope.ValueRoot e ∧ ∃ a, Annotated.typedPick (n+1) ρ e = some (j,a) := by
  cases keep : form with
  | flag leaf =>
    refine ⟨?_,typed_atoms (n+1) leaf⟩
    cases leaf <;> constructor
  | number tree =>
    obtain ⟨a,ok,_⟩ := tree.typedInitializer s h n
    refine ⟨?_,a,ok⟩
    cases tree with
    | atom leaf => cases leaf <;> constructor
    | _ => constructor
  | compare sp kind left right =>
    obtain ⟨a,ok,_⟩ := left.typedComparison s h n sp kind right
    exact ⟨.binary,a,ok⟩
  | neg _ _ room | group _ _ _ room | conj _ _ _ room | equal _ _ _ room =>
    obtain ⟨a,hit⟩ := form.operators
      (d := 16) (by rw [layers]; exact room) n
    refine ⟨by constructor,a,?_⟩
    rw [Annotated.typedPick]
    dsimp only
    rw [hit]

/-- Sibling expressions use the same picker. Each step records the
initializer before the suffix and charges one plus their maximum height. -/
private theorem FlagBody.recognized {P pick ρ ss e} (line : FlagBody P ρ ss e)
    (picks : Annotated.ArithmeticCoverage.Picks pick P) (sound : Annotated.Sound pick) :
    ∃ a, Annotated.scan pick ρ ss e = some (.flag,a) ∧ Annotated.Chain .flag ρ ss e a := by
  induction line with
  | done tail =>
    obtain ⟨a,hit⟩ := picks tail
    exact ⟨a,hit,.done (sound hit)⟩
  | @step b ρ j ann ss e note value _ ih =>
    have ok : Annotated.agrees j ann := by cases note <;> simp [Annotated.agrees]
    obtain ⟨a,hit⟩ := picks value
    obtain ⟨u,rest,chain⟩ := ih
    refine ⟨Series.cons a u,?_,.step b ok (sound hit) chain⟩
    simp only [Annotated.stmt,Annotated.scan,hit,Option.bind_eq_bind,Option.bind_some,
      ok,↓reduceIte,rest]
    rfl

/-- Both operand kinds use the same picker at every operator depth.
Keep the earlier logic result on a hit. Otherwise a nonempty block uses
the scoped walk. Only a left conjunction contributes its flat trace. -/
private theorem operand_operators {P n ρ e d}
    (form : FlagOperand P ρ e) (room : layers e ≤ d)
    (picks : Annotated.ArithmeticCoverage.Picks (Annotated.typedPick n) P)
    (sound : Annotated.Sound (Annotated.typedPick n)) :
    ∃ a, Annotated.operatorsBy (Annotated.arithmetic (Annotated.typedPick n) 15)
      true (Annotated.typedPick n) d ρ e = some a := by
  induction d generalizing e with
  | zero =>
    rw [layers.eq_def] at room
    split at room <;> omega
  | succ d ih =>
    rcases form with scalar | tree
    · exact scalar.operators room n
    cases tree with
    | compare sp kind left right => exact left.operators sp kind right picks
    | block body sp line =>
      rw [Annotated.operatorsBy]
      dsimp only
      split
      · exact ⟨_,rfl⟩
      · obtain ⟨_,hit,_⟩ := line.recognized picks sound
        rw [hit]
        exact ⟨_,rfl⟩
    | neg sp inner _ =>
      rw [layers] at room
      obtain ⟨_,child⟩ := ih (.scopedBlock inner) (Nat.le_of_succ_le_succ room)
      exact ⟨_,operators_neg sp child⟩
    | group body sp inner _ =>
      rw [layers] at room
      obtain ⟨_,child⟩ := ih (.scopedBlock inner) (Nat.le_of_succ_le_succ room)
      exact ⟨_,operators_group body sp child⟩
    | conj sp left right _ | equal sp left right _ =>
      rw [layers] at room
      obtain ⟨hl,hr⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ room)
      obtain ⟨_,a⟩ := ih left hl
      obtain ⟨_,b⟩ := ih right hr
      first
      | exact ⟨_,operators_conj sp a b⟩
      | exact ⟨_,operators_equal_choice sp a b⟩

section Numeric
open Sorted (Initializers logicAt bindings equalityLayer equalities equalityLayers)
open Annotated.ArithmeticCoverage (Body Picks)

variable {P : Context → Kind → SExpr → Prop} {I : Initializers}
  {ρ σ : Context} {e : SExpr} {d : Nat}

/-- An earlier Boolean pass need only see a subset of the source flags.
Each numeric binding must keep its name out of the flag view of the suffix. -/
private structure Excludes (I : Initializers) (P : Context → Kind → SExpr → Prop) : Prop where
  tail : ∀ {ρ σ : Context} {e}, P ρ .num e → σ .flag ⊆ ρ .flag →
    ∀ k, logicAt true true I k σ e = none
  init : ∀ {ρ σ : Context} {e a}, P ρ .num e → σ .flag ⊆ ρ .flag →
    I.pick (I.number 16) σ e ≠ some (.flag,a)

private theorem walk_miss {ss} (exclude : Excludes I P) (line : Body P ρ ss e)
    (sub : σ .flag ⊆ ρ .flag) (k : Nat) :
    I.walk (I.number 16) (logicAt true true I k) σ ss e = none := by
  induction line generalizing σ with
  | done last => exact exclude.tail last sub k
  | @step b ρ j _ _ _ init note _ ih =>
    cases note with
    | explicit => rfl
    | inferred =>
      simp only [Annotated.stmt,Initializers.walk,Option.bind_eq_bind]
      cases hit : I.pick (I.number 16) σ b.value with
      | none => rfl
      | some pair =>
        obtain ⟨sort,u⟩ := pair
        have keep : push σ b.binder.text sort .flag ⊆ push ρ b.binder.text j .flag := by
          intro y mem
          rcases DualTail.push_hit mem with ⟨rfl,rfl⟩ | ⟨ne,old⟩
          · cases j with
            | flag => simp [push]
            | num => exact (exclude.init init sub hit).elim
          · have found := sub old
            unfold push
            split <;> simp [ne,found]
        simp only [Option.bind_some,ih keep,Option.bind_none]

private theorem atom_miss (I : Initializers) (leaf : Atom ρ .num e)
    (sub : σ .flag ⊆ ρ .flag) (k : Nat) : logicAt true true I k σ e = none := by
  cases k with
  | zero => rfl
  | succ =>
    cases leaf with
    | int | neg => rfl
    | numRef x _ _ _ clear =>
      have no : x.text ∉ σ .flag := fun hit => clear (sub hit)
      simp only [logicAt,Sorted.formula,no,↓reduceIte]

private theorem tree_miss (exclude : Excludes I P)
    (tree : Annotated.ArithmeticCoverage.Tree P ρ d e) (sub : σ .flag ⊆ ρ .flag)
    (k : Nat) : logicAt true true I k σ e = none := by
  induction tree generalizing k with
  | atom leaf => exact atom_miss I leaf sub k
  | add | sub => cases k <;> rfl
  | group _ _ _ ih =>
    cases k with
    | zero => rfl
    | succ => rw [logicAt]; dsimp only; rw [ih]; rfl
  | block _ _ line =>
    cases k with
    | zero => rfl
    | succ => rw [logicAt]; dsimp only; rw [walk_miss exclude line sub]; rfl

/-- A numeric tree can be classified by the earlier initializer only as
a number. The unscoped probes stop at any nonempty block. The scoped
probe receives the exclusion proved for the next smaller language. -/
private theorem pick_numeric (m : Nat) {a}
    (tree : Annotated.ArithmeticCoverage.Tree P ρ d e) (sub : σ .flag ⊆ ρ .flag)
    (deep : ∀ r, logicAt true true (equalities.flagLayers r) 16 σ e = none)
    (num : Series.Parse) :
    (equalities.flagLayers m).pick num σ e ≠ some (.flag,a) := by
  have choice : Sorted.choose num σ e = (num σ e).map (Prod.mk .num) := by
    cases tree with
    | atom leaf =>
      cases leaf with
      | int | neg => rfl
      | numRef x _ _ _ clear =>
        have no : x.text ∉ σ .flag := fun hit => clear (sub hit)
        simp only [Sorted.choose,no,↓reduceIte]
    | _ => rfl
  have lt : Sorted.comparisonInit (equalityLayers 15) σ e = none := by
    cases tree with
    | atom leaf => cases leaf <;> rfl
    | _ => rfl
  have flat (k : Nat) : Sorted.formula k σ e = none ∧
      ∀ L, logicAt false true L k σ e = none := by
    clear deep choice lt
    induction tree generalizing k with
    | atom leaf =>
      cases k with
      | zero => exact ⟨rfl,fun _ => rfl⟩
      | succ =>
        cases leaf with
        | int | neg => exact ⟨rfl,fun _ => rfl⟩
        | numRef x _ _ _ clear =>
          have no : x.text ∉ σ .flag := fun hit => clear (sub hit)
          simp [logicAt,Sorted.formula,no]
    | group _ _ _ ih =>
      cases k with
      | zero => exact ⟨rfl,fun _ => rfl⟩
      | succ k =>
        constructor
        · rw [Sorted.formula]; dsimp only; rw [(ih k).1]; rfl
        · intro L; rw [logicAt]; dsimp only; rw [(ih k).2]; rfl
    | add | sub | block => cases k <;> exact ⟨rfl,fun _ => rfl⟩
  have same : (equalities.flagLayers m).pick num σ e = equalities.pick num σ e := by
    cases m with
    | zero => rfl
    | succ r =>
      have miss : (equalities.flagLayers r).scopedFlag σ e = none := by
        simp only [Initializers.scopedFlag,Initializers.finalFlag,Sorted.logicWith,
          (flat 16).2,deep,Option.map_none]
      rw [Initializers.flagLayers]
      simp only [Initializers.withFlags,miss,Option.map_none]
      cases equalities.pick num σ e <;> rfl
  rw [same]
  change (equalityLayer (equalityLayers 15)).pick num σ e ≠ some (.flag,a)
  simp only [equalityLayer,Sorted.pickWith,Sorted.pickComparison,Sorted.pickFormula,
    choice,(flat 16).1,lt,Sorted.logicWith,(flat 16).2,Option.map_none]
  cases num σ e with
  | some => simp
  | none => simp only [Option.map_none]; split <;> simp

private theorem inside_atom {n j} (leaf : Atom ρ j e) : Inside n ρ j e := by
  cases n with
  | zero => exact leaf
  | succ =>
    cases j with
    | flag => exact .inl (.flag leaf)
    | num => exact .inl (.number (.atom leaf))

private theorem inside_body {n ss} (line : Body Atom ρ ss e) : Body (Inside n) ρ ss e := by
  induction line with
  | done leaf => exact .done (inside_atom leaf)
  | step b leaf note _ ih => exact .step b (inside_atom leaf) note ih

/-- Invert numeric coverage uniformly, including the older scalar
derivations whose nonempty blocks can only contain atoms. -/
theorem Inside.numeric_iff {n ρ e} : Inside (n+1) ρ .num e ↔
    Annotated.ArithmeticCoverage.Tree (Inside n) ρ 16 e := by
  constructor
  · intro form
    rcases form with scalar | tree
    · cases scalar with
      | number tree =>
        suffices ∀ {d x}, Annotated.ArithmeticCoverage.Tree Atom ρ d x →
            Annotated.ArithmeticCoverage.Tree (Inside n) ρ d x from this tree
        intro d x t
        induction t with
        | atom leaf => exact .atom leaf
        | block body sp line => exact .block body sp (inside_body line)
        | group body sp _ ih => exact .group body sp ih
        | add sp _ _ il ir => exact .add sp il ir
        | sub sp _ _ il ir => exact .sub sp il ir
    · exact tree
  · exact fun tree => .inr tree

/-- The earlier flag parser can spend a different number of layers
from the source tree. Generalize its allowance before descending into
the body, so both its tail and its initializer probes are covered. -/
private theorem inside_excludes (n m : Nat) : Excludes (equalities.flagLayers m) (Inside n) := by
  induction n generalizing m with
  | zero =>
    exact ⟨atom_miss _,fun leaf sub => pick_numeric m
      (Annotated.ArithmeticCoverage.Tree.atom (P := Atom) (d := 0) leaf) sub
      (fun _ => atom_miss _ leaf sub 16) _⟩
  | succ n ih =>
    exact ⟨fun form sub => tree_miss (ih m) (Inside.numeric_iff.mp form) sub,
      fun form sub => pick_numeric m (Inside.numeric_iff.mp form) sub
        (fun r => tree_miss (ih r) (Inside.numeric_iff.mp form) sub 16) _⟩

private theorem numeric_miss {n} (tree : Annotated.ArithmeticCoverage.Tree (Inside n) ρ d e)
    (picks : Picks (Annotated.typedPick n) (Inside n)) (depth : Nat) :
    Annotated.operatorsBy (Annotated.arithmetic (Annotated.typedPick n) 15) true
      (Annotated.typedPick n) depth ρ e = none := by
  induction depth generalizing d e with
  | zero => rfl
  | succ depth ih =>
    rw [Annotated.operatorsBy]
    dsimp only
    rw [tree_miss (I := bindings) (inside_excludes n 16) tree (List.Subset.refl _)]
    cases tree with
    | atom leaf => cases leaf <;> rfl
    | add | sub => rfl
    | group _ _ inner => dsimp only; rw [ih inner]; rfl
    | block _ _ line =>
      obtain ⟨_,hit⟩ := line.recognized picks
      dsimp only
      rw [hit]

/-- Groups and arithmetic operators share the arithmetic depth. A block
uses the smaller initializer layer for every binding and its tail. -/
private theorem numeric_input (s : Schema) (h : Header) {n ρ e}
    (picks : Picks (Annotated.typedPick n) (Inside n))
    (tree : Annotated.ArithmeticCoverage.Tree (Inside n) ρ 16 e) :
    ActionScope.ValueRoot e ∧ ∃ a, Annotated.typedPick (n+1) ρ e = some (.num,a) ∧
      Annotated.ScopedValue .num ρ e a := by
  constructor
  · cases tree with
    | atom leaf => cases leaf <;> constructor
    | _ => constructor
  obtain ⟨_,hit⟩ := tree.recognized picks
  have miss := numeric_miss tree picks 16
  suffices ∃ a, Annotated.typedPick (n+1) ρ e = some (.num,a) by
    obtain ⟨a,ok⟩ := this
    exact ⟨a,ok,Annotated.typedPick_sound s h _ ok⟩
  rw [Annotated.typedPick]
  dsimp only
  split
  · cases tree with
    | atom leaf => cases leaf
    | block _ _ line =>
      obtain ⟨_,body⟩ := line.recognized picks
      rw [body]
      exact ⟨_,rfl⟩
  · rw [miss,hit]
    exact ⟨_,rfl⟩

end Numeric

/-- Each nonempty block spends one picker layer. Its tail sees
the final local scope, but the result is certified in the incoming one.
The enclosing mark follows all the inner writes. -/
theorem Inside.picked (s : Schema) (h : Header) {n ρ j e} (form : Inside n ρ j e) :
    ActionScope.ValueRoot e ∧ ∃ a, Annotated.typedPick n ρ e = some (j,a) ∧
      Annotated.ScopedValue j ρ e a := by
  induction n generalizing ρ j e with
  | zero =>
    rw [Inside] at form
    obtain ⟨a,hit⟩ := typed_atoms 0 form
    refine ⟨?_,a,hit,Annotated.typedPick_sound s h 0 hit⟩
    cases form <;> constructor
  | succ n ih =>
    rw [Inside] at form
    have picks : Annotated.ArithmeticCoverage.Picks (Annotated.typedPick n) (Inside n) := by
      intro σ k t child
      obtain ⟨_,a,hit,_⟩ := ih child
      exact ⟨a,hit⟩
    rcases form with value | block
    · obtain ⟨root,a,hit⟩ := scalar_input s h n value
      exact ⟨root,a,hit,Annotated.typedPick_sound s h _ hit⟩
    cases j with
    | num => exact numeric_input s h picks block
    | flag =>
      change FlagBlock (Inside n) ρ e at block
      have sound : Annotated.Sound (Annotated.typedPick n) := Annotated.typedPick_sound s h n
      cases keep : block with
      | block body sp line =>
        obtain ⟨a,hit,chain⟩ := line.recognized picks sound
        refine ⟨.block,Annotated.enclose .flag sp a,?_,chain.block⟩
        rw [Annotated.typedPick]
        simp only [hit,Option.bind_eq_bind,Option.bind_some]
        rfl
      | compare sp kind left right =>
        obtain ⟨a,hit⟩ := left.operators (d := 15) sp kind right picks
        refine ⟨.binary,a,?_,Annotated.typedPick_sound s h (n+1) ?_⟩ <;>
          rw [Annotated.typedPick] <;> dsimp only <;> rw [hit]
      | neg _ _ room | group _ _ _ room | conj _ _ _ room | equal _ _ _ room =>
        obtain ⟨a,hit⟩ := operand_operators (.scopedBlock block)
          (d := 16) (by rw [layers]; exact room) picks sound
        refine ⟨by constructor,a,?_,Annotated.typedPick_sound s h (n+1) ?_⟩ <;>
          rw [Annotated.typedPick] <;> dsimp only <;> rw [hit]

/-- A direct numeric block uses the same inner grammar as a comparison
operand. Each binding and the numeric tail share the smaller picker.
The block pops the local scope and adds its own mark last. -/
theorem numeric_block (s : Schema) (h : Header) {n ρ first more tail}
    (body sp : Span) (line : Annotated.ArithmeticCoverage.Body (Inside n) ρ (first :: more) tail) :
    ∃ a, Annotated.scan (Annotated.typedPick n) ρ (first :: more) tail = some (.num,a) ∧
      Annotated.typedPick (n+1) ρ (.mk (.block (.mk (first :: more) tail body)) sp) =
        some (.num,Annotated.enclose .num sp a) ∧
      Annotated.ScopedValue .num ρ (.mk (.block (.mk (first :: more) tail body)) sp)
        (Annotated.enclose .num sp a) := by
  obtain ⟨a,hit⟩ := line.recognized (pick := Annotated.typedPick n) (by
    intro σ k e form
    obtain ⟨_,u,ok,_⟩ := form.picked s h
    exact ⟨u,ok⟩)
  refine ⟨a,hit,?_,(Annotated.scan_sound (Annotated.typedPick_sound s h n) hit).block⟩
  rw [Annotated.typedPick]
  simp only [hit,Option.bind_eq_bind,Option.bind_some]
  rfl

/-- Numeric initializers use the same induction as numeric block exits. -/
theorem numeric_initializer (s : Schema) (h : Header) {n ρ e}
    (tree : Annotated.ArithmeticCoverage.Tree (Inside n) ρ 16 e) :
    ActionScope.ValueRoot e ∧ ∃ a, Annotated.typedPick (n+1) ρ e = some (.num,a) ∧
      Annotated.ScopedValue .num ρ e a :=
  (Inside.numeric_iff.mpr tree).picked s h

open ActionScope in
/-- Prefixes before a projection keep their original picks, even though
the full action picker must now be available throughout the sequence. -/
private theorem earlier_hit {ρ e j a} (hit : Annotated.typedPick 16 ρ e = some (j,a)) :
    initializer ρ e = some (j,a) := by
  have left {x y : Option (DualTail.Kind × Series.Info)} : x = some (j,a) →
      (match x with | some t => some t | none => y) = some (j,a) := by intro h; rw [h]
  apply left (x := nestedPick ρ e)
  apply left (x := comparisonPick ρ e)
  apply left (x := operatorPick ρ e)
  apply left (x := leafPick ρ e)
  apply left (x := boundPick ρ e)
  apply left (x := groupedPick ρ e)
  apply left (x := equalPick ρ e)
  apply left (x := joinPick ρ e)
  rw [joinPick,negPick,fieldPick,bothPick,arithmeticPick,receiverPick,orderedPick,
    sumPick,pathPick,equalityPick,literalPick,less,forward,hit]

/-- The schedule and fuel are outputs. The same derivation handles
Boolean and numeric copies, comparisons, direct receiver fields and
both annotation forms. -/
theorem Sequence.recognized (s : Schema) (h : Header) {ρ ss} (form : Sequence ρ ss) (sp : Span) :
    ∃ w k, ActionScope.analyze sp ρ ss = some (w,k) := by
  suffices ∃ w k, ActionScope.Proposed sp ρ ss w k by
    obtain ⟨w,k,plan⟩ := this
    exact ⟨w,k,ActionScope.Steps.analyzed plan⟩
  induction form with
  | done => exact ⟨_,_,.done⟩
  | bind b safe note value _ ih =>
    obtain ⟨root,a,ok⟩ := scalar_input s h 15 value
    obtain ⟨_,_,tail⟩ := ih
    exact ⟨_,_,.letStep b (by cases note <;> simp [Annotated.agrees]) safe root (earlier_hit ok) tail⟩
  | guard _ test _ ih =>
    obtain ⟨_,a,ok⟩ := scalar_input s h 15 test
    obtain ⟨_,_,tail⟩ := ih
    exact ⟨_,_,.requireStep (.inl ok) tail⟩
  | bindBlock b safe note value _ ih =>
    have input : Inside 16 _ .flag b.value := .inr value
    obtain ⟨root,a,ok,_⟩ := input.picked s h
    obtain ⟨_,_,tail⟩ := ih
    exact ⟨_,_,.letStep b (by cases note <;> simp [Annotated.agrees]) safe root (earlier_hit ok) tail⟩
  | @bindNumeric b _ _ _ _ _ _ body sp safe note shape line _ ih =>
    obtain ⟨_,_,ok,_⟩ := numeric_block s h body sp line
    rw [← shape] at ok
    obtain ⟨_,_,tail⟩ := ih
    exact ⟨_,_,.letStep b (by cases note <;> simp [Annotated.agrees]) safe
      (by rw [shape]; exact .block) (earlier_hit ok) tail⟩
  | bindArithmetic b safe note tree _ ih =>
    obtain ⟨root,_,ok,_⟩ := numeric_initializer s h tree
    obtain ⟨_,_,tail⟩ := ih
    exact ⟨_,_,.letStep b (by cases note <;> simp [Annotated.agrees]) safe root (earlier_hit ok) tail⟩
  | guardBlock _ test _ ih =>
    have input : Inside 16 _ .flag _ := .inr test
    obtain ⟨_,a,ok,_⟩ := input.picked s h
    obtain ⟨_,_,tail⟩ := ih
    exact ⟨_,_,.requireStep (.inl ok) tail⟩
  | @project ρ ann ss x lhs pat base field proj pos safe note _ ih =>
    obtain ⟨w,k,tail⟩ := ih
    have agree : Annotated.agrees .num ann := by cases note <;> simp [Annotated.agrees]
    exact ⟨_,_,ActionScope.analyze_sound (ActionScope.analyze_projection
      ⟨x,lhs,pat,.mk (.field (.mk .selfValue base) field) proj,pos⟩ rfl safe agree
      (ActionScope.Steps.analyzed tail))⟩
  | @grouped ρ ann ss inner x lhs pat body group field proj pos safe note inside room _ ih =>
    obtain ⟨base,gs,rfl,count⟩ := inside.spine
    obtain ⟨w,k,tail⟩ := ih
    have agree : Annotated.agrees .num ann := by cases note <;> simp [Annotated.agrees]
    exact ⟨_,_,ActionScope.analyze_sound (ActionScope.analyze_wrapped
      x lhs pat base body group gs field proj pos (by omega) safe agree
      (ActionScope.Steps.analyzed tail))⟩

/-- The sequence grammars classify statements independently of successful
checking, recording or translation. The receiver tail may stand alone. -/
def Statements (ss : List SStmt) : Prop :=
  CompareGuards.Conditions ss ∨ Sequence DualTail.empty ss ∨
    ActionScope.FieldSequence DualTail.empty ss

/-- A sufficient source grammar, intentionally separate from Valid. -/
structure Supported (src : Source) : Prop where
  init : Initialization src.init.decl.body
  next : ∃ ss sp outer, src.next.decl.body = .mk ss (.mk .selfValue sp) outer ∧ Statements ss
  constraint : Predicate src.constraint.decl.body
  invariant : Predicate src.invariant.decl.body

/-- A direct let at any position is inferred in the environment of
its prefix. The independent walk has not yet installed its binder. -/
private theorem let_input {d s method env action want sizes ss tail t path pat ann e pos}
    (ok : Sequential.scanAt d s method env action want sizes ss tail = some t)
    (atLet : .let_ (.mk (.path path) pat) ann e pos ∈ ss) :
    ∃ before expected value, expr s method d before false expected e = some value := by
  induction ss generalizing env sizes with
  | nil => contradiction
  | cons stmt ss ih =>
    rcases List.mem_cons.mp atLet with rfl | later
    · simp only [Sequential.scanAt,List.forIn_cons,pure,Option.bind_eq_bind,
        Option.bind_eq_some_iff,Option.some.injEq] at ok
      obtain ⟨_,⟨_,⟨_,_,_,_,_,hit,_⟩,_⟩,_⟩ := ok
      exact ⟨_,_,_,hit⟩
    · simp only [Sequential.scanAt,List.forIn_cons,pure,Option.bind_eq_bind,
        Option.bind_eq_some_iff,Option.some.injEq] at ok
      obtain ⟨_,⟨step,first,after⟩,_,last,eq⟩ := ok
      suffices ∃ next, step = .yield next by
        obtain ⟨⟨locals,rest⟩,rfl⟩ := this
        refine ih (env := locals) (sizes := rest) ?_ later
        simp only [Sequential.scanAt,pure,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq]
        exact ⟨_,after,_,last,eq⟩
      split at first <;> simp only [Option.bind_eq_some_iff,
        Option.some.injEq] at first
      · obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := first
        exact ⟨_,rfl⟩
      · obtain ⟨_,_,_,_,_,_,rfl⟩ := first
        exact ⟨_,rfl⟩
      · obtain ⟨_,bad,_⟩ := first
        contradiction

/-- The projection rule schedules any field spelling. Independent source
typing, together with the selected initializer, forces that spelling to
be the unique integer field. No scanner or checker result is needed. -/
private theorem field_input (v : Valid g m src) (init : Initialization src.init.decl.body)
    {ss tail outer path pat ann base field proj pos}
    (shape : src.next.decl.body = .mk ss tail outer)
    (occurs : .let_ (.mk (.path path) pat) ann
      (.mk (.field base field) proj) pos ∈ ss) :
    src.layout.fields = [(field.text,.int)] ∧ layers base ≤ 15 := by
  obtain ⟨f,hf,_⟩ := wellFormed_file v.2.1
  obtain ⟨mo,sp,model,spec,_⟩ := request_paths v hf
  have selected := Inventory.targets v hf model spec
  obtain ⟨i,hi,_⟩ := selected.init.header
  obtain ⟨n,hn,_⟩ := selected.next.header
  have input := body_inputs v hf _ hi
  have layout : ∃ label, src.layout.fields = [(label,.int)] := by
    rcases init with ⟨r,_,body⟩ | ⟨r,_,body⟩ <;> exact ⟨_,(r.inputs input body).2⟩
  obtain ⟨label,fields⟩ := layout
  obtain ⟨t,run,_⟩ := body_inputs v hf _ hn
  dsimp only at run
  rw [shape] at run
  obtain ⟨_,_,_,hit⟩ := let_input (d := 16) (s := src.layout) (method := n.isSome)
    (sizes := []) (tail := tail) (env := (formalNames src.next.decl).map (·, SortTy.state))
    (action := src.next.decl.kind == .action) (want := some (resultSort src.next.decl))
    (t := t) run occurs
  rw [expr] at hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
  obtain ⟨_,child,_,_,_,lookup,_⟩ := hit
  refine ⟨?_,layers_bound child⟩
  rw [fields,List.lookup_cons] at lookup
  split at lookup
  · rename_i key
    rw [fields,beq_iff_eq.mp key]
  · contradiction

theorem projection_fields (v : Valid g m src) (init : Initialization src.init.decl.body)
    {ss tail outer path pat ann base field proj pos}
    (shape : src.next.decl.body = .mk ss tail outer)
    (occurs : .let_ (.mk (.path path) pat) ann
      (.mk (.field (.mk .selfValue base) field) proj) pos ∈ ss) :
    src.layout.fields = [(field.text,.int)] :=
  (field_input v init shape occurs).1

/-- At any action position, independent inference resolves the field
and supplies the depth bound for every enclosing empty group. -/
theorem Sequence.project_of_valid (v : Valid g m src) (init : Initialization src.init.decl.body)
    {ss tail outer ρ suffix ann base field proj pos} (x : Ident) (lhs pat : Span)
    (shape : src.next.decl.body = .mk ss tail outer)
    (occurs : Annotated.stmt ⟨x,lhs,pat,.mk (.field base field) proj,pos⟩ ann ∈ ss)
    (safe : x.text ≠ "self") (note : Annotation .num ann) (receiver : SelfGroups base)
    (rest : Sequence (push ρ x.text .num) suffix) :
    src.layout.fields = [(field.text,.int)] ∧
      Sequence ρ (Annotated.stmt ⟨x,lhs,pat,.mk (.field base field) proj,pos⟩ ann :: suffix) := by
  obtain ⟨fields,room⟩ := field_input v init shape (path := ⟨[x],lhs⟩) (pat := pat)
    (ann := ann) (base := base) (field := field) (proj := proj) (pos := pos) occurs
  refine ⟨fields,?_⟩
  cases receiver with
  | leaf sp => exact .project x lhs pat sp field proj pos safe note rest
  | group body sp inside =>
    rw [layers] at room
    exact .grouped x lhs pat body sp field proj pos safe note inside (by omega) rest

private theorem earlier {h : Header} (b : CoveredBody h) : Guarded.Prior h :=
  .inl (.inl (.inl (.inl (.inl ⟨b⟩))))

private theorem initial {h : Header} (kind : h.2.kind = .action)
    (form : Initialization h.2.body) : Guarded.Prior h := by
  rcases form with ⟨r,sp,body⟩ | ⟨r,sp,body⟩
  · exact earlier (.literal r kind body)
  · exact earlier (.binding r kind body)

/-- A path used as a field receiver forces a state parameter. Recover its
declaration and signature from independent resolution
and the location of its use. -/
theorem named_shape {h : Header} {r : NamedLt} {sp : Span}
    (v : Valid g m src) (hf : g.files = [f]) (mem : h ∈ f.ast.items.flatMap headers)
    (body : h.2.body = .mk [] (r.term r.kind) sp) : r.Shape h := by
  have placed := (header_ranges v.2.1 hf).1 h mem
  have input := (Mixed.param_inputs (.named r) body (body_inputs v hf h mem)
    placed ((signature_inputs v hf).typed h mem)).1
  obtain ⟨self,⟨x,ty,loc,param,_⟩,_⟩ := input.named (placed.tail body)
  exact ⟨input.2.2.1,self,⟨x,ty,loc,param⟩,sp,body⟩

private theorem predicate {h : Header} (v : Valid g m src)
    (hf : g.files = [f]) (mem : h ∈ f.ast.items.flatMap headers)
    (kind : h.2.kind = .fn) (form : Predicate h.2.body) : Guarded.Prior h := by
  rcases form with ⟨_,_,_,body,nest⟩ | ⟨r,sp,body⟩
  · exact earlier (.visit (.predicate kind body nest))
  · exact earlier (.comparison r (named_shape v hf mem body))

/-- Recover the selected action and the traversal premise shared by
sequence producers. Only the other three selected bodies need hypotheses. -/
theorem other_headers (v : Valid g m src)
    (init : Initialization src.init.decl.body)
    (allow : Predicate src.constraint.decl.body) (safe : Predicate src.invariant.decl.body) :
    ∃ f n, g.files = [f] ∧ (n, src.next.decl) ∈ f.ast.items.flatMap headers ∧
      headerPath (n, src.next.decl) = src.next.path ∧ src.next.decl.kind = .action ∧
      ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ h = (n, src.next.decl) := by
  obtain ⟨f,i,n,c,a,hf,mem,path,kinds,all⟩ := selected_headers v
  refine ⟨f,n,hf,mem,path,kinds.next,?_⟩
  intro h hm
  rcases all h hm with rfl | rfl | rfl | rfl
  · exact .inl (initial kinds.init init)
  · exact .inr rfl
  · exact .inl (predicate v hf hm kinds.allow allow)
  · exact .inl (predicate v hf hm kinds.safe safe)

/-- The conclusion of Complete on this grammar, with no file, header
coverage, scanner, fuel or success premise. -/
theorem fragment_translate (v : Valid g m src) (form : Supported src) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨f,n,hf,mem,_,kind,others⟩ := other_headers v form.init form.constraint form.invariant
  obtain ⟨ss,sp,outer,shape,grammar⟩ := form.next
  have routes : CompareGuards.Conditions ss ∨
      ∃ stmt rest, ss = stmt :: rest ∧
        ∃ w k, ActionScope.analyze sp DualTail.empty (stmt :: rest) = some (w,k) := by
    cases ss with
    | nil => exact .inl (by simp [CompareGuards.Conditions])
    | cons stmt rest =>
      rcases grammar with cond | scalars | fields
      · exact .inl cond
      · exact .inr ⟨stmt,rest,rfl,scalars.recognized src.layout (n,src.next.decl) sp⟩
      · exact .inr ⟨stmt,rest,rfl,fields.recognized sp⟩
  rcases routes with cond | ⟨stmt,rest,rfl,_,_,hit⟩
  · have cov : CompareGuards.Coverage g := by
      rw [CompareGuards.Coverage,hf,List.forall_mem_singleton]
      intro h hm
      rcases others h hm with prior | rfl
      · exact .inl prior
      · exact .inr ⟨kind,ss,sp,outer,shape,cond⟩
    obtain ⟨st,t,front,full,ok,typed,retained,_⟩ := CompareGuards.complete v cov
    exact ⟨st,t,front,full,ok,typed,retained⟩
  · obtain ⟨_,st,t,front,full,ok,typed,retained,_⟩ :=
      ActionScope.complete (h := (n,src.next.decl)) hit v hf mem kind shape others
    exact ⟨st,t,front,full,ok,typed,retained⟩

/-- Removing the invariant request label is observable even if the entire
typed target and the successful action translations remain unchanged. -/
theorem dropped_invariant (src : Source) (st : _root_.Surface.Check.St) (t : TFull) :
    ¬ Retains src st { t with invNames := [] } := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,names,_⟩
  cases names

end Pipeline.Surface.Tr.Fragment.Reuse
