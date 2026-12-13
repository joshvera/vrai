import Pipeline.Surface.Tr.FragmentLeafBodies

/-! # Experimental F0019 / #248, nested Boolean bodies

A literal under any sequence of negations and statement-free blocks.
The independent expression judgment supplies the depth bound. The checker
infers a negated operand with no expected type, even inside a Boolean body.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

/-- Expression spans, outermost first. A block's own delimiters do not
add a second expression recording. -/
inductive BoolNest : _root_.Surface.Expr → List Span → Prop where
  | lit (b : Bool) (sp : Span) : BoolNest (.mk (.bool b) sp) [sp]
  | neg {e spans} (sp : Span) (inner : BoolNest e spans) :
      BoolNest (.mk (.unary .not e) sp) (sp :: spans)
  | group {e spans} (sp outer : Span) (inner : BoolNest e spans) :
      BoolNest (.mk (.block (.mk [] e outer)) sp) (sp :: spans)

theorem BoolNest.bound {e spans} (nest : BoolNest e spans)
    {s method n env action want t} (typed : expr s method n env action want e = some t) :
    spans.length ≤ n := by
  induction nest generalizing n action want t with
  | lit =>
    cases n with
    | zero => contradiction
    | succ => simp
  | neg _ _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [expr] at typed
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at typed
      obtain ⟨_, sub, _⟩ := typed
      exact Nat.succ_le_succ (ih sub)
  | group _ _ _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [expr] at typed
      simp only [block, List.forIn_nil, pure, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff] at typed
      obtain ⟨_, ⟨_, sub, _⟩, _⟩ := typed
      exact Nat.succ_le_succ (ih sub)

/-- Only the active recording table at the indicated span matters.
An existing Boolean at the same key is harmless. -/
structure BoolSlot (st : St) (key : String) (sp : Span) : Prop where
  record : st.record = true
  mono : st.inMono = false
  within : st.within = some key
  available :
    let ty := if st.synthetic then st.monoTy.get? (key, st.cur, sp.lo, sp.hi)
              else st.tyAt.get? (st.cur, sp.lo, sp.hi)
    ty = none ∨ ty = some .bool

/-- Ordinary recordings always append to the trace. A repeated synthetic
key with the same type leaves the instance table unchanged. -/
def saveBool (st : St) (key : String) (sp : Span) : St :=
  if st.synthetic && (st.monoTy.get? (key, st.cur, sp.lo, sp.hi)).isSome then st
  else saveType st key sp .bool

def saveBools (st : St) (key : String) (spans : List Span) : St :=
  spans.foldr (fun sp t => saveBool t key sp) st

private theorem slot_after {st key sp} (slot : BoolSlot st key sp) (spans : List Span) :
    BoolSlot (saveBools st key spans) key sp := by
  induction spans with
  | nil => exact slot
  | cons p ps ih =>
    change BoolSlot (saveBool (saveBools st key ps) key p) key sp
    generalize saveBools st key ps = t at *
    unfold saveBool
    split
    · exact ih
    have av := ih.available
    cases syn : t.synthetic <;> simp only [saveType, syn, Bool.false_eq_true, ↓reduceIte] at av ⊢
    all_goals
      refine ⟨ih.record, ih.mono, ih.within, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_insert]
      split
      · exact .inr rfl
      · exact av

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem bool_inner {d : Nat} {e : _root_.Surface.Expr} {want : Option Check.Ty}
    {st t : St} {key : String} (slot : BoolSlot t key e.sp)
    (run : (exprBodyAt d e want).run st = .ok ({ty := .bool}, t)) :
    (exprInnerAt (d + 1) e want).run st = .ok ({ty := .bool}, saveBool t key e.sp) := by
  rw [exprInnerAt]
  dsimp only
  rw [StateT.run_bind, run, ok_bind]
  have av := slot.available
  cases syn : t.synthetic <;> simp only [syn, Bool.false_eq_true, ↓reduceIte] at av
  all_goals
    rcases av with hit | hit <;>
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_set, pure_bind,
        slot.record, slot.mono, slot.within, syn, Bool.false_or, Bool.true_and,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Check.unit,
        hit, bne_self_eq_false, saveBool, saveType, Option.isSome_none, Option.isSome_some] <;> rfl

private def push (st : St) : St :=
  { st with body := { st.body with scopes := [] :: st.body.scopes } }

private theorem push_bools (st : St) (key : String) (spans : List Span) :
    saveBools (push st) key spans = push (saveBools st key spans) := by
  induction spans with
  | nil => rfl
  | cons p ps ih =>
    change saveBool (saveBools (push st) key ps) key p = push (saveBool (saveBools st key ps) key p)
    rw [ih]
    generalize saveBools st key ps = t
    cases syn : t.synthetic <;> simp [push, saveBool, saveType, syn]
    split <;> simp [syn]

private theorem empty_block {e : _root_.Surface.Expr} {d st key spans want} (outer : Span)
    (run : (exprAt d e want).run (push st) = .ok ({ty := .bool}, saveBools (push st) key spans)) :
    (blockAt (d + 1) (.mk [] e outer) want).run st =
      .ok ({ty := .bool}, saveBools st key spans) := by
  have catch_run {a : Check.M V} {k : Check.Diag → Check.M V} {t : St} :
      (tryCatch a k).run t = tryCatch (a.run t) (fun diag => (k diag).run t) := rfl
  rw [push_bools] at run
  unfold push at run
  rw [blockAt]
  simp only [Check.scope, enter, leave, StateT.run_bind, StateT.run_modify,
    pure_bind, catch_run, List.forIn_nil, StateT.run_pure, run, ok_bind]
  rfl

private theorem bool_expr_step {d : Nat} {k : _root_.Surface.ExprKind} {sp : Span}
    {st key spans want} (slot : BoolSlot st key sp)
    (plain : ∀ x, k ≠ .set [x]) (context : want = none ∨ want = some Check.Ty.bool)
    (run : (exprBodyAt (d + 1) (.mk k sp) want).run st =
      .ok ({ty := .bool}, saveBools st key spans)) :
    (exprAt (d + 3) (.mk k sp) want).run st =
      .ok ({ty := .bool}, saveBools st key (sp :: spans)) := by
  rw [exprAt, StateT.run_bind, bool_inner (slot_after slot spans) run, ok_bind]
  rcases context with rfl | rfl
  · rfl
  change (expectedV (.mk k sp) {ty := .bool} (some .bool)).run
    (saveBools st key (sp :: spans)) = _
  generalize saveBools st key (sp :: spans) = t
  unfold expectedV
  dsimp only [Expr.k]
  split
  · exact (plain _ rfl).elim
  have no : needsCoerce .bool .bool = false := by
    rw [needsCoerce.eq_def, ite_eq_left bool_refl.1]
  have ne : (Check.Ty.bool == .nat) = false := by decide
  simp only [ne, expectTy, bool_refl.2, no, coerce, StateT.run_bind, StateT.run_get, pure_bind,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none,
    Bool.and_false]
  split <;> first | rfl | split <;> first | rfl | split <;> rfl

/-- Reuse the Boolean recording discipline across siblings as well as ancestors. -/
theorem BoolSlot.after {st key sp} (slot : BoolSlot st key sp) (spans : List Span) :
    BoolSlot (saveBools st key spans) key sp :=
  slot_after slot spans

/-- The right operand of equality uses the inner checker directly. -/
theorem BoolSlot.step {d : Nat} {k : _root_.Surface.ExprKind} {sp : Span}
    {st key spans want} (slot : BoolSlot st key sp)
    (plain : ∀ x, k ≠ .set [x]) (context : want = none ∨ want = some Check.Ty.bool)
    (run : (exprBodyAt (d + 1) (.mk k sp) want).run st =
      .ok ({ty := .bool}, saveBools st key spans)) :
    (exprAt (d + 3) (.mk k sp) want).run st =
      .ok ({ty := .bool}, saveBools st key (sp :: spans)) ∧
    (exprInnerAt (d + 2) (.mk k sp) want).run st =
      .ok ({ty := .bool}, saveBools st key (sp :: spans)) :=
  ⟨bool_expr_step slot plain context run, bool_inner (slot.after spans) run⟩

theorem bool_group {e : _root_.Surface.Expr} {d st key spans want} (outer : Span)
    (run : ∀ t, (∀ p ∈ spans, BoolSlot t key p) →
      (exprAt d e want).run t = .ok ({ty := .bool}, saveBools t key spans))
    (slots : ∀ p ∈ spans, BoolSlot st key p) :
    (blockAt (d + 1) (.mk [] e outer) want).run st =
      .ok ({ty := .bool}, saveBools st key spans) := by
  apply empty_block
  exact run _ fun p hp => by
    obtain ⟨a, b, c, f⟩ := slots p hp
    exact ⟨a, b, c, f⟩

/-- Four checker layers per expression suffice, including the block
descent. Neither expected Boolean types nor inference insert coercions. -/
theorem BoolNest.expr_ok {e spans} (nest : BoolNest e spans)
    {st key d want} (slots : ∀ sp ∈ spans, BoolSlot st key sp)
    (fuel : 4 * spans.length ≤ d) (context : want = none ∨ want = some Check.Ty.bool) :
    (exprAt d e want).run st = .ok ({ty := .bool}, saveBools st key spans) := by
  induction nest generalizing st d want with
  | lit b sp =>
    simp only [List.length_cons, List.length_nil] at fuel
    obtain ⟨d, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
    apply bool_expr_step (spans := []) (slots sp (by simp)) (by simp) context
    rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
    rfl
  | @neg e spans sp inner ih =>
    simp only [List.length_cons] at fuel
    obtain ⟨d, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
    obtain ⟨atSp, rest⟩ := List.forall_mem_cons.mp slots
    apply bool_expr_step atSp (by simp) context
    have sub := ih (st := st) (d := d) rest (by omega) (.inl rfl)
    rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
    simp only [Expr.k, show (_root_.Surface.UnaryOp.not == .neg) = false by decide,
      Bool.false_eq_true, ↓reduceIte, StateT.run_bind, sub, ok_bind, expectTy,
      bool_refl.2, isBv]
    rfl
  | @group e spans sp outer inner ih =>
    simp only [List.length_cons] at fuel
    obtain ⟨d, rfl⟩ : ∃ n, d = n + 4 := ⟨d - 4, by omega⟩
    obtain ⟨atSp, rest⟩ := List.forall_mem_cons.mp slots
    apply bool_expr_step atSp (by simp) context
    rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
    simp only [Expr.k]
    apply empty_block
    exact ih (st := push st) (d := d) (fun p hp => by
      obtain ⟨a, b, c, f⟩ := rest p hp
      exact ⟨a, b, c, f⟩) (by omega) context

/-- The bound comes from the independent block judgment at the actual
fragment limit. The outer block consumes one layer of checker depth. -/
theorem BoolNest.block_ok {e spans} (nest : BoolNest e spans)
    {s method env action expected outer t}
    (typed : block s method (expr s method 16) env action expected (.mk [] e outer) = some t)
    {st key} (slots : ∀ sp ∈ spans, BoolSlot st key sp) :
    (Check.block (.mk [] e outer) (some .bool)).run st =
      .ok ({ty := .bool}, saveBools st key spans) := by
  simp only [block, List.forIn_nil, pure, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff] at typed
  obtain ⟨_, sub, _⟩ := typed
  have bound := nest.bound sub
  unfold Check.block
  rw [show checkDepth = 99999 + 1 from rfl]
  apply empty_block
  apply nest.expr_ok _ (by omega) (.inr rfl)
  intro p hp
  obtain ⟨a, b, c, f⟩ := slots p hp
  exact ⟨a, b, c, f⟩

private theorem body_ok {s id st} {h : Header} (input : BodyInput s h)
    (fn : h.2.kind = .fn) {e outer spans} (shape : h.2.body = .mk [] e outer)
    (nest : BoolNest e spans)
    (slots : ∀ sp ∈ spans, BoolSlot (enterBody id h st) (headerKey h) sp) :
    (checkBody id h.2).run (enterBody id h st) =
      .ok ((), saveBools (enterBody id h st) (headerKey h) spans) := by
  obtain ⟨_, typed, _⟩ := input
  rw [shape] at typed
  simp only [checkBody, fn, shape, StateT.run_bind, nest.block_ok typed slots]
  rfl

/-- In the ordered loop the entire diagnostic accumulator and all
unvisited headers pass through. Earlier disjoint recordings are allowed. -/
theorem BoolNest.loop_cons {e spans} (nest : BoolNest e spans)
    {s id st} (scope : RecordScope s id st) {h : Header}
    (sig : Signature s h) (hit : st.callables.get? (headerKey h) = some (callable id h.2))
    (input : BodyInput s h) (fn : h.2.kind = .fn) {outer} (shape : h.2.body = .mk [] e outer)
    (slots : ∀ sp ∈ spans, BoolSlot (enterBody id h st) (headerKey h) sp)
    (hs : List Header) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st =
      (bodyLoop hs ds).run
        {leaveBody st (saveBools (enterBody id h st) (headerKey h) spans) with cur := 0} := by
  rw [bodyLoop_cons scope sig hit, body_ok input fn shape nest slots]

/-- At entry from the constant pass every slot is available, regardless
of which recording table the callable uses. -/
theorem BoolNest.callable_ok {e spans} (nest : BoolNest e spans)
    {s xs id st} (start : BodyStart s xs id st)
    {h : Header} (mem : h ∈ xs.flatMap headers) (fn : h.2.kind = .fn)
    {outer} (shape : h.2.body = .mk [] e outer) :
    (Check.defineCallable h.1 none h.2).run st =
      .ok ((), leaveBody st (saveBools (enterBody id h st) (headerKey h) spans)) := by
  obtain ⟨input, sig, hit, _⟩ := start.inputs h mem
  have slots : ∀ sp ∈ spans, BoolSlot (enterBody id h st) (headerKey h) sp := by
    intro sp _
    refine ⟨start.fresh.record, start.fresh.inMono, rfl, .inl ?_⟩
    simp [enterBody, start.fresh.types, start.fresh.monoTypes]
  rw [callable_body start.owner sig hit, body_ok input fn shape nest slots]
  rfl

/-- All other fields, including pending work, name resolution, declaration
tables and the current scope, are untouched by these recordings. -/
theorem saveBools_frame (st : St) (key : String) (spans : List Span) :
    let t := saveBools st key spans
    t = { st with typed := t.typed, tyAt := t.tyAt, monoTy := t.monoTy } := by
  induction spans with
  | nil => rfl
  | cons p ps ih =>
    change let t := saveBool (saveBools st key ps) key p
           t = { st with typed := t.typed, tyAt := t.tyAt, monoTy := t.monoTy }
    generalize saveBools st key ps = t at *
    dsimp only at ih
    rw [ih]
    unfold saveBool saveType
    split <;> first | rfl | split <;> rfl

namespace Witness

/-- Replace the last predicate in the capture witness with
`fn safe(self)->Bool{!!!!!!!!!!!true}`. Its byte length is unchanged. -/
def negated : Nat → _root_.Surface.Expr
  | 0 => .mk (.bool true) ⟨307, 311⟩
  | n+1 => .mk (.unary .not (negated n)) ⟨306 - n, 311⟩

def nestedMethods : ImplItem :=
  let i := methods "__s"
  { i with items := i.items.map fun f =>
    if f.name.text == "safe" then
      { f with ret := ty "Bool" 291, body := .mk [] (negated 11) ⟨295, 312⟩ }
    else f }

def nested := withMethods nestedMethods

def nestedSpans : List Span := (List.range' 296 12).map fun lo => ⟨lo, 311⟩

/-- A non-leaf predicate at file depth sixteen. The same header satisfies
the source judgment and succeeds from the proved post-constant state. -/
theorem nested_ok :
    ∃ src f id st h, Valid nested "demo" src ∧ src.size = ⟨67, 16⟩ ∧
      nested.files = [f] ∧ BodyStart src.layout f.ast.items id st ∧
      h ∈ f.ast.items.flatMap headers ∧ BodyInput src.layout h ∧
      h.2.kind = .fn ∧ h.2.body = .mk [] (negated 11) ⟨295, 312⟩ ∧
      BoolNest (negated 11) nestedSpans ∧
      (Check.defineCallable h.1 none h.2).run st =
        .ok ((), leaveBody st (saveBools (enterBody id h st) (headerKey h) nestedSpans)) := by
  have boundedSize : (bounded nested "demo").map (·.size) = some ⟨67, 16⟩ := by decide +kernel
  obtain ⟨src, readOk, size⟩ := Option.map_eq_some_iff.mp boundedSize
  have v := bounded_iff.mp readOk
  obtain ⟨f, _, hf, _, _, _, _, st, id, _, _, _, _, _, _, _, start⟩ := define_consts v
  let h : Header := (some nestedMethods.ty, nestedMethods.items[3]'(by decide))
  have mem : h ∈ f.ast.items.flatMap headers := by
    have eq : f = nested.files[0]'(by decide) := List.singleton_inj.mp hf.symm
    rw [eq]
    exact .tail _ (.tail _ (.tail _ (.head _)))
  have nest : BoolNest (negated 11) nestedSpans := by
    repeat' apply BoolNest.neg
    apply BoolNest.lit
  exact ⟨src, f, id, st, h, v, size, hf, start, mem, (start.inputs h mem).1, rfl, rfl, nest,
    nest.callable_ok start mem rfl (outer := ⟨295, 312⟩) rfl⟩

end Witness
end Pipeline.Surface.Tr.Fragment
