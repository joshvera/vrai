import Pipeline.Surface.Tr.FragmentBoolTreeCheck
import Pipeline.Surface.Tr.FragmentTermBodies

/-! # Experimental F0019 / #248, exact reads of a Boolean tree -/

namespace Pipeline.Surface.Tr.Fragment.BoolTree
open _root_.Surface _root_.Surface.Check

def finish (ps : List Span) (id : Nat) (h : Header) (st : St) : St :=
  {leaveBody st (saveBools (enterBody id h st) (headerKey h) ps) with cur := 0}

end Pipeline.Surface.Tr.Fragment.BoolTree

namespace Pipeline.Surface.Tr.Fragment.BoolFormula
open _root_.Surface _root_.Surface.Check BoolTree

variable {s : Schema} {h : Header} {hs : List Header} {st : St} {id : Nat}
  {e : _root_.Surface.Expr} {ps qs : List Span} {n : Nat} {outer : Span}

/-- The independent result rules exclude actions and supply the budget. -/
theorem inputs (tree : BoolFormula e ps qs n) (shape : h.2.body = .mk [] e outer)
    (input : BodyInput s h) : h.2.kind = .fn ∧ n ≤ 16 := by
  obtain ⟨_, run, result⟩ := input
  simp only [shape, block, List.forIn_nil, pure, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨_, sub, rfl⟩ := run
  obtain ⟨depth, ty⟩ := tree.bound sub
  refine ⟨?_, depth⟩
  simp only [ty, resultSort] at result
  cases k : h.2.kind <;> simp [k] at result ⊢ <;> contradiction

theorem advance (tree : BoolFormula e ps qs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (finish ps id h st) ∧
    LoopReady s id hs (finish ps id h st) := by
  obtain ⟨placed,input,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨fn,small⟩ := tree.inputs shape input
  have ins := (tree.inside (placed.tail shape)).1
  refine ⟨?_, ready.bool_tail ins⟩
  let t := enterBody id h st
  have slots : ∀ p ∈ ps, BoolSlot t (headerKey h) p := by
    intro p mem
    have fr := ready.fresh (.head _) (ins p mem)
    exact ⟨fr.record, fr.mono, fr.within, .inl (by simp only [t, fr.span, fr.instanceKey, ite_self])⟩
  have run : (checkBody id h.2).run t = .ok ((), saveBools t (headerKey h) ps) := by
    simp only [checkBody, fn, Check.block, shape, StateT.run_bind]
    rw [show checkDepth = 99996 + 3 + 1 from rfl,
      bool_group outer (fun _ a => ((tree.runs small).1 (d := 99996) a (by omega) (.inr rfl)).1) slots]
    rfl
  rw [bodyLoop_cons ready.scope sig hit, run]
  rfl

end Pipeline.Surface.Tr.Fragment.BoolFormula

namespace Pipeline.Surface.Tr.Fragment.BoolTree
open _root_.Surface _root_.Surface.Check

variable {s : Schema} {h : Header} {hs : List Header} {st last : St} {id : Nat}
  {e : _root_.Surface.Expr} {ps : List Span} {n : Nat} {outer : Span}

theorem inputs (tree : BoolTree e ps n) (shape : h.2.body = .mk [] e outer)
    (input : BodyInput s h) : h.2.kind = .fn ∧ n ≤ 16 := by
  exact tree.formula.inputs shape input

theorem advance (tree : BoolTree e ps n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (finish ps id h st) ∧
    LoopReady s id hs (finish ps id h st) := by
  exact tree.formula.advance shape ready ds

/-- Even repeated expression spans have a Boolean in the active table
and no entry in the other table. No new disjointness premise is needed. -/
theorem tables {key p} (fr : FreshType st key p) (mem : p ∈ ps) :
    let t := saveBools st key ps
    t.monoTy.get? (key, st.cur, p.lo, p.hi) = (if st.synthetic then some .bool else none) ∧
    t.tyAt.get? (st.cur, p.lo, p.hi) = (if st.synthetic then none else some .bool) := by
  have slot : BoolSlot st key p :=
    ⟨fr.record, fr.mono, fr.within, .inl (by simp only [fr.span, fr.instanceKey, ite_self])⟩
  have inactive (qs : List Span) :
      let t := saveBools st key qs
      if st.synthetic then t.tyAt = st.tyAt else t.monoTy = st.monoTy := by
    induction qs with
    | nil => split <;> rfl
    | cons q qs ih =>
      have syn : (saveBools st key qs).synthetic = st.synthetic := by
        rw [saveBools_frame st key qs]
      change (if st.synthetic then (saveBool (saveBools st key qs) key q).tyAt = st.tyAt
        else (saveBool (saveBools st key qs) key q).monoTy = st.monoTy)
      cases mode : st.synthetic <;> simp [saveBool, saveType, syn, mode] at ih ⊢
      · exact ih
      · split <;> exact ih
  induction ps with
  | nil => contradiction
  | cons q qs ih =>
    have av := (slot.after qs).available
    have other := inactive qs
    have syn : (saveBools st key qs).synthetic = st.synthetic := by
      rw [saveBools_frame st key qs]
    have unit : (saveBools st key qs).cur = st.cur := by
      rw [saveBools_frame st key qs]
    change let t := saveBool (saveBools st key qs) key q
           t.monoTy.get? _ = _ ∧ t.tyAt.get? _ = _
    rcases List.mem_cons.mp mem with rfl | later
    · cases mode : st.synthetic <;>
        simp only [saveBool, saveType, syn, unit, mode, Bool.false_eq_true, ↓reduceIte,
          Bool.false_and, Bool.true_and] at av other ⊢
      · simp only [other, fr.instanceKey, Std.HashMap.get?_insert, beq_self_eq_true, ↓reduceIte, and_self]
      · rcases av with a | a <;> simp only [a, other, fr.span, Option.isSome_some, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_insert, beq_self_eq_true, and_self]
    · have old := ih later
      cases mode : st.synthetic <;>
        simp only [saveBool, saveType, syn, unit, mode, Bool.false_eq_true, ↓reduceIte,
          Bool.false_and, Bool.true_and, Std.HashMap.get?_insert] at old ⊢
      · exact ⟨old.1, by split <;> first | exact old.2 | rfl⟩
      · split
        · exact old
        · simp only [Std.HashMap.get?_insert, old.1, old.2, ite_self, and_self]

theorem recorded (tree : BoolTree e ps n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finish ps id h st) last) :
    ∀ p ∈ ps, (NamedLt.bound h last).tyAtRec (NamedLt.bound h last).unit p = some .bool := by
  intro p mem
  let cx := NamedLt.bound h last
  have state : cx.st = last := (Witness.Action.context_frame true h last).1
  have unit : cx.unit = 0 := (Witness.Action.context_frame true h last).2
  have key : cx.key = headerKey h := Inventory.context_key true h last
  have inside := tree.inside ((ready.inputs h (.head _)).1.tail shape) p mem
  have eq := body.ty inside cx
  rw [show {cx with st := last} = cx by rw [← state]] at eq
  change cx.tyAtRec cx.unit p = _
  rw [unit, eq]
  obtain ⟨m,a⟩ := tables (ready.fresh (.head _) inside) mem
  have cur : (enterBody id h st).cur = 0 := ready.scope.plain.cur
  rw [cur] at m a
  simp only [Cx.tyAtRec, key, finish, leaveBody, m, a]
  split <;> rfl

end Pipeline.Surface.Tr.Fragment.BoolTree
