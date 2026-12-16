import Pipeline.Surface.Tr.FragmentNamedWitness

/-! # Experimental F0019 / #248, retaining earlier recordings

The cutoff is a byte boundary in the root unit. Keep both maps behind
each translator lookup, including negative answers and every synthetic
key. Appending to the type trace is allowed.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

structure Stable (st t : St) : Prop where
  units : t.units = st.units
  model : t.model = st.model
  specs : t.specs = st.specs
  calls : t.callables = st.callables
  defs : t.fnDefs = st.fnDefs
  types : t.types = st.types
  effects : t.effects = st.effects
  opaqueTys : t.opaqueTys = st.opaqueTys
  wants : t.wantAt = st.wantAt
  mono : t.monoWant = st.monoWant
  refs : t.refs = st.refs
  pending : t.pending = st.pending
  record : t.record = st.record
  inMono : t.inMono = st.inMono
  dispatch : t.plain = st.plain
  fields : t.plainFields = st.plainFields

structure Earlier (cut : Nat) (st t : St) : Prop extends Stable st t where
  ty : ∀ p : Span, p.lo < cut → t.tyAt.get? (0,p.lo,p.hi) = st.tyAt.get? (0,p.lo,p.hi)
  res : ∀ p : Span, p.lo < cut → t.resAt.get? (0,p.lo,p.hi) = st.resAt.get? (0,p.lo,p.hi)
  monoTy : ∀ p : Span, p.lo < cut → ∀ k,
    t.monoTy.get? (k,0,p.lo,p.hi) = st.monoTy.get? (k,0,p.lo,p.hi)
  monoRes : ∀ p : Span, p.lo < cut → ∀ k,
    t.monoRes.get? (k,0,p.lo,p.hi) = st.monoRes.get? (k,0,p.lo,p.hi)

variable {st t u : St} {cut : Nat}

theorem Stable.trans (a : Stable st t) (b : Stable t u) : Stable st u :=
  ⟨b.units.trans a.units, b.model.trans a.model, b.specs.trans a.specs,
    b.calls.trans a.calls, b.defs.trans a.defs, b.types.trans a.types,
    b.effects.trans a.effects, b.opaqueTys.trans a.opaqueTys, b.wants.trans a.wants,
    b.mono.trans a.mono, b.refs.trans a.refs, b.pending.trans a.pending,
    b.record.trans a.record, b.inMono.trans a.inMono, b.dispatch.trans a.dispatch,
    b.fields.trans a.fields⟩

theorem Stable.plain (keep : Stable st t) (p : NamedLt.Plain st) : NamedLt.Plain t :=
  ⟨keep.effects.trans p.effects, keep.opaqueTys.trans p.clear,
    keep.wants.trans p.wants, keep.mono.trans p.mono⟩

namespace Earlier

theorem refl (cut : Nat) (st : St) : Earlier cut st st :=
  ⟨by constructor <;> rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem trans (a : Earlier cut st t) (b : Earlier cut t u) : Earlier cut st u :=
  ⟨a.toStable.trans b.toStable, fun p l => (b.ty p l).trans (a.ty p l),
    fun p l => (b.res p l).trans (a.res p l),
    fun p l k => (b.monoTy p l k).trans (a.monoTy p l k),
    fun p l k => (b.monoRes p l k).trans (a.monoRes p l k)⟩

theorem enter (cut id : Nat) (h : Header) (st : St) : Earlier cut st (enterBody id h st) :=
  ⟨by constructor <;> rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem leave (keep : Earlier cut st t) :
    Earlier cut st {leaveBody st t with cur := 0} :=
  keep.trans ⟨by constructor <;> rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem save_type (keep : Earlier cut st t) {q : Span} (late : cut ≤ q.lo)
    (key : String) (ty : Check.Ty) : Earlier cut st (saveType t key q ty) := by
  apply keep.trans
  unfold saveType
  split <;> refine ⟨by constructor <;> rfl, ?_, ?_, ?_, ?_⟩ <;> intro p lt <;>
    first | rfl | simp only [Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq,
      Nat.ne_of_gt (Nat.lt_of_lt_of_le lt late), false_and, and_false, ↓reduceIte, implies_true]

theorem save_local (keep : Earlier cut st t) {q : Span} (late : cut ≤ q.lo)
    (key x : String) : Earlier cut st (saveLocal t key q x) := by
  apply keep.trans
  unfold saveLocal
  split <;> refine ⟨by constructor <;> rfl, ?_, ?_, ?_, ?_⟩ <;> intro p lt <;>
    first | rfl | simp only [Std.HashMap.get?_eq_getElem?,
      Std.HashMap.getElem?_insertIfNew, Std.HashMap.getElem?_insert, beq_iff_eq, Prod.mk.injEq,
      Nat.ne_of_gt (Nat.lt_of_lt_of_le lt late), false_and, and_false, ↓reduceIte, implies_true]

theorem save_bools (keep : Earlier cut st t) {spans : List Span}
    (late : ∀ q ∈ spans, cut ≤ q.lo) (key : String) : Earlier cut st (saveBools t key spans) := by
  induction spans with
  | nil => exact keep
  | cons q qs ih =>
    obtain ⟨head, rest⟩ := List.forall_mem_cons.mp late
    change Earlier cut st (saveBool (saveBools t key qs) key q)
    unfold saveBool
    split
    · exact ih rest
    · exact (ih rest).save_type head key .bool

/-- Transfer all five translator reads and the installed definition. -/
theorem recorded (keep : Earlier cut st t) {r : NamedLt} {id : Nat} {h : Header}
    (saved : r.Recorded id h st) (pos : r.Positions h.2.span) (endAt : h.2.span.hi ≤ cut) :
    r.Recorded id h t := by
  have early : ∀ {p}, Syntax.Inside h.2.span p → p.lo < cut :=
    fun {_} ok => Nat.lt_of_lt_of_le ok.2.1 (Nat.le_trans ok.2.2 endAt)
  have typeAt : ∀ {p}, Syntax.Inside h.2.span p →
      (NamedLt.context h t).tyAtRec 0 p = (NamedLt.context h st).tyAtRec 0 p := by
    intro p ok
    simp only [NamedLt.context, Cx.tyAtRec, keep.ty p (early ok), keep.monoTy p (early ok)]
  refine ⟨by rw [keep.defs]; exact saved.definition, ?_, (typeAt pos.base.span).trans saved.base,
    (typeAt pos.proj).trans saved.proj, (typeAt pos.rhs).trans saved.rhs,
    (typeAt pos.root).trans saved.root⟩
  have before := early pos.base.pathSpan
  simp only [NamedLt.context, Cx.resAtRec, keep.res r.path before, keep.monoRes r.path before]
  exact saved.name

end Earlier
end Pipeline.Surface.Tr.Fragment
