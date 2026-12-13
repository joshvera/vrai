import Pipeline.Surface.Tr.FragmentEarlier

/-! # Experimental F0019 / #248, ordered traversal on a singleton Int layout

The cases classify source syntax only. In particular the initializer can
follow a predicate, or the next body can write another named comparison.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

inductive CoveredBody (h : Header) : Type where
  | visit (c : RecordingCase h)
  | literal (r : IntRecord) (act : h.2.kind = .action) {sp}
      (shape : h.2.body = .mk [] r.term sp)
  | binding (r : LocalRecord) (act : h.2.kind = .action) {sp}
      (shape : h.2.body = r.body sp)
  | copy (r : FieldCopy) (ref : FieldCopy.Base) (act : h.2.kind = .action) {sp}
      (shape : h.2.body = r.body ref.kind sp)
  | comparison (r : NamedLt) (shape : r.Shape h)

abbrev Covered := List (Σ h, CoveredBody h)

namespace CoveredBody

variable {s : Schema} {id cut : Nat} {st : St} {h : Header} {hs : List Header}

def finish (c : CoveredBody h) (id : Nat) (st : St) : St :=
  match c with
  | .visit v => v.finish id st
  | .literal r _ _ => r.finish id h st
  | .binding r _ _ => r.finish id h st
  | .copy r ref _ _ => r.finish ref id .int h st
  | .comparison r _ => r.finish id h st

theorem restored (c : CoveredBody h) (id : Nat) (st : St) :
    (c.finish id st).synthetic = false := by
  cases c <;> rfl

theorem keeps (c : CoveredBody h) (id : Nat) (st : St)
    (placed : Syntax.Placed h.2) (late : cut ≤ h.2.span.lo) :
    Earlier cut st (c.finish id st) := by
  have start := Earlier.enter cut id h st
  let key := headerKey h
  have after : ∀ {p}, Syntax.Inside h.2.span p → cut ≤ p.lo :=
    fun {_} ok => Nat.le_trans late ok.1
  cases c with
  | visit v =>
    cases v with
    | predicate _ shape nest =>
      have inside := nest.inside (placed.tail shape)
      exact (start.save_bools (fun p hp => after (inside p hp)) key).leave
    | receiver _ _ shape =>
      exact (start.save_type (after (placed.tail shape).span) key (.def_ id)).leave
    | @parameter _ x p sp outer shape =>
      have located := placed.tail shape
      have name := start.save_local (after located.pathSpan) key x.text
      exact (name.save_type (after located.span) key (.def_ id)).leave
  | literal r _ shape =>
    unfold IntRecord.term at shape
    have body := placed.tail shape
    have value := start.save_type (after body.one_field.1) key .int
    exact (value.save_type (after body.span) key (.def_ id)).leave
  | binding r _ shape =>
    unfold LocalRecord.body LocalRecord.binding IntRecord.localTerm at shape
    have body := placed.tail shape
    have lit := start.save_type (after (placed.let_record shape).1) key .int
    have name := lit.save_local (after body.field_value.pathSpan) key r.x.text
    have value := name.save_type (after body.one_field.1) key .int
    exact (value.save_type (after body.span) key (.def_ id)).leave
  | copy r ref _ shape =>
    unfold FieldCopy.body FieldCopy.binding FieldCopy.term at shape
    have body := placed.tail shape
    have src := (placed.let_projection shape).1
    have b := src.projection.1
    have leaf : Earlier cut st (ref.note (enterBody id h st) key) := by
      cases ref with
      | receiver => exact start
      | named x p => exact start.save_local (after b.pathSpan) key x.text
    have base := leaf.save_type (after b.span) key (.def_ id)
    have field := base.save_type (after src.span) key .int
    have name := field.save_local (after body.field_value.pathSpan) key r.x.text
    have value := name.save_type (after body.one_field.1) key .int
    exact (value.save_type (after body.span) key (.def_ id)).leave
  | comparison r shape =>
    have pos := r.positions placed shape
    have name := start.save_local (after pos.base.pathSpan) key r.use.text
    have base := name.save_type (after pos.base.span) key (.def_ id)
    have field := base.save_type (after pos.proj) key .int
    have rhs := field.save_type (after pos.rhs) key .int
    exact (rhs.save_type (after pos.root) key .bool).leave

/-- The independent schema fixes the label for every covered body. -/
structure Scalar (s : Schema) (id : Nat) (st : St) : Prop where
  layout : ∃ label, s.fields = [(label, .int)] ∧
    st.types[id]? = some ⟨s.state, .struct [⟨label, .int⟩]⟩

  /-- The scalar declaration cannot install an opaque field shape. -/
  concrete : st.plainFields = {}

theorem Scalar.slot (scalar : Scalar s id st) {label sort} (fields : s.fields = [(label, sort)]) :
    st.types[id]? = some ⟨s.state, .struct [⟨label, .int⟩]⟩ := by
  obtain ⟨_, eq, hit⟩ := scalar.layout
  rw [(Prod.mk.inj (List.cons.inj (fields.symm.trans eq)).1).1]
  exact hit

theorem Scalar.transfer (scalar : Scalar s id st) {t} (keep : Stable st t) :
    Scalar s id t := by
  obtain ⟨name, eq, hit⟩ := scalar.layout
  exact ⟨⟨name, eq, by rw [keep.types, hit]⟩, keep.fields.trans scalar.concrete⟩

theorem advance (c : CoveredBody h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (c.finish id st) ∧
      LoopReady s id hs (c.finish id st) := by
  obtain ⟨placed, input, sig, _⟩ := ready.inputs h (.head _)
  cases c with
  | visit v => exact ready.advance v ds
  | literal r act shape =>
    exact r.advance ready act shape (scalar.slot (r.inputs input shape).2) ds
  | binding r act shape =>
    exact r.advance ready act shape (scalar.slot (r.inputs input shape).2) ds
  | copy r ref act shape =>
    obtain ⟨_, fields⟩ := (r.inputs ref placed sig input shape).2.1
    obtain ⟨loop, _, tail⟩ := r.advance ref ready act shape (scalar.slot fields) ds
    exact ⟨loop, tail⟩
  | comparison r shape =>
    obtain ⟨_, fields, _⟩ := scalar.layout
    have exactField := r.fields input shape (by rw [fields]; rfl)
    obtain ⟨loop, _, tail⟩ := r.advance ready shape (scalar.slot exactField) (by simp) ds
    exact ⟨loop, tail⟩

end CoveredBody
end Pipeline.Surface.Tr.Fragment
