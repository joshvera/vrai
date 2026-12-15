import Pipeline.Surface.Tr.FragmentTermBodies

/-! # Experimental F0019 / #248, receiver comparisons from independent typing -/

namespace Pipeline.Surface.Tr.Fragment.ReceiverLt
open _root_.Surface _root_.Surface.Check CoveredBody

variable {s : Schema} {h : Header} {hs : List Header} {st : St} {id : Nat} {r : FieldLt}

/-- Only the body is classified. Independent typing forces a receiver
and determines the function kind and the projected field type. -/
def Form (r : FieldLt) (h : Header) : Prop :=
  ∃ outer, h.2.body = .mk [] (r.term .selfValue) outer

structure Inputs (s : Schema) (r : FieldLt) (h : Header) : Prop where
  fn : h.2.kind = .fn
  self : h.2.selfParam.isSome = true
  empty : h.2.params = []
  lookup : s.fields.lookup r.field.text = some .int

theorem inputs (form : Form r h) (placed : Syntax.Placed h.2) (input : BodyInput s h)
    (sig : Signature s h) : Inputs s r h := by
  obtain ⟨_, body⟩ := form
  obtain ⟨_, run, result⟩ := input
  simp only [body, FieldLt.term, block, List.forIn_nil, pure, Option.bind_eq_bind,
    Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [expr] at run
  simp only [Option.bind_eq_bind, pure] at run
  rw [ite_eq_right (by change ¬ false = true; decide)] at run
  simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨l, left, _, _, _, op, eq⟩ := run
  rw [expr] at left
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at left
  obtain ⟨b, base, _, _, sort, lookup, rfl⟩ := left
  have params := sig.2.2
  unfold Params at params
  have recv : h.2.selfParam.isSome = true ∧ h.2.params = [] := by
    rw [expr] at base
    split at params
    · rename_i absent empty
      simp [formalNames, absent, empty] at base
    · rename_i present empty
      exact ⟨by simp [present], empty⟩
    · rename_i x ty pos absent one
      have ne := placed.param_name (x := x) (t := ty) (sp := pos) (by simp [one])
      simp [formalNames, absent, one, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm ne)] at base
    · contradiction
  unfold binary at op
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp op
  cases sort <;> try contradiction
  cases ok
  refine ⟨?_, recv.1, recv.2, lookup⟩
  rw [← eq, resultSort] at result
  cases k : h.2.kind <;> rw [k] at result <;> first | rfl | contradiction

theorem Inputs.fields (a : Inputs s r h) (size : s.fields.length = 1) :
    s.fields = [(r.field.text, .int)] := by
  have hit := a.lookup
  obtain ⟨⟨label, ty⟩, eq⟩ := List.length_eq_one_iff.mp size
  rw [eq, List.lookup_cons] at hit
  split at hit
  · rename_i key
    cases hit
    rw [eq, beq_iff_eq.mp key]
  · contradiction

structure Positions (r : FieldLt) (outer : Span) : Prop where
  base : Syntax.Inside outer r.base
  proj : Syntax.Inside outer r.proj
  rhs : Syntax.Inside outer r.rhs
  root : Syntax.Inside outer r.root
  baseEnd : r.base.hi < r.proj.hi
  rightEnd : r.proj.hi < r.rhs.hi
  rootEnd : r.proj.hi < r.root.hi
  starts : r.root.lo < r.rhs.lo

theorem positions (form : Form r h) (placed : Syntax.Placed h.2) : Positions r h.2.span := by
  obtain ⟨_, body⟩ := form
  unfold FieldLt.term at body
  have root := placed.tail body
  obtain ⟨l, right, lo, sep, hi⟩ := root.binary
  obtain ⟨base, ends⟩ := l.projection
  have lt := Nat.lt_of_le_of_lt sep right.span.2.1
  exact ⟨base.span, l.span, right.span, root.span, ends, lt, Nat.lt_of_lt_of_le lt hi,
    Nat.lt_of_le_of_lt lo (Nat.lt_of_lt_of_le l.span.2.1 sep)⟩

def finish (r : FieldLt) (id : Nat) (h : Header) (st : St) : St :=
  {leaveBody st (r.written id (enterBody id h st) (headerKey h)) with cur := 0}

theorem advance (form : Form r h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (finish r id h st) ∧
    LoopReady s id hs (finish r id h st) := by
  obtain ⟨placed,input,sig,hit,_⟩ := ready.inputs h (.head _)
  have a := inputs form placed input sig
  have pos := positions form placed
  obtain ⟨_,fields,_⟩ := scalar.layout
  have slot := scalar.slot (a.fields (by rw [fields]; rfl))
  let key := headerKey h
  let t := enterBody id h st
  have leaf : StateLeaf t id key .selfValue t :=
    .self a.self (by simp [t, enterBody, bodyContext, a.self])
  have slots : r.Slots t key :=
    ⟨ready.fresh (.head _) pos.base, ready.fresh (.head _) pos.proj,
      ready.fresh (.head _) pos.rhs, ready.fresh (.head _) pos.root,
      pos.baseEnd, pos.rightEnd, pos.rootEnd, pos.starts⟩
  refine ⟨?_, ready.receiver_tail r pos.base pos.proj pos.rhs pos.root⟩
  obtain ⟨outer,body⟩ := form
  have run : (checkBody id h.2).run t = .ok ((), r.written id t key) := by
    simp only [checkBody, a.fn, Check.block, body, StateT.run_bind]
    rw [show checkDepth = 99986 + 14 from rfl,
      r.block_ok 99986 outer (name := s.state) (fs := [⟨r.field.text,.int⟩])
        leaf slot (by simp) slots]
    rfl
  rw [bodyLoop_cons ready.scope sig hit, run]
  rfl

theorem keeps {cut : Nat} (form : Form r h) (id : Nat) (st : St)
    (placed : Syntax.Placed h.2) (late : cut ≤ h.2.span.lo) :
    Earlier cut st (finish r id h st) := by
  have pos := positions form placed
  have after : ∀ {p}, Syntax.Inside h.2.span p → cut ≤ p.lo :=
    fun {_} ok => Nat.le_trans late ok.1
  let key := headerKey h
  have base := (Earlier.enter cut id h st).save_type (after pos.base) key (.def_ id)
  have field := base.save_type (after pos.proj) key .int
  have rhs := field.save_type (after pos.rhs) key .int
  exact (rhs.save_type (after pos.root) key .bool).leave

end Pipeline.Surface.Tr.Fragment.ReceiverLt
