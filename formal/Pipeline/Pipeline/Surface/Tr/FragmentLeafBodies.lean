import Pipeline.Surface.Tr.FragmentBlocks
import Pipeline.Surface.Tr.FragmentWitness

/-! # Experimental F0019 / #248, leaf bodies at callable entry

The equivalences isolate the comparison in Check.expectedV. Structural
equality discharges it for Boolean and state returns, with the exact
recordings and restored scope stated in the success lemmas.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

private theorem fresh_entry {st : St} (fresh : RecordingStart st) (id : Nat)
    (h : Header) (sp : Span) : FreshType (enterBody id h st) (headerKey h) sp := by
  refine ⟨fresh.record, fresh.inMono, rfl, ?_, ?_⟩ <;>
    simp [enterBody, fresh.types, fresh.monoTypes]

/-- The successful state is specified exactly, including restoration of
the outer body and preservation of every declaration and pending entry. -/
theorem bool_callable {s xs id st} (start : BodyStart s xs id st)
    {h : Header} (mem : h ∈ xs.flatMap headers) (fn : h.2.kind = .fn)
    {b : Bool} {sp outer : Span} (shape : h.2.body = .mk [] (.mk (.bool b) sp) outer) :
    (Check.defineCallable h.1 none h.2).run st =
      .ok ((), leaveBody st (saveType (enterBody id h st) (headerKey h) sp .bool)) ↔
    (Check.Ty.bool == .bool) = true := by
  obtain ⟨_, sig, hit, _⟩ := start.inputs h mem
  rw [callable_body start.owner sig hit]
  simp only [checkBody, fn, shape, Check.block, StateT.run_bind]
  rw [show checkDepth = 99996 + 4 from rfl, block_bool_ok _ _ _ _ _ _ (fresh_entry start.fresh id h sp)]
  exact iff_of_true rfl bool_refl.1

theorem bool_callable_ok {s xs id st} (start : BodyStart s xs id st)
    {h : Header} (mem : h ∈ xs.flatMap headers) (fn : h.2.kind = .fn)
    {b : Bool} {sp outer : Span} (shape : h.2.body = .mk [] (.mk (.bool b) sp) outer) :
    (Check.defineCallable h.1 none h.2).run st =
      .ok ((), leaveBody st (saveType (enterBody id h st) (headerKey h) sp .bool)) :=
  (bool_callable start mem fn shape).2 bool_refl.1

private theorem state_callable {s xs id st} (start : BodyStart s xs id st)
    {h : Header} (mem : h ∈ xs.flatMap headers) (act : h.2.kind = .action)
    {k : _root_.Surface.ExprKind} {sp outer : Span} (shape : h.2.body = .mk [] (.mk k sp) outer)
    {t : St} (leaf : StateLeaf (enterBody id h st) id (headerKey h) k t) :
    (Check.defineCallable h.1 none h.2).run st =
      .ok ((), leaveBody st (saveType t (headerKey h) sp (.def_ id))) ↔
    (Check.Ty.def_ id == .def_ id) = true := by
  obtain ⟨_, sig, hit, _⟩ := start.inputs h mem
  rw [callable_body start.owner sig hit]
  simp only [checkBody, act, shape, Check.stepBlock]
  rw [show checkDepth = 99994 + 6 from rfl, step_block_state_ok _ outer leaf (fresh_entry start.fresh id h sp)]
  exact iff_of_true rfl (record_refl id).1

/-- A moved receiver needs no path-resolution entry. -/
theorem self_callable {s xs id st} (start : BodyStart s xs id st)
    {h : Header} (mem : h ∈ xs.flatMap headers) (act : h.2.kind = .action)
    (receiver : h.2.selfParam.isSome = true)
    {sp outer : Span} (shape : h.2.body = .mk [] (.mk .selfValue sp) outer) :
    (Check.defineCallable h.1 none h.2).run st =
      .ok ((), leaveBody st (saveType (enterBody id h st) (headerKey h) sp (.def_ id))) ↔
    (Check.Ty.def_ id == .def_ id) = true := by
  apply state_callable start mem act shape
  exact .self receiver (by simp [enterBody, bodyContext, receiver])

theorem self_callable_ok {s xs id st} (start : BodyStart s xs id st)
    {h : Header} (mem : h ∈ xs.flatMap headers) (act : h.2.kind = .action)
    (receiver : h.2.selfParam.isSome = true)
    {sp outer : Span} (shape : h.2.body = .mk [] (.mk .selfValue sp) outer) :
    (Check.defineCallable h.1 none h.2).run st =
      .ok ((), leaveBody st (saveType (enterBody id h st) (headerKey h) sp (.def_ id))) :=
  (self_callable start mem act receiver shape).2 (record_refl id).1

private theorem param_lookup {s : Schema} {h : Header} (input : BodyInput s h)
    (act : h.2.kind = .action) {x : Ident} {p sp outer : Span}
    (shape : h.2.body = .mk [] (.mk (.path ⟨[x], p⟩) sp) outer) :
    ((formalNames h.2).map (·, SortTy.state)).lookup x.text = some .state := by
  obtain ⟨t, run, ty⟩ := input
  simp only [shape, block, List.forIn_nil, pure, Option.bind_eq_bind, Option.bind_some,
    act, resultSort] at run ty
  rw [expr] at run
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at run
  obtain ⟨_, ⟨a, resolved, rfl⟩, rfl⟩ := run
  change a = SortTy.state at ty
  subst a
  unfold resolveValue at resolved
  dsimp only at resolved
  split at resolved
  · rename_i v hv
    exact hv.trans resolved
  · unfold constructor at resolved
    simp only [List.map_cons, List.map_nil] at resolved
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp resolved
    split at rest <;> simp [pure] at rest

private theorem local_type (names : List String) (x : String) (id : Nat)
    (hit : (names.map (·, SortTy.state)).lookup x = some .state) :
    (names.map (·, Check.Ty.def_ id, Check.Opaque.none)).lookup x = some (.def_ id, .none) := by
  induction names with
  | nil => contradiction
  | cons a as ih =>
    simp only [List.map_cons, List.lookup_cons] at hit ⊢
    split at hit <;> simp_all

/-- The independent state result forces the singleton path to be a local,
even when the name also occurs in the constructor table. -/
theorem param_callable {s xs id st} (start : BodyStart s xs id st)
    {h : Header} (mem : h ∈ xs.flatMap headers) (act : h.2.kind = .action)
    {x : Ident} {p sp outer : Span} (shape : h.2.body = .mk [] (.mk (.path ⟨[x], p⟩) sp) outer) :
    let t := saveLocal (enterBody id h st) (headerKey h) p x.text
    (Check.defineCallable h.1 none h.2).run st =
      .ok ((), leaveBody st (saveType t (headerKey h) sp (.def_ id))) ↔
    (Check.Ty.def_ id == .def_ id) = true := by
  have hit := local_type _ _ id (param_lookup (start.inputs h mem).1 act shape)
  apply state_callable start mem act shape
  apply StateLeaf.param
  simp [enterBody, bodyContext, hit]

theorem param_callable_ok {s xs id st} (start : BodyStart s xs id st)
    {h : Header} (mem : h ∈ xs.flatMap headers) (act : h.2.kind = .action)
    {x : Ident} {p sp outer : Span} (shape : h.2.body = .mk [] (.mk (.path ⟨[x], p⟩) sp) outer) :
    let t := saveLocal (enterBody id h st) (headerKey h) p x.text
    (Check.defineCallable h.1 none h.2).run st =
      .ok ((), leaveBody st (saveType t (headerKey h) sp (.def_ id))) :=
  (param_callable start mem act shape).2 (record_refl id).1

/-- The existing capture witness contains the Boolean case. No hypothesis
about checker success, equality, or recording freshness is needed. -/
theorem capture_bool :
    ∃ src f id st h, Valid (Witness.graph "__s") "demo" src ∧
      (Witness.graph "__s").files = [f] ∧ BodyStart src.layout f.ast.items id st ∧
      h ∈ f.ast.items.flatMap headers ∧ BodyInput src.layout h ∧
      h.2.kind = .fn ∧ h.2.body = .mk [] (.mk (.bool true) ⟨265, 269⟩) ⟨263, 271⟩ ∧
      ((Check.defineCallable h.1 none h.2).run st =
        .ok ((), leaveBody st (saveType (enterBody id h st) (headerKey h) ⟨265, 269⟩ .bool)) ↔
       (Check.Ty.bool == .bool) = true) := by
  obtain ⟨src, v⟩ := Witness.capture_valid
  obtain ⟨f, _, hf, _, _, _, _, st, id, _, _, _, _, _, _, _, start⟩ := define_consts v
  let i := Witness.methods "__s"
  let h : Header := (some i.ty, i.items[2]'(by decide))
  have mem : h ∈ f.ast.items.flatMap headers := by
    have eq : f = (Witness.graph "__s").files[0]'(by decide) := List.singleton_inj.mp hf.symm
    rw [eq]
    exact .tail _ (.tail _ (.head _))
  exact ⟨src, f, id, st, h, v, hf, start, mem, (start.inputs h mem).1, rfl, rfl,
    bool_callable start mem rfl (b := true) (outer := ⟨263, 271⟩) rfl⟩

theorem capture_bool_ok :
    ∃ src f id st h, Valid (Witness.graph "__s") "demo" src ∧
      (Witness.graph "__s").files = [f] ∧ BodyStart src.layout f.ast.items id st ∧
      h ∈ f.ast.items.flatMap headers ∧ BodyInput src.layout h ∧
      h.2.kind = .fn ∧ h.2.body = .mk [] (.mk (.bool true) ⟨265, 269⟩) ⟨263, 271⟩ ∧
      (Check.defineCallable h.1 none h.2).run st =
        .ok ((), leaveBody st (saveType (enterBody id h st) (headerKey h) ⟨265, 269⟩ .bool)) := by
  obtain ⟨src, f, id, st, h, v, files, start, mem, input, fn, shape, run⟩ := capture_bool
  exact ⟨src, f, id, st, h, v, files, start, mem, input, fn, shape, run.2 bool_refl.1⟩

/-- Parameter lookup also holds after earlier bodies have recorded their
types and names. Entry constructs the local scope from the header alone. -/
theorem param_leaf {s : Schema} {h : Header} (input : BodyInput s h)
    (act : h.2.kind = .action) {x : Ident} {p sp outer : Span}
    (shape : h.2.body = .mk [] (.mk (.path ⟨[x], p⟩) sp) outer) (id : Nat) (st : St) :
    StateLeaf (enterBody id h st) id (headerKey h) (.path ⟨[x], p⟩)
      (saveLocal (enterBody id h st) (headerKey h) p x.text) := by
  have hit := local_type _ _ id (param_lookup input act shape)
  apply StateLeaf.param
  simp [enterBody, bodyContext, hit]

end Pipeline.Surface.Tr.Fragment
