import Pipeline.Surface.Tr.FragmentActionFrame

/-! # Experimental F0019 / #248, final action contexts and recording priority -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Action
open _root_.Surface _root_.Surface.Check TypedTLA

def env (next : Bool) : TyEnv :=
  if next then Pipeline.Model.selfTy .int else fun _ => none

def context (next : Bool) (h : Header) (last : St) : Cx :=
  if next then NamedLt.bound h last else NamedLt.context h last

structure Active (h : Header) (id : Nat) (next : Bool) : Prop where
  act : h.2.kind = .action
  ordinary : lawCopy h.1 h.2 = false
  arity : parameterTypes id h.2 = if next then [.def_ id] else []

variable {h : Header} {s : Schema} {id : Nat} {next : Bool} {last st : St}
  {c : CoveredBody h} {hs : List Header}

theorem context_frame (next : Bool) (h : Header) (last : St) :
    (context next h last).st = last ∧ (context next h last).unit = 0 := by
  cases next
  · exact ⟨rfl, rfl⟩
  simp only [context, ↓reduceIte, NamedLt.bound, Cx.bindState]
  split <;> exact ⟨rfl, rfl⟩

theorem Active.mono (a : Active h id next) (c : CoveredBody h) (st : St) :
    (c.finish id st).monoTy = st.monoTy ∧ (c.finish id st).monoRes = st.monoRes := by
  cases c with
  | comparison _ shape => cases shape.fn.symm.trans a.act
  | visit v =>
    cases v with
    | predicate fn => cases fn.symm.trans a.act
    | receiver | parameter =>
      simp [CoveredBody.finish, RecordingCase.finish, leaveBody, saveType, saveLocal,
        enterBody, a.ordinary]
  | literal | binding =>
    simp [CoveredBody.finish, IntRecord.finish, LocalRecord.finish, LocalRecord.written,
      IntRecord.written, leaveBody, saveType, saveLocal, enterBody, a.ordinary]
  | copy r ref =>
    cases ref <;>
      simp [CoveredBody.finish, FieldCopy.finish, FieldCopy.written, FieldCopy.projected,
        FieldCopy.returned, FieldCopy.Base.note, leaveBody, saveType, saveLocal,
        enterBody, a.ordinary]

/-- Every key in this declaration was vacant on entry. No synthetic
entry masks the ordinary writes, even when the suffix uses law copies. -/
structure Reads (h : Header) (mid : St) (cx : Cx) : Prop where
  ty : ∀ {p}, Syntax.Inside h.2.span p →
    cx.tyAtRec cx.unit p = mid.tyAt.get? (0,p.lo,p.hi)
  res : ∀ {p}, Syntax.Inside h.2.span p →
    cx.resAtRec cx.unit p = mid.resAt.get? (0,p.lo,p.hi)

theorem Active.reads (a : Active h id next) (c : CoveredBody h)
    (ready : LoopReady s id (h :: hs) st)
    (keep : Earlier h.2.span.hi (c.finish id st) last) :
    Reads h (c.finish id st) (context next h last) := by
  obtain ⟨state, unit⟩ := context_frame next h last
  obtain ⟨ty, res⟩ := a.mono c st
  have clear := ready.clear h (.head _)
  constructor
  · intro p pos
    have lt := Nat.lt_of_lt_of_le pos.2.1 pos.2.2
    rw [Cx.tyAtRec, state, unit, keep.ty p lt, keep.monoTy p lt, ty, (clear p pos).monoTy]
    rfl
  · intro p pos
    have lt := Nat.lt_of_lt_of_le pos.2.1 pos.2.2
    rw [Cx.resAtRec, state, unit, keep.res p lt, keep.monoRes p lt, res, (clear p pos).monoRes]
    rfl

/-- Action arity is independent of which table the checker writes. -/
structure Shape (h : Header) (id : Nat) (next : Bool) : Prop where
  act : h.2.kind = .action
  arity : parameterTypes id h.2 = if next then [.def_ id] else []

theorem Active.shape (a : Active h id next) : Shape h id next := ⟨a.act, a.arity⟩

theorem Shape.receiver (a : Shape h id next) (has : h.2.selfParam.isSome = true) :
    next = true := by
  cases next
  · have ar := a.arity
    simp [parameterTypes, has] at ar
  · rfl

theorem Shape.named (a : Shape h id next) (sig : Signature s h) {x : Ident} {p sp t}
    (loc : Syntax.Located h.2.span (.mk (.path ⟨[x], p⟩) sp))
    (leaf : StateLeaf (enterBody id h st) id (headerKey h) (.path ⟨[x], p⟩) t) :
    next = true ∧ h.2.selfParam = none ∧
    ∃ y ty pos, h.2.params = [.mk y ty pos] ∧ x.text = y.text := by
  cases leaf with
  | param _ _ hit =>
    have params := sig.2.2
    unfold Params at params
    simp only [enterBody, bodyContext, formalNames] at hit
    split at params
    · rename_i absent empty
      simp [absent, empty] at hit
    · rename_i present _
      simp [present, List.lookup_cons, beq_eq_false_iff_ne.mpr loc.path_name] at hit
    · rename_i y ty pos absent one
      refine ⟨?_, absent, y, ty, pos, one, ?_⟩
      · have ar := a.arity
        cases next
        · simp [parameterTypes, one] at ar
        · rfl
      · by_cases eq : x.text = y.text
        · exact eq
        · simp [absent, one, List.lookup_cons, beq_eq_false_iff_ne.mpr eq] at hit
    · contradiction

theorem Active.receiver (a : Active h id next) (has : h.2.selfParam.isSome = true) :
    next = true :=
  a.shape.receiver has

theorem Active.named (a : Active h id next) (sig : Signature s h) {x : Ident} {p sp t}
    (loc : Syntax.Located h.2.span (.mk (.path ⟨[x], p⟩) sp))
    (leaf : StateLeaf (enterBody id h st) id (headerKey h) (.path ⟨[x], p⟩) t) :
    next = true ∧ h.2.selfParam = none ∧
    ∃ y ty pos, h.2.params = [.mk y ty pos] ∧ x.text = y.text :=
  a.shape.named sig loc leaf

/-- A successful lookup in the table selected by the checker supplies
the translator's read. A miss in the synthetic table can fall back to
an ordinary entry, so only positive lookups are transferred. -/
structure Hits (h : Header) (mid : St) (cx : Cx) : Prop where
  ty : ∀ {p v}, Syntax.Inside h.2.span p →
    (if lawCopy h.1 h.2 then mid.monoTy.get? (headerKey h, 0, p.lo, p.hi)
      else mid.tyAt.get? (0, p.lo, p.hi)) = some v →
    cx.tyAtRec cx.unit p = some v
  res : ∀ {p v}, Syntax.Inside h.2.span p →
    (if lawCopy h.1 h.2 then mid.monoRes.get? (headerKey h, 0, p.lo, p.hi)
      else mid.resAt.get? (0, p.lo, p.hi)) = some v →
    cx.resAtRec cx.unit p = some v

theorem Reads.hits {cx : Cx} (r : Reads h st cx) (ordinary : lawCopy h.1 h.2 = false) :
    Hits h st cx := by
  constructor
  · intro p v pos hit
    rw [r.ty pos]
    simpa only [ordinary, Bool.false_eq_true, ↓reduceIte] using hit
  · intro p v pos hit
    rw [r.res pos]
    simpa only [ordinary, Bool.false_eq_true, ↓reduceIte] using hit

end Pipeline.Surface.Tr.Fragment.Witness.Action
