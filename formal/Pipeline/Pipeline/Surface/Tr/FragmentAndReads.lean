import Pipeline.Surface.Tr.FragmentBoolTreeReads

/-! # Experimental F0019 / #248, reads of flattened conjunctions -/

namespace Pipeline.Surface.Tr.Fragment.BoolFormula
open _root_.Surface _root_.Surface.Check
open BoolTree (finish tables)

variable {ps : List Span} {s : Schema} {h : Header} {hs : List Header} {st last : St} {id : Nat}

/-- A skipped node need not have a type recording. Test membership
by the complete span, since other nodes can share either endpoint. -/
theorem missing {key p} (fr : FreshType st key p) (absent : p ∉ ps) :
    let t := saveBools st key ps
    t.monoTy.get? (key, st.cur, p.lo, p.hi) = none ∧
    t.tyAt.get? (st.cur, p.lo, p.hi) = none := by
  induction ps with
  | nil => exact ⟨fr.instanceKey,fr.span⟩
  | cons q qs ih =>
    have ne : ¬ (q.lo = p.lo ∧ q.hi = p.hi) := by
      rintro ⟨lo,hi⟩
      have eq : q = p := by cases q; cases p; simp_all
      exact absent (eq ▸ List.mem_cons_self)
    have old := ih (fun mem => absent (.tail _ mem))
    have unit : (saveBools st key qs).cur = st.cur := by rw [saveBools_frame st key qs]
    change let t := saveBool (saveBools st key qs) key q
           t.monoTy.get? _ = _ ∧ t.tyAt.get? _ = _
    unfold saveBool saveType
    split
    · exact old
    · split <;> simp only [unit, Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq,
        ne, and_false, ↓reduceIte, old.1, old.2, and_self]

/-- The final translator context sees exactly the recorded Boolean
spans. This includes a missing lookup for a flattened intermediate
node whenever its coordinates were not otherwise written. -/
theorem reads (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finish ps id h st) last)
    {p} (inside : Syntax.Inside h.2.span p) :
    let cx := NamedLt.bound h last
    (p ∈ ps ∧ cx.tyAtRec cx.unit p = some .bool) ∨
    (p ∉ ps ∧ cx.tyAtRec cx.unit p = none) := by
  let cx := NamedLt.bound h last
  have state : cx.st = last := (Witness.Action.context_frame true h last).1
  have unit : cx.unit = 0 := (Witness.Action.context_frame true h last).2
  have key : cx.key = headerKey h := Inventory.context_key true h last
  have eq := body.ty inside cx
  rw [show {cx with st := last} = cx by rw [← state]] at eq
  have cur : (enterBody id h st).cur = 0 := ready.scope.plain.cur
  have fr := ready.fresh (.head _) inside
  by_cases mem : p ∈ ps
  · refine .inl ⟨mem, ?_⟩
    obtain ⟨m,a⟩ := tables fr mem
    rw [cur] at m a
    change cx.tyAtRec cx.unit p = _
    rw [unit, eq]
    simp only [Cx.tyAtRec, key, finish, leaveBody, m, a]
    split <;> rfl
  · refine .inr ⟨mem, ?_⟩
    obtain ⟨m,a⟩ := missing fr mem
    rw [cur] at m a
    change cx.tyAtRec cx.unit p = _
    rw [unit, eq]
    simp only [Cx.tyAtRec, key, finish, leaveBody, m, a, Option.orElse_none]

theorem no_bv (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finish ps id h st) last)
    {p} (inside : Syntax.Inside h.2.span p) :
    bvAt (NamedLt.bound h last) p = none := by
  rcases reads ready body inside with ⟨_,hit⟩ | ⟨_,hit⟩ <;> rw [bvAt, hit] <;> rfl

end Pipeline.Surface.Tr.Fragment.BoolFormula
