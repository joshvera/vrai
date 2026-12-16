import Pipeline.Surface.Tr.FragmentMixedReads

/-! # Experimental F0019 / #248, exact resolution reads at nested parameter paths -/

namespace Pipeline.Surface.Tr.Fragment.Mixed
open _root_.Surface _root_.Surface.Check CoveredBody

variable {key : String} {xs : LocalWrites} {st : St} {p : Span}

private def resolution (key : String) (p : Span) (t : St) :=
  (t.monoRes.get? (key,0,p.lo,p.hi)).orElse fun _ => t.resAt.get? (0,p.lo,p.hi)

private theorem other {q} (ne : q ≠ p) (unit : st.cur = 0) (key x : String) :
    let t := saveLocal st key q x
    t.monoRes.get? (key,0,p.lo,p.hi) = st.monoRes.get? (key,0,p.lo,p.hi) ∧
      t.resAt.get? (0,p.lo,p.hi) = st.resAt.get? (0,p.lo,p.hi) := by
  have diff : ¬ (q.lo = p.lo ∧ q.hi = p.hi) := by cases p; cases q; simp_all
  unfold saveLocal
  split <;> simp only [unit, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insertIfNew,
    Std.HashMap.getElem?_insert, beq_iff_eq, Prod.mk.injEq, diff, false_and, and_false, ↓reduceIte, and_self]

private theorem missing (key : String) (unit : st.cur = 0) (empty : Vacant st p)
    (sep : ∀ w ∈ xs, p ≠ w.1) :
    let t := locals key st xs
    t.monoRes.get? (key,0,p.lo,p.hi) = none ∧ t.resAt.get? (0,p.lo,p.hi) = none := by
  induction xs with
  | nil => exact ⟨empty.monoRes key,empty.res⟩
  | cons w xs ih =>
    obtain ⟨ne,rest⟩ := List.forall_mem_cons.mp sep
    obtain ⟨a,b⟩ := other (Ne.symm ne) ((local_frame key st xs).1.trans unit) key w.2
    exact ⟨a.trans (ih rest).1,b.trans (ih rest).2⟩

private theorem found {w} (unit : st.cur = 0) (empty : Vacant st w.1)
    (uniq : xs.Pairwise (fun a b => a.1 ≠ b.1)) (mem : w ∈ xs) :
    resolution key w.1 (locals key st xs) = some (.local_ w.2) := by
  induction xs with
  | nil => contradiction
  | cons q xs ih =>
    obtain ⟨ne,tail⟩ := List.pairwise_cons.mp uniq
    have cur := (local_frame key st xs).1.trans unit
    change resolution key w.1 (saveLocal (locals key st xs) key q.1 q.2) = _
    rcases List.mem_cons.mp mem with rfl | later
    · have mono := (missing key unit empty ne).1
      have fresh : (key,0,w.1.lo,w.1.hi) ∉ (locals key st xs).monoRes := by
        rw [Std.HashMap.get?_eq_getElem?] at mono
        simp [Std.HashMap.mem_iff_isSome_getElem?,mono]
      unfold resolution saveLocal
      split
      · simp only [cur,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew,
          fresh,not_false_eq_true,beq_self_eq_true,and_self,↓reduceIte,Option.orElse_some]
      · simp only [cur,mono,Std.HashMap.get?_insert,beq_self_eq_true,↓reduceIte,Option.orElse_none]
    · obtain ⟨a,b⟩ := other (ne w later) cur key q.2
      unfold resolution
      rw [a,b]
      exact ih tail later

private theorem skip_types (id : Nat) (key : String) (p : Span) (ps : TypeWrites) :
    resolution key p (save id key st ps) = resolution key p st := by
  induction ps with
  | nil => rfl
  | cons w ps ih =>
    change resolution key p (saveType (save id key st ps) key w.1 _) = _
    unfold saveType
    split <;> exact ih

def Names (cx : Cx) (xs : LocalWrites) : Prop :=
  ∀ w ∈ xs, cx.resAtRec cx.unit w.1 = some (.local_ w.2)

theorem written_names {s hs id last ps} {h : Header} (ranges : LocalRange h.2.span xs)
    (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finishParams ps xs id h st) last) :
    let cx := NamedLt.bound h last
    Names cx xs ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ xs, p ≠ w.1) →
      cx.resAtRec cx.unit p = none := by
  let cx := NamedLt.bound h last
  have state : cx.st = last := (Witness.Action.context_frame true h last).1
  have unit : cx.unit = 0 := (Witness.Action.context_frame true h last).2
  have key : cx.key = headerKey h := Inventory.context_key true h last
  let t := enterBody id h st
  have read {p} (inside : Syntax.Inside h.2.span p) :
      cx.resAtRec cx.unit p = resolution (headerKey h) p (locals (headerKey h) t xs) := by
    have eq := body.res inside cx
    rw [show {cx with st := last} = cx by rw [← state]] at eq
    rw [unit,eq,← skip_types id _ _ ps]
    simp only [Cx.resAtRec,key,finishParams,leaveBody,write,resolution,t]
  obtain ⟨ins,uniq⟩ := ranges
  have clear {p} (inside : Syntax.Inside h.2.span p) : Vacant t p := by
    obtain ⟨a,b,c,d⟩ := ready.clear h (.head _) p inside
    exact ⟨a,b,c,d⟩
  have cur : t.cur = 0 := ready.scope.plain.cur
  constructor
  · intro w m
    exact (read (ins w m)).trans (found cur (clear (ins w m)) uniq m)
  · intro p inside sep
    obtain ⟨a,b⟩ := missing (headerKey h) cur (clear inside) sep
    exact (read inside).trans (by rw [resolution,a,b]; rfl)

theorem group_names {s h hs id last e ps qs n outer} (tree : GroupedFormula e ps qs xs n)
    (shape : h.2.body = .mk [] e outer) (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finishParams ps xs id h st) last) :
    let cx := NamedLt.bound h last
    Names cx xs ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ xs, p ≠ w.1) →
      cx.resAtRec cx.unit p = none := by
  exact written_names (group_locals tree ((ready.inputs h (.head _)).1.tail shape)) ready body

theorem arith_names {s h hs id last e ps qs n outer} (tree : ArithFormula e ps qs xs n)
    (shape : h.2.body = .mk [] e outer) (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finishParams ps xs id h st) last) :
    let cx := NamedLt.bound h last
    Names cx xs ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ xs, p ≠ w.1) →
      cx.resAtRec cx.unit p = none := by
  exact group_names tree.grouped shape ready body

theorem numeric_names {s h hs id last e ps qs n outer} (tree : NumericFormula e ps qs xs n)
    (shape : h.2.body = .mk [] e outer) (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finishParams ps xs id h st) last) :
    let cx := NamedLt.bound h last
    Names cx xs ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ xs, p ≠ w.1) →
      cx.resAtRec cx.unit p = none := by
  exact arith_names tree.arith shape ready body

theorem param_names {s h hs id last e ps qs n outer} (tree : ParamFormula e ps qs xs n)
    (shape : h.2.body = .mk [] e outer) (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finishParams ps xs id h st) last) :
    let cx := NamedLt.bound h last
    Names cx xs ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ xs, p ≠ w.1) →
      cx.resAtRec cx.unit p = none := by
  exact numeric_names tree.numeric shape ready body

end Pipeline.Surface.Tr.Fragment.Mixed
