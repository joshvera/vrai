import Pipeline.Surface.Tr.FragmentMixedCheck

/-! # Experimental F0019 / #248, exact mixed writes and translator reads -/

namespace Pipeline.Surface.Tr.Fragment.Mixed
open _root_.Surface _root_.Surface.Check CoveredBody

variable {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st last : St}
  {e : _root_.Surface.Expr} {ps qs : TypeWrites} {n : Nat} {outer : Span}

def finish (ps : TypeWrites) (id : Nat) (h : Header) (st : St) : St :=
  {leaveBody st (save id (headerKey h) (enterBody id h st) ps) with cur := 0}

theorem inside (tree : Mixed e ps qs n) (loc : Syntax.Located outer e) :
    ∀ w ∈ ps, Syntax.Inside outer w.1 := by
  have sub := (tree.positions loc).1
  cases e
  exact fun w m => loc.span.trans (sub.inside w m)

theorem advance (tree : Mixed e ps qs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (finish ps id h st) ∧
    LoopReady s id hs (finish ps id h st) := by
  obtain ⟨placed,input,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨a,small⟩ := tree.inputs shape input placed sig
  have loc := placed.tail shape
  have ins := tree.inside loc
  let t := enterBody id h st
  have slots : Ready s h id t ps :=
    ⟨⟨scalar.layout⟩, fun has => .self has (by simp [t,enterBody,bodyContext,has]),
      (tree.positions loc).1.unique,fun w m => ready.fresh (.head _) (ins w m)⟩
  constructor
  · have run : (checkBody id h.2).run t = .ok ((), save id (headerKey h) t ps) := by
      simp only [checkBody, a.2.2.1, Check.block, shape, StateT.run_bind]
      rw [show checkDepth = 99996 + 3 + 1 from rfl, slots.group outer
        (fun u r => ((tree.runs small loc a).1 (d := 99996) r (by omega) (.inr rfl)).1)]
      rfl
    rw [bodyLoop_cons ready.scope sig hit, run]
    rfl
  · apply ready.written_tail
    intro start
    clear slots tree
    induction ps with
    | nil => exact start
    | cons w ps ih =>
      obtain ⟨p,rest⟩ := List.forall_mem_cons.mp ins
      exact (ih rest).save_type p.2.1
        (fun k m => Nat.le_trans p.2.2 ((List.pairwise_cons.mp ready.ordered).1 k m))
        (headerKey h) (w.2.ty id)

theorem keeps (tree : Mixed e ps qs n) (shape : h.2.body = .mk [] e outer)
    (placed : Syntax.Placed h.2) (id : Nat) (st : St) {cut : Nat} (late : cut ≤ h.2.span.lo) :
    Earlier cut st (finish ps id h st) := by
  have ins := tree.inside (placed.tail shape)
  apply Earlier.leave
  clear tree
  induction ps with
  | nil => exact Earlier.enter cut id h st
  | cons w ps ih =>
    obtain ⟨p,rest⟩ := List.forall_mem_cons.mp ins
    exact (ih rest).save_type (Nat.le_trans late p.1) (headerKey h) (w.2.ty id)

private theorem tables {key w} (fresh : FreshType st key w.1) (distinct : Distinct ps)
    (mem : w ∈ ps) (id : Nat) :
    let t := save id key st ps
    t.monoTy.get? (key,st.cur,w.1.lo,w.1.hi) =
      (if st.synthetic then some (w.2.ty id) else none) ∧
    t.tyAt.get? (st.cur,w.1.lo,w.1.hi) =
      (if st.synthetic then none else some (w.2.ty id)) := by
  induction ps with
  | nil => contradiction
  | cons q ps ih =>
    obtain ⟨ne,tail⟩ := List.pairwise_cons.mp distinct
    obtain ⟨unit,syn,_⟩ := frame id key st ps
    change let t := saveType (save id key st ps) key q.1 (q.2.ty id)
           t.monoTy.get? _ = _ ∧ t.tyAt.get? _ = _
    rcases List.mem_cons.mp mem with rfl | later
    · have f := untouched fresh ne id
      have a := f.instanceKey
      have b := f.span
      rw [unit] at a b
      cases mode : st.synthetic <;>
        simp only [saveType, syn, unit, mode, Bool.false_eq_true, ↓reduceIte, a, b,
          Std.HashMap.get?_insert, beq_self_eq_true, and_self]
    · have diff : ¬ (q.1.lo = w.1.lo ∧ q.1.hi = w.1.hi) := by
        rintro ⟨a,b⟩
        apply ne w later
        generalize q.1 = u at *
        generalize w.1 = v at *
        cases u; cases v; simp_all
      obtain ⟨a,b⟩ := ih tail later
      cases mode : st.synthetic <;>
        simp only [saveType,syn,unit,mode, Bool.false_eq_true,↓reduceIte,
          Std.HashMap.get?_insert,beq_iff_eq,Prod.mk.injEq,diff,and_false,a,b,and_self]

def Reads (id : Nat) (cx : Cx) (ps : TypeWrites) : Prop :=
  ∀ w ∈ ps, cx.tyAtRec cx.unit w.1 = some (w.2.ty id)

theorem reads (tree : Mixed e ps qs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finish ps id h st) last) :
    let cx := NamedLt.bound h last
    Reads id cx ps ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ ps, p ≠ w.1) →
      cx.tyAtRec cx.unit p = none := by
  let cx := NamedLt.bound h last
  have state : cx.st = last := (Witness.Action.context_frame true h last).1
  have unit : cx.unit = 0 := (Witness.Action.context_frame true h last).2
  have key : cx.key = headerKey h := Inventory.context_key true h last
  have read {p} (inside : Syntax.Inside h.2.span p) :
      cx.tyAtRec cx.unit p = {cx with st := finish ps id h st}.tyAtRec 0 p := by
    have eq := body.ty inside cx
    rw [show {cx with st := last} = cx by rw [← state]] at eq
    exact (congrArg (fun u => cx.tyAtRec u p) unit).trans eq
  have cur : (enterBody id h st).cur = 0 := ready.scope.plain.cur
  constructor
  · intro w m
    have loc := (ready.inputs h (.head _)).1.tail shape
    have ins := tree.inside loc w m
    obtain ⟨a,b⟩ := tables (ready.fresh (.head _) ins) (tree.positions loc).1.unique m id
    rw [cur] at a b
    rw [read ins]
    simp only [Cx.tyAtRec,key,finish,leaveBody,a,b]
    split <;> rfl
  · intro p ins sep
    have fr := untouched (ready.fresh (.head _) ins) sep id
    have a := fr.instanceKey
    have b := fr.span
    rw [(frame _ _ _ _).1,cur] at a b
    rw [read ins]
    simp only [Cx.tyAtRec,key,finish,leaveBody,a,b,Option.orElse_none]

end Pipeline.Surface.Tr.Fragment.Mixed
