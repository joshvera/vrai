import Pipeline.Surface.Tr.FragmentMixed

/-! # Experimental F0019 / #248, extracting receiver facts for each nested comparison -/

namespace Pipeline.Surface.Tr.Fragment.Mixed
open _root_.Surface _root_.Surface.Check

variable {s : Schema} {h : Header} {e : _root_.Surface.Expr} {ps qs : TypeWrites} {n : Nat}

theorem closed (tree : Mixed e ps qs n) (d : Nat) : needsContext d e = false := by
  induction tree generalizing d with
  | group _ _ _ ih => cases d with
    | zero => rfl
    | succ d => exact ih d
  | _ => cases d <;> rfl

abbrev infer (s : Schema) (h : Header) (d : Nat) :=
  expr s h.1.isSome d ((formalNames h.2).map (·, SortTy.state))

/-- Preserve the independent typing context when descending through the formula. -/
def Input (s : Schema) (h : Header) (e : _root_.Surface.Expr) : Prop :=
  Syntax.Placed h.2 ∧ Signature s h ∧ h.2.kind = .fn ∧
    ∃ d action want t, infer s h d action want e = some t

private theorem comparison {r : FieldLt} {d action want t}
    (run : infer s h d action want (r.term .selfValue) = some t) :
    3 ≤ d ∧ t.ty = .bool ∧
    ((formalNames h.2).map (·, SortTy.state)).lookup "self" = some .state ∧
    s.fields.lookup r.field.text = some .int := by
  unfold infer FieldLt.term at run
  obtain ⟨d,rfl⟩ : ∃ j, d = j+3 := by
    match d with
    | 0 | 1 | 2 => simp [expr, needsContext, pure] at run
    | d+3 => exact ⟨d,rfl⟩
  rw [expr] at run
  simp only [Option.bind_eq_bind, pure] at run
  rw [ite_eq_right (by change ¬ false = true; decide)] at run
  simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨_,left,_,_,_,op,rfl⟩ := run
  rw [expr] at left
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at left
  obtain ⟨_,base,_,ok,sort,lookup,rfl⟩ := left
  rw [expr] at base
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at base
  obtain ⟨ty,hit,rfl⟩ := base
  cases ty <;> try contradiction
  unfold binary at op
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp op
  cases sort <;> try contradiction
  cases result
  exact ⟨by omega,rfl,hit,lookup⟩

theorem Input.receiver {r : FieldLt} (input : Input s h (r.term .selfValue)) :
    ReceiverLt.Inputs s r h := by
  obtain ⟨placed,sig,fn,_,_,_,_,run⟩ := input
  obtain ⟨_,_,hit,lookup⟩ := comparison run
  have params := sig.2.2
  unfold Params at params
  split at params
  · rename_i absent empty
    simp [formalNames, absent, empty] at hit
  · rename_i present empty
    exact ⟨fn,by simp [present],empty,lookup⟩
  · rename_i x ty pos absent one
    have ne := placed.param_name (x := x) (t := ty) (sp := pos) (by simp [one])
    simp [formalNames, absent, one, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm ne)] at hit
  · contradiction

theorem Input.neg {sp} (input : Input s h (.mk (.unary .not e) sp)) : Input s h e := by
  obtain ⟨a,b,c,d,x,w,t,hit⟩ := input
  cases d with
  | zero => contradiction
  | succ d =>
    unfold infer at hit
    rw [expr] at hit
    obtain ⟨_,sub,_⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨a,b,c,d,_,_,_,sub⟩

theorem Input.group {sp outer} (input : Input s h (.mk (.block (.mk [] e outer)) sp)) :
    Input s h e := by
  obtain ⟨a,b,c,d,x,w,t,hit⟩ := input
  cases d with
  | zero => contradiction
  | succ d =>
    unfold infer at hit
    rw [expr] at hit
    simp only [block,List.forIn_nil,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
    obtain ⟨_,⟨_,sub,_⟩,_⟩ := hit
    exact ⟨a,b,c,d,_,_,_,sub⟩

theorem Input.pair {op r sp} (input : Input s h (.mk (.binary op e r) sp))
    (tree : Mixed e ps qs n) : Input s h e ∧ Input s h r := by
  obtain ⟨a,b,c,d,x,w,t,hit⟩ := input
  cases d with
  | zero => contradiction
  | succ d =>
    unfold infer at hit
    rw [expr] at hit
    simp only [tree.closed, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hit
    obtain ⟨_,l,_,v,_⟩ := hit
    exact ⟨⟨a,b,c,d,_,_,_,l⟩,⟨a,b,c,d,_,_,_,v⟩⟩

theorem bound (tree : Mixed e ps qs n) {d action want t}
    (typed : infer s h d action want e = some t) : n ≤ d ∧ t.ty = .bool := by
  unfold infer at typed
  induction tree generalizing d action want t with
  | lit =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at typed
      cases typed
      exact ⟨Nat.succ_pos _, rfl⟩
  | lt r =>
    have a := comparison (s := s) (h := h) (r := r) typed
    exact ⟨a.1,a.2.1⟩
  | neg _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at typed
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at typed
      obtain ⟨_, sub, _, _, rfl⟩ := typed
      exact ⟨Nat.succ_le_succ (ih sub).1, rfl⟩
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at typed
      simp only [block, List.forIn_nil, pure, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.some.injEq] at typed
      obtain ⟨_, ⟨_, sub, rfl⟩, rfl⟩ := typed
      exact ⟨Nat.succ_le_succ (ih sub).1, (ih sub).2⟩
  | equal _ left _ il ir | conj _ left _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at typed
      simp only [left.closed, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at typed
      obtain ⟨l, hl, r, hr, _, rfl, _, op, rfl⟩ := typed
      have a := il hl
      have b := ir hr
      simp only [a.2, b.2] at op
      cases op
      exact ⟨Nat.succ_le_succ (Nat.max_le.mpr ⟨a.1, b.1⟩), rfl⟩

theorem inputs {outer} (tree : Mixed e ps qs n) (shape : h.2.body = .mk [] e outer)
    (input : BodyInput s h) (placed : Syntax.Placed h.2) (sig : Signature s h) :
    Input s h e ∧ n ≤ 16 := by
  obtain ⟨_, run, result⟩ := input
  simp only [shape, block, List.forIn_nil, pure, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨_, sub, rfl⟩ := run
  obtain ⟨depth, ty⟩ := tree.bound (s := s) (h := h) sub
  refine ⟨⟨placed,sig,?_,16,_,_,_,sub⟩, depth⟩
  simp only [ty, resultSort] at result
  cases k : h.2.kind <;> simp [k] at result ⊢ <;> contradiction

end Pipeline.Surface.Tr.Fragment.Mixed
