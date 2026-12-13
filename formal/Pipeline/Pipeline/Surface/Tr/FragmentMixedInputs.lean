import Pipeline.Surface.Tr.FragmentMixed

/-! # Experimental F0019 / #248, independent facts for each nested comparison -/

namespace Pipeline.Surface.Tr.Fragment.Mixed
open _root_.Surface _root_.Surface.Check

variable {s : Schema} {h : Header} {e : _root_.Surface.Expr} {ps qs : TypeWrites} {n : Nat}

theorem group_closed {xs} (tree : GroupedFormula e ps qs xs n) (d : Nat) : needsContext d e = false := by
  induction tree generalizing d with
  | group _ _ _ ih => cases d with
    | zero => rfl
    | succ d => exact ih d
  | _ => cases d <;> rfl

theorem arith_closed {xs} (tree : ArithFormula e ps qs xs n) (d : Nat) : needsContext d e = false := by
  exact group_closed tree.grouped d

theorem numeric_closed {xs} (tree : NumericFormula e ps qs xs n) (d : Nat) : needsContext d e = false := by
  exact arith_closed tree.arith d

theorem param_closed {xs} (tree : ParamFormula e ps qs xs n) (d : Nat) : needsContext d e = false := by
  exact numeric_closed tree.numeric d

theorem closed (tree : Mixed e ps qs n) (d : Nat) : needsContext d e = false :=
  param_closed tree.params d

abbrev infer (s : Schema) (h : Header) (d : Nat) :=
  expr s h.1.isSome d ((formalNames h.2).map (·, SortTy.state))

/-- Preserve the independent typing context when descending through the formula. -/
def Input (s : Schema) (h : Header) (e : _root_.Surface.Expr) : Prop :=
  Syntax.Placed h.2 ∧ Signature s h ∧ h.2.kind = .fn ∧
    ∃ d action want t, infer s h d action want e = some t

private theorem comparison {r : FieldLt} {k d action want t}
    (run : infer s h d action want (r.term k) = some t) :
    3 ≤ d ∧ t.ty = .bool ∧
    (∃ j b, infer s h (j+1) false (some .state) (.mk k r.base) = some b ∧ b.ty = .state) ∧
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
  obtain ⟨b,base,_,ok,sort,lookup,rfl⟩ := left
  have state : b.ty = .state := by
    cases ht : b.ty <;> rw [ht] at ok <;> first | rfl | contradiction
  unfold binary at op
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp op
  cases sort <;> try contradiction
  cases result
  exact ⟨by omega,rfl,⟨d,b,base,state⟩,lookup⟩

private theorem receiver_base {d p v} (placed : Syntax.Placed h.2) (sig : Signature s h)
    (base : infer s h (d+1) false (some .state) (.mk .selfValue p) = some v) :
    h.2.selfParam.isSome = true ∧ h.2.params = [] := by
  unfold infer at base
  rw [expr] at base
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at base
  obtain ⟨_,hit,rfl⟩ := base
  have params := sig.2.2
  unfold Params at params
  split at params
  · rename_i absent empty
    simp [formalNames, absent, empty] at hit
  · rename_i present empty
    exact ⟨by simp [present],empty⟩
  · rename_i x ty pos absent one
    have ne := placed.param_name (x := x) (t := ty) (sp := pos) (by simp [one])
    simp [formalNames, absent, one, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm ne)] at hit
  · contradiction

private theorem named_base {d outer p v path} {use : Ident} (sig : Signature s h)
    (loc : Syntax.Located outer (.mk (.path ⟨[use],path⟩) p))
    (base : infer s h (d+1) false (some .state) (.mk (.path ⟨[use],path⟩) p) = some v)
    (state : v.ty = .state) :
    h.2.selfParam = none ∧ ∃ x ty pos, h.2.params = [.mk x ty pos] ∧ use.text = x.text := by
  unfold infer at base
  rw [expr] at base
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at base
  obtain ⟨sort,hit,rfl⟩ := base
  have localName : ((formalNames h.2).map (·, SortTy.state)).lookup use.text = some .state := by
    simp only [resolveValue] at hit
    split at hit
    · rename_i t eq
      cases hit
      exact eq.trans (congrArg some state)
    · unfold constructor at hit
      simp only [List.map_cons,List.map_nil] at hit
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
      split at rest <;> simp [pure] at rest <;> subst sort <;> contradiction
  have params := sig.2.2
  unfold Params at params
  split at params
  · rename_i absent empty
    simp [formalNames, absent, empty] at localName
  · rename_i present empty
    have ne := loc.path_name
    simp [formalNames, present, List.lookup_cons, beq_eq_false_iff_ne.mpr ne] at localName
  · rename_i x ty pos absent one
    refine ⟨absent,x,ty,pos,one,?_⟩
    by_cases ne : use.text = x.text
    · exact ne
    simp [formalNames, absent, one, List.lookup_cons, beq_eq_false_iff_ne.mpr ne] at localName
  · contradiction

theorem Input.receiver {r : FieldLt} (input : Input s h (r.term .selfValue)) :
    ReceiverLt.Inputs s r h := by
  obtain ⟨placed,sig,fn,_,_,_,_,run⟩ := input
  obtain ⟨_,_,⟨_,_,base,state⟩,lookup⟩ := comparison run
  obtain ⟨has,empty⟩ := receiver_base placed sig base
  exact ⟨fn,has,empty,lookup⟩

/-- A constructor fallback always has a tag sort. Only an actual
formal can supply the state required by the projection. -/
theorem Input.named {r : NamedLt} {outer} (input : Input s h (r.term r.kind))
    (loc : Syntax.Located outer (r.term r.kind)) :
    h.2.selfParam = none ∧
    (∃ x ty pos, h.2.params = [.mk x ty pos] ∧ r.use.text = x.text) ∧
    s.fields.lookup r.field.text = some .int := by
  obtain ⟨_,sig,_,_,_,_,_,run⟩ := input
  obtain ⟨_,_,⟨_,_,base,state⟩,lookup⟩ := comparison run
  unfold FieldLt.term NamedLt.kind at loc
  obtain ⟨absent,one⟩ := named_base sig loc.binary.1.projection.1 base state
  exact ⟨absent,one,lookup⟩

def BaseOK (h : Header) : FieldCopy.Base → Prop
  | .receiver => h.2.selfParam.isSome = true
  | .named use _ => h.2.selfParam = none ∧
      ∃ x ty pos, h.2.params = [.mk x ty pos] ∧ use.text = x.text

theorem Input.field {outer p f sp} {ref : FieldCopy.Base} {st id}
    (input : Input s h (.mk (.field (.mk ref.kind p) f) sp))
    (loc : Syntax.Located outer (.mk (.field (.mk ref.kind p) f) sp))
    (scalar : CoveredBody.Scalar s id st) :
    BaseOK h ref ∧ st.types[id]? = some ⟨s.state, .struct [⟨f.text,.int⟩]⟩ := by
  obtain ⟨placed,sig,_,d,_,_,_,hit⟩ := input
  unfold infer at hit
  obtain ⟨d,rfl⟩ : ∃ j, d = j+2 := by
    match d with
    | 0 | 1 => simp [expr] at hit
    | j+2 => exact ⟨j,rfl⟩
  rw [expr] at hit
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hit
  obtain ⟨b,base,_,ok,sort,lookup,rfl⟩ := hit
  have state : b.ty = .state := by
    cases ht : b.ty <;> rw [ht] at ok <;> first | rfl | contradiction
  constructor
  · cases ref with
    | receiver => exact (receiver_base placed sig base).1
    | named use path => exact named_base sig loc.projection.1 base state
  · obtain ⟨label,fields,slot⟩ := scalar.layout
    rw [fields,List.lookup_cons] at lookup
    split at lookup
    · rename_i eq
      rw [beq_iff_eq.mp eq]
      exact slot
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

theorem operand_closed {xs} (tree : ArithOperand e ps qs xs n) (d : Nat) : needsContext d e = false := by
  cases tree <;> cases d <;> rfl

theorem grouped_closed {xs} (tree : GroupedOperand e ps qs xs n) (d : Nat) :
    needsContext d e = false := by
  induction tree generalizing d with
  | plain a => exact operand_closed a d
  | group _ _ _ ih => cases d with
    | zero => rfl
    | succ d => exact ih d
  | _ => cases d <;> rfl

theorem int_closed {xs} (tree : IntOperand e ps xs n) (d : Nat) : needsContext d e = false := by
  cases tree <;> cases d <;> rfl

theorem Input.split_pair {op r sp} (input : Input s h (.mk (.binary op e r) sp))
    (closed : ∀ d, needsContext d e = false) : Input s h e ∧ Input s h r := by
  obtain ⟨a,b,c,d,x,w,t,hit⟩ := input
  cases d with
  | zero => contradiction
  | succ d =>
    unfold infer at hit
    rw [expr] at hit
    simp only [closed, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hit
    obtain ⟨_,l,_,v,_⟩ := hit
    exact ⟨⟨a,b,c,d,_,_,_,l⟩,⟨a,b,c,d,_,_,_,v⟩⟩

theorem Input.param_pair {xs} {op r sp} (input : Input s h (.mk (.binary op e r) sp))
    (tree : ParamFormula e ps qs xs n) : Input s h e ∧ Input s h r := by
  exact input.split_pair (param_closed tree)

theorem operand_bound {xs} (tree : ArithOperand e ps qs xs n) {d action want t}
    (typed : infer s h d action want e = some t) : n ≤ d := by
  unfold infer at typed
  induction tree generalizing d action want t with
  | lit | negative => cases d <;> first | contradiction | exact Nat.succ_pos _
  | field =>
    match d with
    | 0 | 1 => simp [expr] at typed
    | j+2 => omega
  | pair _ _ _ left _ il ir | more _ _ _ left _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at typed
      simp only [operand_closed left, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at typed
      obtain ⟨_,hl,_,hr,_⟩ := typed
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨il hl,ir hr⟩)

theorem grouped_bound {xs} (tree : GroupedOperand e ps qs xs n) {d action want t}
    (typed : infer s h d action want e = some t) : n ≤ d := by
  unfold infer at typed
  induction tree generalizing d action want t with
  | plain a => exact operand_bound (s := s) (h := h) a typed
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at typed
      simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.some.injEq] at typed
      obtain ⟨_,⟨_,sub,rfl⟩,rfl⟩ := typed
      exact Nat.succ_le_succ (ih sub)
  | pair _ _ _ left _ il ir | more _ _ _ left _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at typed
      simp only [grouped_closed left, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at typed
      obtain ⟨_,hl,_,hr,_⟩ := typed
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨il hl,ir hr⟩)

theorem int_bound {xs} (tree : IntOperand e ps xs n) {d action want t}
    (typed : infer s h d action want e = some t) : n ≤ d := by
  obtain ⟨_,a⟩ := tree.arith
  exact operand_bound (s := s) (h := h) a typed

theorem Input.pair {op r sp} (input : Input s h (.mk (.binary op e r) sp))
    (tree : Mixed e ps qs n) : Input s h e ∧ Input s h r := by
  exact input.param_pair tree.params

theorem group_bound {xs} (tree : GroupedFormula e ps qs xs n) {d action want t}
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
  | test _ cmp left right =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at typed
      simp only [grouped_closed left, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at typed
      obtain ⟨l,hl,r,hr,_,rfl,_,op,rfl⟩ := typed
      refine ⟨Nat.succ_le_succ (Nat.max_le.mpr
        ⟨grouped_bound (s := s) (h := h) left hl,grouped_bound (s := s) (h := h) right hr⟩),?_⟩
      unfold binary at op
      obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp op
      dsimp only at result
      generalize l.ty = sort at result
      rcases cmp with rfl | rfl <;> cases sort <;> cases result <;> rfl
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
      simp only [group_closed left, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at typed
      obtain ⟨l, hl, r, hr, _, rfl, _, op, rfl⟩ := typed
      have a := il hl
      have b := ir hr
      simp only [a.2, b.2] at op
      cases op
      exact ⟨Nat.succ_le_succ (Nat.max_le.mpr ⟨a.1, b.1⟩), rfl⟩

theorem arith_bound {xs} (tree : ArithFormula e ps qs xs n) {d action want t}
    (typed : infer s h d action want e = some t) : n ≤ d ∧ t.ty = .bool := by
  exact group_bound tree.grouped typed

theorem numeric_bound {xs} (tree : NumericFormula e ps qs xs n) {d action want t}
    (typed : infer s h d action want e = some t) : n ≤ d ∧ t.ty = .bool := by
  exact arith_bound tree.arith typed

theorem param_bound {xs} (tree : ParamFormula e ps qs xs n) {d action want t}
    (typed : infer s h d action want e = some t) : n ≤ d ∧ t.ty = .bool := by
  exact numeric_bound tree.numeric typed

theorem bound (tree : Mixed e ps qs n) {d action want t}
    (typed : infer s h d action want e = some t) : n ≤ d ∧ t.ty = .bool := by
  exact param_bound tree.params typed

theorem group_inputs {xs} {outer} (tree : GroupedFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (input : BodyInput s h) (placed : Syntax.Placed h.2) (sig : Signature s h) :
    Input s h e ∧ n ≤ 16 := by
  obtain ⟨_, run, result⟩ := input
  simp only [shape, block, List.forIn_nil, pure, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨_, sub, rfl⟩ := run
  obtain ⟨depth, ty⟩ := group_bound (s := s) (h := h) tree sub
  refine ⟨⟨placed,sig,?_,16,_,_,_,sub⟩, depth⟩
  simp only [ty, resultSort] at result
  cases k : h.2.kind <;> simp [k] at result ⊢ <;> contradiction

theorem arith_inputs {xs} {outer} (tree : ArithFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (input : BodyInput s h) (placed : Syntax.Placed h.2) (sig : Signature s h) :
    Input s h e ∧ n ≤ 16 := by
  exact group_inputs tree.grouped shape input placed sig

theorem numeric_inputs {xs} {outer} (tree : NumericFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (input : BodyInput s h) (placed : Syntax.Placed h.2) (sig : Signature s h) :
    Input s h e ∧ n ≤ 16 := by
  exact arith_inputs tree.arith shape input placed sig

theorem param_inputs {xs} {outer} (tree : ParamFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (input : BodyInput s h) (placed : Syntax.Placed h.2) (sig : Signature s h) :
    Input s h e ∧ n ≤ 16 := by
  exact numeric_inputs tree.numeric shape input placed sig

theorem inputs {outer} (tree : Mixed e ps qs n) (shape : h.2.body = .mk [] e outer)
    (input : BodyInput s h) (placed : Syntax.Placed h.2) (sig : Signature s h) :
    Input s h e ∧ n ≤ 16 := by
  exact param_inputs tree.params shape input placed sig

end Pipeline.Surface.Tr.Fragment.Mixed
