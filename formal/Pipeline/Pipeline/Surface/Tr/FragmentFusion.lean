import Pipeline.Surface.Tr.FragmentDualTail

/-! # Experimental F0019 / #248, integer tests inside Boolean guard formulas -/

namespace Pipeline.Surface.Tr.Fragment.Fusion
open _root_.Surface Mixed LocalTail Sequential
open DualTail (Context Kind rule push empty)

/-- Detect a block anywhere in an arithmetic tree. Ungrouped
subtrees use the existing number constructor. -/
def grouped : SExpr → Bool
  | .mk (.block _) _ => true
  | .mk (.binary _ l r) _ => grouped l || grouped r
  | _ => false

/-- The inner integer trace handles nonempty scopes. At each such
boundary its arithmetic children must use the bare context probe.
A nested binding checks its own children when introduced. -/
def bare : SExpr → Bool
  | .mk (.block (.mk [] _ _)) _ => false
  | .mk (.binary _ l r) _ => bare l && bare r
  | _ => true

/-- Groups and arithmetic consume one probe step per descent. The
direct and flattened writes are computed from the same children.
Only a same-operator left child contributes its flattened writes. -/
inductive Side : Context → Nat → SExpr → Writes → Writes → Nat → Prop where
  | number {ρ d e w f n} (a : Scope.Number (rule ρ) e w f n) : Side ρ (d+1) e w f n
  | group {ρ d e w f n} (body sp) (inner : Side ρ d e w f n) :
      Side ρ (d+1) (.mk (.block (.mk [] e body)) sp) (w.mark sp .number) ⟨[],[]⟩ (n+1)
  | bind (b : Sequential.Binding) {ρ d e u v lf rf i j} (body sp : Span)
      (plain : bare b.value && bare e)
      (init : Side ρ d b.value u lf i)
      (tail : Side (push ρ b.binder.text .num) d e v rf j) :
      Side ρ (d+1) (.mk (.block (.mk [b.stmt] e body)) sp)
        ((u.thenWrite v).mark sp .number) ⟨[],[]⟩ (max i j + 1)
  | arith {ρ d l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (kind : op = .add ∨ op = .sub) (has : grouped l || grouped r)
      (left : Side ρ d l u lf a) (right : Side ρ d r v rf b) :
      Side ρ (d+1) (.mk (.binary op l r) sp)
        ((if leftChain op l then lf.thenWrite v else Wrapped.order d l r u v).mark sp .number)
        (if leftChain op l then lf.thenWrite v else Wrapped.start d op l r u v) (max a b + 1)

/-- Both sorts use the same incoming lexical scope. A comparison is
a leaf for conjunction flattening, even when its operator is equality. -/
inductive Formula (ρ : Context) : SExpr → Writes → Writes → Nat → Prop where
  | test {e w n} (cmp : Scope.Test (ρ .num) (rule ρ) e w n) : Formula ρ e w w n
  | wrapped {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (cmp : op = .lt ∨ op = .eq) (has : grouped l || grouped r)
      (left : Side ρ 15 l u lf a) (right : Side ρ 15 r v rf b) :
      Formula ρ (.mk (.binary op l r) sp) ((Wrapped.order 15 l r u v).mark sp .flag)
        ((Wrapped.order 15 l r u v).mark sp .flag) (max a b + 1)
  | path (r : LocalRef) (hit : r.use.text ∈ ρ .flag) :
      Formula ρ r.name ⟨[(r.ref,.flag)],r.names⟩ ⟨[(r.ref,.flag)],r.names⟩ 1
  | lit (b : Bool) (sp : Span) :
      Formula ρ (.mk (.bool b) sp) ⟨[(sp,.flag)],[]⟩ ⟨[(sp,.flag)],[]⟩ 1
  | neg {e w f n} (sp : Span) (inner : Formula ρ e w f n) :
      Formula ρ (.mk (.unary .not e) sp) (w.mark sp .flag) (w.mark sp .flag) (n+1)
  | group {e w f n} (sp body : Span) (inner : Formula ρ e w f n) :
      Formula ρ (.mk (.block (.mk [] e body)) sp) (w.mark sp .flag) (w.mark sp .flag) (n+1)
  | equal {l r u v lf rf a b} (sp : Span)
      (left : Formula ρ l u lf a) (right : Formula ρ r v rf b) :
      Formula ρ (.mk (.binary .eq l r) sp)
        ((Wrapped.order 16 l r u v).mark sp .flag) ((Wrapped.order 16 l r u v).mark sp .flag) (max a b + 1)
  | conj {l r u v lf rf a b} (sp : Span)
      (left : Formula ρ l u lf a) (right : Formula ρ r v rf b) :
      Formula ρ (.mk (.binary .and l r) sp)
        ((lf.thenWrite v).mark sp .flag) (lf.thenWrite v) (max a b + 1)

inductive Value (ρ : Context) : Kind → SExpr → Writes → Nat → Prop where
  | num {e w f n} (tree : Scope.Number (rule ρ) e w f n) : Value ρ .num e w n
  | wrapped {e w f n} (has : grouped e) (tree : Side ρ 16 e w f n) : Value ρ .num e w n
  | flag {e w f n} (tree : Formula ρ e w f n) : Value ρ .flag e w n

/-- The RHS always sees the old context. The suffix sees the new one. -/
inductive Chain (limit : Nat → Prop) : Context → List SStmt → SExpr → Writes → Prop where
  | done {ρ e w n} (tail : Value ρ .flag e w n) (bound : limit n) : Chain limit ρ [] e w
  | step (b : Sequential.Binding) {ρ k ss e u v n} (init : Value ρ k b.value u n) (bound : limit n)
      (rest : Chain limit (push ρ b.binder.text k) ss e v) :
      Chain limit ρ (b.stmt :: ss) e (u.thenWrite v)

inductive Tree : List SStmt → SExpr → Writes → Prop where
  | previous {ss e w} (old : DualTail.Tree ss e w) : Tree ss e w
  | mixed {ss e w} (chain : Chain (fun _ => True) empty ss e w) : Tree ss e w

inductive Checked (s : Schema) (h : Header) : List SStmt → SExpr → Writes → Prop where
  | previous {ss e w} (old : DualTail.Checked s h ss e w) : Checked s h ss e w
  | mixed {ss e w} (chain : Chain (· ≤ 16) empty ss e w) : Checked s h ss e w

variable {s : Schema} {h : Header} {ρ : Context} {ss : List SStmt} {e : SExpr}
  {w f : Writes} {n : Nat} {p : Span} {k : Kind}

theorem ungrouped {rule} (tree : Scope.Number rule e w f n) : grouped e = false := by
  induction tree with
  | pair _ _ _ _ _ il ir | more _ _ _ _ _ il ir => simp only [grouped,il,ir,Bool.or_false]
  | _ => rfl

private theorem number_unique {σ : Context} {u v m}
    (a : Scope.Number (rule ρ) e w f n) (b : Scope.Number (rule σ) e u v m) :
    w = u ∧ f = v := by
  induction a generalizing u v m with
  | use r =>
    cases r
    cases b with | use => exact ⟨rfl,rfl⟩
  | lit | negative => cases b; exact ⟨rfl,rfl⟩
  | field _ _ _ _ bad => exact False.elim bad
  | pair _ _ single _ _ il ir =>
    cases b with
    | pair _ _ _ l r => rw [(il l).1,(ir r).1]; exact ⟨rfl,rfl⟩
    | more _ _ same => exact Bool.noConfusion (same.symm.trans single)
  | more _ _ same _ _ il ir =>
    cases b with
    | pair _ _ single => exact Bool.noConfusion (same.symm.trans single)
    | more _ _ _ l r => rw [(il l).2,(ir r).1]; exact ⟨rfl,rfl⟩

/-- Different lexical derivations of one operand have identical direct
and flattened recordings. No checker execution is needed for uniqueness. -/
theorem Side.unique {i u v m} {σ : Context} (a : Side ρ i e w f n) (b : Side σ i e u v m) :
    w = u ∧ f = v := by
  induction a generalizing σ u v m with
  | number num =>
    cases b with
    | number other => exact number_unique num other
    | group | bind => cases num
    | arith _ _ has => exact Bool.noConfusion (has.symm.trans (ungrouped num))
  | group _ _ _ ih =>
    cases b with
    | number num => cases num
    | group _ _ inner => rw [(ih inner).1]; exact ⟨rfl,rfl⟩
  | bind binding _ _ _ _ _ il ir =>
    cases binding
    cases b with
    | number num => cases num
    | bind other _ _ _ init tail =>
      rw [(il init).1,(ir tail).1]
      exact ⟨rfl,rfl⟩
  | arith _ _ has _ _ il ir =>
    cases b with
    | number num => exact Bool.noConfusion (has.symm.trans (ungrouped num))
    | arith _ _ _ l r =>
      rw [(il l).1,(il l).2,(ir r).1]
      exact ⟨rfl,rfl⟩

/-- Invert a less-than leaf without requiring the caller to choose
between grouped and ungrouped derivations. -/
theorem Formula.lt_unique {l r sp u v m} {σ : Context}
    (a : Formula ρ (.mk (.binary .lt l r) sp) w f n)
    (b : Formula σ (.mk (.binary .lt l r) sp) u v m) : w = u := by
  cases a with
  | test cmp =>
    cases cmp with | compare _ _ left right =>
    cases b with
    | test other =>
      cases other with | compare _ _ l r =>
      rw [(number_unique left l).1,(number_unique right r).1]
    | wrapped _ _ has => simp [ungrouped left,ungrouped right] at has
  | wrapped _ _ has left right =>
    cases b with
    | test other =>
      cases other with | compare _ _ l r =>
      simp [ungrouped l,ungrouped r] at has
    | wrapped _ _ _ l r => rw [(left.unique l).1,(right.unique r).1]

theorem Side.anchor {d} (tree : Side ρ d e w f n) : Scope.Anchor (ρ .num) e := by
  cases tree with
  | number a =>
    cases a with
    | use r hit => exact hit
    | _ => trivial
  | _ => trivial

theorem Side.context {d} (tree : Side ρ d e w f n) (ok : bare e) :
    needsContext d e = LocalTail.context e := by
  cases tree with
  | number a => cases a <;> rfl
  | group => contradiction
  | _ => rfl

/-- Convert the part inside a nonempty scope to the existing integer
block induction. Its initializer uses the old numeric view and only
its tail sees the new integer. -/
theorem Side.inner {d} (tree : Side ρ d e w f n) (ok : bare e) :
    Inner.Number (Scope.resolved s h) (ρ .num) e w f n := by
  induction tree with
  | number a => exact .base (DualTail.number a)
  | group => contradiction
  | bind b body sp plain init tail il ir =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp plain
    exact .block b body sp init.anchor tail.anchor (il l) (ir r)
  | @arith _ _ l r _ _ _ _ _ _ op sp kind _ left right il ir =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    cases same : leftChain op l with
    | true => exact .more sp kind same (il a) (ir b)
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,Wrapped.start,Wrapped.order,left.context a,right.context b]
      exact .pair sp kind same (il a) (ir b)

/-- The same recursive bridge supplies both checker probes and typed
translation. Entry at 15 reserves one of the 16 levels for comparison. -/
theorem Side.trace {i} (tree : Side ρ i e w f n) :
    Wrapped.Trace s h (ρ .num) i e w f n := by
  induction tree with
  | number a => exact .base (.base (.base (.base (.base (DualTail.number a)))))
  | group body sp _ ih => exact .group body sp ih
  | bind b body sp plain init tail =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp plain
    exact .base (.base (.base (.base
      (.block b body sp init.anchor tail.anchor (init.inner l) (tail.inner r)))))
  | @arith _ _ l _ _ _ _ _ _ _ op sp kind _ _ _ il ir =>
    cases same : leftChain op l with
    | false => exact .pair sp kind same il ir
    | true => exact .more sp kind same il ir

theorem Side.depth {i} (tree : Side ρ i e w f n) {d action want t env self}
    (run : expr s self d env action want e = some t) : n ≤ d := by
  induction tree generalizing d action want t env with
  | number a => exact DualTail.number_depth a run
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.some.injEq] at run
      obtain ⟨_,⟨_,sub,_⟩,_⟩ := run
      exact Nat.succ_le_succ (ih sub)
  | bind b _ _ _ _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨t,scan,rfl⟩ := run
      obtain ⟨_,init,rest⟩ := scanAt_step b (d := d) (s := s) (m := self) (env := env)
        (action := action) (want := want) (sizes := []) (ss := []) (t := t) scan
      simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.some.injEq] at rest
      obtain ⟨_,tail,rfl⟩ := rest
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨il init,ir tail⟩)
  | arith _ _ _ _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,l,r,_⟩ := LocalTail.split run
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨il l,ir r⟩)

/-- An enclosing arithmetic node may need either trace of its left child. -/
theorem Side.rangesBoth {i} (tree : Side ρ i e w f n) (loc : Syntax.Located p e) :
    Fits e.sp w ∧ Fits e.sp f := by
  induction tree generalizing p with
  | number a => exact a.ranges loc
  | group _ _ _ ih =>
    obtain ⟨_,_,sub,lt,child⟩ := loc.suffix
    exact ⟨Nested.enclose (widen (ih child.nil).1 (within child.nil)) sub lt,
      ⟨by simp,by simp [Distinct]⟩,by simp [LocalRange]⟩
  | bind b _ _ _ _ _ il ir =>
    obtain ⟨_,_,sub,lt,inside⟩ := loc.suffix
    obtain ⟨l,_,r,sep,tail⟩ := binding_at (b := b) inside
    have rest := widen (ir tail.nil).1 (within tail.nil)
    exact ⟨Nested.enclose ((il l).1.concat rest (within l) r sep) sub lt,
      ⟨by simp,by simp [Distinct]⟩,by simp [LocalRange]⟩
  | @arith _ d l _ _ _ _ _ _ _ op _ _ _ _ _ il ir =>
    obtain ⟨a,b⟩ := operands loc
    cases leftChain op l with
    | false =>
      have both := Wrapped.fits_order (depth := d) loc (il a).1 (ir b).1 .number
      refine ⟨both.1,?_⟩
      simp only [Bool.false_eq_true,↓reduceIte,Wrapped.start]
      split <;> first | exact LocalTail.drop both.2 | exact LocalTail.drop both.1
    | true =>
      have fit := (pair_fit loc (il a).2 (ir b).1 .number).2
      exact ⟨fit,LocalTail.drop fit⟩

theorem Side.ranges {i} (tree : Side ρ i e w f n) (loc : Syntax.Located p e) : Fits e.sp w :=
  (tree.rangesBoth loc).1

/-- Recover the ungrouped constructor when no subtree is a group. -/
theorem Side.plain {i} (tree : Side ρ i e w f n) (plain : grouped e = false) :
    Scope.Number (rule ρ) e w f n := by
  cases tree with
  | number a => exact a
  | group | bind => contradiction
  | arith _ _ has => exact Bool.noConfusion (has.symm.trans plain)

/-- Integer initializers take the full probe depth. An operand of a
comparison reserves one step for the comparison instead. -/
theorem Value.numeric : Value ρ .num e w n ↔ ∃ flat, Side ρ 16 e w flat n := by
  constructor
  · intro v
    cases v with
    | num a => exact ⟨_,.number a⟩
    | wrapped _ a => exact ⟨_,a⟩
  · rintro ⟨_,tree⟩
    cases has : grouped e with
    | false => exact .num (tree.plain has)
    | true => exact .wrapped has tree

theorem Formula.lift (tree : LinkTail.Formula (ρ .flag) e w f n) : Formula ρ e w f n := by
  induction tree with
  | path r hit => exact .path r hit
  | lit => exact .lit _ _
  | neg sp _ ih => exact .neg sp ih
  | group sp body _ ih => exact .group sp body ih
  | equal sp _ _ l r => exact .equal sp l r
  | conj sp _ _ l r => exact .conj sp l r

theorem Value.lift (a : DualTail.Value ρ k e w n) : Value ρ k e w n := by
  cases a with
  | num t => exact .num t
  | test t => exact .flag (.test t)
  | flag t => exact .flag (Formula.lift t)

theorem Chain.lift {limit} (old : DualTail.Chain limit ρ ss e w) : Chain limit ρ ss e w := by
  induction old with
  | done tail bound => exact .done (Value.lift tail) bound
  | step b init bound _ ih => exact .step b (Value.lift init) bound ih

theorem Formula.depth (tree : Formula ρ e w f n) {d action want t env self}
    (run : expr s self d env action want e = some t) : n ≤ d := by
  induction tree generalizing d action want t with
  | test a => exact (DualTail.Value.test a).depth run
  | wrapped _ _ _ left right =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,l,r,_⟩ := LocalTail.split run
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨left.depth l,right.depth r⟩)
  | path | lit => cases d <;> first | contradiction | omega
  | neg _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,sub,_⟩ := run
      exact Nat.succ_le_succ (ih sub)
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.some.injEq] at run
      obtain ⟨_,⟨_,sub,_⟩,_⟩ := run
      exact Nat.succ_le_succ (ih sub)
  | equal _ _ _ il ir | conj _ _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,l,r,_⟩ := LocalTail.split run
      have a := il l
      have b := ir r
      omega

theorem Value.depth (tree : Value ρ k e w n) {d action want t env self}
    (run : expr s self d env action want e = some t) : n ≤ d := by
  cases tree with
  | num a => exact DualTail.number_depth a run
  | wrapped _ a => exact a.depth run
  | flag a => exact a.depth run

theorem Chain.derive (tree : Chain (fun _ => True) ρ ss e w) {d action want sizes t env self}
    (lim : d ≤ 16) (run : scanAt d s self env action want sizes ss e = some t) :
    ss.length + (sizes.map (·.nodes)).sum ≤ t.size.nodes ∧ Chain (· ≤ 16) ρ ss e w := by
  induction tree generalizing env sizes with
  | done tail =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,last,rfl⟩ := run
    exact ⟨by simp [node]; omega,.done tail (Nat.le_trans (tail.depth last) lim)⟩
  | step b init _ _ ih =>
    obtain ⟨_,val,rest⟩ := scanAt_step b run
    obtain ⟨len,next⟩ := ih rest
    refine ⟨?_,.step b init (Nat.le_trans (init.depth val) lim) next⟩
    simp only [node,List.map_cons,List.sum_cons,List.length_cons] at len ⊢
    omega

theorem Tree.derive (tree : Tree ss e w) {d action want sizes t env}
    (lim : d ≤ 16) (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (run : scanAt d s h.1.isSome env action want sizes ss e = some t) :
    ss.length + (sizes.map (·.nodes)).sum ≤ t.size.nodes ∧
    ∀ label, s.fields = [(label,.int)] → env = locals h [] → Checked s h ss e w := by
  induction tree generalizing env sizes with
  | previous old =>
    obtain ⟨len,build⟩ := old.derive lim placed sig kind run
    exact ⟨len,fun label fields eq => .previous (build label fields eq)⟩
  | mixed chain =>
    obtain ⟨len,ok⟩ := chain.derive lim run
    exact ⟨len,fun _ _ _ => .mixed ok⟩

theorem Formula.ranges (tree : Formula ρ e w f n) (loc : Syntax.Located p e) :
    Fits e.sp w ∧ Fits e.sp f := by
  induction tree generalizing p with
  | test a => exact ⟨a.ranges loc,a.ranges loc⟩
  | wrapped _ _ _ left right =>
    obtain ⟨l,r⟩ := operands loc
    have fit := (Wrapped.fits_order (depth := 15) loc (left.ranges l) (right.ranges r) .flag).1
    exact ⟨fit,fit⟩
  | path r hit =>
    have a := (FlagTail.Use.path r hit).ranges loc
    exact ⟨a,a⟩
  | lit =>
    have fit := Mixed.atom loc.span.2.1 .flag
    exact ⟨⟨fit,by simp [LocalRange]⟩,⟨fit,by simp [LocalRange]⟩⟩
  | @neg e _ _ _ sp _ ih =>
    cases e
    have a := (ih loc.unary).1
    have b := loc.tight.unary.span
    have fit := And.intro (enclose (mark := .flag) a.1 b (.inl loc.unary_start)) (widen a b).2
    exact ⟨fit,fit⟩
  | @group e _ _ _ sp _ _ ih =>
    cases e
    have a := (ih loc.group).1
    have b := loc.tight.group.span
    have fit := And.intro (enclose (mark := .flag) a.1 b (.inr loc.group_end)) (widen a b).2
    exact ⟨fit,fit⟩
  | equal _ _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have fit := (Wrapped.fits_order (depth := 16) loc (il l).1 (ir r).1 .flag).1
    exact ⟨fit,fit⟩
  | conj _ _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have fit := (pair_fit loc (il l).2 (ir r).1 .flag).2
    exact ⟨fit,LocalTail.drop fit⟩

theorem Value.ranges (tree : Value ρ k e w n) (loc : Syntax.Located p e) : Fits e.sp w := by
  cases tree with
  | num a => exact (a.ranges loc).1
  | wrapped _ a => exact a.ranges loc
  | flag a => exact (a.ranges loc).1

theorem Chain.ranges {level limit} (tree : Chain limit ρ ss e w)
    (loc : Syntax.SuffixAt level p ss e) : Fits p w := by
  induction tree generalizing p with
  | done tail => exact widen (tail.ranges loc.nil) (within loc.nil)
  | step b init _ _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_at (b := b) loc
    exact (init.ranges l).concat (ih r) (within l) sub sep

theorem Tree.ranges {level} (tree : Tree ss e w) (loc : Syntax.SuffixAt level p ss e) : Fits p w := by
  induction tree generalizing p with
  | previous old => exact old.ranges loc
  | mixed chain => exact chain.ranges loc

end Pipeline.Surface.Tr.Fragment.Fusion
