import Pipeline.Surface.Tr.FragmentDualTail

/-! # Experimental F0019 / #248, integer tests inside Boolean guard formulas -/

namespace Pipeline.Surface.Tr.Fragment.Fusion
open _root_.Surface Mixed LocalTail Sequential
open DualTail (Context Kind rule push empty)

/-- Empty groups consume one probe step each. Only the innermost
number supplies the integer evidence, including lexical hits. -/
inductive Side (ρ : Context) : Nat → SExpr → Writes → Writes → Nat → Prop where
  | number {d e w f n} (a : Scope.Number (rule ρ) e w f n) : Side ρ (d+1) e w f n
  | group {d e w f n} (body sp) (inner : Side ρ d e w f n) :
      Side ρ (d+1) (.mk (.block (.mk [] e body)) sp) (w.mark sp .number) ⟨[],[]⟩ (n+1)

/-- Leave ungrouped comparisons to the existing test constructor. -/
def grouped : SExpr → Bool
  | .mk (.block (.mk [] _ _)) _ => true
  | _ => false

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

/-- The same recursive bridge supplies both checker probes and typed
translation. Entry at 15 reserves one of the 16 levels for comparison. -/
theorem Side.trace {i} (tree : Side ρ i e w f n) :
    Wrapped.Trace s h (ρ .num) i e w f n := by
  induction tree with
  | number a => exact .base (.base (.base (.base (.base (DualTail.number a)))))
  | group body sp _ ih => exact .group body sp ih

theorem Side.depth {i} (tree : Side ρ i e w f n) {d action want t env self}
    (run : expr s self d env action want e = some t) : n ≤ d := by
  induction tree generalizing d action want t with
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

theorem Side.ranges {i} (tree : Side ρ i e w f n) (loc : Syntax.Located p e) : Fits e.sp w := by
  induction tree generalizing p with
  | number a => exact (a.ranges loc).1
  | group _ _ _ ih =>
    obtain ⟨_,_,sub,lt,child⟩ := loc.suffix
    exact Nested.enclose (widen (ih child.nil) (within child.nil)) sub lt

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
