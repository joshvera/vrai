import Pipeline.Surface.Tr.FragmentLinkGuards

/-! # Experimental F0019 / #248, mixed local sorts in require blocks -/

namespace Pipeline.Surface.Tr.Fragment.DualTail
open _root_.Surface Mixed LocalTail Sequential

inductive Kind where
  | num
  | flag
  deriving DecidableEq

/-- Views of the same lexical stack. A new binder hides every older
occurrence of its spelling in the opposite view. -/
abbrev Context := Kind → List String

def empty : Context := fun _ => []

def push (ρ : Context) (x : String) (k : Kind) : Context :=
  fun j => if j = k then x :: ρ j else (ρ j).filter (· != x)

theorem push_hit {ρ : Context} {x y k j} (mem : y ∈ push ρ x k j) :
    (y = x ∧ j = k) ∨ (y ≠ x ∧ y ∈ ρ j) := by
  by_cases same : j = k <;> by_cases eq : y = x <;> simp_all [push]

/-- The mixed case uses local arithmetic, without projections. Hits
are lexical conditions on source names, independent of both tables. -/
def rule (ρ : Context) : Scope.Rule := ⟨(· ∈ ρ .num),fun _ _ => False⟩

inductive Value (ρ : Context) : Kind → SExpr → Writes → Nat → Prop where
  | num {e w f n} (tree : Scope.Number (rule ρ) e w f n) : Value ρ .num e w n
  | test {e w n} (tree : Scope.Test (ρ .num) (rule ρ) e w n) : Value ρ .flag e w n
  | flag {e w f n} (tree : LinkTail.Formula (ρ .flag) e w f n) : Value ρ .flag e w n

/-- The RHS always sees the old context. The suffix sees the new one. -/
inductive Chain (limit : Nat → Prop) : Context → List SStmt → SExpr → Writes → Prop where
  | done {ρ e w n} (tail : Value ρ .flag e w n) (bound : limit n) : Chain limit ρ [] e w
  | step (b : Sequential.Binding) {ρ k ss e u v n} (init : Value ρ k b.value u n) (bound : limit n)
      (rest : Chain limit (push ρ b.binder.text k) ss e v) :
      Chain limit ρ (b.stmt :: ss) e (u.thenWrite v)

inductive Tree : List SStmt → SExpr → Writes → Prop where
  | previous {ss e w} (old : LinkTail.Tree [] ss e w) : Tree ss e w
  | mixed {ss e w} (chain : Chain (fun _ => True) empty ss e w) : Tree ss e w

inductive Checked (s : Schema) (h : Header) : List SStmt → SExpr → Writes → Prop where
  | previous {ss e w} (old : LinkTail.Checked s h [] ss e w) : Checked s h ss e w
  | mixed {ss e w} (chain : Chain (· ≤ 16) empty ss e w) : Checked s h ss e w

variable {s : Schema} {h : Header} {ρ : Context} {ss : List SStmt} {e : SExpr}
  {w f : Writes} {n : Nat} {p : Span} {k : Kind}

theorem number (tree : Scope.Number (rule ρ) e w f n) :
    Scope.Number (Scope.resolved s h (ρ .num)) e w f n := by
  induction tree with
  | use r hit => exact .use r hit
  | lit => exact .lit _ _
  | negative => exact .negative _ _ _
  | field _ _ _ _ hit => exact False.elim hit
  | pair sp op single _ _ l r => exact .pair sp op single l r
  | more sp op same _ _ l r => exact .more sp op same l r

theorem test (tree : Scope.Test (ρ .num) (rule ρ) e w n) :
    BoolTail.Formula (ρ .num) (Scope.resolved s h (ρ .num)) e w w n := by
  cases tree with
  | compare sp cmp l r => exact .test (.compare sp cmp (number l) (number r))

theorem number_depth (tree : Scope.Number (rule ρ) e w f n) {d action want t env self}
    (run : expr s self d env action want e = some t) : n ≤ d := by
  induction tree generalizing d action want t with
  | use | lit | negative => cases d <;> first | contradiction | omega
  | field _ _ _ _ hit => exact False.elim hit
  | pair _ _ _ _ _ il ir | more _ _ _ _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,l,r,_⟩ := LocalTail.split run
      have a := il l; have b := ir r; omega

theorem Value.depth (tree : Value ρ k e w n) {d action want t env self}
    (run : expr s self d env action want e = some t) : n ≤ d := by
  cases tree with
  | num a => exact number_depth a run
  | flag a => exact a.depth run
  | test a =>
    cases a with | compare _ _ left right =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,l,r,_⟩ := LocalTail.split run
      have a := number_depth left l; have b := number_depth right r; omega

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

theorem Value.ranges (tree : Value ρ k e w n) (loc : Syntax.Located p e) : Fits e.sp w := by
  cases tree with
  | num a => exact (a.ranges loc).1
  | flag a => exact (a.ranges loc).1
  | test a => exact a.ranges loc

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

end Pipeline.Surface.Tr.Fragment.DualTail
