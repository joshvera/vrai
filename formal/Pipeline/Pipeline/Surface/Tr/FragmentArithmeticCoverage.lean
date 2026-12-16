import Pipeline.Surface.Tr.FragmentAnnotatedOps

/-! # Experimental F0019 / #248, sufficient syntax for annotated arithmetic

The grammar describes source expressions before scanning. Depth counts arithmetic
layers, including empty groups and the final leaf. A nonempty block is one node here. Its initializers
and tail use the picker's own allowance, independently of the length of the block.
-/

namespace Pipeline.Surface.Tr.Fragment.Annotated.ArithmeticCoverage
open _root_.Surface LocalTail
open DualTail (Context Kind push)
open Series (Info)
open Sorted (bindings)

/-- At a mixed-sort lookup the picker tries flags first. Only a numeric
reference needs exclusion from the flag view of an arbitrary context. -/
inductive Atom (ρ : Context) : Kind → SExpr → Prop where
  | int (n : Int) (sp : Span) : Atom ρ .num (.mk (.int n) sp)
  | neg (n : Int) (p sp : Span) : Atom ρ .num (.mk (.unary .neg (.mk (.int n) p)) sp)
  | numRef (x : Ident) (p sp : Span) (hit : x.text ∈ ρ .num) (clear : x.text ∉ ρ .flag) :
      Atom ρ .num (.mk (.path ⟨[x],p⟩) sp)
  | bool (b : Bool) (sp : Span) : Atom ρ .flag (.mk (.bool b) sp)
  | flagRef (x : Ident) (p sp : Span) (hit : x.text ∈ ρ .flag) :
      Atom ρ .flag (.mk (.path ⟨[x],p⟩) sp)

/-- The only picker obligation for recognition concerns the chosen block
language. No returned marks, heights or fast-path choices are prescribed. -/
def Picks (pick : Picker) (P : Context → Kind → SExpr → Prop) : Prop :=
  ∀ {ρ k e}, P ρ k e → ∃ a, pick ρ e = some (k,a)

/-- The annotation is absent or a single scalar type name with no arguments. -/
inductive Annotation (k : Kind) : Option _root_.Surface.TypeExpr → Prop where
  | inferred : Annotation k none
  | explicit (x p t : Span) :
      Annotation k (some (.mk (.path ⟨[⟨spelling k,x⟩],p⟩ []) t))

/-- Initializers read the incoming scope. The binding hides older names
only in the suffix, whose final value must be numeric. -/
inductive Body (P : Context → Kind → SExpr → Prop) : Context → List SStmt → SExpr → Prop where
  | done {ρ e} (tail : P ρ .num e) : Body P ρ [] e
  | step (b : Sequential.Binding) {ρ k ann ss e}
      (init : P ρ k b.value) (annotation : Annotation k ann)
      (rest : Body P (push ρ b.binder.text k) ss e) :
      Body P ρ (stmt b ann :: ss) e

inductive Tree (P : Context → Kind → SExpr → Prop) (ρ : Context) : Nat → SExpr → Prop where
  | atom {d e} (leaf : Atom ρ .num e) : Tree P ρ (d+1) e
  | block {d b ss t} (body sp : Span) (line : Body P ρ (b :: ss) t) :
      Tree P ρ (d+1) (.mk (.block (.mk (b :: ss) t body)) sp)
  | group {d t} (body sp : Span) (inner : Tree P ρ d t) :
      Tree P ρ (d+1) (.mk (.block (.mk [] t body)) sp)
  | add {d l r} (sp : Span) (left : Tree P ρ d l) (right : Tree P ρ d r) :
      Tree P ρ (d+1) (.mk (.binary .add l r) sp)
  | sub {d l r} (sp : Span) (left : Tree P ρ d l) (right : Tree P ρ d r) :
      Tree P ρ (d+1) (.mk (.binary .sub l r) sp)

variable {ρ : Context} {pick : Picker} {P : Context → Kind → SExpr → Prop}
  {e l r : SExpr} {ss : List SStmt} {d : Nat}

/-- Lift independently sized siblings to a common operand allowance. -/
theorem Tree.weaken (tree : Tree P ρ d e) {n : Nat} (room : d ≤ n) : Tree P ρ n e := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le room
  clear room
  induction tree <;> rw [Nat.succ_add]
  case atom leaf => exact .atom leaf
  case block body sp line => exact .block body sp line
  case group body sp _ ih => exact .group body sp ih
  case add sp _ _ il ir => exact .add sp il ir
  case sub sp _ _ il ir => exact .sub sp il ir

theorem Body.recognized (line : Body P ρ ss e) (picks : Picks pick P) :
    ∃ a, scan pick ρ ss e = some (.num,a) := by
  induction line with
  | done tail => exact picks tail
  | @step b _ k ty _ _ init annotation _ ih =>
    have ann : agrees k ty := by cases annotation <;> simp [agrees]
    obtain ⟨_,first⟩ := picks init
    obtain ⟨_,rest⟩ := ih
    simp only [stmt,scan,first,Option.bind_eq_bind,Option.bind_some,ann,↓reduceIte,rest]
    exact ⟨_,rfl⟩

theorem Tree.recognized (tree : Tree P ρ d e) (picks : Picks pick P) :
    ∃ a, arithmetic pick d ρ e = some a := by
  induction tree with
  | atom leaf =>
    cases leaf with
    | int | neg => exact ⟨_,rfl⟩
    | numRef _ _ _ hit _ =>
      simp only [arithmetic,Sorted.Initializers.number,Series.number,hit,↓reduceIte]
      exact ⟨_,rfl⟩
  | block _ _ line =>
    obtain ⟨_,body⟩ := line.recognized picks
    rw [arithmetic]
    dsimp only
    split
    · exact ⟨_,rfl⟩
    · simp only [body]
      exact ⟨_,rfl⟩
  | group _ _ _ ih =>
    obtain ⟨_,inner⟩ := ih
    rw [arithmetic]
    dsimp only
    split
    · exact ⟨_,rfl⟩
    · simp only [inner]
      exact ⟨_,rfl⟩
  | add _ _ _ il ir | sub _ _ _ il ir =>
    obtain ⟨_,left⟩ := il
    obtain ⟨_,right⟩ := ir
    rw [arithmetic]
    dsimp only
    split
    · exact ⟨_,rfl⟩
    · simp only [left,right]
      exact ⟨_,rfl⟩

theorem Tree.checked (tree : Tree P ρ d e) (picks : Picks pick P)
    (sound : Sound pick) (bound : d ≤ 16) :
    ∃ a, arithmetic pick d ρ e = some a ∧ Arithmetic d ρ e a := by
  obtain ⟨a,hit⟩ := tree.recognized picks
  exact ⟨a,hit,arithmetic_sound sound bound hit⟩

/-- Scalar atoms take the first alternative at every picker layer. -/
theorem atom_picks (n : Nat) : Picks (arithmeticPick n) Atom := by
  intro ρ k e leaf
  have first : ∃ a, Sorted.choose (bindings.number 16) ρ e = some (k,a) := by
    cases leaf with
    | int | neg | bool => exact ⟨_,rfl⟩
    | flagRef _ _ _ hit =>
      simp only [Sorted.choose,hit,↓reduceIte]; exact ⟨_,rfl⟩
    | numRef _ _ _ hit clear =>
      simp only [Sorted.choose,clear,↓reduceIte,Sorted.Initializers.number,Series.number,hit]
      exact ⟨_,rfl⟩
  obtain ⟨a,hit⟩ := first
  have base : bindings.pick (bindings.number 16) ρ e = some (k,a) := by
    change ((Sorted.equalityLayer (Sorted.equalityLayers 15)).withFlags
      (Sorted.equalities.flagLayers 15)).pick _ _ _ = _
    simp only [Sorted.Initializers.withFlags,Sorted.equalityLayer,Sorted.pickWith,
      Sorted.pickComparison,Sorted.pickFormula,hit]
  have old : formulaPick 16 ρ e = some (k,a) := by
    have leafHit : leafPick ρ e = some (k,a) := by simp only [leafPick,base]
    have nested : nestedPick 16 ρ e = some (k,a) := by rw [nestedPick]; simp only [leafHit]
    rw [formulaPick]
    simp only [nested]
  exact ⟨a,by cases n <;> rw [arithmeticPick,pickWith] <;> simp only [old]⟩

/-- Both arithmetic operands feed the comparison parser at its actual depth. -/
theorem Tree.comparison {op : _root_.Surface.BinaryOp} (sp : Span) (kind : op = .lt ∨ op = .eq)
    (left : Tree P ρ 15 l) (right : Tree P ρ 15 r) (picks : Picks pick P) (sound : Sound pick) :
    ∃ a, pairBy true (arithmetic pick 15) ρ sp l r = some a ∧
      Formula ρ (.mk (.binary op l r) sp) a.marks a.flat a.height 1 := by
  obtain ⟨u,hu,lu⟩ := left.checked picks sound (by decide)
  obtain ⟨v,hv,rv⟩ := right.checked picks sound (by decide)
  let t := Series.test sp l r u v
  exact ⟨Sorted.flagInfo t.marks t.height,by simp only [pairBy,hu,hv]; rfl,
    .numeric sp kind (arithmetic_operand lu) (arithmetic_operand rv)⟩

/-- Earlier Boolean hits, including the two-Boolean equality route, suffice
on their own. A missed route can always use the two arithmetic operands. -/
theorem Tree.operators {op : _root_.Surface.BinaryOp} (sp : Span) (kind : op = .lt ∨ op = .eq)
    (left : Tree P ρ 15 l) (right : Tree P ρ 15 r) (picks : Picks pick P) :
    ∃ a, operatorsBy (arithmetic pick 15) true pick (d+1) ρ (.mk (.binary op l r) sp) = some a := by
  obtain ⟨_,hu⟩ := left.recognized picks
  obtain ⟨_,hv⟩ := right.recognized picks
  have pair : ∃ a, pairBy true (arithmetic pick 15) ρ sp l r = some a := by
    simp only [pairBy,hu,hv]; exact ⟨_,rfl⟩
  rw [operatorsBy]
  dsimp only
  split
  · exact ⟨_,rfl⟩
  rcases kind with rfl | rfl
  · exact pair
  · dsimp only
    split
    · exact ⟨_,rfl⟩
    · exact pair

/-- Earlier policies can consume a comparison, but none can label it numeric. -/
private theorem prior_flag {op : _root_.Surface.BinaryOp} {sp a k}
    (kind : op = .lt ∨ op = .eq)
    (hit : formulaPick 16 ρ (.mk (.binary op l r) sp) = some (k,a)) : k = .flag := by
  rw [formulaPick] at hit
  dsimp only at hit
  split at hit
  · rename_i prior
    rw [nestedPick] at prior
    dsimp only at prior
    split at prior <;> try contradiction
    rename_i found
    cases hit
    cases prior
    unfold leafPick at found
    have same : bindings.pick = ((Sorted.equalityLayer (Sorted.equalityLayers 15)).withFlags
        (Sorted.equalities.flagLayers 15)).pick := rfl
    rw [same] at found
    simp only [Sorted.Initializers.withFlags,Sorted.equalityLayer,Sorted.pickWith,
      Sorted.pickComparison,Sorted.pickFormula,Sorted.choose] at found
    have flag {y : Option Info} (h : y.map (Prod.mk Kind.flag) = some (k,a)) : k = .flag := by
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      rfl
    split at found
    · rename_i h
      cases found
      split at h
      · rename_i old
        cases h
        split at old
        · rename_i cmp
          cases old
          split at cmp
          · rename_i form
            cases cmp
            rcases kind with rfl | rfl <;>
              simp only [Sorted.Initializers.number,Series.number,Option.map_none] at form <;>
              exact flag form
          · exact flag cmp
        · rcases kind with rfl | rfl
          · contradiction
          · exact flag old
      · exact flag h
    · exact flag found
  · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    rfl

/-- With scalar block leaves the actual guard picker needs no extra hypotheses. -/
theorem Tree.picked {op : _root_.Surface.BinaryOp} (n : Nat) (sp : Span)
    (kind : op = .lt ∨ op = .eq) (left : Tree Atom ρ 15 l) (right : Tree Atom ρ 15 r) :
    ∃ a, arithmeticPick (n+1) ρ (.mk (.binary op l r) sp) = some (.flag,a) := by
  obtain ⟨a,hit⟩ := left.operators (d := 15) sp kind right (atom_picks n)
  rw [arithmeticPick,pickWith]
  dsimp only
  split
  · rename_i pair prior
    obtain ⟨k,u⟩ := pair
    cases prior_flag kind prior
    exact ⟨u,rfl⟩
  · unfold arithmeticPick at hit
    rw [hit]
    exact ⟨a,rfl⟩

namespace Example
open Witness (ident ref ty)

def scope := push DualTail.empty "y" .num
private def copy : Sequential.Binding :=
  ⟨ident "t" 5,⟨5,6⟩,⟨5,6⟩,ref "y" 13,⟨1,14⟩⟩
private def shadow : Sequential.Binding :=
  ⟨ident "y" 19,⟨19,20⟩,⟨19,20⟩,.mk (.bool true) ⟨27,31⟩,⟨15,31⟩⟩

/-- Copy the incoming integer, shadow it with a flag, then read the
integer again outside the group. The right operand uses the old parser. -/
def lhs (ann tail sibling : String) : SExpr :=
  let ss := [stmt copy (some (ty ann 7)),stmt shadow (some (ty "Bool" 21))]
  let block := Expr.mk (.block (.mk ss (ref tail 32) ⟨0,34⟩)) ⟨0,34⟩
  let neg := Expr.mk (.unary .neg (.mk (.int 1) ⟨36,37⟩)) ⟨35,37⟩
  let sum := Expr.mk (.binary .add block neg) ⟨0,37⟩
  let group := Expr.mk (.block (.mk [] sum ⟨0,38⟩)) ⟨0,38⟩
  .mk (.binary .sub group (ref sibling 39)) ⟨0,40⟩

def rhs : SExpr := .mk (.binary .add (ref "y" 42) (.mk (.int 2) ⟨44,45⟩)) ⟨42,45⟩

theorem mixed : Tree Atom scope 4 (lhs "Int" "t" "y") :=
  .sub _ (.group _ _ (.add _
    (.block _ _ (.step copy (.numRef _ _ _ (by decide) (by decide)) (.explicit _ _ _)
      (.step shadow (.bool _ _) (.explicit _ _ _)
        (.done (.numRef _ _ _ (by decide) (by decide))))))
    (.atom (.neg _ _ _))))
    (.atom (.numRef _ _ _ (by decide) (by decide)))

theorem comparison {op : _root_.Surface.BinaryOp} (kind : op = .lt ∨ op = .eq) :
    ∃ a, arithmeticPick 16 scope (.mk (.binary op (lhs "Int" "t" "y") rhs) ⟨0,45⟩) =
      some (.flag,a) :=
  (mixed.weaken (n := 15) (by decide)).picked 15 _ kind
    (.add _ (.atom (.numRef _ _ _ (by decide) (by decide))) (.atom (.int _ _)))

/-- The previous operand parser misses the mixed expression. Removing one
depth level, mistyping the copy, using the shadowed integer or leaking
the local into its sibling defeats the new scan too. -/
theorem controls :
    numberAt (arithmeticPick 15) scope (lhs "Int" "t" "y") = none ∧
    arithmetic (arithmeticPick 15) 3 scope (lhs "Int" "t" "y") = none ∧
    arithmetic (arithmeticPick 15) 15 scope (lhs "Bool" "t" "y") = none ∧
    arithmetic (arithmeticPick 15) 15 scope (lhs "Int" "y" "y") = none ∧
    arithmetic (arithmeticPick 15) 15 scope (lhs "Int" "t" "t") = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Example

end Pipeline.Surface.Tr.Fragment.Annotated.ArithmeticCoverage

namespace Pipeline.Surface.Tr.Fragment.Annotated.ArithmeticCoverage
open _root_.Surface LocalTail
open DualTail (Context Kind push)
open Sorted (bindings)

variable {ρ : Context} {e l r : SExpr} {ss : List SStmt} {d : Nat}

/-- Scalar leaves work even at the last layer, where the picker falls
back to the previous formula grammar. -/
theorem typed_atoms (n : Nat) : Picks (typedPick n) Atom := by
  cases n with
  | zero => exact atom_picks 0
  | succ n =>
    intro ρ k e leaf
    cases leaf with
    | int | neg | bool => exact ⟨_,rfl⟩
    | flagRef _ _ _ hit =>
      simp only [typedPick,operatorsBy,Sorted.logicAt,Sorted.formula,hit,↓reduceIte]
      exact ⟨_,rfl⟩
    | numRef _ _ _ hit clear =>
      simp only [typedPick,operatorsBy,Sorted.logicAt,Sorted.formula,clear,↓reduceIte,
        arithmetic,Sorted.Initializers.number,Series.number,hit]
      exact ⟨_,rfl⟩

private theorem Atom.noLogic (leaf : Atom ρ .num e) (depth : Nat) :
    Sorted.logicAt true true bindings depth ρ e = none := by
  cases depth with
  | zero => rfl
  | succ depth =>
    cases leaf with
    | int | neg => rfl
    | numRef _ _ _ _ clear => simp only [Sorted.logicAt,Sorted.formula,clear,↓reduceIte]

/-- The older Boolean walk rejects annotations. On inferred bindings
any hit agrees with the first alternative of the layer-zero picker. -/
private theorem Body.noLogic (line : Body Atom ρ ss e) (depth : Nat) :
    bindings.walk (bindings.number 16) (Sorted.logicAt true true bindings depth) ρ ss e = none := by
  induction line with
  | done tail => exact tail.noLogic depth
  | @step b ρ k _ _ _ init annotation _ ih =>
    cases annotation with
    | explicit => rfl
    | inferred =>
      simp only [stmt,Sorted.Initializers.walk,Option.bind_eq_bind]
      cases h : bindings.pick (bindings.number 16) ρ b.value with
      | none => rfl
      | some pair =>
        obtain ⟨_,hit⟩ := atom_picks 0 init
        change formulaPick 16 ρ b.value = _ at hit
        rw [formulaPick] at hit
        simp only [nestedPick,leafPick,h] at hit
        cases hit
        simp only [Option.bind_some,ih,Option.bind_none]

private theorem Tree.noLogic (tree : Tree Atom ρ d e) (depth : Nat) :
    Sorted.logicAt true true bindings depth ρ e = none := by
  induction tree generalizing depth with
  | atom leaf => exact leaf.noLogic depth
  | add | sub => cases depth <;> rfl
  | group _ _ _ ih =>
    cases depth with
    | zero => rfl
    | succ depth => rw [Sorted.logicAt]; dsimp only; rw [ih]; rfl
  | block _ _ line =>
    cases depth with
    | zero => rfl
    | succ depth => rw [Sorted.logicAt]; dsimp only; rw [line.noLogic]; rfl

/-- At a nonempty block the second Boolean route sees the very same
numeric scan. An empty group passes the question to its child. -/
private theorem Tree.noOperators (tree : Tree Atom ρ d e) (n depth : Nat) :
    operatorsBy (arithmetic (typedPick n) 15) true (typedPick n) depth ρ e = none := by
  induction depth generalizing d e with
  | zero => rfl
  | succ depth ih =>
    rw [operatorsBy]
    dsimp only
    rw [tree.noLogic]
    cases tree with
    | atom leaf => cases leaf <;> rfl
    | add | sub => rfl
    | group _ _ inner => dsimp only; rw [ih inner]; rfl
    | block _ _ line =>
      obtain ⟨_,hit⟩ := line.recognized (typed_atoms n)
      dsimp only
      rw [hit]

/-- One positive picker layer suffices for the scalar block grammar.
Numeric trees cannot be diverted by the earlier Boolean alternatives. -/
theorem Tree.typedInitializer (s : Schema) (h : Header) (n : Nat) (tree : Tree Atom ρ 16 e) :
    ∃ a, typedPick (n+1) ρ e = some (.num,a) ∧ ScopedValue .num ρ e a := by
  obtain ⟨_,hit⟩ := tree.recognized (typed_atoms n)
  have miss := tree.noOperators n 16
  have run : ∃ a, typedPick (n+1) ρ e = some (.num,a) := by
    rw [typedPick]
    dsimp only
    split
    · cases tree with
      | atom leaf => cases leaf
      | block _ _ line =>
        obtain ⟨_,body⟩ := line.recognized (typed_atoms n)
        rw [body]
        exact ⟨_,rfl⟩
    · rw [miss,hit]
      exact ⟨_,rfl⟩
  obtain ⟨a,ok⟩ := run
  exact ⟨a,ok,typedPick_sound s h _ ok⟩

/-- A comparison reserves one arithmetic layer for the context probe.
Any earlier Boolean hit is already of the requested sort. -/
theorem Tree.typedComparison (s : Schema) (h : Header) (n : Nat)
    {op : _root_.Surface.BinaryOp} (sp : Span) (kind : op = .lt ∨ op = .eq)
    (left : Tree Atom ρ 15 l) (right : Tree Atom ρ 15 r) :
    ∃ a, typedPick (n+1) ρ (.mk (.binary op l r) sp) = some (.flag,a) ∧
      ScopedValue .flag ρ (.mk (.binary op l r) sp) a := by
  obtain ⟨a,hit⟩ := left.operators (d := 15) sp kind right (typed_atoms n)
  have run : typedPick (n+1) ρ (.mk (.binary op l r) sp) = some (.flag,a) := by
    rw [typedPick]
    dsimp only
    rw [hit]
  exact ⟨a,run,typedPick_sound s h _ run⟩

namespace Example
open Witness (ident ref ty)

/-- The mixed expression also works directly as a comparison operand. -/
theorem typedComparison (s : Schema) (h : Header) {op : _root_.Surface.BinaryOp}
    (kind : op = .lt ∨ op = .eq) :
    ∃ a, typedPick 16 scope (.mk (.binary op (lhs "Int" "t" "y") rhs) ⟨0,45⟩) =
      some (.flag,a) ∧ ScopedValue .flag scope (.mk (.binary op (lhs "Int" "t" "y") rhs) ⟨0,45⟩) a :=
  (mixed.weaken (n := 15) (by decide)).typedComparison s h 15 _ kind
    (.add _ (.atom (.numRef _ _ _ (by decide) (by decide))) (.atom (.int _ _)))

-- The outer bindings use fresh synthetic spans beyond the operand fixtures.
private def seed : Sequential.Binding :=
  ⟨ident "y" 50,⟨50,51⟩,⟨50,51⟩,.mk (.int 3) ⟨52,53⟩,⟨46,53⟩⟩

private def result : Sequential.Binding :=
  ⟨ident "z" 58,⟨58,59⟩,⟨58,59⟩,lhs "Int" "t" "y",⟨54,65⟩⟩

def statements (ann : String) := [stmt seed none,stmt result (some (ty ann 61))]

def comparisonTail (op : _root_.Surface.BinaryOp) (x : String) : SExpr :=
  .mk (.binary op (ref x 40) rhs) ⟨40,45⟩

/-- Start in the guard's empty scope, infer y, bind the mixed initializer
as z : Int, then compare z with y + 2 in the extended scope. -/
theorem typedScan (s : Schema) (h : Header) {op : _root_.Surface.BinaryOp}
    (kind : op = .lt ∨ op = .eq) :
    ∃ a, scan (typedPick 16) DualTail.empty (statements "Int") (comparisonTail op "z") = some (.flag,a) ∧
      Chain .flag DualTail.empty (statements "Int") (comparisonTail op "z") a := by
  have first : Tree Atom DualTail.empty 16 seed.value := .atom (.int _ _)
  obtain ⟨u,hu,_⟩ := first.typedInitializer s h 15
  obtain ⟨v,hv,_⟩ := (mixed.weaken (n := 16) (by decide)).typedInitializer s h 15
  let ctx := push scope "z" .num
  have left : Tree Atom ctx 15 (ref "z" 40) := .atom (.numRef _ _ _ (by decide) (by decide))
  have right : Tree Atom ctx 15 rhs :=
    .add _ (.atom (.numRef _ _ _ (by decide) (by decide))) (.atom (.int _ _))
  obtain ⟨w,hw,_⟩ := left.typedComparison s h 15 ⟨40,45⟩ kind right
  have run : scan (typedPick 16) DualTail.empty (statements "Int") (comparisonTail op "z") =
      some (.flag,Series.cons u (Series.cons v w)) := by
    change typedPick 16 (push DualTail.empty seed.binder.text .num) result.value = _ at hv
    change typedPick 16 (push (push DualTail.empty seed.binder.text .num) result.binder.text .num)
      (comparisonTail op "z") = _ at hw
    have ann : agrees .num (some (ty "Int" 61)) := rfl
    simp only [statements,stmt,scan,hu,hv,hw,Option.bind_eq_bind,Option.bind_some,
      show agrees .num none = true from rfl,ann,↓reduceIte]
    rfl
  exact ⟨_,run,scan_sound (typedPick_sound s h 16) run⟩

theorem typedControls :
    arithmeticPick 16 scope (lhs "Int" "t" "y") = none ∧
    typedPick 0 scope (lhs "Int" "t" "y") = none ∧
    typedPick 16 scope (lhs "Bool" "t" "y") = none ∧
    typedPick 16 scope (lhs "Int" "y" "y") = none ∧
    typedPick 16 scope (lhs "Int" "t" "t") = none ∧
    scan (typedPick 16) DualTail.empty (statements "Bool") (comparisonTail .lt "z") = none ∧
    scan (typedPick 16) DualTail.empty (statements "Int") (comparisonTail .eq "t") = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Example

end Pipeline.Surface.Tr.Fragment.Annotated.ArithmeticCoverage
