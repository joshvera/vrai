import Pipeline.Surface.Tr.FragmentFusion

/-! # Experimental F0019 / #248, syntax-directed integer prefixes in mixed guards -/

namespace Pipeline.Surface.Tr.Fragment.Fusion
open _root_.Surface Mixed LocalTail Sequential
open DualTail (Context rule push)

/-- Only syntax and visible integer names. The depth is shared by
siblings, independently of the length of the statement list. -/
def arithmetic (ρ : Context) : Nat → SExpr → Bool
  | 0, _ => false
  | d+1, e => match e with
    | .mk (.int _) _ => true
    | .mk (.unary .neg (.mk (.int _) _)) _ => true
    | .mk (.path ⟨[x],_⟩) _ => decide (x.text ∈ ρ .num)
    | .mk (.block (.mk [] e _)) _ => arithmetic ρ d e
    | .mk (.block (.mk [.let_ (.mk (.path ⟨[x],_⟩) _) none a _] e _)) _ =>
      (bare a && bare e) && arithmetic ρ d a && arithmetic (push ρ x.text .num) d e
    | .mk (.binary .add l r) _
    | .mk (.binary .sub l r) _ => arithmetic ρ d l && arithmetic ρ d r
    | _ => false

variable {ρ σ : Context} {l r e : SExpr} {d : Nat}

private theorem combine {op : _root_.Surface.BinaryOp} (sp : Span)
    (kind : op = .add ∨ op = .sub)
    (left : ∃ w f n, Side ρ d l w f n) (right : ∃ w f n, Side ρ d r w f n) :
    ∃ w f n, Side ρ (d+1) (.mk (.binary op l r) sp) w f n := by
  obtain ⟨_,_,_,a⟩ := left
  obtain ⟨_,_,_,b⟩ := right
  cases has : grouped l || grouped r with
  | true => exact ⟨_,_,_,.arith sp kind has a b⟩
  | false =>
    obtain ⟨hl,hr⟩ := Bool.or_eq_false_iff.mp has
    cases same : leftChain op l with
    | false => exact ⟨_,_,_,.number (.pair sp kind same (a.plain hl) (b.plain hr))⟩
    | true => exact ⟨_,_,_,.number (.more sp kind same (a.plain hl) (b.plain hr))⟩

/-- Recover both write orders without a supplied trace, height,
grouping decision or choice of flattened traversal. -/
theorem side_of_arithmetic (ok : arithmetic ρ d e) : ∃ w f n, Side ρ d e w f n := by
  induction d generalizing ρ e with
  | zero => contradiction
  | succ d ih =>
    rw [arithmetic.eq_def] at ok
    dsimp only at ok
    split at ok
    · exact ⟨_,_,_,.number (.lit _ _)⟩
    · exact ⟨_,_,_,.number (.negative _ _ _)⟩
    · rename_i x p sp
      exact ⟨_,_,_,.number (.use ⟨x,p,sp⟩ (show x.text ∈ ρ .num from of_decide_eq_true ok))⟩
    · obtain ⟨_,_,_,inner⟩ := ih ok
      exact ⟨_,_,_,.group _ _ inner⟩
    · rename_i x path pat a stmt e body sp
      obtain ⟨both,tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨plain,init⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨_,_,_,left⟩ := ih init
      obtain ⟨_,_,_,right⟩ := ih tail
      exact ⟨_,_,_,.bind ⟨x,path,pat,a,stmt⟩ body sp plain left right⟩
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      exact combine _ (.inl rfl) (ih a) (ih b)
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      exact combine _ (.inr rfl) (ih a) (ih b)
    · contradiction

theorem lt_of_arithmetic (sp : Span) (lhs : arithmetic ρ 15 l) (rhs : arithmetic ρ 15 r) :
    ∃ w n, Formula ρ (.mk (.binary .lt l r) sp) w w n := by
  obtain ⟨_,_,_,a⟩ := side_of_arithmetic lhs
  obtain ⟨_,_,_,b⟩ := side_of_arithmetic rhs
  cases has : grouped l || grouped r with
  | true => exact ⟨_,_,.wrapped sp (.inl rfl) has a b⟩
  | false =>
    obtain ⟨hl,hr⟩ := Bool.or_eq_false_iff.mp has
    exact ⟨_,_,.test (.compare sp (.inl rfl) (a.plain hl) (b.plain hr))⟩

/-- A prefix can start in any mixed context. Test each initializer
before extending the scope, even if the same spelling is already live. -/
def numbers : Context → List Sequential.Binding → Option Context
  | ρ, [] => some ρ
  | ρ, b :: bs => if arithmetic ρ 16 b.value then numbers (push ρ b.binder.text .num) bs else none

theorem Chain.prepend {bs : List Sequential.Binding} {ss w}
    (ok : numbers ρ bs = some σ) (rest : Chain (fun _ => True) σ ss e w) :
    ∃ u, Chain (fun _ => True) ρ (bs.map Sequential.Binding.stmt ++ ss) e u := by
  induction bs generalizing ρ with
  | nil =>
    cases Option.some.inj ok
    exact ⟨_,rest⟩
  | cons b bs ih =>
    rw [numbers] at ok
    split at ok
    · rename_i a
      obtain ⟨_,_,_,tree⟩ := side_of_arithmetic a
      obtain ⟨_,next⟩ := ih ok
      exact ⟨_,.step b (Value.numeric.mpr ⟨_,tree⟩) trivial next⟩
    · contradiction

/-- The same arithmetic syntax works before a binder and on either
side of the final comparison. Only the prefix updates the context. -/
def testAfter (ρ : Context) (bs : List Sequential.Binding) (x : String) (l r : SExpr) : Bool :=
  match numbers ρ bs with
  | none => false
  | some σ => decide (x ∈ σ .flag) && arithmetic σ 15 l && arithmetic σ 15 r

theorem Chain.of_testAfter {bs : List Sequential.Binding} (x : LocalRef) (cmp root : Span)
    (ok : testAfter ρ bs x.use.text l r) :
    ∃ w, Chain (fun _ => True) ρ (bs.map Sequential.Binding.stmt)
      (.mk (.binary .and x.name (.mk (.binary .lt l r) cmp)) root) w := by
  unfold testAfter at ok
  split at ok
  · contradiction
  · rename_i σ run
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    obtain ⟨⟨flag,left⟩,right⟩ := ok
    obtain ⟨_,_,test⟩ := lt_of_arithmetic cmp left right
    have tail := Formula.conj root (.path x flag) test
    simpa only [List.append_nil] using Chain.prepend run (.done (.flag tail) trivial)

end Pipeline.Surface.Tr.Fragment.Fusion
