import Pipeline.Surface.Tr.Whole.Records.BodySites
import Pipeline.Surface.Tr.Families.Boolean

/-! F0019, #440. The expression body returns its intrinsic type. The
surrounding exprInnerAt records it and exprAt applies expectedV. Keep
checker depth, before/after states and translation fuel independent. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat} {sp : Span}
  {before after : St} {want : Option Check.Ty} {v : V} {e : SExpr}

/-- Recover the head of a successful checker bind without assuming its
writes survive the suffix. This also works for instance checks. -/
private theorem headRun {α β : Type} {x : Check.M α} {f : α → Check.M β} {y : β}
    (run : (x >>= f).run before = .ok (y,after)) :
    ∃ a mid, x.run before = .ok (a,mid) ∧ (f a).run mid = .ok (y,after) := by
  rw [StateT.run_bind] at run
  cases h : x.run before with
  | error err => rw [h] at run; contradiction
  | ok pair =>
    obtain ⟨a,mid⟩ := pair
    rw [h] at run
    exact ⟨a,mid,rfl,run⟩

/-- The two wrappers decrease depth separately. Preserve both boundaries
so a future lookup law can distinguish narrowing from an inserted meet. -/
theorem expectedRun
    (run : (Check.exprAt (d+2) e want).run before = .ok (v,after)) :
    ∃ raw mid innerValue recorded,
      (Check.exprBodyAt d e want).run before = .ok (raw,mid) ∧
      (Check.exprInnerAt (d+1) e want).run before = .ok (innerValue,recorded) ∧
      (Check.expectedV e innerValue want).run recorded = .ok (v,after) := by
  rw [Check.exprAt] at run
  obtain ⟨raw,recorded,inner,meet⟩ := headRun run
  have innerRun := inner
  rw [Check.exprInnerAt] at innerRun
  obtain ⟨w,mid,body,_⟩ := headRun innerRun
  exact ⟨w,mid,raw,recorded,body,inner,meet⟩

theorem boolValue (b : Bool) (plain : cx.wantAtRec cx.unit sp = none) :
    tr (k+1) Φ Γ cx (.mk (.bool b) sp) = .ok ⟨.bool,Tm.boolLit b⟩ := by
  rw [tr,plain] <;> rfl

theorem intValue (n : Int) (plain : cx.wantAtRec cx.unit sp = none)
    (ordinary : bvAt cx sp = none) :
    tr (k+1) Φ Γ cx (.mk (.int n) sp) = .ok ⟨.int,Tm.intLit n⟩ := by
  rw [tr,plain]
  simp only [ordinary] <;> rfl

theorem narrowedValue (n : Int) {s w} (plain : cx.wantAtRec cx.unit sp = none)
    (bits : bvAt cx sp = some (s,w)) :
    tr (k+1) Φ Γ cx (.mk (.int n) sp) = .ok (bvLitAt s w n) := by
  rw [tr,plain]
  simp only [bits] <;> rfl

theorem suffixedValue {raw : String} {n : Int} {s w}
    (plain : cx.wantAtRec cx.unit sp = none)
    (bits : bvAt cx sp = some (s,w)) (digits : bvLitValue raw = some n) :
    tr (k+1) Φ Γ cx (.mk (.bitVec raw) sp) = .ok (bvLitAt s w n) := by
  rw [tr,plain]
  simp only [bits,digits] <;> rfl

private theorem variableRead {x : Var} {τ : Ty} (bound : Γ x = some τ) :
    Tm.var (Φ := Φ) (Γ := Γ) x = .ok ⟨τ,⟨.var x,.var bound⟩⟩ := by
  unfold Tm.var
  split
  · rename_i t ht
    rw [bound] at ht
    cases ht
    rfl
  · rename_i ht
    rw [bound] at ht
    contradiction

theorem receiver {x : Var} {τ : Ty} (plain : cx.wantAtRec cx.unit sp = none)
    (self : cx.self = some x) (bound : Γ x = some τ) :
    tr (k+1) Φ Γ cx (.mk .selfValue sp) = .ok ⟨τ,⟨.var x,.var bound⟩⟩ := by
  rw [tr,plain]
  simp only [self]
  exact variableRead bound

/-- Resolution uses the path span, not the enclosing expression span. -/
theorem localRead {p : _root_.Surface.Path} {name : String} {x : Var} {τ : Ty}
    (plain : cx.wantAtRec cx.unit sp = none)
    (resolved : cx.resAtRec cx.unit p.span = some (.local_ name))
    (visible : cx.locals.lookup name = some x) (bound : Γ x = some τ) :
    tr (k+2) Φ Γ cx (.mk (.path p) sp) = .ok ⟨τ,⟨.var x,.var bound⟩⟩ := by
  rw [tr,plain]
  change trPath (k+1) Φ Γ cx p.span sp = _
  rw [trPath]
  simp only [Cx.res,resolved,Bind.bind,Except.bind,Pure.pure,Except.pure,visible]
  exact variableRead bound

theorem negation {t : Tm Φ Γ .bool} (plain : cx.wantAtRec cx.unit sp = none)
    (child : trAt k Φ Γ cx .bool e = .ok t) :
    tr (k+1) Φ Γ cx (.mk (.unary .not e) sp) = .ok ⟨.bool,Tm.not t⟩ := by
  rw [tr,plain]
  simp only [child] <;> rfl

theorem intAt {t : Tm Φ Γ .int} (child : tr k Φ Γ cx e = .ok ⟨.int,t⟩) :
    trAt (k+1) Φ Γ cx .int e = .ok t := by
  simp only [trAt.eq_def, child] <;> rfl

theorem interval {lo hi : SExpr} {a b : Tm Φ Γ .int} (inclusive : Bool)
    (plain : cx.wantAtRec cx.unit sp = none)
    (left : trAt k Φ Γ cx .int lo = .ok a) (right : trAt k Φ Γ cx .int hi = .ok b) :
    tr (k+1) Φ Γ cx (.mk (.range lo hi inclusive) sp) =
      .ok ⟨.set .int, if inclusive then Tm.rangeSet a b else rangeExcl a b⟩ := by
  rw [tr,plain]
  simp only [left,right] <;> rfl

/-- Recover both checked endpoints and their sequencing. Neither endpoint
is inferred from the other's type. -/
theorem intervalRun {lo hi : SExpr} {inclusive : Bool}
    (run : (Check.exprBodyAt (d+1) (.mk (.range lo hi inclusive) sp) want).run before =
      .ok (v,after)) :
    v.ty = .set .int ∧ ∃ a mid b,
      (Check.exprAt d lo (some .int)).run before = .ok (a,mid) ∧
      (Check.exprAt d hi (some .int)).run mid = .ok (b,after) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨a,mid,left,rest⟩ := headRun run
  obtain ⟨b,last,right,doneEq⟩ := headRun rest
  change Except.ok (ε := Check.Diag) (({ ty := .set .int } : V),last) = .ok (v,after) at doneEq
  cases doneEq
  exact ⟨rfl,a,mid,b,left,right⟩

/-- Induct on the checker depth at a successful body. The caller can choose
a motive generalizing over the target context, remaining budget and result.
Use expectedRun to cross the two wrapper checks at child sites. -/
theorem bodyInduction {st : St} {rs : BodyLimits.RequestRoots st}
    (selected : BodyLimits.roots st = .ok rs)
    (run : (Check.exprBodyAt d e want).run before = .ok (v,after))
    (P : St → SExpr → Option Check.Ty → V → St → Prop)
    (step : ∀ n b k s w r z,
      (Check.exprBodyAt (n+1) (.mk k s) w).run b = .ok (r,z) →
      BodyLimits.SpanInjective st →
      (∀ i, i ≤ n → ∀ b' e' w' v' z',
        (Check.exprBodyAt i e' w').run b' = .ok (v',z') → P b' e' w' v' z') →
      P b (.mk k s) w r z) :
    P before e want v after := by
  induction d using Nat.strongRecOn generalizing before e want v after with
  | ind n ih =>
    cases n with
    | zero => rw [Check.exprBodyAt] at run; contradiction
    | succ n =>
      cases e with
      | mk kind s =>
        apply step n before kind s want v after run
          (BodyLimits.roots_spanInjective selected)
        intro i smaller b x w a z checked
        exact ih i (Nat.lt_succ_of_le smaller) checked

/-- A checked Boolean needs no premise about type or resolution tables. -/
theorem checkedBool {b : Bool}
    (run : (Check.exprBodyAt (d+1) (.mk (.bool b) sp) want).run before = .ok (v,after))
    (plain : cx.wantAtRec cx.unit sp = none) :
    before = after ∧ v.ty = .bool ∧
    tr (k+1) Φ Γ cx (.mk (.bool b) sp) = .ok ⟨.bool,Tm.boolLit b⟩ := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  change Except.ok (ε := Check.Diag) (({ ty := .bool } : V),before) = .ok (v,after) at run
  cases run
  exact ⟨rfl,rfl,boolValue b plain⟩

/-- The unsuffixed, context-free integer is the checker leaf before any
sibling pairing. An eventual Nat write has the same layout. -/
theorem checkedInt {i : Int}
    (run : (Check.exprBodyAt (d+1) (.mk (.int i) sp) none).run before = .ok (v,after))
    (plain : cx.wantAtRec cx.unit sp = none) (ordinary : bvAt cx sp = none) :
    before = after ∧ v.ty = .int ∧ v.lit = some i ∧
    tr (k+1) Φ Γ cx (.mk (.int i) sp) = .ok ⟨.int,Tm.intLit i⟩ := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  change Except.ok (ε := Check.Diag) (({ ty := .int, lit := some i } : V),before) =
    .ok (v,after) at run
  cases run
  exact ⟨rfl,rfl,rfl,intValue i plain ordinary⟩

/- Local checkpoint only. Live will come from the mutual inversion of
selected, reached sites within limits. It must relate the lexical scope,
recording history, active keys and remaining budget. Arbitrary Live does
not imply the open goals. No soundness claim is exported by the example. -/
variable {st : St} {rs : BodyLimits.RequestRoots st}
  (Live : St → SExpr → Option Check.Ty → V → St → Nat → FnTyEnv → TyEnv → Cx → Prop)

set_option maxHeartbeats 1000000 in
example (selected : BodyLimits.roots st = .ok rs)
    (run : (Check.exprBodyAt d e want).run before = .ok (v,after)) :
    ∀ n Φ Γ c, Live before e want v after n Φ Γ c → c.st = st →
      ∃ τ, Front.lay st Front.layDepth v.ty = some τ ∧
        ∃ t, tr (n+1) Φ Γ c e = .ok ⟨τ,t⟩ := by
  refine bodyInduction selected run (fun b x w r z => ∀ n Φ Γ c,
    Live b x w r z n Φ Γ c → c.st = st →
    ∃ τ, Front.lay st Front.layDepth r.ty = some τ ∧
      ∃ t, tr (n+1) Φ Γ c x = .ok ⟨τ,t⟩) ?_
  intro depth b kind s w r z checked spans ih n Φ Γ c live finalState
  by_cases plain : c.wantAtRec c.unit s = none
  case neg =>
    sorry -- effective coercion write, met re-entry, nested conversion and NatDepth
  cases kind with
  | bool value =>
    obtain ⟨_,ty,h⟩ := checkedBool (Φ := Φ) (Γ := Γ) (k := n) checked plain
    exact ⟨.bool,by rw [ty] <;> rfl,_,h⟩
  | int i =>
    cases w with
    | none =>
      have ordinary : bvAt c s = none := by
        sorry -- effective literal type survives later writes, including Nat narrowing
      obtain ⟨_,ty,_,h⟩ := checkedInt (Φ := Φ) (Γ := Γ) (k := n) checked plain ordinary
      exact ⟨.int,by rw [ty] <;> rfl,_,h⟩
    | some t =>
      have shape : (Front.lay st Front.layDepth r.ty = some .int ∧ bvAt c s = none) ∨
          ∃ sign width, Front.lay st Front.layDepth r.ty = some (.bv sign width) ∧
            bvAt c s = some (sign,width) := by
        sorry -- bvWant and effective specialized or ordinary type after expectedV
      rcases shape with ⟨layout,ordinary⟩ | ⟨sign,width,layout,bits⟩
      · exact ⟨_,layout,_,intValue i plain ordinary⟩
      · exact ⟨_,layout,_,narrowedValue i plain bits⟩
  | bitVec raw =>
    have bits : ∃ sign width i, Front.lay st Front.layDepth r.ty = some (.bv sign width) ∧
        bvAt c s = some (sign,width) ∧ bvLitValue raw = some i := by
      sorry -- suffix and effective type agree, excluding BitWidth and BitDigits
    obtain ⟨sign,width,i,layout,recorded,digits⟩ := bits
    exact ⟨_,layout,_,suffixedValue plain recorded digits⟩
  | selfValue =>
    have self : ∃ τ x, Front.lay st Front.layDepth r.ty = some τ ∧
        c.self = some x ∧ Γ x = some τ := by
      sorry -- receiver layout and binding survive fresh scope extensions
    obtain ⟨τ,x,layout,name,bound⟩ := self
    exact ⟨_,layout,_,receiver plain name bound⟩
  | path p =>
    cases resolution : c.resAtRec c.unit p.span with
    | none => sorry -- reached path resolution write survives ordinary and instance fallback
    | some res =>
      cases res with
      | local_ name =>
        cases lookup : c.locals.lookup name with
        | some x =>
          have binding : ∃ τ m, Front.lay st Front.layDepth r.ty = some τ ∧
              n = m+1 ∧ Γ x = some τ := by
            sorry -- effective lexical binding agrees with checker scope and path budget
          obtain ⟨τ,m,layout,rfl,bound⟩ := binding
          exact ⟨_,layout,_,localRead plain resolution lookup bound⟩
        | none => sorry -- receiver fallback only after lexical miss for self
      | const key => sorry -- constant value unit, bound owner and substitution-indexed const cache
      | atom => sorry -- scoped model atom identity and declared layout
      | ctor => sorry -- nullary constructor owner and substitution-indexed alias cache
      | fn => sorry -- resolution stability excludes a standalone function
  | genericPath => sorry -- selected instance and specialized constructor resolution
  | field => sorry -- stored slot or derived key agrees with the checked owner
  | component => sorry -- checked projection index and tuple layout
  | index => sorry -- map key or sequence offset, compatible layouts
  | unary op x =>
    cases op with
    | not => sorry -- effective operand layout distinguishes BitNot from Boolean negation
    | neg => sorry -- contextual negative literal or signed operand layout
  | binary op l h =>
    cases op with
    | implies => sorry -- sequential Boolean checks and child expected-type budgets
    | or => sorry -- flattened Boolean chain, including unrecorded intermediates
    | and => sorry -- flattened Boolean chain, including unrecorded intermediates
    | eq => sorry -- paired layout after range type equality under substitution
    | ne => sorry -- paired layout after range type equality under substitution
    | lt => sorry -- paired integer or fixed-width comparison
    | le => sorry -- effective left layout selects subset or numeric comparison
    | gt => sorry -- reversed integer or fixed-width comparison
    | ge => sorry -- reversed non-strict comparison
    | in_ => sorry -- probe type, literal set or range bound owner
    | union => sorry -- typed chain, sibling join or bitwise union
    | intersect => sorry -- typed chain, set probe or bitwise intersection
    | xor => sorry -- matching bit-vector layouts
    | shl => sorry -- matching bit-vector layouts
    | shr => sorry -- matching bit-vector layouts
    | add => sorry -- flattened arithmetic accumulator and effective width
    | sub => sorry -- typed chain, difference or checked subtraction
    | concat => sorry -- sequence sibling join through the typed chain
    | mul => sorry -- flattened arithmetic accumulator and effective width
    | div => sorry -- flattened arithmetic accumulator and effective width
    | rem => sorry -- flattened arithmetic accumulator and effective width
  | range lo hi inclusive =>
    obtain ⟨ty,a,mid,b',left,right⟩ := intervalRun checked
    have endpoint : ∀ u x y q,
        (Check.exprAt depth x (some .int)).run u = .ok (y,q) →
        ((u = b ∧ x = lo ∧ q = mid) ∨ (u = mid ∧ x = hi ∧ q = z)) →
        ∃ t, trAt n Φ Γ c .int x = .ok t := by
      intro u x y q child position
      have site : ∃ j m raw out, j ≤ depth ∧ n = m+2 ∧
          (Check.exprBodyAt j x (some .int)).run u = .ok (raw,out) ∧
          Front.lay st Front.layDepth raw.ty = some .int ∧
          Live u x (some .int) raw out m Φ Γ c := by
        sorry -- expectedRun, child budgets and Int layout under range type equality
      obtain ⟨j,m,raw,out,smaller,fuel,body,layout,reached⟩ := site
      obtain ⟨τ,eq,t,h⟩ := ih j smaller u x _ raw out body m Φ Γ c reached finalState
      rw [layout] at eq
      cases eq
      rw [fuel]
      exact ⟨_,intAt h⟩
    obtain ⟨x,hx⟩ := endpoint b lo a mid left (.inl ⟨rfl,rfl,rfl⟩)
    obtain ⟨y,hy⟩ := endpoint mid hi b' z right (.inr ⟨rfl,rfl,rfl⟩)
    exact ⟨.set .int,by rw [ty] <;> rfl,_,interval inclusive plain hx hy⟩
  | call =>
    sorry -- active stack uses resolved keys, actuals and instantiated declaration agree
  | method =>
    sorry -- receiver dispatch, builtin signatures and substitution-indexed method lookup
  | tuple => sorry -- ordered component induction
  | set => sorry -- sibling join and EmptyLiteralType
  | map => sorry -- key and value induction
  | seq => sorry -- sibling join and EmptyLiteralType
  | setOf => sorry -- set binder induction
  | mapOf => sorry -- map binder induction
  | seqOf => sorry -- sequence binder induction
  | quant => sorry -- quantified block induction and bound owner identity
  | struct => sorry -- row induction, including shorthand and spread
  | if_ => sorry -- branch induction and sibling join
  | block => sorry -- scoped statement induction
  | match_ => sorry -- ordered arm and pattern induction
  | floatLit _ | charLit _ | strLit _ =>
    sorry -- ordinary checker preserves staticOnly = false
  | hole | guardedMatch | try_ | within | random | closure | lambda =>
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [_root_.Surface.Expr.k] at checked
    contradiction
  | any bs _ =>
    cases bs <;> rw [Check.exprBodyAt.eq_def] at checked <;>
      simp only [_root_.Surface.Expr.k] at checked <;> contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
