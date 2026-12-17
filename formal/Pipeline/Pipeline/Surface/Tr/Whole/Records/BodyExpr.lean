import Pipeline.Surface.Tr.Whole.Records.BodyLimits
import Pipeline.Surface.Tr.Families.Boolean
import Pipeline.Surface.Tr.Model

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
    (P : Nat → St → SExpr → Option Check.Ty → V → St → Prop)
    (step : ∀ n b k s w r z,
      (Check.exprBodyAt (n+1) (.mk k s) w).run b = .ok (r,z) →
      BodyLimits.SpanInjective st →
      (∀ i, i ≤ n → ∀ b' e' w' v' z',
        (Check.exprBodyAt i e' w').run b' = .ok (v',z') → P i b' e' w' v' z') →
      P (n+1) b (.mk k s) w r z) :
    P d before e want v after := by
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

/-- Scope is independent of the expression being checked. In particular a
method receiver remains available even if a lexical binding shadows its name. -/
structure Scope (b : St) (Γ : TyEnv) (c : Cx) : Prop where
  selfBound : b.body.hasSelf = true → ∃ x τ, c.self = some x ∧
    Front.lay c.st Front.layDepth b.body.selfTy = some τ ∧ Γ x = some τ
  visible : ∀ name t opaqueInfo,
    (b.body.scopes.findSome? fun sc => sc.lookup name) = some (t,opaqueInfo) →
    ∃ x τ, (c.locals.lookup name = some x ∨
      (c.locals.lookup name = none ∧ name = "self" ∧ c.self = some x)) ∧
      Front.lay c.st Front.layDepth t = some τ ∧ Γ x = some τ

/-- Invert the actual checker guard before using the scope invariant. -/
theorem selfRun
    (run : (Check.exprBodyAt (d+1) (.mk .selfValue sp) want).run before = .ok (v,after)) :
    before.body.hasSelf = true ∧ v.ty = before.body.selfTy := by
  rw [Check.exprBodyAt.eq_def] at run
  cases h : before.body.hasSelf <;>
    simp only [_root_.Surface.Expr.k,StateT.run_bind,StateT.run_get,pure_bind,h] at run
  · contradiction
  · change Except.ok (ε := Check.Diag) (({ ty := before.body.selfTy } : V),before) =
      .ok (v,after) at run
    cases run
    exact ⟨rfl,rfl⟩

variable {st : St} {rs : BodyLimits.RequestRoots st}

/-- Scope extension preserves variables available to the continuation. -/
def Extends (Γ Δ : TyEnv) : Prop :=
  ∀ x τ, Γ x = some τ → Δ x = some τ

/-- The projection needed from RequestFrame and checker inversion. Tests
retain their occurrence index and BooleanAt evidence. The checker enters
the block's fresh scope before its first statement or its tail. -/
structure Entry (rs : BodyLimits.RequestRoots st) (c : Cx) (r : BodyLimits.Root)
    (step : Bool) (b : St) : Prop where
  requested : if step then
      (r = rs.initial ∧ st.callables.get? r.key = some (.action [] rs.state) ∧
        c = Cx.forCall st r.unit r.key r.fn.name.text) ∨
      (r = rs.next ∧ st.callables.get? r.key = some (.action [rs.state] rs.state) ∧
        c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn)
    else (∃ i : Nat, ∃ p, rs.tests[i]? = some p ∧ r = p.val) ∧
      c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn
  installed : st.fnDefs.get? r.key = some (r.fn,r.unit)
  checkedBlock : ∃ start finish : St,
    start.cur = r.unit ∧ start.within = some r.key ∧
    start.body.hasSelf = r.fn.selfParam.isSome ∧
    Check.enter.run start = .ok ((),b) ∧
    (if step then (Check.stepBlock r.fn.body rs.state).run start = .ok ((),finish)
     else ∃ result, (Check.block r.fn.body (some .bool)).run start = .ok (result,finish) ∧
       result.ty = .bool)

/-- Concrete source paths used by this checkpoint. Indices are the depth of
exprAt and the fuel of tr (including their outer wrappers). A path starts
in a requested block. Additional statement and callee edges belong to
the mutual derivation, not to an arbitrary predicate supplied by a caller. -/
inductive ValuePath (rs : BodyLimits.RequestRoots st) (c : Cx) :
    Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | predicate {r b x s} (entry : Entry rs c r false b)
      (body : r.fn.body = .mk [] x s) :
      ValuePath rs c (checkDepth-1) b x (some .bool) 998
  | returned {r b u s} {x : SExpr} (entry : Entry rs c r true b)
      (body : r.fn.body = .mk [] x s)
      (valueForm : match x.k with
        | .any .. | .block .. | .if_ .. | .match_ .. | .random .. => False
        | _ => True)
      (ordinary : (Check.actionCallAt (checkDepth-2) x).run b = .ok (none,u)) :
      ValuePath rs c (checkDepth-2) u x (some rs.state) 998
  | guard {r b x s rest tail t} (entry : Entry rs c r true b)
      (body : r.fn.body = .mk (.require x s :: rest) tail t) :
      ValuePath rs c (checkDepth-2) b x (some .bool) 998
  | firstLet {r b x p s rest tail t} (entry : Entry rs c r false b)
      (body : r.fn.body = .mk (.let_ p none x s :: rest) tail t) :
      ValuePath rs c (checkDepth-1) b x none 997
  | endpoint {i b w n lo hi incl s u x}
      (parent : ValuePath rs c (i+3) b (.mk (.range lo hi incl) s) w (n+2))
      (plain : c.wantAtRec c.unit s = none)
      (child : (x = lo ∧ u = b) ∨
        (x = hi ∧ ∃ a, (Check.exprAt i lo (some .int)).run b = .ok (a,u))) :
      ValuePath rs c i u x (some .int) n

/-- Temporary expression projection of Reached and At (#440). Keep both
sides of the recording boundary. The continuation expectedV may change
the intrinsic type. Its result fixes the layout requested of tr. -/
structure ExprReached (rs : BodyLimits.RequestRoots st) (d : Nat) (b : St) (x : SExpr)
    (w : Option Check.Ty) (raw : V) (mid : St) (result : V) (out : St)
    (fuel : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty) : Prop where
  checked : ∃ g m, Check.checkModel g m true = .ok st
  scan : BodyLimits.scan st = .ok ()
  path : ValuePath rs c (d+2) b x w fuel
  functions : Φ = FnTyEnv.empty
  under : ∀ Δ, Extends Γ Δ → Scope b Δ c
  finalState : c.st = st
  unit : b.cur = c.unit
  owner : b.within = some c.key
  recording : b.record = true
  ordinary : b.staticOnly = false
  site : BodyLimits.site c x.sp = .ok ()
  body : (Check.exprBodyAt d x w).run b = .ok (raw,mid)
  accepts : ∀ t, w = some t → Check.compatible raw.ty t = true
  continuation : ∃ recorded,
    (Check.exprInnerAt (d+1) x w).run b = .ok (raw,recorded) ∧
    (Check.expectedV x raw w).run recorded = .ok (result,out) ∧
    (Check.exprAt (d+2) x w).run b = .ok (result,out)
  resultType : result.ty = (match w with | none => raw | some t => Check.coerce raw t).ty
  layout : Front.lay st Front.layDepth result.ty = some τ

variable {result : V} {out : St} {τ : Ty}

/-- The review counterexample cannot lose self even under a fresh extension. -/
theorem ExprReached.selfPresent {Δ : TyEnv}
    (h : ExprReached rs (d+1) before (.mk .selfValue sp) want v after result out k Φ Γ cx τ)
    (ext : Extends Γ Δ) :
    ∃ x τ, cx.self = some x ∧ Front.lay st Front.layDepth v.ty = some τ ∧ Δ x = some τ := by
  obtain ⟨present,ty⟩ := selfRun h.body
  obtain ⟨x,τ,name,layout,bound⟩ := (h.under Δ ext).selfBound present
  rw [h.finalState] at layout
  exact ⟨x,τ,name,by rw [ty]; exact layout,bound⟩

example (h : ExprReached rs (d+1) before (.mk .selfValue sp) want v after result out k Φ Γ cx τ) :
    cx.self ≠ none := by
  obtain ⟨_,_,name,_,_⟩ := h.selfPresent (Δ := Γ) (fun _ _ bound => bound)
  rw [name]
  exact nofun

/-- A Bool body cannot feed an Int continuation, even if the intrinsic
body check ignored the expected type. -/
example (h : ExprReached rs d before e (some .int) v after result out k Φ Γ cx τ) :
    v.ty ≠ .bool := by
  intro ty
  have ok := h.accepts .int rfl
  rw [ty] at ok
  change false = true at ok
  contradiction

set_option maxHeartbeats 1000000 in
example (selected : BodyLimits.roots st = .ok rs)
    (visit : ExprReached rs d before e want v after result out (k+1) Φ Γ cx τ) :
    ∃ t, tr (k+1) Φ Γ cx e = .ok ⟨τ,t⟩ := by
  refine bodyInduction selected visit.body (fun i b x w r z => ∀ y q n f g c t,
    ExprReached rs i b x w r z y q (n+1) f g c t →
    ∃ a, tr (n+1) f g c x = .ok ⟨t,a⟩) ?_ result out k Φ Γ cx τ visit
  intro depth b kind s w r z checked spans ih value last n Φ Γ c target reached
  by_cases direct : c.wantAtRec c.unit s = none ∧
      Front.lay st Front.layDepth r.ty = some target
  case neg =>
    sorry -- effective coercion write or absence, met re-entry, conversion and NatDepth
  obtain ⟨plain,rawLayout⟩ := direct
  suffices ∃ σ, Front.lay st Front.layDepth r.ty = some σ ∧
      ∃ t, tr (n+1) Φ Γ c (.mk kind s) = .ok ⟨σ,t⟩ by
    obtain ⟨σ,layout,translated⟩ := this
    rw [rawLayout] at layout
    cases layout
    exact translated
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
    obtain ⟨x,τ,name,layout,bound⟩ :=
      reached.selfPresent (Δ := Γ) (fun _ _ bound => bound)
    exact ⟨τ,layout,_,receiver plain name bound⟩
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
          ExprReached rs j u x (some .int) raw out y q (m+1) Φ Γ c .int := by
        sorry -- expectedRun, child budgets and Int layout under range type equality
      obtain ⟨j,m,raw,mid,smaller,fuel,childSite⟩ := site
      obtain ⟨t,h⟩ := ih j smaller u x _ raw mid childSite.body y q m Φ Γ c .int childSite
      rw [fuel]
      exact ⟨_,intAt h⟩
    obtain ⟨x,hx⟩ := endpoint b lo a mid left (.inl ⟨rfl,rfl,rfl⟩)
    obtain ⟨y,hy⟩ := endpoint mid hi b' z right (.inr ⟨rfl,rfl,rfl⟩)
    exact ⟨.set .int,by rw [ty] <;> rfl,_,interval inclusive plain hx hy⟩
  | call =>
    sorry -- #440 callable identity, resolved active keys for State::init vs free init and callee signature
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
