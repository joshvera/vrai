import Pipeline.Surface.Tr.Whole.Records.BodyExprRegistry
import Pipeline.Surface.Tr.Whole.Records.BodyExprCoercion
import Pipeline.Surface.Tr.Whole.Records.BodyExprEnclosed
import Pipeline.Surface.Tr.Whole.Records.BodyExprVisitContext
import Pipeline.Surface.Tr.Whole.Records.BodyExprVisitTables
import Pipeline.Surface.Tr.Whole.Records.BodyExprPattern
import Pipeline.Surface.Tr.Whole.Records.BodyExprScan
import Pipeline.Surface.Tr.Whole.Records.BodyExprNat
import Pipeline.Surface.Tr.Whole.Records.BodyExprMatch
import Pipeline.Surface.Tr.Whole.Records.BodyExprDigits
import Pipeline.Surface.Tr.Whole.Records.BodyExprPaths
import Pipeline.Surface.Tr.Whole.Records.BodyExprScope
import Pipeline.Surface.Tr.Whole.Records.BodyExprSequence
import Pipeline.Surface.Tr.Families.Boolean
import Pipeline.Surface.Tr.Whole.Records.BodyRecords

/-! F0019, #440. The expression body returns its intrinsic type. The
surrounding exprInnerAt records it and exprAt applies expectedV. Keep
checker depth, before/after states and translation fuel independent. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyEntry (Extends scopeExtend)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat} {sp : Span}
  {before after : St} {want : Option Check.Ty} {v : V} {e : SExpr}

/-- The two wrappers decrease depth separately. Preserve both boundaries
so a future lookup law can distinguish narrowing from an inserted meet. -/
theorem expectedRun
    (run : (Check.exprAt (d+2) e want).run before = .ok (v,after)) :
    ∃ raw mid recorded,
      (Check.exprBodyAt d e want).run before = .ok (raw,mid) ∧
      (Check.exprInnerAt (d+1) e want).run before = .ok (raw,recorded) ∧
      (Check.expectedV e raw want).run recorded = .ok (v,after) := by
  rw [Check.exprAt] at run
  obtain ⟨raw,recorded,inner,meet⟩ := BodyHistory.bindRun run
  obtain ⟨mid,body⟩ := innerRun inner
  exact ⟨raw,mid,recorded,body,inner,meet⟩

theorem boolValue (b : Bool) (plain : cx.wantAtRec cx.unit sp = none) :
    tr (k+1) Φ Γ cx (.mk (.bool b) sp) = .ok ⟨.bool,Tm.boolLit b⟩ := by
  rw [tr,plain] <;> rfl

theorem intValue (n : Int) (plain : cx.wantAtRec cx.unit sp = none)
    (ordinary : bvAt cx sp = none) :
    tr (k+1) Φ Γ cx (.mk (.int n) sp) = .ok ⟨.int,Tm.intLit n⟩ := by
  rw [tr,plain]
  simp only [ordinary] <;> rfl

theorem narrowedValue (n : Int) {s w} (plain : cx.wantAtRec cx.unit sp = none)
    (bits : bvAt cx sp = some (s,w))
    (fits : inI64b n = true ∧ inBvBounds s w n = true) :
    tr (k+1) Φ Γ cx (.mk (.int n) sp) = .ok ⟨.bv s w,Tm.bvLit s w n⟩ := by
  rw [tr,plain]
  simp [bits,bvLitAt,checkedBvLit,fits.1,fits.2,Bind.bind,Except.bind,pure,Except.pure]

theorem suffixedValue {raw : String} {n : Int} {s w}
    (plain : cx.wantAtRec cx.unit sp = none)
    (bits : bvAt cx sp = some (s,w)) (digits : bvLitValue s w raw = .ok n) :
    tr (k+1) Φ Γ cx (.mk (.bitVec raw) sp) = .ok ⟨.bv s w,Tm.bvLit s w n⟩ := by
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

variable {result : V} {out : St} {τ : Ty}

theorem Frame.selfPresent {Δ : TyEnv} (h : Frame st before Γ cx)
    (body : (Check.exprBodyAt (d+1) (.mk .selfValue sp) want).run before = .ok (v,after))
    (ext : Extends Γ Δ) :
    ∃ x τ, cx.self = some x ∧ Front.lay st Front.layDepth v.ty = some τ ∧ Δ x = some τ := by
  obtain ⟨present,ty⟩ := selfRun body
  obtain ⟨x,τ,name,layout,bound⟩ := (scopeExtend h.scope ext).receiver present
  rw [h.finalState] at layout
  exact ⟨x,τ,name,by rw [ty]; exact layout,bound⟩

/-- The review counterexample cannot lose self even under a fresh extension. -/
theorem ExprReached.selfPresent {Δ : TyEnv}
    (h : ExprReached rs (d+1) before (.mk .selfValue sp) want v after result out k Φ Γ cx τ)
    (ext : Extends Γ Δ) :
    ∃ x τ, cx.self = some x ∧ Front.lay st Front.layDepth v.ty = some τ ∧ Δ x = some τ :=
  h.toFrame.selfPresent h.body ext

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

/-- The translation of a skipped and/or prefix only consults the
final coercion tables. Direct branches passed the dispatch check. -/
def FlatBoolean (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop :=
  ∀ {i b op l r sp w n z},
    VisitPath rs c false (i+4) b (.mk (.binary op l r) sp) w n →
    (op = .and ∨ op = .or) → Spine op i (i+4) b (.mk (.binary op l r) sp) z →
    c.wantAtRec c.unit sp = none

/-- Direct bitvector arguments must fit both the Int operand and the
destination after its sign is applied. -/
def FitsLiteral : Ty → SExpr → Prop
  | .bv s w, .mk (.int i) _ => inI64b i = true ∧ inBvBounds s w i = true
  | .bv s w, .mk (.unary .neg (.mk (.int i) _)) _ => inI64b i = true ∧ inBvBounds s w (-i) = true
  | _, _ => True

private theorem bindOk {α β : Type} {x : E α} {f : α → E β} {y}
    (h : (x >>= f) = .ok y) : ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x with
  | error _ => contradiction
  | ok a => exact ⟨a,rfl,h⟩

private theorem meetType {a v : STm Φ Γ} {src dst}
    (h : natMeet cx src dst a = .ok v) : a.ty = v.ty := by
  unfold natMeet at h
  obtain ⟨_,_,h⟩ := bindOk h
  obtain ⟨z,_,h⟩ := bindOk h
  cases z with
  | none => cases h; rfl
  | some =>
    obtain ⟨_,_,h⟩ := bindOk h
    cases h; rfl

private theorem fromLit {sg w i neg} {v : STm Φ Γ}
    (h : bvLitAt sg w i neg = .ok v) :
    v.ty = .bv sg w ∧ inI64b i = true ∧ inBvBounds sg w (if neg then -i else i) = true := by
  cases p : inI64b i <;> cases q : inBvBounds sg w (if neg then -i else i) <;>
    simp only [bvLitAt,checkedBvLit,p,q,Bool.false_eq_true,↓reduceIte] at h <;> try contradiction
  cases h
  exact ⟨rfl,rfl,rfl⟩

/-- A coercion either produces Int or keeps the value layout. Peel it
before extracting the bounds on a successfully translated literal. -/
private theorem literalFits {v : STm Φ Γ}
    (lit : BVLiteral v.ty e) (run : tr n Φ Γ cx e = .ok v) :
    FitsLiteral v.ty e := by
  obtain ⟨τ,a⟩ := v
  change BVLiteral τ e at lit
  change FitsLiteral τ e
  induction n generalizing cx a with
  | zero => rw [tr] at run; contradiction
  | succ n ih =>
    cases lit <;> rw [tr] at run <;> simp only at run
    all_goals
      split at run
      try split at run
      all_goals
        first
        | (split at run <;> try contradiction
           obtain ⟨⟨ty,v⟩,h,rest⟩ := bindOk run
           split at rest
           · obtain ⟨_,_,rest⟩ := bindOk rest
             obtain ⟨_,_,rest⟩ := bindOk rest
             cases rest
           · have eq := meetType rest
             simp only at eq
             subst ty
             exact ih v h)
        | (split at run
           · obtain ⟨eq,valid⟩ := fromLit run
             cases eq
             exact valid
           · cases run)

theorem BVLiteral.argument {n} (lit : BVLiteral τ e) (fits : FitsLiteral τ e) :
    ∃ a, trAt (n+1) Φ Γ cx τ e = .ok a := by
  cases lit <;> obtain ⟨p,q⟩ := fits <;>
    simp [trAt.eq_def,bvLitAt,checkedBvLit,p,q,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]

/-- A parent may translate its child as a value or at a known layout.
In particular, trAt translates the elements of a nonempty bit-vector
set itself, without first translating the set as a value. -/
def Ready (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (e : SExpr) (τ : Ty) : Prop :=
  (∃ a, tr n Φ Γ c e = .ok ⟨τ,a⟩) ∧ ∃ a, trAt (n+1) Φ Γ c τ e = .ok a

theorem readyOfValue {n} (other : ¬ ∃ es, e.k = .set es)
    (value : ∃ a, tr n Φ Γ cx e = .ok ⟨τ,a⟩) : Ready n Φ Γ cx e τ := by
  refine ⟨value,?_⟩
  obtain ⟨a,run⟩ := value
  by_cases lit : BVLiteral τ e
  · exact lit.argument (literalFits (v := ⟨τ,a⟩) lit run)
  simp only [trAt.eq_def]
  split
  · exact False.elim (lit .pos)
  · exact False.elim (lit .neg)
  · exact False.elim (other ⟨_,rfl⟩)
  · simp [run,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]

theorem bvArgument {sign width} {a : Tm Φ Γ (.bv sign width)}
    (run : tr n Φ Γ cx e = .ok ⟨.bv sign width,a⟩) :
    ∃ b, trAt (n+1) Φ Γ cx (.bv sign width) e = .ok b := by
  by_cases lit : BVLiteral (.bv sign width) e
  · exact lit.argument (literalFits (v := ⟨_,a⟩) lit run)
  simp only [trAt.eq_def]
  split
  · exact False.elim (lit .pos)
  · exact False.elim (lit .neg)
  · contradiction
  · simp [run,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]

/-- The induction also visits the RHS of a left-first pair. This is
the same selected occurrence evidence with its actual finishing rule. -/
structure BodyUse (rs : BodyLimits.RequestRoots st) (d : Nat) (b : St) (x : SExpr)
    (w : Option Check.Ty) (raw : V) (mid : St) (result : V) (out : St)
    (fuel : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty) : Prop
    extends Frame st b Γ c where
  finish : Finish rs c fuel d b x w raw mid result out
  selected : BodyLimits.roots st = .ok rs
  scan : BodyLimits.scan st = .ok ()
  path : ValuePath rs c (d+2) b x w fuel
  functions : Φ = FnTyEnv.empty
  site : BodyLimits.site c x.sp = .ok ()
  layout : Front.lay st Front.layDepth result.ty = some τ

theorem ExprReached.useBody
    (h : ExprReached rs d before e want v after result out k Φ Γ cx τ) :
    BodyUse rs d before e want v after result out k Φ Γ cx τ :=
  ⟨h.toFrame,.full h.toTrace,h.selected,h.scan,h.path,h.functions,h.site,h.layout⟩

/-- Immediate trAt arguments bypass the recursive value visit. Retain
the same parent and checker position as the corresponding VisitPath edge,
including the probe that fixes the element width of a literal set. -/
structure DirectLiteralBounds (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop where
  slot : ∀ {i b e w n v z τ}, SlotPath rs c i b e w n →
    (Check.exprAt i e w).run b = .ok (v,z) → Front.lay st Front.layDepth v.ty = some τ →
    BVLiteral τ e → FitsLiteral τ e
  index : ∀ {i b x key sp w n base a t k κ arg z},
    ValuePath rs c (i+3) b (.mk (.index x key) sp) w (n+1) →
    c.wantAtRec c.unit sp = none → (Check.exprAt i x none).run b = .ok (base,a) →
    Domain t base.ty k → Front.lay st Front.layDepth k = some κ →
    (Check.exprAt i key (some k)).run a = .ok (arg,z) →
    BVLiteral κ key → FitsLiteral κ key
  arm : ∀ {i b w n x arms s y a v z t σ original e u m hint c' j k r out τ},
      ValuePath rs c (i+3) b (.mk (.match_ x arms) s) w (n+1) →
      c.wantAtRec c.unit s = none →
      (Check.exprAt i x none).run b = .ok (y,a) →
      ArmSchedule i arms y.ty s a w v z →
      c.checkTy x.sp = .ok t → Front.lay c.st Front.layDepth t = some σ →
      RowAt i arms y.ty v.ty a w original e u m hint →
      ArmContext c t σ arms original e (k+1) c' →
      BodyLimits.AtTypeScan j c (k+1) e →
      (Check.exprAt i e hint).run m = .ok (r,out) →
      Front.lay st Front.layDepth r.ty = some τ →
      BVLiteral τ e → FitsLiteral τ e
  seqValue : ∀ {i b w k x filter s a u y m σ},
      ValuePath rs c (i+3) b (.mk (.seqOf x [] filter) s) w (k+3) →
      c.wantAtRec c.unit s = none → Check.enter.run b = .ok ((),a) →
      FilterRun i a filter u →
      (Check.exprAt i x (seqWant w)).run u = .ok (y,m) →
      Front.lay st Front.layDepth y.ty = some σ →
      BVLiteral σ x → FitsLiteral σ x
  member : ∀ {i b l x xs p sp w n v a y z sign width},
    ValuePath rs c (i+4) b (.mk (.binary .in_ l (.mk (.set (x::xs)) p)) sp) w n →
    c.wantAtRec c.unit sp = none →
    (Check.exprInnerAt i l (some .int)).run b = .ok (v,a) →
    (Check.exprAt i (.mk (.set (x::xs)) p) (some (.set v.ty))).run a = .ok (y,z) →
    Front.lay st Front.layDepth v.ty = some (.bv sign width) →
    (∀ e ∈ x::xs, Check.untypedLiteral e = true) →
    ∀ e ∈ x::xs, FitsLiteral (.bv sign width) e

/-- The recursive call is indexed by the smaller intrinsic body check.
Its caller supplies the actual continuation, never a translated child. -/
structure Descent (rs : BodyLimits.RequestRoots st) (depth : Nat) (Φ : FnTyEnv)
    (Γ : TyEnv) (c : Cx) : Prop where
  selected : BodyLimits.roots st = .ok rs
  scan : BodyLimits.scan st = .ok ()
  functions : Φ = FnTyEnv.empty
  budget : PathBudget rs c
  bounds : DirectLiteralBounds rs c
  recur : ∀ i, i ≤ depth → ∀ b x w v m y z n τ,
    BodyUse rs i b x w v m y z (n+1) Φ Γ c τ →
    Ready (n+1) Φ Γ c x τ

variable {i n : Nat}

theorem Descent.ready (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (path : ValuePath rs cx i before e want n) (frame : Frame st before Γ cx)
    (run : (Check.exprAt i e want).run before = .ok (result,out))
    (layout : ∀ j raw mid, Trace j before e want raw mid result out →
      Front.lay st Front.layDepth result.ty = some τ) :
    Ready n Φ Γ cx e τ := by
  obtain ⟨j,raw,mid,rfl,trace⟩ := traceExpr run
  obtain ⟨site,pos,_⟩ := go.budget path
  cases n with
  | zero => contradiction
  | succ m =>
    exact go.recur j (by omega) _ _ _ _ _ _ _ m τ
      ⟨frame,.full trace,go.selected,go.scan,path,go.functions,site,layout _ _ _ trace⟩

theorem Descent.child (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (path : ValuePath rs cx i before e want n) (frame : Frame st before Γ cx)
    (run : (Check.exprAt i e want).run before = .ok (result,out))
    (layout : ∀ j raw mid, Trace j before e want raw mid result out →
      Front.lay st Front.layDepth result.ty = some τ) :
    ∃ a, tr n Φ Γ cx e = .ok ⟨τ,a⟩ :=
  (go.ready le path frame run layout).1

/-- A block with no statements preserves the entire value of the tail.
Keep both scope transitions, including the writes made inside the block. -/
theorem emptyBlockRun {tail : SExpr} {p}
    (run : (Check.exprBodyAt (d+1) (.mk (.block (.mk [] tail p)) sp) want).run before =
      .ok (v,after)) :
    ∃ i a m, d = i+1 ∧ Check.enter.run before = .ok ((),a) ∧
      (Check.exprAt i tail want).run a = .ok (v,m) ∧ Check.leave.run m = .ok ((),after) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  cases d with
  | zero => rw [Check.blockAt.eq_def] at run; contradiction
  | succ i =>
    rw [BodyStmt.blockRun] at run
    obtain ⟨a,m,enter,scope,leave⟩ := BodyHistory.scopeRun run
    obtain ⟨_,_,values,last⟩ := BodyHistory.bindRun scope
    cases last
    simp only [BodyStmt.values,List.forIn_nil,pure_bind] at values
    exact ⟨i,a,m,rfl,enter,values,leave⟩

theorem Descent.emptyBlock {tail : SExpr} {p}
    (go : Descent rs d Φ Γ cx) (plain : cx.wantAtRec cx.unit sp = none)
    (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.block (.mk [] tail p)) sp) want (k+1))
    (run : (Check.exprBodyAt (d+1) (.mk (.block (.mk [] tail p)) sp) want).run before =
      .ok (v,after))
    (lay : Front.lay st Front.layDepth v.ty = some τ) :
    ∃ t, tr (k+1) Φ Γ cx (.mk (.block (.mk [] tail p)) sp) = .ok ⟨τ,t⟩ := by
  obtain ⟨i,a,m,rfl,enter,child,_⟩ := emptyBlockRun run
  have visit := VisitPath.blockChild path plain enter .tailValue
  have pos := (go.budget visit).2.1
  cases k with
  | zero => contradiction
  | succ n =>
    obtain ⟨t,ok⟩ := go.child (τ := τ) (by omega) visit (frame.entered enter) child
      (fun _ _ _ _ => lay)
    exact ⟨t,BodyStmt.valueBlock p sp plain (BodyStmt.valueNil (k := n) ok)⟩

theorem boolAt {a : Tm Φ Γ .bool} (h : tr n Φ Γ cx e = .ok ⟨.bool,a⟩) :
    trAt (n+1) Φ Γ cx .bool e = .ok a := by
  simp only [trAt.eq_def,h] <;> rfl

theorem logicTerm {op : BinaryOp} {l r : SExpr} {a b : Tm Φ Γ .bool} (opKind : Logical op)
    (plain : cx.wantAtRec cx.unit sp = none)
    (left : trAt k Φ Γ cx .bool l = .ok a) (right : trAt k Φ Γ cx .bool r = .ok b) :
    ∃ t, tr (k+2) Φ Γ cx (.mk (.binary op l r) sp) = .ok ⟨.bool,t⟩ := by
  rcases opKind with rfl | rfl | rfl
  · refine ⟨Tm.and a b,?_⟩
    rw [tr,plain,trBinary]
    cases (bvAt cx l.sp <|> bvAt cx r.sp) with
    | none => simp only [left,right] <;> rfl
    | some bits => cases bits; simp only [left,right] <;> rfl
  · exact ⟨_,Families.Boolean.disjunction plain left right⟩
  · exact ⟨_,Families.Boolean.implication plain left right⟩

/-- Rebuild flattened Boolean syntax by induction on the checker spine.
Only leaves go through the depth IH. Each right sibling starts after the
complete left run, including any intermediate recording effects. -/
theorem Descent.logic {op j actual} (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (logical : Logical op) (history : FlatBoolean rs cx)
    (tree : Spine op i j before e after)
    (path : VisitPath rs cx actual j before e want n) (frame : Frame st before Γ cx)
    (direct : j ≠ i → actual = true ∨ op = .implies → cx.wantAtRec cx.unit e.sp = none)
    (atLeaf : j = i → want = some .bool ∧ actual = true) :
    Frame st after Γ cx ∧ ∃ a, tr n Φ Γ cx e = .ok ⟨.bool,a⟩ := by
  induction tree generalizing want n actual with
  | leaf _ run =>
    obtain ⟨rfl,rfl⟩ := atLeaf rfl
    exact ⟨frame.transport (exprPreserves run),
      go.child le path frame run (fun _ _ _ trace => trace.boolLayout)⟩
  | @branch j b l a r v z s ordinary left right ih =>
    have plain : cx.wantAtRec cx.unit s = none := by
      by_cases root : actual = true ∨ op = .implies
      · exact direct (by omega) root
      have skipped : actual = false := Bool.eq_false_iff.mpr (fun h => root (.inl h))
      subst actual
      have flat : op = .and ∨ op = .or := by
        rcases logical with h | h | h
        · exact .inl h
        · exact .inr h
        · exact False.elim (root (.inr h))
      have tree := Spine.branch ordinary left right (sp := s)
      exact history path flat tree
    have lp := VisitPath.logicLeft path logical plain ordinary left
    have rp := VisitPath.logicRight path logical plain ordinary left
    obtain ⟨mid,_,lt⟩ := ih lp frame (by
      intro ne root
      exact False.elim (ne (root.elim eq_of_beq ordinary))) (fun eq => ⟨rfl,beq_iff_eq.mpr eq⟩)
    obtain ⟨_,rt⟩ := go.child le rp mid right (τ := .bool) (fun _ _ _ trace => trace.boolLayout)
    refine ⟨mid.transport (exprPreserves right),?_⟩
    have pos := (go.budget lp).2.1
    have term := logicTerm logical plain (boolAt lt) (boolAt rt)
    rwa [show n-3+1+2 = n by omega] at term

theorem Descent.intervalTerm {lo hi : SExpr} {inclusive : Bool}
    (go : Descent rs d Φ Γ cx) (plain : cx.wantAtRec cx.unit sp = none)
    (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.range lo hi inclusive) sp) want (n+1))
    (run : (Check.exprBodyAt (d+1) (.mk (.range lo hi inclusive) sp) want).run before =
      .ok (v,after)) :
    v.ty = .set .int ∧
      ∃ a, tr (n+1) Φ Γ cx (.mk (.range lo hi inclusive) sp) = .ok ⟨.set .int,a⟩ := by
  obtain ⟨ty,_,mid,_,left,right⟩ := intervalRun run
  have lp := VisitPath.endpoint (u := before) (x := lo) path plain (.inl ⟨rfl,rfl⟩)
  have rp := VisitPath.endpoint (u := mid) (x := hi) path plain (.inr ⟨rfl,_,left⟩)
  obtain ⟨_,lt⟩ := go.child (τ := .int) (Nat.le_refl _) lp frame left (fun _ _ _ trace => trace.intLayout)
  have next := frame.transport (exprPreserves left)
  obtain ⟨_,rt⟩ := go.child (τ := .int) (Nat.le_refl _) rp next right (fun _ _ _ trace => trace.intLayout)
  have pos := (go.budget lp).2.1
  have l := intAt lt
  have r := intAt rt
  rw [show n+1-2+1 = n by omega] at l r
  exact ⟨ty,_,interval inclusive plain l r⟩

/-- The open recording law compares the actual slot at the end of the
inner check with the final lookup at this occurrence. -/
def TypeHistory (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop :=
  ∀ {i b e w n raw u}, ValuePath rs c (i+2) b e w n →
    (Check.exprInnerAt (i+1) e w).run b = .ok (raw,u) → TypeAt c e.sp u

/-- The slot is written before expectedV. Follow the successful inner
check to its own endpoint, including a sibling checked without expectedV. -/
theorem VisitPath.innerRecording (path : ValuePath rs cx (i+2) before e want n)
    (selected : BodyLimits.roots st = .ok rs)
    (inner : (Check.exprInnerAt (i+1) e want).run before = .ok (v,after)) :
    (after.record = true ∧ after.cur = cx.unit) ∧ after.within = some cx.key :=
  ⟨((path.facts selected).advance (((BodyHistory.Pass.step _).exprInnerAt _ _).progress inner)).recording,
    (innerPreserves inner).2.2.1.trans path.owner⟩

section
open BodyStmt.TypeWrite (Survives)
variable {b a : St} {x : SExpr} {w : Option Check.Ty} {c : Cx}

/-- A path from the inner post-state to a committed statement.
This records only local checker effects, with no final lookup premise. -/
def InnerSite (rs : BodyLimits.RequestRoots st) (c : Cx) (x : SExpr) (a : St) : Prop :=
  ∃ i start parent hint, CallerBoundary rs c i start parent hint ∧
    Nested i start parent hint x a

theorem InnerSite.bitProbe {r}
    (outer : Enclosed rs c (d+5) b (.mk (.binary .in_ x r) sp) w)
    (literal : Check.literalSet r = true)
    (inner : (Check.exprInnerAt (d+1) x (some .int)).run b = .ok (v,a))
    (bits : Check.isBv v.ty = true) : InnerSite rs c x a := by
  obtain ⟨_,_,_,_,root,lift⟩ := outer.lift
  exact ⟨_,_,_,_,root,lift (.bitProbe literal inner bits)⟩

theorem InnerSite.sibling {op l start y}
    (outer : Enclosed rs c (d+8) start (.mk (.binary op l x) sp) w)
    (kind : UsesPair op l w) (order : LeftFirst start l x)
    (lhs : (Check.exprAt (d+2) l none).run start = .ok (y,b))
    (inner : (Check.exprInnerAt (d+1) x (some (Check.siblingTy y.ty))).run b = .ok (v,a)) :
    InnerSite rs c x a := by
  obtain ⟨_,_,_,_,root,lift⟩ := outer.lift
  exact ⟨_,_,_,_,root,lift (.sibling kind order lhs inner)⟩

theorem InnerSite.typedSibling {i op l start y}
    (outer : Enclosed rs c (i+5) start (.mk (.binary op l x) sp) w)
    (kind : TypedOp op) (prev : TypedOp.Sibling op w start l x i (d+2) y b)
    (inner : (Check.exprInnerAt (d+1) x (some (Check.siblingTy y.ty))).run b = .ok (v,a)) :
    InnerSite rs c x a := by
  obtain ⟨_,_,_,_,root,lift⟩ := outer.lift
  exact ⟨_,_,_,_,root,lift (.typedSibling kind prev inner)⟩

theorem InnerSite.retained (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs c (d+2) b x w n)
    (inner : (Check.exprInnerAt (d+1) x w).run b = .ok (v,a))
    (site : InnerSite rs c x a) : RetainedSlot c a x.sp := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  obtain ⟨_,_,_,_,root,nested⟩ := site
  obtain ⟨state,_,q,_,saved⟩ := root.committed h selected nested
  obtain ⟨⟨_,unit⟩,owner⟩ := path.innerRecording selected inner
  exact saved.inner state unit.symm (Option.some.inj (owner.symm.trans saved.owner)) inner

theorem SuffixSlot.exit (selected : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.scan st = .ok ())
    (path : ValuePath rs c (d+2) b x w n)
    (inner : (Check.exprInnerAt (d+1) x w).run b = .ok (v,a))
    (covered : SuffixSlot rs c (d+2) b x w) : ExitSlot c a x v w := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  obtain ⟨y,z,run,_,_,_,_,_,_,_,site,slot⟩ := covered
  obtain ⟨_,_,_,_,req,pick,atBlock,occ,ctx⟩ := site.slot h selected slot
  have keep : Survives c z x.sp := by
    change Survives (BodyStmt.caller c) z x.sp
    rw [ctx]
    exact (BodyHistory.committedExpressionSlot h selected scan req pick atBlock occ).2
  rw [Check.exprAt,StateT.run_bind,inner,BodyHistory.okBind] at run
  exact .inr ⟨y,z,run,fun mode => (keep.1 mode).2,keep.2⟩

/-- The committed child slot and the actual visit agree on unit and
owner. Align their post-state with the intrinsic write via exprAt. -/
theorem Enclosed.exit (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs c (d+2) b x w n)
    (inner : (Check.exprInnerAt (d+1) x w).run b = .ok (v,a))
    (site : Enclosed rs c (d+2) b x w) : ExitSlot c a x v w := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  obtain ⟨⟨y,z,run⟩,_,_,_,_,root,lift⟩ := site
  obtain ⟨state,_,q,_,saved⟩ := root.committed h selected (lift (.here run))
  obtain ⟨_,unit,owner,_⟩ := exprPreserves run
  have key : c.key = q.key := Option.some.inj ((owner.trans path.owner).symm.trans saved.owner)
  have keep := (saved.full run).survives state (unit.trans (path.facts selected).caller).symm key
  rw [Check.exprAt,StateT.run_bind,inner,BodyHistory.okBind] at run
  exact .inr ⟨y,z,run,fun mode => (keep.1 mode).2,keep.2⟩

/-- A completed parent or a checker branch that stops immediately
after the inner write. In either case descendants can be carried to
the same committed statement, even when translation skips their node. -/
def VisitSite (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat)
    (b : St) (x : SExpr) (w : Option Check.Ty) : Prop :=
  Enclosed rs c d b x w ∨
    ∀ {e u}, InnerNested (d-1) b x w e u → InnerSite rs c e u

/-- Push a descendant through either exit of an actual visit. -/
theorem VisitSite.lift {e post}
    (site : VisitSite rs c d b x w)
    (keep : ∀ full : Bool, During b x
      (if full then Check.exprAt d x w else Check.exprInnerAt (d-1) x w) e post) :
    InnerSite rs c e post := by
  rcases site with full | lift
  · obtain ⟨_,_,_,_,root,up⟩ := full.lift
    exact ⟨_,_,_,_,root,up (keep true)⟩
  · exact lift (keep false)

theorem VisitSite.bitProbe {r}
    (outer : VisitSite rs c (d+5) b (.mk (.binary .in_ x r) sp) w)
    (literal : Check.literalSet r = true)
    (inner : (Check.exprInnerAt (d+1) x (some .int)).run b = .ok (v,a))
    (bits : Check.isBv v.ty = true) :
    VisitSite rs c (d+2) b x (some .int) :=
  .inr fun slot => outer.lift fun full => During.bitProbe full literal inner bits slot

theorem VisitSite.sibling {op l start y}
    (outer : VisitSite rs c (d+8) start (.mk (.binary op l x) sp) w)
    (kind : UsesPair op l w) (order : LeftFirst start l x)
    (lhs : (Check.exprAt (d+2) l none).run start = .ok (y,b))
    (inner : (Check.exprInnerAt (d+1) x (some (Check.siblingTy y.ty))).run b = .ok (v,a)) :
    VisitSite rs c (d+2) b x (some (Check.siblingTy y.ty)) :=
  .inr fun slot => outer.lift fun full => During.sibling full kind order lhs inner slot

theorem VisitSite.typedSibling {i op l start y}
    (outer : VisitSite rs c (i+5) start (.mk (.binary op l x) sp) w)
    (kind : TypedOp op) (prev : TypedOp.Sibling op w start l x i (d+2) y b)
    (inner : (Check.exprInnerAt (d+1) x (some (Check.siblingTy y.ty))).run b = .ok (v,a)) :
    VisitSite rs c (d+2) b x (some (Check.siblingTy y.ty)) :=
  .inr fun slot => outer.lift fun full => During.typedSibling full kind prev inner slot

theorem InnerSite.scope {child : Cx} (site : InnerSite rs c x a)
    (same : BodyStmt.caller child = BodyStmt.caller c) : InnerSite rs child x a := by
  obtain ⟨_,_,_,_,root,slot⟩ := site
  exact ⟨_,_,_,_,root.scope same,slot⟩

theorem VisitSite.scope {child : Cx} (site : VisitSite rs c d b x w)
    (same : BodyStmt.caller child = BodyStmt.caller c) : VisitSite rs child d b x w := by
  rcases site with full | lift
  · exact .inl (full.scope same)
  · exact .inr fun slot => (lift slot).scope same

theorem VisitSite.exit (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs c (d+2) b x w n)
    (inner : (Check.exprInnerAt (d+1) x w).run b = .ok (v,a))
    (site : VisitSite rs c (d+2) b x w) : ExitSlot c a x v w := by
  rcases site with full | lift
  · exact full.exit selected path inner
  · exact .inl ((lift (.here inner)).retained selected path inner)

theorem ActionSlot.exit (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs c (d+2) b x w n)
    (inner : (Check.exprInnerAt (d+1) x w).run b = .ok (v,a))
    (site : ActionSlot rs c (d+2) b x w) : ExitSlot c a x v w :=
  (Boundary.action site).enclosed.exit selected path inner

/-- Use a committed slot for every covered suffix, action or enclosed
check. The residual visits are strictly below the outer check and
lack a full chain of enclosing checks. -/
theorem TypeHistory.ofSlots (selected : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.scan st = .ok ())
    (other : ∀ {i b e w n raw u}, ValuePath rs c (i+2) b e w n →
      (Check.exprInnerAt (i+1) e w).run b = .ok (raw,u) →
      i+2+3 < checkDepth → ¬ Enclosed rs c (i+2) b e w →
      ¬ InnerSite rs c e u → ExitSlot c u e raw w) : TypeHistory rs c := by
  intro i b e w n raw u path inner
  have exit : ExitSlot c u e raw w := by
    rcases path.depth.2 rfl with covered | action | nested
    · exact covered.exit selected scan path inner
    · exact action.exit selected path inner
    · by_cases site : Enclosed rs c (i+2) b e w
      · exact site.exit selected path inner
      · by_cases direct : InnerSite rs c e u
        · exact .inl (direct.retained selected path inner)
        · exact other path inner nested site direct
  exact exit.typeAt (path.innerRecording selected inner) (innerSlot inner)

/-- Structural coverage of the actual value visits. The continuation
works for any descendant. It makes no assertion about the final tables. -/
def VisitSites (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop :=
  ∀ {i b e w n}, ValuePath rs c (i+2) b e w n → VisitSite rs c (i+2) b e w

theorem VisitSites.ofNested
    (other : ∀ {i b e w n}, ValuePath rs c (i+2) b e w n →
      i+2+3 < checkDepth → ¬ Enclosed rs c (i+2) b e w →
      ∀ {x u}, InnerNested (i+1) b e w x u → InnerSite rs c x u) :
    VisitSites rs c := by
  intro i b e w n path
  rcases path.location.2 rfl with ⟨root,_⟩ | nested
  · exact .inl root.enclosed
  by_cases full : Enclosed rs c (i+2) b e w
  · exact .inl full
  · exact .inr (other path nested full)

theorem VisitSites.history (sites : VisitSites rs c)
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ()) :
    TypeHistory rs c := by
  apply TypeHistory.ofSlots selected scan
  intro i b e w n raw u path inner _ _ _
  exact (sites path).exit selected path inner

section
open BodyHistory.Slots

/-- A lift through a committed boundary cannot be vacuous. Otherwise
the same occurrence could be lifted with any post-state, contradicting
the recording flag at the saved address. -/
theorem VisitSite.input {target post}
    (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs c d b x w n) (site : VisitSite rs c d b x w)
    (slot : Nested d b x w target post) :
    State (focus (Mode.ofState b) target.sp) b ∧
      ∃ i, Room target.sp (BodyLimits.Occurrence.visit i (.expr x)) 1 := by
  apply Classical.byContradiction
  intro missing
  have any (u : St) : InnerSite rs c target u := by
    apply site.lift
    intro full
    refine ⟨slot.probe,slot.cost,?_⟩
    intro i m _ _ h active room _
    have mode : Mode.ofState b = m := h.mode
    subst m
    exact False.elim (missing ⟨h,i,room⟩)
  obtain ⟨_,_,_,_,root,lift⟩ := any { b with record := false }
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  obtain ⟨_,_,_,_,saved⟩ := root.committed h selected lift
  exact Bool.false_ne_true saved.active

/-- A skipped prefix has no type in the active recording mode.
Direct declarations also rule out an ordinary fallback type. -/
structure PrefixVacancy (c : Cx) (b : St) (sp : Span) : Prop where
  uncoerced : c.tyAtRec c.unit sp = none → c.wantAtRec c.unit sp = none
  early : BodyStmt.TypeWrite.slot b c.key sp = none
  keyed : c.st.monoTy.get? (c.key,c.unit,sp.lo,sp.hi) = none
  overlap : b.inMono = true → c.st.tyAt.get? (c.unit,sp.lo,sp.hi) ≠ none →
    Registry.FormulaOverlap c.st c.key c.unit sp
  plain : b.inMono = false →
    c.st.tyAt.get? (c.unit,sp.lo,sp.hi) = none

private theorem VisitSite.prefixVacancy {op l r}
    (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs c (d+4) b (.mk (.binary op l r) sp) w n)
    (site : VisitSite rs c (d+4) b (.mk (.binary op l r) sp) w)
    (slot : ∀ full : Bool, During b (.mk (.binary op l r) sp)
      (if full then Check.exprAt (d+4) (.mk (.binary op l r) sp) w
       else Check.exprInnerAt (d+3) (.mk (.binary op l r) sp) w) x b) :
    PrefixVacancy c b x.sp := by
  have fresh := (site.input selected path (slot true)).1.stored
  obtain ⟨_,_,_,_,root,lift⟩ := site.lift slot
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  obtain ⟨state,_,q,_,saved⟩ := root.committed h selected lift
  have coverage : CoercionsTyped c.st := by rw [state]; exact Coercion.checked checked
  have key := Option.some.inj (path.owner.symm.trans saved.owner)
  have unit := (path.facts selected).caller
  simp only [Address.stored,focus,Mode.owner,Mode.ofState,path.owner] at fresh
  cases mode : (b.inMono || b.synthetic) with
  | true =>
    simp only [mode,↓reduceIte] at fresh
    refine ⟨coverage.absent,?_,?_,?_,?_⟩
    · simp only [BodyStmt.TypeWrite.slot,mode,↓reduceIte]; exact fresh.1
    · rw [state,← unit,key,(saved.mono mode).2,← key]
      exact fresh.1
    · rw [state,← unit,key]
      intro queued present
      exact Registry.formulaOnly selected (saved.overlap queued present)
    · intro direct
      rw [state,← unit]
      exact saved.fallback direct mode
  | false =>
    simp only [mode,Bool.false_eq_true,↓reduceIte] at fresh
    refine ⟨coverage.absent,?_,?_,?_,?_⟩
    · simpa only [BodyStmt.TypeWrite.slot,mode,Bool.false_eq_true,↓reduceIte] using fresh
    · rw [state,← unit,key]; exact (saved.plain mode).1
    · intro queued; simp [queued] at mode
    · intro _
      rw [state,← unit,(saved.plain mode).2]
      exact fresh

theorem VisitSite.arithmetic {op l r}
    (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs c (d+4) b (.mk (.binary op l r) sp) w n)
    (site : VisitSite rs c (d+4) b (.mk (.binary op l r) sp) w)
    (kind : Arithmetic op) (pos : ArithPrefix op x l) :
    PrefixVacancy c b x.sp :=
  site.prefixVacancy selected path fun full => During.arithmetic full kind pos

theorem VisitSite.boolean {op l r}
    (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs c (d+4) b (.mk (.binary op l r) sp) w n)
    (site : VisitSite rs c (d+4) b (.mk (.binary op l r) sp) w)
    (flat : op = .and ∨ op = .or) (pos : ArithPrefix op x l) :
    PrefixVacancy c b x.sp :=
  site.prefixVacancy selected path fun full => During.boolean full flat pos

theorem VisitSites.arithmetic {op l r} (sites : VisitSites rs c)
    (selected : BodyLimits.roots st = .ok rs)
    (path : VisitPath rs c false d b (.mk (.binary op l r) sp) w n)
    (kind : Arithmetic op) : PrefixVacancy c b sp := by
  obtain ⟨_,_,_,_,_,_,parent,pos⟩ := path.arithmeticParent rfl kind
    (ArithPrefix.here (by cases op <;> rfl))
  exact (sites parent).arithmetic selected parent kind pos

theorem VisitSites.typed {op l r} (sites : VisitSites rs c)
    (selected : BodyLimits.roots st = .ok rs)
    (path : VisitPath rs c false d b (.mk (.binary op l r) sp) w n)
    (kind : TypedOp op) : PrefixVacancy c b sp := by
  obtain ⟨j,_,_,_,_,parent,pos⟩ := path.typedParent rfl kind
    (ArithPrefix.here (by cases op <;> rfl))
  exact VisitSite.prefixVacancy (d := j+1) selected parent (sites parent)
    fun full => During.typed full kind pos

theorem VisitSites.boolean {op l r} (sites : VisitSites rs c)
    (selected : BodyLimits.roots st = .ok rs)
    (path : VisitPath rs c false d b (.mk (.binary op l r) sp) w n)
    (flat : op = .and ∨ op = .or) : PrefixVacancy c b sp := by
  obtain ⟨_,_,_,_,_,_,parent,pos⟩ := path.booleanParent rfl flat
    (ArithPrefix.here (by cases op <;> rfl))
  exact (sites parent).boolean selected parent flat pos

end

end

theorem TypeHistory.unhinted (history : TypeHistory rs cx)
    (selected : BodyLimits.roots st = .ok rs) (budget : PathBudget rs cx)
    (path : ValuePath rs cx i before e none n)
    (run : (Check.exprAt i e none).run before = .ok (v,after))
    (keep : Check.narrowsToNat v.ty .nat ≠ true) : cx.tyAtRec cx.unit e.sp = some v.ty := by
  obtain ⟨_,_,_,rfl,trace⟩ := traceExpr run
  obtain ⟨_,inner,_⟩ := trace.continuation
  rw [trace.resultEq] at keep ⊢
  exact (history path inner).exactType (path.innerRecording selected inner)
    (budget path).1 (innerSlot inner) keep

theorem Descent.notTerm {x : SExpr}
    (go : Descent rs d Φ Γ cx) (plain : cx.wantAtRec cx.unit sp = none)
    (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.unary .not x) sp) want (n+1))
    (run : (Check.exprBodyAt (d+1) (.mk (.unary .not x) sp) want).run before = .ok (v,after))
    (history : TypeHistory rs cx) :
    v.ty = .bool ∧ ∃ a, tr (n+1) Φ Γ cx (.mk (.unary .not x) sp) = .ok ⟨.bool,a⟩ := by
  have p := VisitPath.negated path plain
  obtain ⟨a,u,child,bits | ⟨arg,ty⟩⟩ := notRun run
  · have excluded : (BodyLimits.typed cx x.sp).any Check.isBv = false :=
      (go.budget path).2.2.2
    have read := history.unhinted go.selected go.budget p child (by
      intro can
      cases t : a.ty <;> rw [t] at bits can <;> contradiction)
    simp only [BodyLimits.typed,read,Option.any_some,bits] at excluded
    contradiction
  obtain ⟨_,t⟩ := go.child (τ := .bool) (Nat.le_refl _) p frame child (by rw [arg]; intros; rfl)
  have pos := (go.budget p).2.1
  have term := boolAt t
  rw [show n+1-2+1 = n by omega] at term
  exact ⟨ty,_,negation plain term⟩

theorem Descent.binaryLogic {op : BinaryOp} {l r : SExpr}
    (go : Descent rs d Φ Γ cx) (logical : Logical op) (history : FlatBoolean rs cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.binary op l r) sp) want n)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) sp) want).run before =
        .ok (v,after)) :
    v.ty = .bool ∧ ∃ a, tr n Φ Γ cx (.mk (.binary op l r) sp) = .ok ⟨.bool,a⟩ := by
  obtain ⟨i,rfl,ty,tree⟩ := logicRun logical run
  exact ⟨ty,(go.logic (by omega) logical history tree path frame (fun _ _ => plain) (by intro; omega)).2⟩

theorem lexicalRead {p : _root_.Surface.Path} {name : String} {t : Check.Ty} {info}
    (frame : Frame st before Γ cx) (plain : cx.wantAtRec cx.unit sp = none)
    (resolved : cx.resAtRec cx.unit p.span = some (.local_ name))
    (visible : (before.body.scopes.findSome? fun sc => sc.lookup name) = some (t,info)) :
    ∃ τ, Front.lay st Front.layDepth t = some τ ∧
      ∃ a, tr (k+2) Φ Γ cx (.mk (.path p) sp) = .ok ⟨τ,a⟩ := by
  obtain ⟨x,τ,read,layout,bound⟩ := frame.scope.visible _ _ _ visible
  rw [frame.finalState] at layout
  rcases read with hit | ⟨miss,rfl,self⟩
  · exact ⟨τ,layout,_,localRead plain resolved hit bound⟩
  · refine ⟨τ,layout,⟨.var x,.var bound⟩,?_⟩
    rw [tr,plain]
    change trPath (k+1) Φ Γ cx p.span sp = _
    rw [trPath]
    simp only [Cx.res,resolved,Bind.bind,Except.bind,Pure.pure,Except.pure,miss,
      Cx.receiverFor,beq_self_eq_true,↓reduceIte,self]
    exact variableRead bound

/-- Only the recording history between the checked path and the final
lookup is open. The identity of a terminal write follows from noteRes. -/
def PathRecording (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop :=
  ∀ {p kind sp d b w n raw z}, PathForm p kind →
    ValuePath rs c (d+2) b (.mk kind sp) w n →
    (Check.exprBodyAt d (.mk kind sp) w).run b = .ok (raw,z) →
    ResolutionAt c p.span z

/-- Only the nominal type actually read by the checker needs a stable
row. Built-in options have no row to preserve. -/
def RetainsType (z st : St) (t : Check.Ty) : Prop :=
  ∀ i, t = .def_ i → i < z.types.size → st.types[i]? = z.types[i]?

/-- Only nominal owners absent from both registries can need a
separate row argument, for example a fresh generic specialization. -/
def UnlistedRows (z st : St) (t : Check.Ty) : Prop :=
  ∀ i, t = .def_ i → ¬ ListedOwner st i → i < z.types.size → st.types[i]? = z.types[i]?

theorem GlobalCtors.retains {z : St} {t} (ready : GlobalCtors z st)
    (rest : UnlistedRows z st t) : RetainsType z st t := by
  intro id eq bound
  by_cases listed : ListedOwner st id
  · exact (ready.listed _ listed).2
  · exact rest id eq listed bound

theorem retainsTypeOfTables {z : St} (tables : BodyHistory.Pass.Tables z st) (t : Check.Ty) :
    RetainsType z st t :=
  fun i _ => tables.rows i

theorem RetainsType.declaration {z : St} {id kind}
    (same : RetainsType z st (.def_ id)) (read : z.types[id]!.kind = kind)
    (real : (default : Check.TypeDef).kind ≠ kind) :
    ∃ name, st.types[id]? = some ⟨name,kind⟩ := by
  by_cases h : id < z.types.size
  · rw [getElem!_pos z.types id h] at read
    rw [same id rfl h,Array.getElem?_eq_getElem h,← read]
    exact ⟨_,rfl⟩
  · rw [getElem!_neg z.types id h] at read
    exact False.elim (real read)

/-- A valid index rules out both a missing list and the default row
of the checker's unchecked array lookup. -/
theorem RetainsType.constructors {z : St} {t cs j}
    (same : RetainsType z st t) (clear : st.opaqueTys = [])
    (decl : (Check.variantCtors t).run z = .ok (cs,z))
    (bound : j < (cs.getD []).length) : DeclaredCtors st t (cs.getD []) := by
  rw [BodyStmt.Guard.variantRun] at decl
  cases decl
  cases t <;> try exact False.elim ((Nat.not_lt_zero _) bound)
  case option => exact .option
  case def_ id =>
    simp only [BodyStmt.Guard.variants] at bound ⊢
    cases read : z.types[id]!.kind <;> rw [read] at bound <;>
      try exact False.elim ((Nat.not_lt_zero _) bound)
    obtain ⟨_,row⟩ := same.declaration read (by intro bad; contradiction)
    exact .variant (by rw [clear]; rfl) row

section
open BodyStmt.Guard (variantRun variants)
open BodyHistory (bindRun okBind)
variable {b z : St} {w : Option Check.Ty}

/-- Resolution either indexes a variant directly or uses a singleton
entry in the unqualified constructor table. -/
def CtorSource (z : St) (t : Check.Ty) (i : Nat) : Prop :=
  (∃ cs, variants z t = some cs ∧ i < cs.length) ∨
  ∃ key id, t = .def_ id ∧ z.ctors.get? key = some [(id,i)]

private theorem indexedCtor {t cs i} {test : Check.Ctor → Bool}
    (rows : variants z t = some cs) (index : cs.findIdx? test = some i) : CtorSource z t i :=
  .inl ⟨cs,rows,List.findIdx?_eq_some_iff_getElem.mp index |>.choose⟩

theorem ctorSource {p t i}
    (hit : (Check.resolveCtorAt n p w).run b = .ok (some (t,i),z)) : CtorSource z t i := by
  cases n with
  | zero => rw [Check.resolveCtorAt.eq_def] at hit; contradiction
  | succ n =>
    rw [Check.resolveCtorAt.eq_def] at hit
    have scope : (Check.scopedPath p).run b = .ok (Check.scopedPath.go b b.cur p.segments,b) := rfl
    simp only [StateT.run_bind,scope,okBind,StateT.run_get,pure_bind] at hit
    generalize Check.scopedPath.go b b.cur p.segments = pair at hit
    obtain ⟨j,xs⟩ := pair
    match xs with
    | [] | _::_::_::_ => dsimp only at hit; cases hit
    | [x] =>
      dsimp only at hit
      cases w
      case' none => dsimp only at hit
      case' some t =>
        simp only [StateT.run_bind,variantRun,okBind] at hit
        split at hit
        case' h_1 cs rows =>
          split at hit
          · rename_i idx index
            cases hit
            exact indexedCtor rows index
      all_goals
        split at hit
        · obtain ⟨_,_,bad,_⟩ := bindRun hit; contradiction
        simp only [StateT.run_bind,StateT.run_get,pure_bind] at hit
        split at hit
        · rename_i id tag key
          cases hit
          exact .inr ⟨_,_,rfl,key⟩
        · contradiction
        · split at hit <;> cases hit
    | [y,x] =>
      -- Both generic owners and qualified names consult the variant list.
      -- An alias lookup can move the state before that read.
      simp only [StateT.run_bind,StateT.run_get,pure_bind] at hit
      repeat' first
        | solve | cases hit
        | solve | cases hit; apply indexedCtor <;> assumption
        | simp only [StateT.run_bind,StateT.run_get,pure_bind,variantRun,okBind] at hit
        | split at hit
        | obtain ⟨⟨_,_⟩,_,hit⟩ := BodyHistory.bindResult hit

theorem CtorSource.bound {t i cs u}
    (source : CtorSource b t i) (table : BodyStmt.Guard.Registry st)
    (decl : (Check.variantCtors t).run b = .ok (cs,u))
    (write : (Check.noteRes sp (.ctor t i)).run u = .ok ((),z))
    (global : GlobalCtors z st) :
    i < (cs.getD []).length := by
  have finalRead := variantAfter decl write
  rw [variantRun] at decl finalRead
  cases decl
  rcases source with ⟨ctors,read,lt⟩ | ⟨key,id,rfl,hit⟩
  · rw [read]
    exact lt
  · have kept := (BodyHistory.Pass.Safe.noteRes _ _).tables write
    rw [← kept.globals,global.globals] at hit
    obtain ⟨ctors,k,read,slot⟩ := table _ _ _ hit
    have eq := (global.listed id (.inr ⟨key,_,i,hit,.head _⟩)).2
    have visible : variants z (.def_ id) = some ctors := by
      simpa only [variants,getElem!_def,eq] using read
    rw [visible] at finalRead
    rw [← (Prod.mk.inj (Except.ok.inj finalRead)).1]
    exact (List.getElem?_eq_some_iff.mp slot).choose

end

theorem VisitFacts.body {b z : St} {x w unit}
    (start : VisitFacts b st unit) (run : (Check.exprBodyAt d x w).run b = .ok (v,z)) :
    VisitFacts z st unit :=
  start.advance (((BodyHistory.Pass.step d).exprBodyAt _ _).progress run)

/-- A terminal resolution write uses the visiting callable's key even
when a subcheck temporarily changes declaration scope. -/
theorem VisitPath.bodyRecording (path : ValuePath rs cx (d+2) before e want n)
    (selected : BodyLimits.roots st = .ok rs)
    (run : (Check.exprBodyAt d e want).run before = .ok (v,after)) :
    (after.record = true ∧ after.cur = cx.unit) ∧ after.within = some cx.key :=
  ⟨((path.facts selected).body run).recording,
    (((Lexical.step d).exprBodyAt _ _).run run).2.trans path.owner⟩

/-- Only owners absent from both registries need a separate argument. -/
def CtorRecording (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop :=
  ∀ {p kind sp d b w n raw z cs i}, PathForm p kind →
    ValuePath rs c (d+2) b (.mk kind sp) w n →
    (Check.exprBodyAt d (.mk kind sp) w).run b = .ok (raw,z) →
    c.resAtRec c.unit p.span = some (.ctor raw.ty i) →
    (Check.variantCtors raw.ty).run z = .ok (cs,z) →
    UnlistedRows z c.st raw.ty

/-- A nullary constructor reads the same recorded index and payload
under any conversion marker. The path lookup itself needs one step. -/
theorem ctorAtPath {p kind a u cs j} (mark : Option (Nat × Nat × Nat)) (selected : BodyLimits.roots st = .ok rs)
    (form : PathForm p kind)
    (writes : PathRecording rs cx) (ctors : CtorRecording rs cx) (state : cx.st = st)
    (path : ValuePath rs cx (d+2) before (.mk kind sp) want n)
    (run : (Check.exprBodyAt d (.mk kind sp) want).run before = .ok (v,after))
    (layout : Front.lay cx.st Front.layDepth v.ty = some τ)
    (decl : (Check.variantCtors v.ty).run a = .ok (cs,u))
    (index : (kind = .path p ∧
      (Check.resolveCtorAt (d-2) p want).run before = .ok (some (v.ty,j),a)) ∨ j < (cs.getD []).length)
    (empty : (cs.getD [])[j]!.fields.isEmpty = true)
    (write : (Check.noteRes p.span (.ctor v.ty j)).run u = .ok ((),after)) :
    ∃ t, trPath (k+1) Φ Γ {cx with met := mark} p.span sp = .ok ⟨τ,t⟩ := by
  have global := (path.facts selected).body run
  have resolved := (writes form path run).read (path.bodyRecording selected run) write
  have atExit := variantAfter decl write
  rw [← state] at global
  have row := global.toGlobalCtors.retains (ctors form path run resolved atExit)
  have bound : j < (cs.getD []).length := by
    rcases index with ⟨_,hit⟩ | found
    · obtain ⟨_,_,checked⟩ := path.checkedModel
      obtain ⟨h⟩ := BodyHistory.checkedHistory checked
      have registry := BodyStmt.Guard.registered h selected
      rw [← state] at registry
      exact (ctorSource hit).bound registry decl write global.toGlobalCtors
    · exact found
  have same := row.constructors (by rw [state,path.noOpaque]) atExit bound
  obtain ⟨ts,payload,rfl,hit⟩ := same.payload bound empty layout
  obtain ⟨tm,ok⟩ := nullaryAt (Φ := Φ) (Γ := Γ) hit
  let target := {cx with met := mark}
  change target.resAtRec target.unit p.span = some (.ctor v.ty j) at resolved
  change target.payloadTys v.ty = .ok ts at payload
  refine ⟨tm,?_⟩
  change trPath (k+1) Φ Γ target _ _ = _
  rw [trPath]
  simp only [Cx.res,resolved,Bind.bind,Except.bind,Pure.pure,Except.pure,payload,ok]

theorem ctorTerm {p kind a u cs j} (selected : BodyLimits.roots st = .ok rs)
    (form : PathForm p kind) (budget : PathBudget rs cx)
    (writes : PathRecording rs cx) (ctors : CtorRecording rs cx) (state : cx.st = st)
    (plain : cx.wantAtRec cx.unit sp = none)
    (path : ValuePath rs cx (d+2) before (.mk kind sp) want n)
    (run : (Check.exprBodyAt d (.mk kind sp) want).run before = .ok (v,after))
    (layout : Front.lay cx.st Front.layDepth v.ty = some τ)
    (decl : (Check.variantCtors v.ty).run a = .ok (cs,u))
    (index : (kind = .path p ∧
      (Check.resolveCtorAt (d-2) p want).run before = .ok (some (v.ty,j),a)) ∨ j < (cs.getD []).length)
    (empty : (cs.getD [])[j]!.fields.isEmpty = true)
    (write : (Check.noteRes p.span (.ctor v.ty j)).run u = .ok ((),after)) :
    ∃ t, tr n Φ Γ cx (.mk kind sp) = .ok ⟨τ,t⟩ := by
  have enough := (budget path).2.2.1 p form
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  obtain ⟨tm,value⟩ := ctorAtPath (Φ := Φ) (Γ := Γ) (k := k) cx.met selected form
    writes ctors state path run layout decl index empty write
  refine ⟨tm,?_⟩
  cases form <;> rw [tr,plain] <;> exact value

theorem atomTerm {p : _root_.Surface.Path} {id j name names}
    (plain : cx.wantAtRec cx.unit sp = none)
    (resolved : cx.resAtRec cx.unit p.span = some (.atom id j))
    (visible : st.opaqueTys.contains id = false)
    (decl : st.types[id]? = some ⟨name,.atoms names⟩) :
    Front.lay st Front.layDepth (.def_ id) = some .atom ∧
    tr (k+2) Φ Γ cx (.mk (.path p) sp) =
      .ok ⟨.atom,Tm.atomLit (cx.atomBase id + j)⟩ := by
  constructor
  · rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay]
    simp only [visible,Bool.false_eq_true,↓reduceIte,decl] <;> rfl
  · rw [tr,plain]
    change trPath (k+1) Φ Γ cx p.span sp = _
    rw [trPath]
    simp only [Cx.res,resolved,Bind.bind,Except.bind,Pure.pure,Except.pure]

def NumericSite : ExprKind → Prop
  | .int _ | .bitVec _ | .unary .neg _ => True
  | _ => False

/-- At a direct numeric occurrence only the target layout is observed.
An Int to Nat write may change the recorded type without changing it. -/
def NumericRead (c : Cx) (sp : Span) (τ : Ty) : Prop :=
  (c.tyAtRec c.unit sp >>= Front.lay c.st Front.layDepth) = some τ

theorem PathBudget.digits {i b kind w n} (budget : PathBudget rs cx)
    (path : ValuePath rs cx i b (.mk kind sp) w n) :
    BodyLimits.validLiteral cx sp kind = true := by
  have h := (budget path).2.2.2
  cases kind <;> first | rfl | exact h | skip
  rename_i op x
  cases op <;> try rfl
  obtain ⟨k,p⟩ := x
  cases k <;> first | rfl | exact h

theorem integerTerm {m : Int}
    (run : (Check.exprBodyAt (d+1) (.mk (.int m) sp) want).run before = .ok (v,after))
    (layout : Front.lay st Front.layDepth v.ty = some τ)
    (read : NumericRead cx sp τ) (plain : cx.wantAtRec cx.unit sp = none)
    (valid : BodyLimits.validLiteral cx sp (.int m) = true) :
    ∃ t, tr (k+1) Φ Γ cx (.mk (.int m) sp) = .ok ⟨τ,t⟩ := by
  unfold NumericRead at read
  rcases intRun run with ty | ⟨_,_,ty,_⟩
  · rw [ty] at layout
    have eq := Option.some.inj (show some Ty.int = some τ from layout)
    subst τ
    exact ⟨_,intValue m plain (by rw [bvAt,read])⟩
  · obtain ⟨_,_,rfl⟩ := bitsLayout layout ty
    simp only [BodyLimits.validLiteral,BodyLimits.fitsMagnitude,bvAt,read,Bool.and_eq_true] at valid
    exact ⟨_,narrowedValue m plain (by rw [bvAt,read]) valid⟩

theorem suffixTerm {raw : String}
    (run : (Check.exprBodyAt (d+1) (.mk (.bitVec raw) sp) want).run before = .ok (v,after))
    (layout : Front.lay st Front.layDepth v.ty = some τ)
    (read : NumericRead cx sp τ) (plain : cx.wantAtRec cx.unit sp = none)
    (digits : BodyLimits.validLiteral cx sp (.bitVec raw) = true) :
    ∃ t, tr (k+1) Φ Γ cx (.mk (.bitVec raw) sp) = .ok ⟨τ,t⟩ := by
  obtain ⟨_,_,ty⟩ := bitRun run
  obtain ⟨_,_,rfl⟩ := bitsLayout layout ty
  unfold NumericRead at read
  obtain ⟨m,ok⟩ := parsedMagnitude (c := cx) (by rw [bvAt,read]) digits
  exact ⟨_,suffixedValue plain (by rw [bvAt,read]) ok⟩

/-- Preserve the checked width and signedness when translating a
suffixed bitvector literal under its own conversion marker. -/
theorem BodyUse.markedSuffix {raw : String} {dst : Check.Ty} {hint : Option Check.Ty}
    (here : BodyUse rs (d+1) before (.mk (.bitVec raw) sp) hint v after result out (n+1) Φ Γ cx τ)
    (budget : PathBudget rs cx) (read : RecordedLayout cx sp τ)
    (want : cx.wantAtRec cx.unit sp = some dst) (room : 0 < n) :
    ∃ t, tr n Φ Γ {cx with met := some (cx.unit,sp.lo,sp.hi)} (.mk (.bitVec raw) sp) = .ok ⟨τ,t⟩ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt room)
  obtain ⟨_,_,ty⟩ := bitRun here.finish.body
  have layout := (here.finish.layout st Front.layDepth).symm.trans here.layout
  obtain ⟨sg,width,rfl⟩ := bitsLayout layout ty
  unfold RecordedLayout at read
  have bits : bvAt cx sp = some (sg,width) := by rw [bvAt,read]
  obtain ⟨i,ok⟩ := parsedMagnitude bits (PathBudget.digits budget here.path)
  let marked := {cx with met := some (cx.unit,sp.lo,sp.hi)}
  have hit : marked.wantAtRec marked.unit sp = some dst := want
  have same : (marked.met != some (marked.unit,sp.lo,sp.hi)) = false := by simp [marked]
  change bvAt marked sp = some (sg,width) at bits
  change ∃ t, tr (k+1) Φ Γ marked (.mk (.bitVec raw) sp) = .ok ⟨.bv sg width,t⟩
  rw [tr]
  simp only [hit,same,Bool.false_eq_true,↓reduceIte,bits,ok]
  exact ⟨_,rfl⟩

section

/-- The lookup obligation concerns the actual inner write. A later
narrowing from Int to Nat can change the type but preserves its layout.
For equality the same observation is needed for non-scalar operands. -/
def LayoutRecording (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop :=
  ∀ {i b e w n raw u}, ValuePath rs c (i+2) b e w n →
    (Check.exprInnerAt (i+1) e w).run b = .ok (raw,u) →
    ∃ t, c.tyAtRec c.unit e.sp = some t ∧
      Front.lay st Front.layDepth t = Front.lay st Front.layDepth raw.ty

theorem TypeHistory.layouts (history : TypeHistory rs cx)
    (selected : BodyLimits.roots st = .ok rs) (budget : PathBudget rs cx) :
    LayoutRecording rs cx := by
  intro i b e w n raw u path inner
  exact (history path inner).layout (path.innerRecording selected inner)
    (budget path).1 (innerSlot inner)

theorem finishRead (recording : LayoutRecording rs cx)
    (path : ValuePath rs cx (i+2) before e want n)
    (finish : Finish rs cx n i before e want v after result out)
    (state : cx.st = st) (site : BodyLimits.site cx e.sp = .ok ()) :
    ∃ σ, Front.lay st Front.layDepth v.ty = some σ ∧ RecordedLayout cx e.sp σ := by
  obtain ⟨_,inner⟩ := finish.inner
  obtain ⟨u,read,same⟩ := recording path inner
  obtain ⟨σ,lay⟩ := siteLayout site read
  refine ⟨σ,?_,?_⟩
  · rwa [state,same] at lay
  · unfold RecordedLayout
    rw [read]
    exact lay

/-- The source path is a binder even when it spells a constructor (#509).
Use the statement frame theorem for the environment extension. -/
theorem Frame.namedLet {x : Ident} {q p y o σ}
    (frame : Frame st before Γ cx) (room : MatchScope cx)
    (run : (Check.letPatternAt i (.mk (.path ⟨[x],q⟩) p) y o).run before = .ok ((),after))
    (lay : Front.lay st Front.layDepth y = some σ) :
    Frame st after (Γ.extend (cx.name x.text) σ) (cx.bind x.text) := by
  have current : BodyStmt.Frame before Γ cx :=
    ⟨frame.unit,frame.owner,room.active,frame.recording,frame.scope⟩
  have next := current.afterName room.separate run (frame.finalState.symm ▸ lay)
  refine ⟨next.scope,frame.finalState,next.unit,next.owner,next.recording,?_⟩
  cases i with
  | zero => rw [Check.letPatternAt.eq_1] at run; contradiction
  | succ i => rw [Check.letPatternAt] at run; cases run; exact frame.ordinary

/-- Supply the induction hypothesis and the type read only at the exact
RHS or tail, with the context obtained from the checked prefix. -/
def NameChildren (rs : BodyLimits.RequestRoots st) (d i : Nat) (Φ : FnTyEnv)
    (c : Cx) (b : St) (ss : List SStmt) (tail : SExpr) (w : Option Check.Ty) (n : Nat) : Prop :=
  ∀ {cx u e t k}, NameVisit i tail w c b ss n cx u e t k →
    ValuePath rs cx i u e t k ∧ LayoutRecording rs cx ∧ ∀ Δ, Descent rs d Φ Δ cx

/-- The scanner's replay chooses the translator branch. On the direct
branch the term and layout come from the actual checker child, so no
equality of the declaration and occurrence types is required. -/
theorem DirectAnn.term {ann p s ss σ} {a : Tm Φ Γ σ}
    (direct : DirectAnn cx ann e)
    (reads : NameReads cx (.let_ p ann e s :: ss))
    (layout : Front.lay cx.st Front.layDepth v.ty = some σ)
    (ok : tr k Φ Γ cx e = .ok ⟨σ,a⟩) :
    ∃ t, trLetValue (k+1) Φ Γ cx ann e = .ok ⟨σ,t⟩ := by
  cases ann with
  | none => exact BodyStmt.letTerm (w := none) ⟨layout,k,rfl,a,ok⟩ rfl
  | some te =>
    obtain ⟨t,_,hit,_⟩ := reads (List.mem_cons_self ..)
    have read : BodyStmt.Replay cx (some te) e (some t) := by
      have ann := BodyStmt.replayRead (c := cx) hit
      simp [BodyStmt.Replay,Option.mapM,ann]; rfl
    have plain := direct te t rfl hit
    have other : (t == .nat) = false := by
      cases h : t == .nat with
      | false => rfl
      | true => cases eq_of_beq h; contradiction
    refine BodyStmt.letTerm ⟨layout,k,rfl,?_⟩ read
    simp only [BodyStmt.RhsTerm,natNested,plain,Bool.and_false,other,Bool.false_eq_true,↓reduceIte]
    exact ⟨a,ok⟩

/-- The temporary in a checked conversion is installed before it
is read. This proves construction even if the resulting term will
reject a negative value when evaluated. -/
theorem toNatTerm (x : Var) (a : Tm Φ Γ .int) : ∃ b, toNat x a = .ok b := by
  obtain ⟨b,ok⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Γ.extend x .int)
    (x := x) (ξ := .int) (by simp [TyEnv.extend])
  unfold toNat
  split
  · split
    · exact ⟨_,rfl⟩
    · simp only [ok,Bind.bind,Except.bind]; exact ⟨_,rfl⟩
  · simp only [ok,Bind.bind,Except.bind]; exact ⟨_,rfl⟩

theorem natMeetSame (t : Check.Ty) (a : STm Φ Γ) : natMeet cx t t a = .ok a := by
  let x := cx.temp "natMap"
  obtain ⟨b,ok⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Γ.extend x a.ty)
    (x := x) (ξ := a.ty) (by simp [TyEnv.extend])
  dsimp only [x] at ok
  simp only [natMeet,ok,Bind.bind,Except.bind]
  rw [natParts.eq_def]
  simp only [beq_self_eq_true,↓reduceIte,pure,Except.pure]

theorem NatStep.term {t : Check.Ty} {σ : Ty} {a : Tm Φ Γ σ}
    (step : NatStep cx e t) (nat : mentionsNat t = true) (record : RecordedLayout cx e.sp σ)
    (lay : Front.lay cx.st Front.layDepth t = some σ)
    (ok : trAt (k+1) Φ Γ cx σ e = .ok a) :
    ∃ b, trDest (k+2) Φ Γ cx t σ e = .ok b := by
  rw [trDest.eq_def]
  by_cases met : (cx.wantAtRec cx.unit e.sp).isSome = true
  · simp only [met,↓reduceIte,ok]; exact ⟨_,rfl⟩
  by_cases scalar : t == .nat
  · have eq := eq_of_beq scalar
    subst t
    change some Ty.int = some σ at lay
    cases lay
    obtain ⟨b,converted⟩ := toNatTerm (cx.temp "n") a
    simp only [met,↓reduceIte,natNested,natDest,beq_self_eq_true,bne_self_eq_false,
      Bool.false_and,Bool.false_eq_true,Bool.not_true,ok,converted,Bind.bind,Except.bind,
      pure,Except.pure,Tm.at?]
    exact ⟨_,rfl⟩
  have nested : natNested t = true := by simp [natNested,nat,scalar,bne]
  cases read : cx.tyAtRec cx.unit e.sp with
  | none => simp [RecordedLayout,read] at record
  | some src =>
    have plain : cx.wantAtRec cx.unit e.sp = none := by
      cases h : cx.wantAtRec cx.unit e.sp <;> simp_all only [Option.isSome_some,not_true_eq_false]
    obtain ⟨base,scan⟩ := step nested plain src read
    obtain ⟨b,converted⟩ := natMeetTerm scan lay a
    simp only [met,nested,↓reduceIte,read,ok,converted,Bind.bind,Except.bind,Tm.at?]
    exact ⟨_,rfl⟩

theorem NameRoute.term {ann p s ss σ extra}
    (route : NameRoute cx e ann extra) (reads : NameReads cx (.let_ p ann e s :: ss))
    (layout : Front.lay cx.st Front.layDepth v.ty = some σ)
    (record : RecordedLayout cx e.sp σ) (ready : Ready k Φ Γ cx e σ) :
    ∃ t, trLetValue (k+extra+1) Φ Γ cx ann e = .ok ⟨σ,t⟩ := by
  cases route with
  | direct plain =>
    obtain ⟨_,ok⟩ := ready.1
    exact plain.term (v := v) reads layout ok
  | @destination te t τ hit nat lay read =>
    obtain ⟨u,_,replayed,step⟩ := reads (List.mem_cons_self ..)
    cases Option.some.inj (hit.symm.trans replayed)
    have same : τ = σ := Option.some.inj (Eq.trans (Eq.symm read) record)
    subst τ
    have replay : BodyStmt.Replay cx (some te) e (some t) := by
      have ann := BodyStmt.replayRead (c := cx) hit
      simp [BodyStmt.Replay,Option.mapM,ann]; rfl
    obtain ⟨_,ok⟩ := ready.2
    have dest := step.term nat record lay ok
    refine BodyStmt.letTerm ⟨layout,k+2,rfl,?_⟩ replay
    cases scalar : t == .nat with
    | true =>
      have eq := eq_of_beq scalar
      subst t
      change some Ty.int = some σ at lay
      cases lay
      exact ⟨rfl,dest⟩
    | false =>
      have nested : natNested t = true := by simp [natNested,nat,scalar,bne]
      rw [BodyStmt.RhsTerm,ite_eq_left nested]
      exact ⟨by rw [Cx.lay,lay]; rfl,dest⟩

theorem NamedLets.translate {ss tail}
    (names : NamedLets cx ss) (reads : NameReads cx ss) (smaller : i ≤ d)
    (run : (BodyStmt.values i want ss tail).run before = .ok (v,after))
    (frame : Frame st before Γ cx) (lay : Front.lay st Front.layDepth v.ty = some τ)
    (children : NameChildren rs d i Φ cx before ss tail want n) :
    ∃ t, trBlock n Φ Γ cx ss tail = .ok ⟨τ,t⟩ := by
  induction names generalizing before Γ n with
  | nil =>
    simp only [BodyStmt.values,List.forIn_nil,pure_bind] at run
    obtain ⟨visit,_,go⟩ := children .tailValue
    have pos := ((go Γ).budget visit).2.1
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨t,ok⟩ := (go Γ).child (τ := τ) smaller visit frame run (fun _ _ _ _ => lay)
      exact ⟨t,BodyStmt.valueNil (k := n) ok⟩
  | @cons cx x q p ann e s ss extra route _ ih =>
    obtain ⟨m,head,rest⟩ := BodyStmt.valuesCons run
    obtain ⟨w,_,⟨u,y,z,read,rhs,rfl,pat⟩⟩ := BodyStmt.rhsRun head
    have current := frame.transport (annotationPreserves read)
    obtain ⟨visit,history,steps⟩ := children (.rhs route read)
    have go := steps Γ
    obtain ⟨site,pos,_⟩ := go.budget visit
    obtain ⟨j,rfl⟩ : ∃ j, n = j+extra+2 := ⟨n-2-extra,by omega⟩
    rw [show j+extra+2-2-extra = j by omega] at visit
    obtain ⟨σ,layout,record⟩ : ∃ σ, Front.lay st Front.layDepth y.ty = some σ ∧
        RecordedLayout cx e.sp σ := by
      obtain ⟨depth,r,z,rfl,trace⟩ := traceExpr rhs
      have finish := Finish.full (rs := rs) (c := cx) (fuel := j) trace
      obtain ⟨σ,h,record⟩ := finishRead history visit finish current.finalState site
      exact ⟨σ,(finish.layout st Front.layDepth).trans h,record⟩
    have ready := go.ready (τ := σ) smaller visit current rhs (fun _ _ _ _ => layout)
    obtain ⟨_,term⟩ := route.term (v := y) reads (by rw [frame.finalState]; exact layout) record ready
    have next := (current.transport (exprPreserves rhs)).namedLet visit.matchScope pat layout
    have later : NameReads (cx.bind x.text) ss := fun mem => reads (List.mem_cons_of_mem _ mem)
    obtain ⟨t,done⟩ := ih (n := j+extra+1) later rest next (fun pos => children (.later head pos))
    exact ⟨_,BodyStmt.valueName q p s term done⟩

theorem Descent.namedBlock {ss tail p}
    (go : Descent rs d Φ Γ cx) (plain : cx.wantAtRec cx.unit sp = none)
    (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.block (.mk ss tail p)) sp) want (k+1))
    (run : (Check.exprBodyAt (d+1) (.mk (.block (.mk ss tail p)) sp) want).run before =
      .ok (v,after))
    (lay : Front.lay st Front.layDepth v.ty = some τ) (names : NamedLets cx ss)
    (step : ∀ {i b c u e t n}, d = i+1 → Check.enter.run before = .ok ((),b) →
      NameVisit i tail want cx b ss k c u e t n → ValuePath rs c i u e t n →
      LayoutRecording rs c ∧ ∀ Δ, Descent rs d Φ Δ c) :
    ∃ t, tr (k+1) Φ Γ cx (.mk (.block (.mk ss tail p)) sp) = .ok ⟨τ,t⟩ := by
  cases ss with
  | nil => exact go.emptyBlock plain frame path run lay
  | cons stmt ss =>
    rw [Check.exprBodyAt.eq_def] at run
    simp only [_root_.Surface.Expr.k] at run
    cases d with
    | zero => rw [Check.blockAt.eq_def] at run; contradiction
    | succ i =>
      rw [BodyStmt.blockRun] at run
      obtain ⟨a,m,enter,scope,_⟩ := BodyHistory.scopeRun run
      obtain ⟨y,_,values,last⟩ := BodyHistory.bindRun scope
      cases last
      have children : NameChildren rs (i+1) i Φ cx a (stmt::ss) tail want k := by
        intro c u e t n pos
        have child := VisitPath.blockChild path plain enter pos
        exact ⟨child,step rfl enter pos child⟩
      have reads : NameReads cx (stmt::ss) := (go.budget path).2.2.2 names
      obtain ⟨t,ok⟩ := names.translate reads (Nat.le_succ i) values (frame.entered enter)
        (τ := τ) lay children
      exact ⟨t,BodyStmt.valueBlock p sp plain ok⟩

theorem scalarRead {t : Check.Ty} (recording : LayoutRecording rs cx)
    (path : ValuePath rs cx (i+2) before e want n)
    (finish : Finish rs cx n i before e want v after result out)
    (state : cx.st = st) (site : BodyLimits.site cx e.sp = .ok ())
    (ty : scalar v.ty = some t) :
    ∃ σ, Front.lay st Front.layDepth t = some σ ∧ RecordedLayout cx e.sp σ := by
  obtain ⟨σ,lay,read⟩ := finishRead recording path finish state site
  rw [scalarLayout ty] at lay
  exact ⟨σ,lay,read⟩

theorem numericScalar {kind : ExprKind} (num : NumericSite kind)
    (run : (Check.exprBodyAt (d+1) (.mk kind sp) want).run before = .ok (v,after)) :
    ∃ t, scalar v.ty = some t := by
  cases kind <;> try contradiction
  case int =>
    rcases intRun run with ty | ⟨_,_,ty,_⟩ <;> rw [ty] <;> exact ⟨_,rfl⟩
  case bitVec =>
    obtain ⟨_,_,ty⟩ := bitRun run
    rw [ty]; exact ⟨_,rfl⟩
  case unary op x =>
    cases op with
    | not => contradiction
    | neg =>
      rcases negativeRun run with ⟨_,_,_,_,ty⟩ | ⟨a,_,_,⟨ty,_⟩ | ⟨ty,other⟩⟩
      · rw [ty]; exact ⟨_,rfl⟩
      · rw [ty]; exact ⟨_,rfl⟩
      · rw [ty]
        cases h : a.ty <;> rw [h] at other <;> first | contradiction | exact ⟨_,rfl⟩

def ScalarTerm (st : St) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (e : SExpr)
    (t : Check.Ty) (n : Nat) : Prop :=
  ∃ σ, Front.lay st Front.layDepth t = some σ ∧ RecordedLayout cx e.sp σ ∧
    ∃ a, tr n Φ Γ cx e = .ok ⟨σ,a⟩

theorem Descent.scalarChild {t : Check.Ty} (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (recording : LayoutRecording rs cx) (path : ValuePath rs cx i before e want n)
    (frame : Frame st before Γ cx)
    (run : (Check.exprAt i e want).run before = .ok (result,out))
    (ty : scalar result.ty = some t) :
    Frame st out Γ cx ∧ ScalarTerm st Φ Γ cx e t n := by
  obtain ⟨j,raw,mid,rfl,trace⟩ := traceExpr run
  obtain ⟨σ,layout,read⟩ := scalarRead recording path (.full trace) frame.finalState
    (go.budget path).1 (trace.scalarEq.symm.trans ty)
  refine ⟨frame.transport (exprPreserves run),σ,layout,read,go.child le path frame run ?_⟩
  intro _ _ _ _
  rwa [scalarLayout ty]

variable {op : BinaryOp} {cmp : Bool} {l r : SExpr} {t : Check.Ty}

theorem Descent.scalarPair (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (kind : Paired op l) (recording : LayoutRecording rs cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (i+6) before (.mk (.binary op l r) sp) want n)
    (pair : CheckedPair i before l r t) :
    0 < n-3 ∧ (∃ u, scalar u = some t) ∧
      ScalarTerm st Φ Γ cx l t (n-3) ∧ ScalarTerm st Φ Γ cx r t (n-3) := by
  have edge {left u x w} (pos : PairPosition i before l r left u x w) :
      ValuePath rs cx i u x w (n-3) := .operand path kind plain pair pos
  cases pair with
  | left order lhs _ rhs lt rt =>
    have lp := edge (.lhs order)
    have rp := edge (.sibling order lhs)
    obtain ⟨mid,left⟩ := go.scalarChild le recording lp frame lhs lt
    exact ⟨(go.budget lp).2.1,⟨_,lt⟩,left,(go.scalarChild le recording rp mid rhs rt).2⟩
  | right order rhs lhs lt rt =>
    have rp := edge (.rhs order rhs)
    have lp := edge (.inferred order rhs)
    obtain ⟨mid,right⟩ := go.scalarChild le recording rp frame rhs rt
    exact ⟨(go.budget rp).2.1,⟨_,lt⟩,(go.scalarChild le recording lp mid lhs lt).2,right⟩

private theorem scalarShape (source : ∃ u, scalar u = some t)
    (layout : Front.lay st Front.layDepth t = some τ) :
    (t = .int ∧ τ = .int) ∨ ∃ sign width, τ = .bv sign width := by
  obtain ⟨u,h⟩ := source
  cases u <;> cases h <;> try contradiction
  all_goals first
    | exact .inl ⟨rfl,(Option.some.inj (show some Ty.int = some τ from layout)).symm⟩
    | exact .inr (bitsLayout layout rfl)

set_option maxHeartbeats 1200000 in
theorem scalarBinary {σ : Ty} {a b : Tm Φ Γ σ} (kind : ScalarOp op cmp)
    (plain : cx.wantAtRec cx.unit sp = none) (source : ∃ u, scalar u = some t)
    (output : ScalarOutput cmp t v.ty)
    (layout : Front.lay st Front.layDepth t = some σ)
    (target : Front.lay st Front.layDepth v.ty = some τ)
    (rl : RecordedLayout cx l.sp σ) (rr : RecordedLayout cx r.sp σ)
    (lhs : tr k Φ Γ cx l = .ok ⟨σ,a⟩) (rhs : tr k Φ Γ cx r = .ok ⟨σ,b⟩) :
    ∃ z, tr (k+3) Φ Γ cx (.mk (.binary op l r) sp) = .ok ⟨τ,z⟩ := by
  have result : τ = if cmp then .bool else σ := by
    cases cmp with
    | true =>
      change v.ty = .bool at output
      rw [output] at target
      exact (Option.some.inj (show some Ty.bool = some τ from target)).symm
    | false =>
      change Check.isBv t = true ∧ v.ty = t at output
      rw [output.2] at target
      exact Option.some.inj (target.symm.trans layout)
  subst τ
  unfold RecordedLayout at rl rr
  rcases scalarShape source layout with ⟨rfl,rfl⟩ | ⟨s,w,rfl⟩
  · have cmpTrue : cmp = true := by
      cases cmp
      · change Check.isBv .int = true ∧ _ at output
        exact False.elim (Bool.false_ne_true output.1)
      · rfl
    subst cmp
    have no : (bvAt cx l.sp <|> bvAt cx r.sp) = none := by rw [bvAt,bvAt,rl,rr]; rfl
    cases kind <;> rw [tr,plain,trBinary] <;>
      simp only [no,intAt lhs,intAt rhs] <;> exact ⟨_,rfl⟩
  · obtain ⟨_,la⟩ := bvArgument lhs
    obtain ⟨_,ra⟩ := bvArgument rhs
    have bits : (bvAt cx l.sp <|> bvAt cx r.sp) = some (s,w) := by rw [bvAt,rl]; rfl
    cases kind <;> rw [tr,plain,trBinary] <;>
      simp only [bits,la,ra] <;> exact ⟨_,rfl⟩

theorem Descent.scalarTerm (go : Descent rs d Φ Γ cx)
    (kind : ScalarOp op cmp) (recording : LayoutRecording rs cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.binary op l r) sp) want n)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) sp) want).run before = .ok (v,after))
    (target : Front.lay st Front.layDepth v.ty = some τ) :
    ∃ z, tr n Φ Γ cx (.mk (.binary op l r) sp) = .ok ⟨τ,z⟩ := by
  obtain ⟨i,t,rfl,output,pair⟩ := scalarRun kind run
  obtain ⟨pos,source,⟨σ,lay,rl,_,lhs⟩,⟨ρ,lay',rr,_,rhs⟩⟩ :=
    go.scalarPair (by omega) (.inl ⟨_,kind⟩) recording plain frame path pair
  rw [lay] at lay'
  cases lay'
  have term := scalarBinary kind plain source output lay target rl rr lhs rhs
  rwa [show n-3+3 = n by omega] at term

/-- A comparison consumes the layout of each operand, and may use
either of the two translations provided by the smaller body check. -/
def Compared (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (x : SExpr) (σ : Ty) : Prop :=
  RecordedLayout c x.sp σ ∧ Ready n Φ Γ c x σ

theorem Descent.compared (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (recording : LayoutRecording rs cx) (path : ValuePath rs cx (i+2) before e want n)
    (frame : Frame st before Γ cx) (finish : Finish rs cx n i before e want v after result out) :
    ∃ σ, Front.lay st Front.layDepth result.ty = some σ ∧ Compared n Φ Γ cx e σ := by
  obtain ⟨site,pos,_⟩ := go.budget path
  obtain ⟨σ,lay,read⟩ := finishRead recording path finish frame.finalState site
  have layout := (finish.layout st Front.layDepth).trans lay
  refine ⟨σ,layout,read,?_⟩
  cases n with
  | zero => contradiction
  | succ k =>
    exact go.recur i le _ _ _ _ _ _ _ k σ
      ⟨frame,finish,go.selected,go.scan,path,go.functions,site,layout⟩

/-- Both operand orders yield the layout of the checked pair's left
result, even when pairCheckedV erases a nested Nat or range. -/
theorem Descent.comparisonPair {p q a} (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (kind : ComparisonOp op) (recording : LayoutRecording rs cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (i+6) before (.mk (.binary op l r) sp) want n)
    (checked : PairOrder i before l r p q a) :
    0 < n-3 ∧ ∃ σ, Front.lay st Front.layDepth p.ty = some σ ∧
      Compared (comparisonFuel op cx l r n true) Φ Γ cx l σ ∧ Compared (n-3) Φ Γ cx r σ := by
  have edge {left u x w} (pos : PairPosition i before l r left u x w) :
      ValuePath rs cx i u x w (comparisonFuel op cx l r n left) :=
    .compared path kind plain checked pos
  have rightFirst {y b w x z} (order : RightFirst before l r y w)
      (rhs : (Check.exprAt i r none).run before = .ok (y,b))
      (lhs : (Check.exprAt i l w).run b = .ok (x,z))
      (same : LayoutEq x.ty y.ty) (joined : LayoutEq p.ty x.ty) :
      0 < n-3 ∧ ∃ σ, Front.lay st Front.layDepth p.ty = some σ ∧
        Compared (comparisonFuel op cx l r n true) Φ Γ cx l σ ∧
        Compared (n-3) Φ Γ cx r σ := by
    have rp := edge (.rhs order rhs)
    have lp := edge (.inferred order rhs)
    have mid := frame.transport (exprPreserves rhs)
    obtain ⟨j,_,_,rfl,right⟩ := traceExpr rhs
    obtain ⟨_,_,_,eq,left⟩ := traceExpr lhs
    cases Nat.add_right_cancel eq
    obtain ⟨σ,lay,rt⟩ := go.compared (by omega) recording rp frame (.full right)
    obtain ⟨τ,lay',lt⟩ := go.compared (by omega) recording lp mid (.full left)
    rw [same,lay] at lay'
    cases lay'
    exact ⟨(go.budget rp).2.1,σ,(joined st _).trans ((same st _).trans lay),lt,rt⟩
  cases checked with
  | inferred order rhs lhs =>
    refine rightFirst order rhs lhs ?_ (fun _ _ => rfl)
    obtain ⟨_,_,_,_,trace⟩ := traceExpr lhs
    exact fun _ _ => trace.expectedLayout
  | literal order rhs lhs join =>
    exact rightFirst order rhs lhs (fun st n => (joinedLayout join st n).symm)
      (joinedLeftLayout join)
  | left order lhs rhs =>
    have lp := edge (.lhs order)
    have rp := edge (.sibling order lhs)
    have mid := frame.transport (exprPreserves lhs)
    obtain ⟨j,_,_,rfl,left⟩ := traceExpr lhs
    rw [Check.pairRhsAt.eq_def] at rhs
    obtain ⟨_,_,inner,join⟩ := BodyHistory.bindRun rhs
    obtain ⟨_,body⟩ := innerRun inner
    obtain ⟨σ,lay,lt⟩ := go.compared (by omega) recording lp frame (.full left)
    obtain ⟨τ,lay',rt⟩ := go.compared (by omega) recording rp mid
      (.sibling path kind plain order lhs rfl body inner join)
    rw [joinedLayout join,lay] at lay'
    cases lay'
    exact ⟨(go.budget rp).2.1,σ,(joinedLeftLayout join st _).trans lay,lt,rt⟩

set_option maxHeartbeats 800000 in
theorem equalityBinary {σ : Ty} (kind : EqualityOp op) (plain : cx.wantAtRec cx.unit sp = none)
    (lhs : Compared (equalityFuel cx l r (k+3) true) Φ Γ cx l σ)
    (rhs : Compared k Φ Γ cx r σ) :
    ∃ t, tr (k+3) Φ Γ cx (.mk (.binary op l r) sp) = .ok ⟨.bool,t⟩ := by
  obtain ⟨rl,lv,la⟩ := lhs
  obtain ⟨rr,_,b,ra⟩ := rhs
  cases bits : (bvAt cx l.sp <|> bvAt cx r.sp) with
  | none =>
    simp only [equalityFuel,bits] at lv
    obtain ⟨a,left⟩ := lv
    change tr (k+1) Φ Γ cx l = .ok ⟨σ,a⟩ at left
    cases kind <;> rw [tr,plain,trBinary] <;>
      simp only [bits,left,ra,Bind.bind,Except.bind,Pure.pure,Except.pure] <;> exact ⟨_,rfl⟩
  | some sw =>
    obtain ⟨s,w⟩ := sw
    have ty : σ = .bv s w := by
      unfold RecordedLayout at rl rr
      rw [bvAt,bvAt,rl,rr] at bits
      cases σ <;> cases bits <;> rfl
    subst σ
    simp only [equalityFuel,bits] at la
    obtain ⟨a,left⟩ := la
    change trAt (k+1) Φ Γ cx (.bv s w) l = .ok a at left
    cases kind <;> rw [tr,plain,trBinary] <;>
      simp only [bits,left,ra,Bind.bind,Except.bind,Pure.pure,Except.pure] <;> exact ⟨_,rfl⟩

theorem Descent.equalityTerm (go : Descent rs d Φ Γ cx)
    (kind : EqualityOp op) (recording : LayoutRecording rs cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.binary op l r) sp) want n)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) sp) want).run before = .ok (v,after)) :
    v.ty = .bool ∧ ∃ t, tr n Φ Γ cx (.mk (.binary op l r) sp) = .ok ⟨.bool,t⟩ := by
  obtain ⟨ty,i,_,_,_,rfl,order⟩ := equalityRun kind run
  obtain ⟨enough,σ,_,left,right⟩ :=
    go.comparisonPair (by omega) (.inl kind) recording plain frame path order
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  cases kind <;> exact ⟨ty,equalityBinary (by constructor) plain left right⟩

/-- Only the left intermediate nodes skipped by the checker need this
lookup fact. The right operand still supplies the fixed width to trBinary. -/
def FlatArithmetic (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop :=
  ∀ {i b op l r sp w n}, VisitPath rs c false i b (.mk (.binary op l r) sp) w n →
    Arithmetic op → c.wantAtRec c.unit sp = none ∧ bvAt c sp = none

/-- Split the outstanding history argument at the skipped subtree.
Its own accumulator and both recording wrappers are handled here. -/
theorem flatAt {x : SExpr} (tree : ArithSpine op d t i before x v after)
    (history : observations cx.key cx.unit x.sp before = (none,none,none,none) ∧
      Apart cx.key cx.unit x.sp op d t before x ∧
      observations cx.key cx.unit x.sp cx.st = observations cx.key cx.unit x.sp after) :
    cx.wantAtRec cx.unit x.sp = none ∧ bvAt cx x.sp = none := by
  obtain ⟨early,apart,late⟩ := history
  have absent := late.trans ((tree.otherSite apart).trans early)
  simp only [observations,Prod.mk.injEq] at absent
  obtain ⟨ty,mono,want,monoWant⟩ := absent
  rw [Cx.wantAtRec,bvAt,Cx.tyAtRec,ty,mono,want,monoWant]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1200000 in
/-- Both direct bit-vector literals and ordinary value checks can supply
the expected-type translations consumed by a binary operator. -/
theorem arithmeticAt {a b : Tm Φ Γ τ} (kind : Arithmetic op)
    (source : ∃ u, scalar u = some t)
    (layout : Front.lay st Front.layDepth t = some τ)
    (left : RecordedLayout cx l.sp τ ∨ bvAt cx l.sp = none) (right : RecordedLayout cx r.sp τ)
    (lhs : trAt (k+1) Φ Γ cx τ l = .ok a) (rhs : trAt (k+1) Φ Γ cx τ r = .ok b) :
    ∃ z, trBinary (k+2) Φ Γ cx op l r = .ok ⟨τ,z⟩ := by
  unfold RecordedLayout at left right
  rcases scalarShape source layout with ⟨_,rfl⟩ | ⟨s,w,rfl⟩
  · have no : (bvAt cx l.sp <|> bvAt cx r.sp) = none := by
      rcases left with read | skip
      · rw [bvAt,bvAt,read,right]; rfl
      · rw [skip,bvAt,right]; rfl
    cases kind <;> rw [trBinary] <;>
      simp only [no,lhs,rhs] <;> exact ⟨_,rfl⟩
  · have bits : (bvAt cx l.sp <|> bvAt cx r.sp) = some (s,w) := by
      rcases left with read | skip
      · rw [bvAt,read]; rfl
      · rw [skip,bvAt,right]; rfl
    cases kind <;> rw [trBinary] <;>
      simp only [bits,lhs,rhs] <;> exact ⟨_,rfl⟩

theorem arithmeticBinary {a b : Tm Φ Γ τ} (kind : Arithmetic op)
    (plain : cx.wantAtRec cx.unit sp = none) (source : ∃ u, scalar u = some t)
    (layout : Front.lay st Front.layDepth t = some τ)
    (left : RecordedLayout cx l.sp τ ∨ bvAt cx l.sp = none) (right : RecordedLayout cx r.sp τ)
    (lhs : tr k Φ Γ cx l = .ok ⟨τ,a⟩) (rhs : tr k Φ Γ cx r = .ok ⟨τ,b⟩) :
    ∃ z, tr (k+3) Φ Γ cx (.mk (.binary op l r) sp) = .ok ⟨τ,z⟩ := by
  rw [tr,plain]
  rcases scalarShape source layout with ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · exact arithmeticAt kind source layout left right (intAt lhs) (intAt rhs)
  · obtain ⟨_,la⟩ := bvArgument lhs
    obtain ⟨_,ra⟩ := bvArgument rhs
    exact arithmeticAt kind source layout left right la ra

/-- Translate the flattened part by induction on the checker accumulator.
Only a real expression visit can use the smaller-depth hypothesis. -/
theorem Descent.arithmeticSpine {j actual} (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (kind : Arithmetic op) (recording : LayoutRecording rs cx) (flat : FlatArithmetic rs cx)
    (tree : ArithSpine op i t j before e v after)
    (path : VisitPath rs cx actual j before e want n) (frame : Frame st before Γ cx)
    (layout : Front.lay st Front.layDepth t = some τ)
    (atLeaf : j = i → want = none ∧ actual = true)
    (root : j ≠ i → actual = true → ∀ l r s, e = .mk (.binary op l r) s →
      sameLeft op l = true ∧ cx.wantAtRec cx.unit s = none) :
    Frame st after Γ cx ∧ (actual = false → bvAt cx e.sp = none) ∧
      (j = i → RecordedLayout cx e.sp τ) ∧ ∃ a, tr n Φ Γ cx e = .ok ⟨τ,a⟩ := by
  induction tree generalizing want n actual with
  | leaf _ run ty =>
    obtain ⟨rfl,rfl⟩ := atLeaf rfl
    obtain ⟨last,_,lay,read,term⟩ := go.scalarChild le recording path frame run ty
    rw [layout] at lay
    cases lay
    exact ⟨last,nofun,fun _ => read,term⟩
  | @branch j b a z l r p y v s left right ty _ ih =>
    have chain := fun h => root (by omega) h l r s rfl
    have plain : cx.wantAtRec cx.unit s = none := by
      cases actual
      · exact (flat path kind).1
      · exact (chain rfl).2
    have lp := VisitPath.arithLeft path kind (fun h => (chain h).1) plain left
    have rp := VisitPath.arithRight path kind (fun h => (chain h).1) plain left
    obtain ⟨mid,skip,read,_,lhs⟩ := ih lp frame (fun eq => ⟨rfl,beq_iff_eq.mpr eq⟩)
      (fun ne hit => False.elim (ne (beq_iff_eq.mp hit)))
    obtain ⟨last,_,lay,rr,_,rhs⟩ := go.scalarChild le recording rp mid right ty
    rw [layout] at lay
    cases lay
    have rl : RecordedLayout cx l.sp τ ∨ bvAt cx l.sp = none := by
      by_cases eq : j = i
      · exact .inl (read eq)
      · exact .inr (skip (beq_eq_false_iff_ne.mpr eq))
    refine ⟨last,?_,fun h => by omega,?_⟩
    · intro eq; subst actual; exact (flat path kind).2
    · have pos := (go.budget lp).2.1
      have term := arithmeticBinary kind plain ⟨_,ty⟩ layout rl rr lhs rhs
      rwa [show n-3+3 = n by omega] at term

theorem Descent.arithmeticTerm (go : Descent rs d Φ Γ cx)
    (kind : Arithmetic op) (recording : LayoutRecording rs cx) (flat : FlatArithmetic rs cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.binary op l r) sp) want n)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) sp) want).run before = .ok (v,after))
    (layout : Front.lay st Front.layDepth v.ty = some τ) :
    ∃ z, tr n Φ Γ cx (.mk (.binary op l r) sp) = .ok ⟨τ,z⟩ := by
  obtain ⟨t,ty,check⟩ := arithmeticRun kind run
  rw [scalarLayout ty] at layout
  rcases check with ⟨single,i,rfl,pair⟩ | ⟨chain,i,rfl,tree⟩
  · obtain ⟨pos,source,⟨_,lay,rl,_,lhs⟩,⟨_,lay',rr,_,rhs⟩⟩ :=
      go.scalarPair (by omega) (.inr ⟨kind,single⟩) recording plain frame path pair
    rw [layout] at lay lay'
    cases lay
    cases lay'
    have term := arithmeticBinary kind plain source layout (.inl rl) rr lhs rhs
    rwa [show n-3+3 = n by omega] at term
  · refine (go.arithmeticSpine (by omega) kind recording flat tree path frame layout
      (fun h => by omega) ?_).2.2.2
    intro _ _ l r s eq
    cases eq
    exact ⟨chain,plain⟩

private def typedBits : Ty → Option (Signedness × IntWidth)
  | .bv s w => some (s,w)
  | _ => none

set_option maxHeartbeats 1600000 in
/-- A skipped prefix has no bit-vector read. In that case the right
operand alone selects the bit-vector branch. -/
theorem typedBinary (form : TypedOp.Form op τ)
    (plain : cx.wantAtRec cx.unit sp = none) (room : 0 < n-3)
    (read : RecordedLayout cx l.sp τ ∨ bvAt cx l.sp = none)
    (lhs : Ready (equalityFuel cx l r n true) Φ Γ cx l τ)
    (rhs : Compared (n-3) Φ Γ cx r τ) :
    ∃ a, tr n Φ Γ cx (.mk (.binary op l r) sp) = .ok ⟨τ,a⟩ := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  obtain ⟨rr,_,b,ra⟩ := rhs
  have bits : (bvAt cx l.sp <|> bvAt cx r.sp) =
      typedBits τ := by
    unfold RecordedLayout at read rr
    rcases read with rl | skip
    · rw [bvAt,bvAt,rl,rr]; cases τ <;> rfl
    · rw [skip,bvAt,rr]; cases τ <;> rfl
  change trAt (k+1) Φ Γ cx τ r = .ok b at ra
  cases form
  all_goals
    dsimp only [typedBits] at bits
    simp only [equalityFuel,bits] at lhs
    obtain ⟨⟨a,left⟩,x,la⟩ := lhs
    rw [tr,plain,trBinary]
    first
    | solve
      | change tr (k+1) Φ Γ cx l = .ok ⟨_,a⟩ at left
        simp [bits,left,ra,STm.at,Tm.at?,Tm.cast,setElem,Bind.bind,Except.bind,Pure.pure,Except.pure]
    | change trAt (k+1) Φ Γ cx _ l = .ok x at la
      simp only [bits,la,ra,Bind.bind,Except.bind,Pure.pure,Except.pure]
      exact ⟨_,rfl⟩

/-- Read only at the unvisited intermediate nodes of a typed chain. -/
def FlatTyped (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop :=
  ∀ {i b op l r sp w n v z}, VisitPath rs c false (i+5) b (.mk (.binary op l r) sp) w n →
    TypedOp op → TypedOp.Spine op i w b (.mk (.binary op l r) sp) v z →
    c.wantAtRec c.unit sp = none ∧ bvAt c sp = none

theorem Descent.typedFull (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (recording : LayoutRecording rs cx) (path : ValuePath rs cx i before e want n)
    (frame : Frame st before Γ cx) (run : (Check.exprAt i e want).run before = .ok (v,after)) :
    Frame st after Γ cx ∧ ∀ τ, Front.lay st Front.layDepth v.ty = some τ →
      Compared n Φ Γ cx e τ := by
  refine ⟨frame.transport (exprPreserves run),?_⟩
  obtain ⟨_,_,_,rfl,trace⟩ := traceExpr run
  obtain ⟨_,layout,value⟩ := go.compared (by omega) recording path frame (.full trace)
  intro τ lay
  rw [lay] at layout
  cases layout
  exact value

theorem Descent.typedSibling {actual j a p q}
    (go : Descent rs d Φ Γ cx) (le : j ≤ d) (kind : TypedOp op)
    (recording : LayoutRecording rs cx)
    (parent : VisitPath rs cx actual (i+5) before (.mk (.binary op l r) sp) want n)
    (plain : cx.wantAtRec cx.unit sp = none)
    (prev : TypedOp.Sibling op want before l r i j v a) (frame : Frame st a Γ cx)
    (run : (Check.pairRhsAt j v r).run a = .ok ((p,q),after)) :
    Frame st after Γ cx ∧ LayoutEq p.ty v.ty ∧ 0 < n-3 ∧
      ∀ τ, Front.lay st Front.layDepth v.ty = some τ → Compared (n-3) Φ Γ cx r τ := by
  have path := VisitPath.typedSibling parent kind plain prev
  cases j with
  | zero => rw [Check.pairRhsAt] at run; contradiction
  | succ j =>
    rw [Check.pairRhsAt.eq_def] at run
    obtain ⟨y,u,inner,join⟩ := BodyHistory.bindRun run
    cases j with
    | zero => rw [Check.exprInnerAt] at inner; contradiction
    | succ j =>
      obtain ⟨b,body⟩ := innerRun inner
      have finish : Finish rs cx (n-3) j a r _ y b y u :=
        .typed parent kind plain prev rfl body inner join
      obtain ⟨_,layout,value⟩ := go.compared (by omega) recording path frame finish
      have stable := innerPreserves inner
      have last := joinedState join
      subst after
      refine ⟨frame.transport stable,joinedLeftLayout join,(go.budget path).2.1,?_⟩
      intro τ lay
      rw [joinedLayout join,lay] at layout
      cases layout
      exact value

/-- Preserve the actual inference order of the first pair. Once
both checks finish, their terms are consumed in source order. -/
theorem Descent.typedFirst {actual p q} (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (kind : TypedOp op) (recording : LayoutRecording rs cx)
    (parent : VisitPath rs cx actual (i+5) before (.mk (.binary op l r) sp) want n)
    (plain : cx.wantAtRec cx.unit sp = none) (atomic : sameLeft op l ≠ true)
    (frame : Frame st before Γ cx)
    (run : (TypedOp.first op i want l r).run before = .ok ((p,q),after)) :
    Frame st after Γ cx ∧ 0 < n-3 ∧ ∀ τ, Front.lay st Front.layDepth p.ty = some τ →
      Compared (equalityFuel cx l r n true) Φ Γ cx l τ ∧
      Compared (n-3) Φ Γ cx r τ := by
  unfold TypedOp.first at run
  split at run
  · rename_i keep
    obtain ⟨_,_,lhs,rest⟩ := BodyHistory.bindRun run
    obtain ⟨_,_,rhs,last⟩ := BodyHistory.bindRun rest
    cases last
    have lp := VisitPath.typedLeft parent kind plain keep atomic
    have rp := VisitPath.typedRight parent kind plain keep (.inl ⟨atomic,lhs⟩)
    obtain ⟨mid,left⟩ := go.typedFull le recording lp frame lhs
    obtain ⟨done,right⟩ := go.typedFull le recording rp mid rhs
    obtain ⟨_,_,_,_,trace⟩ := traceExpr rhs
    exact ⟨done,(go.budget rp).2.1,fun _ layout => ⟨left _ layout,right _
      (trace.expectedLayout.trans ((TypedOp.operandLayout op _ st _).trans layout))⟩⟩
  rename_i infer
  cases i with
  | zero => rw [Check.pairAt] at run; contradiction
  | succ i =>
    have checked := pairOrder run
    have edge {left u x w} (pos : PairPosition i before l r left u x w) :
        ValuePath rs cx i u x w (equalityFuel cx l r n left) :=
      .typedOrder parent kind plain infer atomic checked pos
    have reverse {y b w x} (order : RightFirst before l r y w)
        (rhs : (Check.exprAt i r none).run before = .ok (y,b))
        (lhs : (Check.exprAt i l w).run b = .ok (x,after))
        (same : LayoutEq x.ty y.ty) (joined : LayoutEq p.ty x.ty) :
        Frame st after Γ cx ∧ 0 < n-3 ∧ ∀ τ, Front.lay st Front.layDepth p.ty = some τ →
          Compared (equalityFuel cx l r n true) Φ Γ cx l τ ∧
          Compared (n-3) Φ Γ cx r τ := by
      have rp := edge (.rhs order rhs)
      obtain ⟨mid,right⟩ := go.typedFull (by omega) recording rp frame rhs
      obtain ⟨done,left⟩ := go.typedFull (by omega) recording (edge (.inferred order rhs)) mid lhs
      refine ⟨done,(go.budget rp).2.1,?_⟩
      intro τ lay
      rw [joined] at lay
      exact ⟨left _ lay,right _ ((same st _).symm.trans lay)⟩
    cases checked with
    | inferred order rhs lhs =>
      obtain ⟨_,_,_,_,trace⟩ := traceExpr lhs
      exact reverse order rhs lhs (fun _ _ => trace.expectedLayout) (fun _ _ => rfl)
    | literal order rhs lhs join =>
      have last := joinedState join
      subst after
      exact reverse order rhs lhs (fun _ _ => (joinedLayout join _ _).symm) (joinedLeftLayout join)
    | left order lhs rhs =>
      obtain ⟨mid,left⟩ := go.typedFull (by omega) recording (edge (.lhs order)) frame lhs
      obtain ⟨done,same,pos,right⟩ := go.typedSibling (by omega) kind recording parent plain
        (.head atomic infer order lhs) mid rhs
      refine ⟨done,pos,?_⟩
      intro τ lay
      rw [same] at lay
      exact ⟨left _ lay,right _ lay⟩

theorem Descent.typedNext {actual a p q} (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (kind : TypedOp op) (recording : LayoutRecording rs cx)
    (parent : VisitPath rs cx actual (i+5) before (.mk (.binary op l r) sp) want n)
    (plain : cx.wantAtRec cx.unit sp = none) (prev : TypedOp.Spine op i want before l v a)
    (frame : Frame st a Γ cx)
    (run : (TypedOp.next op i want v r).run a = .ok ((p,q),after)) :
    Frame st after Γ cx ∧ LayoutEq p.ty v.ty ∧ 0 < n-3 ∧
      ∀ τ, Front.lay st Front.layDepth v.ty = some τ → Compared (n-3) Φ Γ cx r τ := by
  unfold TypedOp.next at run
  split at run
  · rename_i keep
    obtain ⟨_,_,rhs,last⟩ := BodyHistory.bindRun run
    cases last
    have rp := VisitPath.typedRight parent kind plain keep (.inr prev)
    obtain ⟨done,right⟩ := go.typedFull le recording rp frame rhs
    obtain ⟨_,_,_,_,trace⟩ := traceExpr rhs
    exact ⟨done,fun _ _ => rfl,(go.budget rp).2.1,fun _ lay => right _
      (trace.expectedLayout.trans ((TypedOp.operandLayout op _ st _).trans lay))⟩
  · exact go.typedSibling le kind recording parent plain (.later (by assumption) prev) frame run

/-- The prefix produces a frame before the next check. Its layout
is requested only after that check supplies the sibling join. -/
theorem Descent.typedSpine {actual} (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (kind : TypedOp op) (recording : LayoutRecording rs cx)
    (flat : FlatTyped rs cx)
    (tree : TypedOp.Spine op i want before e v after)
    (path : VisitPath rs cx actual (i+5) before e want n) (frame : Frame st before Γ cx)
    (root : actual = true → cx.wantAtRec cx.unit e.sp = none) :
    Frame st after Γ cx ∧ (actual = false → bvAt cx e.sp = none) ∧
      ∀ τ, Front.lay st Front.layDepth v.ty = some τ → Ready n Φ Γ cx e τ := by
  have skipped {l r sp b w v z actual n}
      (p : VisitPath rs cx actual (i+5) b (.mk (.binary op l r) sp) w n)
      (t : TypedOp.Spine op i w b (.mk (.binary op l r) sp) v z)
      (h : actual = true → cx.wantAtRec cx.unit sp = none) :
      cx.wantAtRec cx.unit sp = none ∧ (actual = false → bvAt cx sp = none) := by
    cases actual
    · exact ⟨(flat p kind t).1,fun _ => (flat p kind t).2⟩
    · exact ⟨h rfl,nofun⟩
  induction tree generalizing n actual with
  | start atomic pair combine =>
    obtain ⟨plain,miss⟩ := skipped path (.start atomic pair combine) root
    obtain ⟨rfl,same,form⟩ := TypedOp.values kind combine
    obtain ⟨done,pos,values⟩ := go.typedFirst le kind recording path plain atomic frame pair
    refine ⟨done,miss,?_⟩
    intro τ layout
    rw [same] at layout
    obtain ⟨⟨read,left⟩,right⟩ := values τ layout
    apply readyOfValue (by rintro ⟨_,h⟩; contradiction)
    exact typedBinary (form _ _ layout) plain pos (.inl read) left right
  | extend prev pair combine ih =>
    obtain ⟨plain,miss⟩ := skipped path (.extend prev pair combine) root
    obtain ⟨rfl,same,form⟩ := TypedOp.values kind combine
    obtain ⟨mid,skip,left⟩ := ih (.typedPrefix path kind plain prev) nofun
    obtain ⟨done,joined,pos,right⟩ := go.typedNext le kind recording path plain prev mid pair
    refine ⟨done,miss,?_⟩
    intro τ layout
    rw [same] at layout
    have shape := form _ _ layout
    rw [joined] at layout
    apply readyOfValue (by rintro ⟨_,h⟩; contradiction)
    exact typedBinary shape plain pos (.inr (skip rfl)) (left _ layout) (right _ layout)

theorem Descent.typedTerm (go : Descent rs d Φ Γ cx)
    (kind : TypedOp op) (recording : LayoutRecording rs cx)
    (flat : FlatTyped rs cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.binary op l r) sp) want n)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) sp) want).run before = .ok (v,after))
    (layout : Front.lay st Front.layDepth v.ty = some τ) :
    ∃ z, tr n Φ Γ cx (.mk (.binary op l r) sp) = .ok ⟨τ,z⟩ := by
  obtain ⟨i,rfl,tree⟩ := TypedOp.recover kind run
  exact ((go.typedSpine (by omega) kind recording flat tree path frame
    (fun _ => plain)).2.2 τ layout).1

end

theorem Descent.negativeTerm {x : SExpr}
    (go : Descent rs d Φ Γ cx) (plain : cx.wantAtRec cx.unit sp = none)
    (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.unary .neg x) sp) want (n+1))
    (run : (Check.exprBodyAt (d+1) (.mk (.unary .neg x) sp) want).run before = .ok (v,after))
    (layout : Front.lay st Front.layDepth v.ty = some τ)
    (read : RecordedLayout cx sp τ) (recording : LayoutRecording rs cx) :
    ∃ t, tr (n+1) Φ Γ cx (.mk (.unary .neg x) sp) = .ok ⟨τ,t⟩ := by
  obtain ⟨shape,arg⟩ := negativeLayout (negativeRun run) layout
  unfold RecordedLayout at read
  rw [tr.eq_def]
  rcases shape with rfl | ⟨sign,width,rfl⟩ <;> simp only [plain,bvAt,read]
  · split
    · exact ⟨_,rfl⟩
    · rename_i other
      have notInt : ∀ k, x.k ≠ .int k := by
        cases x with
        | mk kind s => intro k eq; cases eq; exact other _ _ rfl
      obtain ⟨a,u,child,lay⟩ := arg notInt
      have p := VisitPath.minus path plain child notInt
      have noSuffix : ∀ t, x.k ≠ .bitVec t := by
        intro text eq
        obtain ⟨_,_,_,_,trace⟩ := traceExpr child
        cases x with
        | mk kind s =>
          cases eq
          obtain ⟨_,_,bad⟩ := trace.bitLayout lay
          cases bad
      have cost : minusCost x = 2 := by
        unfold minusCost
        split
        · rename_i eq; exact False.elim (noSuffix _ eq)
        · rfl
      rw [cost] at p
      have pos := (go.budget p).2.1
      obtain ⟨_,lt⟩ := go.child (Nat.le_refl _) p frame child (fun _ _ _ _ => lay)
      have term := intAt lt
      rw [show n+1-2+1 = n by omega] at term
      simp only [term]; exact ⟨_,rfl⟩
  · split
    · have valid := PathBudget.digits go.budget path
      simp only [BodyLimits.validLiteral,BodyLimits.fitsMagnitude,bvAt,read,Bool.and_eq_true,↓reduceIte] at valid
      simp [bvLitAt,checkedBvLit,valid.1,valid.2,Bind.bind,Except.bind,pure,Except.pure]
    · obtain ⟨_,_,child,lay⟩ := arg (by simp [_root_.Surface.Expr.k])
      have p := VisitPath.minus path plain child (by simp [_root_.Surface.Expr.k])
      obtain ⟨j,_,_,rfl,trace⟩ := traceExpr child
      have body := trace.body
      cases j with
      | zero => rw [Check.exprBodyAt] at body; contradiction
      | succ j =>
        obtain ⟨sg,w,ty⟩ := bitRun body
        obtain ⟨_,eq,childRead⟩ := scalarRead (t := .bv sg w) recording p (.full trace)
          frame.finalState (go.budget p).1 (by rw [ty]; rfl)
        rw [trace.resultEq,ty,eq] at lay
        cases lay
        simp only [RecordedLayout,_root_.Surface.Expr.sp] at childRead
        obtain ⟨_,valid⟩ := parsedMagnitude (c := cx) (by rw [bvAt,childRead]) (PathBudget.digits go.budget p)
        rw [valid]
        simp only [Bind.bind,Except.bind]
        split <;> exact ⟨_,rfl⟩
    · rename_i otherInt other
      have notInt : ∀ k, x.k ≠ .int k := by
        cases x with
        | mk kind s => intro k eq; cases eq; exact otherInt _ _ rfl
      obtain ⟨_,_,child,lay⟩ := arg notInt
      have p := VisitPath.minus path plain child notInt
      have cost : minusCost x = 2 := by
        unfold minusCost
        cases x with
        | mk kind s =>
          simp only [_root_.Surface.Expr.k]
          split
          · exact False.elim (other _ _ rfl)
          · rfl
      rw [cost] at p
      have pos := (go.budget p).2.1
      obtain ⟨_,lt⟩ := go.child (Nat.le_refl _) p frame child (fun _ _ _ _ => lay)
      obtain ⟨_,term⟩ := bvArgument lt
      rw [show n+1-2+1 = n by omega] at term
      simp only [term]; exact ⟨_,rfl⟩

/-- A component reads the tuple's field list through checkTy. A
layout alone cannot distinguish a singleton tuple from its element. -/
def BaseRecording (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop :=
  ∀ {i b x n y z}, ValuePath rs c i b x none n →
    (Check.exprAt i x none).run b = .ok (y,z) →
    (∃ cs, y.ty = .tuple cs) →
    c.tyAtRec c.unit x.sp = some y.ty

theorem TypeHistory.bases (history : TypeHistory rs cx)
    (selected : BodyLimits.roots st = .ok rs) (budget : PathBudget rs cx) :
    BaseRecording rs cx := by
  rintro i b x n y z path child ⟨cs,ty⟩
  apply history.unhinted selected budget path child
  rw [ty]
  intro can
  contradiction

theorem componentValue {x : SExpr} {j : Nat} {js cs ts} {base : Tm Φ Γ (Front.tupTy ts)}
    (plain : cx.wantAtRec cx.unit sp = none)
    (recorded : cx.tyAtRec cx.unit x.sp = some (.tuple cs))
    (mapped : cs.mapM cx.lay = .ok ts) (item : ts[j]? = some τ)
    (translated : trAt n Φ Γ cx (Front.tupTy ts) x = .ok base) :
    ∃ a, tr (n+1) Φ Γ cx (.mk (.component x j js) sp) = .ok ⟨τ,a⟩ := by
  rw [tr,plain]
  simp only [Cx.checkTy,recorded,Bind.bind,Except.bind,Pure.pure,Except.pure,mapped,translated]
  exact fieldAt item base

theorem Descent.componentTerm {x : SExpr} {j : Nat} {js}
    (go : Descent rs d Φ Γ cx) (recording : BaseRecording rs cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.component x j js) sp) want (n+1))
    (run : (Check.exprBodyAt (d+1) (.mk (.component x j js) sp) want).run before =
      .ok (v,after)) :
    ∃ σ, Front.lay st Front.layDepth v.ty = some σ ∧
      ∃ a, tr (n+1) Φ Γ cx (.mk (.component x j js) sp) = .ok ⟨σ,a⟩ := by
  obtain ⟨base,cs,child,ty,item⟩ := componentRun run
  have p := VisitPath.component path plain
  have read := recording p child ⟨cs,ty⟩
  obtain ⟨site,pos,_⟩ := go.budget p
  obtain ⟨ρ,layout⟩ := siteLayout site read
  rw [ty] at read layout
  obtain ⟨ts,σ,rfl,mapped,atIndex,field⟩ := projectionLayout layout item
  rw [frame.finalState] at layout field
  have ready := go.ready (Nat.le_refl _) p frame child (τ := Front.tupTy ts)
    (fun _ _ _ _ => ty.symm ▸ layout)
  obtain ⟨_,term⟩ := ready.2
  rw [show n-1+1 = n by omega] at term
  exact ⟨σ,field,componentValue plain read mapped atIndex term⟩

/-- A hit needs stability of the owner's row. A miss records a
derived call at the field name. -/
def FieldRecording (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop :=
  ∀ {i b x f s w n raw z base m owner fs},
    ValuePath rs c (i+3) b (.mk (.field x f) s) w (n+1) →
    (Check.exprBodyAt (i+1) (.mk (.field x f) s) w).run b = .ok (raw,z) →
    (Check.exprAt i x none).run b = .ok (base,m) →
    base.ty = .def_ owner → m.types[owner]!.kind = .struct fs →
    if (fs.find? (·.name == f.text)).isSome then
      UnlistedRows m c.st (.def_ owner)
    else ResolutionAt c f.span z

/-- Recover the first declared slot and its layout from the base check
and the field lookup. An absent effective resolution excludes a derived
call because that branch writes the function key. -/
theorem Descent.storedTerm {x : SExpr} {f : Ident}
    (go : Descent rs d Φ Γ cx) (history : TypeHistory rs cx) (fields : FieldRecording rs cx)
    (plain : cx.wantAtRec cx.unit sp = none) (stored : cx.resAtRec cx.unit f.span = none)
    (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.field x f) sp) want (n+1))
    (run : (Check.exprBodyAt (d+1) (.mk (.field x f) sp) want).run before = .ok (v,after)) :
    ∃ σ, Front.lay st Front.layDepth v.ty = some σ ∧
      ∃ a, tr (n+1) Φ Γ cx (.mk (.field x f) sp) = .ok ⟨σ,a⟩ := by
  obtain ⟨base,m,owner,fs,child,ty,kind,finish⟩ := fieldRun run
  have record := fields path run child ty kind
  cases finish with
  | derived miss lookup write =>
    simp only [miss,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at record
    have resolved := record.read (path.bodyRecording go.selected run) write
    rw [stored] at resolved
    contradiction
  | stored hit result _ =>
    simp only [hit,Option.isSome_some,↓reduceIte] at record
    have global := (path.facts go.selected).toGlobalCtors.later (((BodyHistory.Pass.step d).exprAt _ _).tables child)
    rw [← frame.finalState] at global
    obtain ⟨name,decl⟩ := (global.retains record).declaration kind (by intro bad; contradiction)
    have visible : cx.st.opaqueTys.contains owner = false := by rw [frame.finalState,path.noOpaque]; rfl
    have edge := VisitPath.stored path plain stored
    have read := history.unhinted go.selected go.budget edge child (by rw [ty]; intro can; contradiction)
    obtain ⟨site,room,_⟩ := go.budget edge
    obtain ⟨ρ,layout⟩ := siteLayout site read
    rw [ty] at read layout
    obtain ⟨ts,σ,i,rfl,mapped,index,item,field⟩ := storedLayout visible decl layout hit
    rw [frame.finalState] at layout field
    obtain ⟨term,baseTr⟩ := (go.ready (Nat.le_refl _) edge frame child (τ := Front.tupTy ts)
      (fun _ _ _ _ => ty.symm ▸ layout)).2
    rw [show n-1+1 = n by omega] at baseTr
    obtain ⟨_,slot⟩ := fieldAt item term
    have checked : cx.checkTy x.sp = .ok (.def_ owner) := by rw [Cx.checkTy,read]; rfl
    have ordinary : readsHandler cx (.def_ owner) = .ok () := by
      simp only [readsHandler,visible,Bool.false_eq_true,↓reduceIte]; rfl
    have shape : cx.structFields (.def_ owner) = .ok fs := by rw [Cx.structFields,decl]; rfl
    exact ⟨σ,by rw [result]; exact field,_,BodyRecords.storedField plain checked ordinary
      shape mapped index baseTr slot⟩

theorem indexValue {x key : SExpr} {σ κ} {a : Tm Φ Γ σ} {b : Tm Φ Γ κ}
    (plain : cx.wantAtRec cx.unit sp = none) (dom : Target τ σ κ)
    (base : tr n Φ Γ cx x = .ok ⟨σ,a⟩) (arg : trAt n Φ Γ cx κ key = .ok b) :
    ∃ z, tr (n+1) Φ Γ cx (.mk (.index x key) sp) = .ok ⟨τ,z⟩ := by
  rw [tr,plain]
  cases dom <;> simp [base,arg,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]

theorem Descent.indexTerm {x key : SExpr}
    (go : Descent rs d Φ Γ cx) (recording : LayoutRecording rs cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.index x key) sp) want (n+1))
    (run : (Check.exprBodyAt (d+1) (.mk (.index x key) sp) want).run before = .ok (v,after))
    (target : Front.lay st Front.layDepth v.ty = some τ) :
    ∃ z, tr (n+1) Φ Γ cx (.mk (.index x key) sp) = .ok ⟨τ,z⟩ := by
  obtain ⟨base,a,k,arg,child,dom,check⟩ := indexRun run
  have p := VisitPath.indexed path plain
  obtain ⟨j,_,_,rfl,trace⟩ := traceExpr child
  obtain ⟨σ,layout,_,⟨_,term⟩,_⟩ := go.compared (by omega) recording p frame (.full trace)
  obtain ⟨κ,keyType,kind⟩ := dom.layout layout target
  have pos := (go.budget p).2.1
  cases n with
  | zero => contradiction
  | succ n =>
    have argument : ∃ b, trAt (n+1) Φ Γ cx κ key = .ok b := by
      by_cases lit : BVLiteral κ key
      · exact lit.argument (go.bounds.index path plain child dom keyType check lit)
      have q := VisitPath.indexKey path plain child dom keyType lit
      have next := frame.transport (exprPreserves child)
      exact (go.ready (Nat.le_refl _) q next check
        (fun _ _ _ trace => trace.expectedLayout.trans keyType)).2
    obtain ⟨_,argTerm⟩ := argument
    exact indexValue plain kind term argTerm

/-- A direct occurrence has the intrinsic layout even when the
effective type entry changed during the rest of the checker run. -/
theorem BodyUse.directRead (h : BodyUse rs d before e want v after result out n Φ Γ cx τ)
    (recording : LayoutRecording rs cx) (layout : Front.lay st Front.layDepth v.ty = some τ) :
    RecordedLayout cx e.sp τ := by
  obtain ⟨σ,lay,read⟩ := finishRead recording h.path h.finish h.finalState h.site
  rw [layout] at lay
  cases lay
  exact read

/-- The collection rules read the layout through tyAt. They never
inspect the source type that produced it. -/
theorem collectionRead (read : RecordedLayout cx sp τ) : cx.tyAt sp = .ok τ := by
  unfold RecordedLayout at read
  unfold Cx.tyAt Cx.checkTy
  cases eq : cx.tyAtRec cx.unit sp with
  | none => rw [eq] at read; contradiction
  | some t =>
    rw [eq] at read
    change Front.lay cx.st Front.layDepth t = some τ at read
    change cx.lay t = _
    rw [Cx.lay,read]
    rfl

private theorem boundAt {x : Var} (hit : Γ x = some τ) :
    varAt (Φ := Φ) (Γ := Γ) x τ = .ok ⟨.var x,.var hit⟩ := by
  rw [varAt,variableRead hit]
  simp [Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast] <;> rfl

theorem ArmWork.plan {t : Check.Ty} {σ : Ty} {arms} {s : Tm Φ Γ σ}
    (work : ArmWork Φ Γ cx t τ k arms s) (layout : Front.lay cx.st Front.layDepth t = some σ) :
    ArmPlan Φ Γ cx t τ k arms s := by
  unfold ArmWork at work
  split at work
  · change some Ty.bool = some σ at layout
    cases layout
    have hit : Γ.extend (cx.temp "ms") .bool (cx.temp "ms") = some .bool := by simp [TyEnv.extend]
    exact .ordered rfl (work.ordered (ino := fun _ => varAt (cx.temp "ms") .bool) (boundAt hit))
  · exact work

/-- The arm proof receives the original checker schedule and the exact
term of the scrutinee. Only a recorded narrowing to Nat may change
the checked type, and the common layout is retained either way. -/
def MatchBranches (d n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty)
    (b : St) (x : SExpr) (arms : List Arm) (sp : Span) (w : Option Check.Ty) (v : V) (z : St) :
    Prop :=
  ∀ {k y a t σ} {s : Tm Φ Γ σ}, n = k+1 →
    (Check.exprAt d x none).run b = .ok (y,a) → ArmSchedule d arms y.ty sp a w v z →
    (t = y.ty ∨ (Check.narrowsToNat y.ty .nat = true ∧ t = .nat)) →
    c.checkTy x.sp = .ok t → Front.lay c.st Front.layDepth t = some σ →
    tr (k+1) Φ Γ c x = .ok ⟨σ,s⟩ → ArmPlan Φ Γ c t τ k arms s

/-- A change of context requires an actual match arm and its visited
body. The checker depth decreases independently of this scope change. -/
structure ScopedDescent (rs : BodyLimits.RequestRoots st) (d : Nat) (Φ : FnTyEnv)
    (Γ : TyEnv) (c : Cx) : Prop extends Descent rs d Φ Γ c where
  arm : ∀ {t σ arms p e k cx i b w}, ArmContext c t σ arms p e (k+1) cx →
    ValuePath rs cx i b e w k → ∀ Δ, Descent rs d Φ Δ cx

/-- The residual checker facts involve no translated scrutinee or
branch terms. Flat binding correspondence is needed only on a name hit. -/
def PatternHistory (d n : Nat) (c : Cx) (b : St) (x : SExpr) (arms : List Arm)
    (sp : Span) (w : Option Check.Ty) (v : V) (z : St) : Prop :=
  ∀ {k y a t}, n = k+1 →
    (Check.exprAt d x none).run b = .ok (y,a) → ArmSchedule d arms y.ty sp a w v z →
    (t = y.ty ∨ (Check.narrowsToNat y.ty .nat = true ∧ t = .nat)) →
    c.checkTy x.sp = .ok t →
    PatternFacts c d arms y.ty v.ty a w k

/-- Every translation of an arm body uses its original checker input,
even when reached through an alternative or a repeated wildcard. -/
theorem ScopedDescent.matchBranches {x : SExpr} {arms : List Arm}
    (descend : ScopedDescent rs d Φ Γ cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.match_ x arms) sp) want (n+1))
    (resultLayout : Front.lay st Front.layDepth v.ty = some τ)
    (history : PatternHistory d n cx before x arms sp want v after) :
    MatchBranches d n Φ Γ cx τ before x arms sp want v after := by
  intro k y a t σ s fuel child schedule origin recorded layout translated
  subst n
  have go := descend.toDescent
  have facts := history rfl child schedule origin recorded
  have visible : ∀ i, t = .def_ i → cx.st.opaqueTys.contains i = false := by
    intro i _
    rw [frame.finalState,path.noOpaque]
    rfl
  obtain ⟨rows,flat⟩ := facts.history schedule origin
  have scan : ArmScan cx t k arms := (go.budget path).2.2.2 plain k t rfl recorded
  have start := frame.transport (exprPreserves child)
  have scrutinee : Front.lay cx.st Front.layDepth y.ty = some σ := by
    rcases origin with rfl | ⟨narrow,rfl⟩
    · exact layout
    · cases eq : y.ty <;> rw [eq] at narrow <;> first | contradiction | exact layout
  have body : ∀ {p e u m hint fuel j Δ c'},
      RowAt d arms y.ty v.ty a want p e u m hint →
      ArmContext cx t σ arms p e fuel c' → fuel ≤ k → BodyLimits.AtTypeScan j cx fuel e →
      Frame st m Δ c' → ∃ b, trAt fuel Φ Δ c' τ e = .ok b := by
    intro p e u m hint fuel j Δ c' row scope paid scanned here
    obtain ⟨r,last,run,lay⟩ := row.body
    have target := (lay st Front.layDepth).trans resultLayout
    cases fuel with
    | zero => contradiction
    | succ n =>
      by_cases lit : BVLiteral τ e
      · exact lit.argument (descend.bounds.arm path plain child schedule recorded layout row scope scanned run target lit)
      have visit := VisitPath.arm path plain child schedule recorded layout row scope
        ⟨scanned,Nat.lt_succ_of_le paid⟩ run target lit
      exact ((descend.arm scope visit Δ).ready (Nat.le_refl _) visit here run (fun _ _ _ _ => target)).2
  refine scan.plan visible layout ?_ ?_ s
  · intro queue
    apply queue.orderedWithin
    intro q e fuel j fromArms single pat scanned
    obtain ⟨paid,p,asp,mem,choice⟩ := fromArms
    obtain ⟨u,m,hint,row⟩ := schedule.atArm mem
    obtain ⟨r,test,cond,lets,here⟩ := rows.prepare (Φ := Φ) path.matchScope start row choice single origin scrutinee pat
    exact ⟨r,test,cond,boundLets lets (body row (.ordered choice test) (Nat.le_of_succ_le_succ paid) scanned here)⟩
  · intro cs names known Δ ctor ts binds e j env inTable fields pick scanned
    obtain ⟨p,u,m,hint,z,row,writes,exports⟩ := flat names known inTable pick
    obtain ⟨_,_,_,_,_,_,pre,_,entered⟩ := row.start
    have opened := (start.transport pre.restore).entered entered
    let role := if binds.isEmpty then "ignore" else "p"
    have kind : role = "ignore" ∨ role = "p" := by unfold role; split <;> simp
    have held := opened.held path.matchScope (env.keep path.matchScope role kind (Front.tupTy ts))
    have read : Δ.extend (generated role) (Front.tupTy ts) (generated role) =
        some (Front.tupTy ts) := by simp [TyEnv.extend]
    obtain ⟨ready,installed,same⟩ := writes.install (Φ := Φ) fields held path.matchScope.separate read
    have post := exports.frame installed
    have scopedBody := body row (.flat names inTable pick) (Nat.le_refl _) scanned
      ⟨post.scope,same.trans frame.finalState,post.unit,post.owner,post.recording,
        row.mode.trans opened.ordinary⟩
    refine ⟨binds,e,ts,pick,fields,?_⟩
    dsimp only
    rw [show (if binds.isEmpty then generated "ignore" else generated "p") = generated role by
      unfold role; split <;> rfl]
    exact boundLets ready scopedBody

theorem Descent.matchTerm {x : SExpr} {arms : List Arm}
    (go : Descent rs d Φ Γ cx) (history : TypeHistory rs cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.match_ x arms) sp) want (n+1))
    (run : (Check.exprBodyAt (d+1) (.mk (.match_ x arms) sp) want).run before = .ok (v,after))
    (read : RecordedLayout cx sp τ)
    (branches : MatchBranches d n Φ Γ cx τ before x arms sp want v after) :
    ∃ t, tr (n+1) Φ Γ cx (.mk (.match_ x arms) sp) = .ok ⟨τ,t⟩ := by
  obtain ⟨y,a,checked,schedule⟩ := matchRun run
  have p := VisitPath.scrutinee path plain
  obtain ⟨site,pos,_⟩ := go.budget p
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  obtain ⟨j,raw,mid,rfl,trace⟩ := traceExpr checked
  obtain ⟨_,inner,_⟩ := trace.continuation
  have slot := innerSlot inner
  have written := history p inner
  have recording := p.innerRecording go.selected inner
  obtain ⟨t,hit,same⟩ := written.layout (st := st) recording site slot
  have origin : t = y.ty ∨ (Check.narrowsToNat y.ty .nat = true ∧ t = .nat) := by
    rw [trace.resultEq]
    rcases written.read recording site slot with direct | ⟨narrow,changed⟩
    · exact .inl (Option.some.inj (hit.symm.trans direct))
    · exact .inr ⟨narrow,Option.some.inj (hit.symm.trans changed)⟩
  obtain ⟨σ,layout⟩ := siteLayout site hit
  have checkTy : cx.checkTy x.sp = .ok t := by rw [Cx.checkTy,hit]; rfl
  obtain ⟨s,child⟩ := go.child (Nat.le_refl _) p frame checked (τ := σ) (by
    intro _ _ _ _
    rw [trace.resultEq]
    rw [frame.finalState,same] at layout
    exact layout)
  have work := branches rfl checked schedule origin checkTy layout child
  exact work.translate plain (collectionRead read) checkTy child

/-- Only the subset branch re-enters the left operand at greater
temporary depth, under the binding for the evaluated right set. -/
def SubsetLeft (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (l : SExpr) : Prop :=
  ∀ t, Compared n Φ Γ c l (.set t) →
    ∃ a, trAt (n+1) Φ (Γ.extend (c.temp "subsetS") (.set t)) c.deeper (.set t) l = .ok a

/-- Both generated reads are well typed in the body of the universal.
The bound element cannot shadow the temporary holding the right set. -/
theorem subsetBinary {t : Ty} (plain : cx.wantAtRec cx.unit sp = none)
    (lhs : Compared k Φ Γ cx l (.set t)) (rhs : Compared k Φ Γ cx r (.set t))
    (under : SubsetLeft k Φ Γ cx l) :
    ∃ z, tr (k+3) Φ Γ cx (.mk (.binary .le l r) sp) = .ok ⟨.bool,z⟩ := by
  obtain ⟨a,left⟩ := under t lhs
  have lookup := collectionRead lhs.1
  obtain ⟨rl,_⟩ := lhs
  obtain ⟨rr,_,b,right⟩ := rhs
  unfold RecordedLayout at rl rr
  have no : (bvAt cx l.sp <|> bvAt cx r.sp) = none := by rw [bvAt,bvAt,rl,rr]; rfl
  have distinct : cx.temp "subsetS" ≠ cx.temp "subsetX" := by
    simp [Cx.temp,generated,String.append_left_inj]; decide
  let inner := (Γ.extend (cx.temp "subsetS") (.set t)).extend (cx.temp "subsetX") t
  have hx : inner (cx.temp "subsetX") = some t := by simp [inner,TyEnv.extend]
  have hs : inner (cx.temp "subsetS") = some (.set t) := by simp [inner,TyEnv.extend,distinct]
  rw [tr,plain,trBinary]
  simp only [no,lookup,right,left,boundAt hx,boundAt hs,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨_,rfl⟩

/-- Equality infers its left type except at a fixed width. All
ordering operators translate both operands at a known layout. -/
def comparisonExpected (op : _root_.Surface.BinaryOp) (fixed : Bool) : Bool :=
  match op with
  | .eq | .ne => fixed
  | _ => true

/-- Equality alone uses an unhinted left value at integer layout.
In particular an immediate bit-vector literal need only supply trAt. -/
def ComparisonArgument (atType : Bool) (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv)
    (c : Cx) (x : SExpr) (σ : Ty) : Prop :=
  if atType then ∃ a, trAt n Φ Γ c σ x = .ok a else ∃ a, tr n Φ Γ c x = .ok ⟨σ,a⟩

set_option maxHeartbeats 1200000 in
theorem NumericComparison.term {fixed : Bool} {σ : Ty} {b : Tm Φ Γ σ}
    (kind : NumericComparison op) (plain : cx.wantAtRec cx.unit sp = none)
    (source : ∃ u, scalar u = some t) (layout : Front.lay st Front.layDepth t = some σ)
    (rl : RecordedLayout cx l.sp σ) (rr : RecordedLayout cx r.sp σ)
    (width : fixed = (bvAt cx l.sp <|> bvAt cx r.sp).isSome)
    (lhs : ComparisonArgument (comparisonExpected op fixed) (k+1) Φ Γ cx l σ)
    (rhs : trAt (k+1) Φ Γ cx σ r = .ok b) :
    ∃ z, tr (k+3) Φ Γ cx (.mk (.binary op l r) sp) = .ok ⟨.bool,z⟩ := by
  subst fixed
  have lookup := collectionRead rl
  unfold RecordedLayout at rl rr
  rcases scalarShape source layout with ⟨_,rfl⟩ | ⟨s,w,rfl⟩
  · have no : (bvAt cx l.sp <|> bvAt cx r.sp) = none := by rw [bvAt,bvAt,rl,rr]; rfl
    rw [no] at lhs
    rcases kind with cmp | equal | rfl
    · have left : ∃ a, trAt (k+1) Φ Γ cx .int l = .ok a := by cases cmp <;> exact lhs
      obtain ⟨_,left⟩ := left
      cases cmp <;> rw [tr,plain,trBinary] <;> simp only [no,left,rhs] <;> exact ⟨_,rfl⟩
    · have left : ∃ a, tr (k+1) Φ Γ cx l = .ok ⟨.int,a⟩ := by cases equal <;> exact lhs
      obtain ⟨_,left⟩ := left
      cases equal <;> rw [tr,plain,trBinary] <;>
        simp only [no,left,rhs,Bind.bind,Except.bind,Pure.pure,Except.pure] <;> exact ⟨_,rfl⟩
    · obtain ⟨_,left⟩ : ∃ a, trAt (k+1) Φ Γ cx .int l = .ok a := lhs
      rw [tr,plain,trBinary]
      simp only [no,lookup,left,rhs,Bind.bind,Except.bind,Pure.pure,Except.pure]
      exact ⟨_,rfl⟩
  · have bits : (bvAt cx l.sp <|> bvAt cx r.sp) = some (s,w) := by rw [bvAt,rl]; rfl
    rw [bits] at lhs
    have atType : comparisonExpected op (some (s,w)).isSome = true := by cases op <;> rfl
    rw [atType] at lhs
    obtain ⟨_,left⟩ : ∃ a, trAt (k+1) Φ Γ cx (.bv s w) l = .ok a := lhs
    rcases kind with cmp | equal | rfl
    · cases cmp <;> rw [tr,plain,trBinary] <;> simp only [bits,left,rhs] <;> exact ⟨_,rfl⟩
    · cases equal <;> rw [tr,plain,trBinary] <;>
        simp only [bits,left,rhs,Bind.bind,Except.bind,Pure.pure,Except.pure] <;> exact ⟨_,rfl⟩
    · rw [tr,plain,trBinary]
      simp only [bits,left,rhs]
      exact ⟨_,rfl⟩

theorem lessBinary {σ : Ty} (plain : cx.wantAtRec cx.unit sp = none)
    (shape : (∃ u, scalar t = some u) ∨ ∃ u, t = .set u)
    (layout : Front.lay st Front.layDepth t = some σ)
    (lhs : Compared k Φ Γ cx l σ) (rhs : Compared k Φ Γ cx r σ)
    (under : SubsetLeft k Φ Γ cx l) :
    ∃ z, tr (k+3) Φ Γ cx (.mk (.binary .le l r) sp) = .ok ⟨.bool,z⟩ := by
  rcases shape with ⟨u,h⟩ | ⟨u,rfl⟩
  · obtain ⟨rl,_,left⟩ := lhs
    obtain ⟨rr,_,_,right⟩ := rhs
    rw [scalarLayout h] at layout
    exact NumericComparison.term (.inr (.inr rfl)) plain ⟨_,h⟩ layout rl rr rfl left right
  · obtain ⟨_,rfl,_⟩ := setLayout layout
    exact subsetBinary plain lhs rhs under

/-- The left operand always runs through exprAt, even when its
sibling supplied the expectation. Recover its exact input state and
the result layout after the sibling join. -/
theorem Descent.subsetLeft {p q a σ} (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (i+6) before (.mk (.binary .le l r) sp) want n)
    (order : PairOrder i before l r p q a)
    (layout : Front.lay st Front.layDepth p.ty = some σ)
    (read : RecordedLayout cx l.sp σ)
    (under : ∀ {j b w k}, ValuePath rs cx.deeper j b l w k → ∀ Δ, Descent rs d Φ Δ cx.deeper) :
    SubsetLeft (n-3) Φ Γ cx l := by
  intro t compared
  have eq := compared.1
  unfold RecordedLayout at read eq
  rw [read] at eq
  cases eq
  have source : ∃ b w v z, PairPosition i before l r true b l w ∧ Frame st b Γ cx ∧
      (Check.exprAt i l w).run b = .ok (v,z) ∧ LayoutEq p.ty v.ty := by
    cases order with
    | inferred first rhs lhs =>
      exact ⟨_,_,_,_,.inferred first rhs,frame.transport (exprPreserves rhs),lhs,fun _ _ => rfl⟩
    | literal first rhs lhs join =>
      exact ⟨_,_,_,_,.inferred first rhs,frame.transport (exprPreserves rhs),lhs,joinedLeftLayout join⟩
    | left first lhs rhs =>
      obtain ⟨_,_,_,rfl,_⟩ := traceExpr lhs
      rw [Check.pairRhsAt.eq_def] at rhs
      obtain ⟨_,_,_,join⟩ := BodyHistory.bindRun rhs
      exact ⟨_,_,_,_,.lhs first,frame,lhs,joinedLeftLayout join⟩
  obtain ⟨b,w,v,z,pos,here,run,joined⟩ := source
  have visit := VisitPath.subset path plain order pos run (collectionRead compared.1)
  have actual : Front.lay st Front.layDepth v.ty = some (.set t) :=
    (joined st _).symm.trans layout
  exact ((under visit _).ready le visit (here.temporary path.subsetSpace) run
    (fun _ _ _ _ => actual)).2

theorem Descent.lessTerm (go : Descent rs d Φ Γ cx) (recording : LayoutRecording rs cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.binary .le l r) sp) want n)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary .le l r) sp) want).run before = .ok (v,after))
    (under : ∀ {j b w k}, ValuePath rs cx.deeper j b l w k → ∀ Δ, Descent rs d Φ Δ cx.deeper) :
    v.ty = .bool ∧ ∃ t, tr n Φ Γ cx (.mk (.binary .le l r) sp) = .ok ⟨.bool,t⟩ := by
  obtain ⟨ty,i,_,_,_,rfl,order,shape⟩ := lessRun run
  obtain ⟨enough,σ,layout,left,right⟩ :=
    go.comparisonPair (by omega) (.inr rfl) recording plain frame path order
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  have lifted := go.subsetLeft (by omega) plain frame path order layout left.1 under
  exact ⟨ty,lessBinary (k := k) plain shape layout left right lifted⟩

theorem Descent.argument (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (pos : SlotPath rs cx i before e want n) (frame : Frame st before Γ cx)
    (run : (Check.exprAt i e want).run before = .ok (v,after))
    (layout : Front.lay st Front.layDepth v.ty = some τ) (fuel : 0 < n) :
    Frame st after Γ cx ∧ ∃ a, trAt n Φ Γ cx τ e = .ok a := by
  refine ⟨frame.transport (exprPreserves run),?_⟩
  cases n with
  | zero => contradiction
  | succ m =>
    by_cases lit : BVLiteral τ e
    · exact lit.argument (go.bounds.slot pos run layout lit)
    obtain ⟨_,_,_,_,_,_,parent,plain,slot⟩ := pos
    have path := VisitPath.argument parent plain slot run layout lit
    exact (go.ready le path frame run (fun _ _ _ _ => layout)).2

/-- Open evaluation obligation for #493. If two different rows produce
the same key, evaluating the literal must fail. This includes computed
keys. The runtime guard introduced in #500 is exercised by the controls.
It is separate from the translation success required by #440. -/
def DuplicateKeyFailure (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx)
    (κ υ : Ty) (xs : List (SExpr × SExpr)) (δ : FnEnv) (ρ : ValEnv) : Prop :=
  ∀ m, trEntries n Φ Γ cx κ υ xs (Tm.mapEmpty κ υ) = .ok m →
    ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j →
    ∀ left right key,
      trAt (n-1-i) Φ Γ cx κ xs[i].1 = .ok left →
      trAt (n-1-j) Φ Γ cx κ xs[j].1 = .ok right →
      evalM elabCfg δ ρ left.e = .ok key →
      evalM elabCfg δ ρ right.e = .ok key →
      evalM elabCfg δ ρ m.e = .err

/-- The value of a guarded map entry needs the same induction
hypothesis under one additional temporary. -/
structure EntryDescent (rs : BodyLimits.RequestRoots st) (d : Nat) (Φ : FnTyEnv) (c : Cx) : Prop where
  space : EntrySpace c
  under : ∀ {b e t n}, ValuePath rs c.deeper d b e t n → ∀ Δ, Descent rs d Φ Δ c.deeper

/-- Translation succeeds at the indicated map type. The induction
tracks checker states, layouts and fuel only. -/
theorem Descent.entries {xs kw vw kt vt κ υ} (go : Descent rs d Φ Γ cx)
    (buffer : EntryDescent rs d Φ cx)
    (rows : Rows d kt vt before xs kw vw after)
    (frame : Frame st before Γ cx) (enough : xs.length < n)
    (sites : ∀ {j s e w}, RowPosition d before xs kw vw j s e w →
      SlotPath rs cx d s e w (n-1-j))
    (guarded : ∀ {j s e w}, RowPosition d before xs kw vw j s e w →
      xs[j]?.map Prod.snd = some e → ValuePath rs cx d s e w (n-1-j-1) →
      ValuePath rs cx.deeper d s e w (n-1-j-1))
    (keys : Front.lay st Front.layDepth kt = some κ)
    (values : Front.lay st Front.layDepth vt = some υ) (acc : Tm Φ Γ (.map κ υ)) :
    ∃ a, trEntries n Φ Γ cx κ υ xs acc = .ok a := by
  induction rows generalizing n acc with
  | nil =>
    cases n with
    | zero => contradiction
    | succ => exact ⟨_,by rw [trEntries]; rfl⟩
  | @cons b a u z k x xs kw vw kv xv key value keyTy valueTy _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [List.length_cons] at enough
      obtain ⟨mid,_,lhs⟩ := go.argument (Nat.le_refl _) (sites .key) frame key
        ((keyTy _ _).trans keys) (by omega)
      obtain ⟨next,_,rhs⟩ := go.argument (Nat.le_refl _) (sites (.value key)) mid value
        ((valueTy _ _).trans values) (by omega)
      have rest := ih (n := n) next (by omega) (fun {j s e w} pos => by
        have later := sites (.later key value pos)
        rwa [show n+1-1-(j+1) = n-1-j by omega] at later) (fun {j s e w} pos hit => by
        have later := guarded (.later key value pos) hit
        rwa [show n+1-1-(j+1) = n-1-j by omega] at later)
      simp only [Nat.add_sub_cancel,Nat.sub_zero] at lhs rhs
      have lifted : ∃ a, trAt n Φ (Γ.extend (cx.temp "entry") (.pair (.map κ υ) κ))
          cx.deeper υ x = .ok a := by
        cases n with
        | zero => omega
        | succ n =>
          by_cases lit : BVLiteral υ x
          · exact lit.argument (go.bounds.slot (sites (.value key)) value ((valueTy _ _).trans values) lit)
          obtain ⟨_,_,_,_,_,_,parent,plain,slot⟩ := sites (.value key)
          have direct := VisitPath.argument parent plain slot value ((valueTy _ _).trans values) lit
          have path := guarded (.value key) rfl direct
          exact ((buffer.under path _).ready (Nat.le_refl _) path (mid.temporary (role := "entry") buffer.space) value
            (fun _ _ _ _ => (valueTy _ _).trans values)).2
      obtain ⟨_,run⟩ := lifted
      have read : (Γ.extend (cx.temp "entry") (.pair (.map κ υ) κ)) (cx.temp "entry") =
          some (.pair (.map κ υ) κ) := by simp [TyEnv.extend]
      obtain ⟨_,pair⟩ := BodyStmt.Guard.variableRead (Φ := Φ) read
      rw [trEntries]
      simp only [lhs,Bind.bind,Except.bind]
      split
      · simp only [rhs,Pure.pure,Except.pure]; exact rest _
      · simp only [pair,run,Pure.pure,Except.pure]; exact rest _

/-- A direct map literal translates to a typed term under the descent,
layout and lookup premises. DuplicateKeyFailure (#493) remains open. -/
theorem Descent.mapTerm {xs} (go : Descent rs d Φ Γ cx)
    (buffer : EntryDescent rs d Φ cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.map xs) sp) want (n+1))
    (run : (Check.exprBodyAt (d+1) (.mk (.map xs) sp) want).run before = .ok (v,after))
    (layout : Front.lay st Front.layDepth v.ty = some τ) (read : cx.tyAt sp = .ok τ) :
    ∃ a, tr (n+1) Φ Γ cx (.mk (.map xs) sp) = .ok ⟨τ,a⟩ := by
  obtain ⟨kt,vt,ty,rows⟩ := mapRun run
  rw [ty] at layout
  obtain ⟨κ,υ,rfl,keys,values⟩ := mapLayout layout
  have enough : xs.length + 1 < n+1 := (go.budget path).2.2.2
  obtain ⟨_,entries⟩ := go.entries buffer rows frame (Nat.lt_of_succ_lt_succ enough)
    (fun pos => ⟨_,_,_,_,_,_,path,plain,.entry pos⟩)
    (fun pos hit direct => .guarded path plain pos hit direct) keys values (Tm.mapEmpty κ υ)
  rw [tr,plain]
  simp only [read,Bind.bind,Except.bind,Pure.pure,Except.pure,entries]
  exact ⟨_,rfl⟩

/-- Collect translations by their source indices, even when a cached
element was checked before the first element of the list. -/
theorem Descent.steps {xs pre ty indices} (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (steps : Steps i xs pre ty before indices want after)
    (frame : Frame st before Γ cx) (fuel : ∀ j ∈ indices, 0 < n-1-j)
    (sites : ∀ {j s w}, StepPosition i xs pre before indices want j s w →
      SlotPath rs cx i s xs[j]! w (n-1-j))
    (cached : ∀ j y, pre = some (j,y) → ∃ a, trAt (n-1-j) Φ Γ cx τ xs[j]! = .ok a)
    (layout : Front.lay st Front.layDepth ty = some τ) :
    ∀ j ∈ indices, ∃ a, trAt (n-1-j) Φ Γ cx τ xs[j]! = .ok a := by
  induction steps with
  | nil => simp
  | check fresh checked shape _ ih =>
    obtain ⟨next,term⟩ := go.argument le (sites (.here fresh)) frame checked
      ((shape _ _).trans layout) (fuel _ List.mem_cons_self)
    intro j mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact term
    · exact ih next (fun _ h => fuel _ (List.mem_cons_of_mem _ h))
        (fun pos => sites (.next fresh checked pos)) j later
  | reuse hit _ ih =>
    intro j mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact cached _ _ hit
    · exact ih frame (fun _ h => fuel _ (List.mem_cons_of_mem _ h))
        (fun pos => sites (.skip hit pos)) j later

theorem listAtOfIndices {xs : List SExpr} (enough : xs.length < n)
    (terms : ∀ j ∈ List.range xs.length, ∃ a, trAt (n-1-j) Φ Γ cx τ xs[j]! = .ok a) :
    ∃ ts, trListAt n Φ Γ cx τ xs = .ok ts := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => contradiction
    | succ => exact ⟨[],by rw [trListAt]; rfl⟩
  | cons x xs ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [List.length_cons] at enough terms
      obtain ⟨_,head⟩ := terms 0 (List.mem_range.mpr (by omega))
      simp only [Nat.add_sub_cancel,Nat.sub_zero,List.getElem!_cons_zero] at head
      obtain ⟨_,tail⟩ := ih (n := n) (by omega) (fun j mem => by
        have later := terms (j+1) (List.mem_range.mpr (Nat.succ_lt_succ (List.mem_range.mp mem)))
        rwa [List.getElem!_cons_succ,show n+1-1-(j+1) = n-1-j by omega] at later)
      rw [trListAt,head,tail]
      exact ⟨_,rfl⟩

theorem Descent.elements {xs ty} (go : Descent rs d Φ Γ cx) (le : i ≤ d)
    (schedule : Schedule i xs before ty after want)
    (frame : Frame st before Γ cx) (enough : xs.length < n)
    (sites : ∀ {j s w}, ListPosition i xs before want j s w →
      SlotPath rs cx i s xs[j]! w (n-1-j))
    (layout : Front.lay st Front.layDepth ty = some τ) :
    ∃ ts, trListAt n Φ Γ cx τ xs = .ok ts := by
  have fuel : ∀ j ∈ List.range xs.length, 0 < n-1-j := by
    intro j mem
    have := List.mem_range.mp mem
    omega
  apply listAtOfIndices enough
  cases schedule with
  | direct order steps =>
    exact go.steps le steps frame fuel (fun pos => sites (.direct order pos))
      (fun _ _ eq => by contradiction) layout
  | seed pick checked shape steps =>
    obtain ⟨next,term⟩ := go.argument le (sites (.first pick)) frame checked
      ((shape _ _).trans layout) (fuel _ ((seedIndexRun pick).2 _ rfl))
    exact go.steps le steps next fuel (fun pos => sites (.later pick checked pos))
      (fun _ _ eq => by cases eq; exact term) layout

theorem Descent.seqTerm {xs} (go : Descent rs d Φ Γ cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.seq xs) sp) want (n+1))
    (run : (Check.exprBodyAt (d+1) (.mk (.seq xs) sp) want).run before = .ok (v,after))
    (layout : Front.lay st Front.layDepth v.ty = some τ) (read : cx.tyAt sp = .ok τ) :
    ∃ a, tr (n+1) Φ Γ cx (.mk (.seq xs) sp) = .ok ⟨τ,a⟩ := by
  obtain ⟨room,empty⟩ := (go.budget path).2.2.2
  have enough : xs.length < n := Nat.lt_of_succ_lt_succ room
  cases xs with
  | nil =>
    obtain ⟨_,rfl⟩ := empty rfl τ read
    cases n with
    | zero => contradiction
    | succ =>
      rw [tr,plain]
      simp only [read,Bind.bind,Except.bind,Pure.pure,Except.pure,trListAt]
      exact ⟨_,rfl⟩
  | cons x xs =>
    obtain ⟨i,t,rfl,ty,schedule⟩ := seqRun run
    rw [ty] at layout
    obtain ⟨σ,rfl,elem⟩ := seqLayout layout
    obtain ⟨_,terms⟩ := go.elements (Nat.le_succ _) schedule frame enough
      (fun pos => ⟨_,_,_,_,_,_,path,plain,.seq pos⟩) elem
    rw [tr,plain]
    simp only [read,Bind.bind,Except.bind,Pure.pure,Except.pure,terms]
    exact ⟨_,rfl⟩

/-- trAt uses the list directly for a nonempty set of bit vectors.
The ordinary value path and the empty set both go through tr. -/
theorem setReady {xs : List SExpr}
    (value : ∃ a, tr n Φ Γ cx (.mk (.set xs) sp) = .ok ⟨τ,a⟩)
    (special : ∀ s w, τ = .set (.bv s w) → xs ≠ [] →
      ∃ ts, trListAt n Φ Γ cx (.bv s w) xs = .ok ts) :
    Ready n Φ Γ cx (.mk (.set xs) sp) τ := by
  refine ⟨value,?_⟩
  obtain ⟨a,run⟩ := value
  simp only [trAt.eq_def]
  split
  · rename_i eq
    cases eq
  · rename_i eq
    cases eq
  · rename_i eq
    cases eq
    by_cases empty : xs = []
    · subst xs
      simp [run,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]
    · obtain ⟨ts,terms⟩ := special _ _ rfl empty
      simp [empty,terms,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]
  · simp [run,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]

/-- Branch selection can run a sibling before the condition. It restores
the caller's frame while retaining any new checker recordings. -/
theorem Descent.ifGuard {test yes other walk u hint y}
    (go : Descent rs d Φ Γ cx) (plain : cx.wantAtRec cx.unit sp = none)
    (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.if_ test yes (some other)) sp) want (n+1))
    (depth : d = i+1) (first : IfFirst i before want test yes other u hint y)
    (scan : IfScan walk cx n test yes other) :
    ∃ t, trAt n Φ Γ cx .bool test = .ok t := by
  subst d
  obtain ⟨_,_,_,start,guard,_⟩ := first
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by have := scan.room; omega⟩
  have visit := VisitPath.ifGuard path plain start guard
  obtain ⟨t,ok⟩ := go.child (τ := .bool) (by omega) visit (frame.transport start.preserves)
    guard (fun _ _ _ trace => trace.boolLayout)
  exact ⟨t,boolAt ok⟩

/-- Only patterns outside NamedLets still require a then-block translation.
The checker run supplies the joined layout for the first branch. -/
structure IfBranches (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (τ : Ty) (yes : _root_.Surface.Block) (other : SExpr) : Prop where
  pattern : ∀ ss tail p, yes = .mk ss tail p → ¬ NamedLets c ss →
    ∃ t, trBlock (n-1) Φ Γ c ss tail = .ok ⟨τ,t⟩
  tail : (¬ FinalElse other ∨ ∃ e p s, other = .mk (.block (.mk [] e p)) s ∧
      c.wantAtRec c.unit s ≠ none) → ∃ t, trAt n Φ Γ c τ other = .ok t

theorem Descent.ifTerm {test yes other walk u hint y}
    (go : Descent rs d Φ Γ cx) (plain : cx.wantAtRec cx.unit sp = none)
    (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.if_ test yes (some other)) sp) want (n+1))
    (depth : d = i+1) (first : IfFirst i before want test yes other u hint y)
    (scan : IfScan walk cx n test yes other)
    (read : cx.tyAt sp = .ok τ)
    (joined : Front.lay st Front.layDepth y.ty = some τ)
    (last : ElseRun i before want yes other u hint y)
    (branches : IfBranches n Φ Γ cx τ yes other)
    (step : ∀ {j ss tail p a c z e t k}, yes = .mk ss tail p → i = j+1 →
      Check.enter.run u = .ok ((),a) → NameVisit j tail hint cx a ss (n-1) c z e t k →
      ValuePath rs c j z e t k → LayoutRecording rs c ∧ ∀ Δ, Descent rs d Φ Δ c) :
    ∃ t, tr (n+1) Φ Γ cx (.mk (.if_ test yes (some other)) sp) = .ok ⟨τ,t⟩ := by
  obtain ⟨_,cond⟩ := go.ifGuard plain frame path depth first scan
  have otherTerm : ∃ t, trAt n Φ Γ cx τ other = .ok t := by
    by_cases final : FinalElse other
    case neg => exact branches.tail (.inl final)
    obtain ⟨a,t,result,pos⟩ := last final
    obtain ⟨_,run,layout⟩ := pos.checked first
    subst d
    have childFrame := frame.transport (pos.preserves first)
    have target := (layout _ _).trans joined
    by_cases same : ifElse other = other
    · rw [same] at run
      exact (go.argument (Nat.le_succ _)
        ⟨_,_,_,_,_,_,path,plain,.fallback first ⟨final,same⟩ pos⟩ childFrame run target scan.room).2
    obtain ⟨e,p,q,rfl⟩ := strippedElse same
    by_cases absent : cx.wantAtRec cx.unit q = none
    case neg => exact branches.tail (.inr ⟨e,p,q,rfl,absent⟩)
    have visit := VisitPath.ifElseTail path plain absent first pos
    have room := (go.budget visit).2.1
    obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
    obtain ⟨x,child⟩ := go.child (τ := τ) (Nat.le_succ _) visit childFrame run
      (fun _ _ _ _ => target)
    have value := BodyStmt.valueBlock p q absent (BodyStmt.valueNil (k := k) child)
    exact (readyOfValue (by rintro ⟨_,h⟩; cases h) ⟨x,value⟩).2
  obtain ⟨ss,tail,p⟩ := yes
  have body : ∃ t, trBlock (n-1) Φ Γ cx ss tail = .ok ⟨τ,t⟩ := by
    by_cases names : NamedLets cx ss
    case neg => exact branches.pattern ss tail p rfl names
    obtain ⟨_,_,_,_,_,block⟩ := id first
    cases i with
    | zero => rw [Check.blockAt.eq_def] at block; contradiction
    | succ j =>
      rw [BodyStmt.blockRun] at block
      obtain ⟨a,m,enter,scope,_⟩ := BodyHistory.scopeRun block
      obtain ⟨result,_,values,ret⟩ := BodyHistory.bindRun scope
      cases ret
      have reads : NameReads cx ss := ScanTrace.valueBlockReads scan.branch names
      have layout : Front.lay st Front.layDepth result.ty = some τ := by
        cases ss <;> exact joined
      refine names.translate (rs := rs) reads (by omega : j ≤ d) values
        ((frame.transport first.preserves).entered enter) layout ?_
      intro c z e t k pos
      have visit := VisitPath.ifThen path plain depth first enter pos
      exact ⟨visit,step rfl rfl enter pos visit⟩
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by have := scan.room; omega⟩
  obtain ⟨a,body⟩ := body
  obtain ⟨_,fallback⟩ := otherTerm
  rw [Nat.add_sub_cancel] at body
  have yesTerm : trBlockAt (k+1) Φ Γ cx τ ss tail = .ok a := by
    rw [trBlockAt,body]
    simp [STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]
  exact ⟨_,BodyStmt.valueIf p sp plain read cond yesTerm fallback⟩

/-- The remaining facts at a recorded coercion. The writer's source
type need not be the final source read. -/
structure MeetInputs (k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (e : SExpr) (τ : Ty) (dst : Check.Ty) : Prop where
  layout : Front.lay c.st Front.layDepth dst = some τ
  raw : ∃ a, tr k Φ Γ { c with met := some (c.unit,e.sp.lo,e.sp.hi) } e = .ok ⟨τ,a⟩
  needed : ∃ src, Check.needsCoerce src dst = true

/-- Once the effective writer is located, use its own source type for
compatibility. A separate final read supplies natMeet's source type. -/
theorem MeetInputs.ofWrite {dst : Check.Ty} {x : SExpr}
    (run : (Check.expectedV x v want).run before = .ok (result,after))
    (old : ({ cx with st := before } : Cx).wantAtRec cx.unit e.sp ≠ some dst)
    (hit : ({ cx with st := after } : Cx).wantAtRec cx.unit e.sp = some dst)
    (layout : Front.lay cx.st Front.layDepth v.ty = some τ)
    (raw : ∃ a, tr k Φ Γ { cx with met := some (cx.unit,e.sp.lo,e.sp.hi) } e = .ok ⟨τ,a⟩) :
    MeetInputs k Φ Γ cx e τ dst := by
  obtain ⟨_,compat,need⟩ := changedWant run old hit
  exact ⟨(compatibleLayout compat).symm.trans layout,raw,_,need⟩

theorem MeetInputs.value {kind dst} (inputs : MeetInputs k Φ Γ cx (.mk kind sp) τ dst)
    (fresh : cx.met = none) (site : BodyLimits.site cx sp = .ok ())
    (read : RecordedLayout cx sp τ) (want : cx.wantAtRec cx.unit sp = some dst) :
    ∃ a, tr (k+1) Φ Γ cx (.mk kind sp) = .ok ⟨τ,a⟩ := by
  obtain ⟨layout,⟨a,raw⟩,_⟩ := inputs
  cases source : cx.tyAtRec cx.unit sp with
  | none => simp [RecordedLayout,source] at read
  | some src =>
    have mark : (cx.met != some (cx.unit,sp.lo,sp.hi)) = true := by rw [fresh]; rfl
    rw [tr.eq_def]
    simp only [want,mark,source,↓reduceIte]
    simp only [_root_.Surface.Expr.sp] at raw
    by_cases scalar : dst == .nat
    · have eq := eq_of_beq scalar
      subst dst
      change some Ty.int = some τ at layout
      cases layout
      obtain ⟨b,converted⟩ := toNatTerm (cx.temp "n") a
      exact ⟨b,by simp [raw,converted,Tm.at?,Tm.cast,Bind.bind,Except.bind,
        pure,Except.pure]⟩
    · have depth := ScanTrace.recordedConversion site source want scalar
      obtain ⟨b,converted⟩ := natMeetTerm depth layout a
      exact ⟨b,by simp only [Bool.false_eq_true,↓reduceIte,raw,scalar,
        converted,Bind.bind,Except.bind]⟩

theorem MeetInputs.ready {kind dst} (inputs : MeetInputs k Φ Γ cx (.mk kind sp) τ dst)
    (fresh : cx.met = none) (site : BodyLimits.site cx sp = .ok ())
    (read : RecordedLayout cx sp τ) (want : cx.wantAtRec cx.unit sp = some dst) :
    Ready (k+1) Φ Γ cx (.mk kind sp) τ := by
  have value := inputs.value fresh site read want
  by_cases form : ∃ es, kind = .set es
  · obtain ⟨es,rfl⟩ := form
    obtain ⟨_,need⟩ := inputs.needed
    refine setReady value ?_
    intro s w eq _
    subst τ
    exact False.elim (NoMeetLayout.bitSet.reject inputs.layout need)
  exact readyOfValue form value

/-- The last comprehension step extends the target with the
accumulator. There is no source binder for that temporary. -/
theorem Descent.seqLeaf {x filter} (go : Descent rs d Φ Γ cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.seqOf x [] filter) sp) want (n+1))
    (run : (Check.exprBodyAt (d+1) (.mk (.seqOf x [] filter) sp) want).run before = .ok (v,after))
    (layout : Front.lay st Front.layDepth v.ty = some τ) (read : cx.tyAt sp = .ok τ)
    (under : ∀ {b e w k}, ValuePath rs cx.deeper d b e w k → ∀ Δ, Descent rs d Φ Δ cx.deeper) :
    ∃ t, tr (n+1) Φ Γ cx (.mk (.seqOf x [] filter) sp) = .ok ⟨τ,t⟩ := by
  have room : 2 < n+1 := (go.budget path).2.2.2
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  obtain ⟨a,u,y,m,enter,guard,value,ty,_⟩ := seqLeafRun run
  rw [ty] at layout
  obtain ⟨σ,rfl,elem⟩ := seqLayout layout
  let Δ := Γ.extend (cx.temp "q") (.seq σ)
  have first : Frame st a Δ cx.deeper := (frame.entered enter).temporary path.seqSpace
  have next : Frame st u Δ cx.deeper := by
    cases guard with
    | absent => exact first
    | present checked => exact first.transport (exprPreserves checked)
  have term : ∃ t, trAt (k+1) Φ Δ cx.deeper σ x = .ok t := by
    by_cases lit : BVLiteral σ x
    · exact lit.argument (go.bounds.seqValue path plain enter guard value elem lit)
    have visit := VisitPath.seqValue path plain enter guard value elem lit
    exact ((under visit Δ).ready (Nat.le_refl _) visit next value (fun _ _ _ _ => elem)).2
  refine SeqInputs.translate ?_ plain read
  refine .leaf term ?_
  intro f someFilter
  subst filter
  cases guard with
  | present checked =>
    have visit := VisitPath.seqFilter path plain enter
    exact ((under visit Δ).ready (τ := .bool) (Nat.le_refl _) visit first checked
      (fun _ _ _ trace => trace.boolLayout)).2

section Membership
variable {l r : SExpr} {s : Signedness} {w : IntWidth}

private theorem memberBits (plain : cx.wantAtRec cx.unit sp = none)
    (left : Compared k Φ Γ cx l (.bv s w))
    (right : ∃ b, trAt (k+1) Φ Γ cx (.set (.bv s w)) r = .ok b) :
    ∃ a, tr (k+3) Φ Γ cx (.mk (.binary .in_ l r) sp) = .ok ⟨.bool,a⟩ := by
  obtain ⟨read,_,_,la⟩ := left
  obtain ⟨_,ra⟩ := right
  have bits : (bvAt cx l.sp <|> bvAt cx r.sp) = some (s,w) := by
    unfold RecordedLayout at read
    rw [bvAt,read]; rfl
  rw [tr,plain,trBinary.eq_def]
  simp only [bits,la,ra,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨_,rfl⟩

private theorem memberValue (plain : cx.wantAtRec cx.unit sp = none)
    (interval : ∀ lo hi incl, r.k ≠ .range lo hi incl)
    (skip : bvAt cx l.sp = none) (left : Compared k Φ Γ cx l τ)
    (right : Compared (k+1) Φ Γ cx r (.set τ)) :
    ∃ a, tr (k+3) Φ Γ cx (.mk (.binary .in_ l r) sp) = .ok ⟨.bool,a⟩ := by
  obtain ⟨_,_,_,la⟩ := left
  obtain ⟨read,⟨_,ra⟩,_⟩ := right
  have bits : (bvAt cx l.sp <|> bvAt cx r.sp) = none := by
    unfold RecordedLayout at read
    rw [skip,bvAt,read]; rfl
  rw [tr,plain,trBinary]
  · simp [bits,ra,la,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]
  · rintro lo hi incl p rfl
    exact interval _ _ _ rfl

private theorem memberRange {lo hi p incl} (plain : cx.wantAtRec cx.unit sp = none)
    (skip : bvAt cx p = none) (left : Compared k Φ Γ cx l .int)
    (low : ∃ a, trAt (k+1) Φ Γ cx .int lo = .ok a)
    (high : ∃ b, trAt (k+1) Φ Γ cx .int hi = .ok b) :
    ∃ a, tr (k+3) Φ Γ cx
      (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) sp) = .ok ⟨.bool,a⟩ := by
  obtain ⟨read,_,_,la⟩ := left
  obtain ⟨_,lt⟩ := low
  obtain ⟨_,ht⟩ := high
  have bits : (bvAt cx l.sp <|> bvAt cx p) = none := by
    unfold RecordedLayout at read
    rw [skip,bvAt,read]; rfl
  obtain ⟨_,fresh⟩ := BodyRecords.freshRead (Φ := Φ) (Γ := Γ)
    (τ := Ty.pair .int (.pair .int .int)) (generated "range")
  rw [tr,plain,trBinary]
  simp only [show (_root_.Surface.Expr.mk (.range lo hi incl) p).sp = p from rfl,
    bits,la,lt,ht,rangeMem,fresh,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨_,rfl⟩

private theorem memberList {x xs p}
    (terms : ∃ ts, trListAt k Φ Γ cx (.bv s w) (x::xs) = .ok ts) :
    ∃ a, trAt (k+1) Φ Γ cx (.set (.bv s w)) (.mk (.set (x::xs)) p) = .ok a := by
  obtain ⟨_,ts⟩ := terms
  simp [trAt.eq_def,ts,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]

private theorem listElement {t u : Check.Ty} (same : LayoutEq (.set u) (.set t))
    (layout : Front.lay st Front.layDepth t = some τ) : Front.lay st Front.layDepth u = some τ := by
  have eq := same st (Front.layDepth+1)
  rw [Front.lay,Front.lay,layout] at eq
  cases h : Front.lay st Front.layDepth u <;> rw [h] at eq <;> cases eq
  rfl

private theorem memberLiterals {x : SExpr} {xs : List SExpr} {p}
    (room : (x::xs).length < k) (all : ∀ y ∈ x::xs, Check.untypedLiteral y = true)
    (fits : ∀ e ∈ x::xs, FitsLiteral (.bv s w) e) :
    ∃ a, trAt (k+1) Φ Γ cx (.set (.bv s w)) (.mk (.set (x::xs)) p) = .ok a := by
  apply memberList
  apply listAtOfIndices room
  intro j mem
  have lt := List.mem_range.mp mem
  have lit := all (x::xs)[j]! (by rw [getElem!_pos (x::xs) j lt]; exact List.getElem_mem lt)
  have arg : BVLiteral (.bv s w) (x::xs)[j]! := by
    generalize (x::xs)[j]! = e at lit ⊢
    rw [Check.untypedLiteral.eq_def] at lit
    split at lit <;> first | constructor | contradiction
  obtain ⟨m,eq⟩ : ∃ m, k-1-j = m+1 := ⟨k-1-j-1,by omega⟩
  rw [eq]
  exact arg.argument (fits _ (by rw [getElem!_pos (x::xs) j lt]; exact List.getElem_mem lt))

/-- A range container is checked and recorded but trBinary skips its
value and visits the bounds directly. Its span still participates in
the width lookup before the range branch. -/
def RangeRecording (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop :=
  ∀ {i b l lo hi incl p sp w n j a t u hint},
    ValuePath rs c (i+4) b (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) sp) w n →
    c.wantAtRec c.unit sp = none →
    MemberOrder i b l (.mk (.range lo hi incl) p) j a t u hint →
    bvAt c p = none

/-- A range never requests contextual typing. Only the container-first
schedule can produce this membership check. -/
theorem MemberOrder.rangeInput {lo hi incl p j a t u hint}
    (order : MemberOrder i before l (.mk (.range lo hi incl) p) j a t u hint) :
    u = before ∧ ∃ y z, (Check.exprAt i (.mk (.range lo hi incl) p) none).run before = .ok (y,z) := by
  cases order with
  | bits literal | ints literal => contradiction
  | context _ probe =>
    have no : (Check.needsContext (.mk (.range lo hi incl) p)).run before = .ok (false,before) := rfl
    rw [no] at probe
    cases probe
  | container _ _ rhs => exact ⟨rfl,_,_,rhs⟩

theorem MemberOrder.rangeRun {lo hi incl p j a t u hint}
    (order : MemberOrder i before l (.mk (.range lo hi incl) p) j a t u hint) :
    ∃ y z, (Check.exprAt i (.mk (.range lo hi incl) p) none).run before = .ok (y,z) :=
  order.rangeInput.2

theorem VisitSite.rangeSlot {lo hi incl p z}
    (site : VisitSite rs cx (i+4) before (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) sp) want)
    (run : (Check.exprAt i (.mk (.range lo hi incl) p) none).run before = .ok (v,z)) :
    InnerSite rs cx (.mk (.range lo hi incl) p) z :=
  site.lift fun full => During.rangeContainer full (.here run)

/-- Recover the exact recorded set type before testing the width. The
range has no scanner site of its own on this translation branch. -/
theorem VisitSite.rangeRead {lo hi incl p j a t u hint}
    (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs cx (i+4) before (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) sp) want n)
    (order : MemberOrder i before l (.mk (.range lo hi incl) p) j a t u hint)
    (site : VisitSite rs cx (i+4) before (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) sp) want) :
    cx.tyAtRec cx.unit p = some (.set .int) := by
  obtain ⟨y,z,run⟩ := order.rangeRun
  obtain ⟨_,_,_,_,root,child⟩ := site.rangeSlot run
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  obtain ⟨state,_,q,_,saved⟩ := root.committed h selected child
  obtain ⟨_,unit,owner,_⟩ := exprPreserves run
  have key := Option.some.inj ((owner.trans path.owner).symm.trans saved.owner)
  have same := (unit.trans (path.facts selected).caller).symm
  obtain ⟨d,v,_,rfl,trace⟩ := traceExpr run
  obtain ⟨_,inner,meet,_⟩ := trace.continuation
  cases meet
  have keep := saved.inner state same key inner
  have body := trace.body
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    have written := BodyStmt.TypeWrite.inner body inner cx.key saved.active
      (fun on => ⟨owner.trans path.owner,keep.1 on⟩)
    exact keep.2.trans (written.trans (congrArg some (intervalRun body).1))

theorem VisitSites.ranges (sites : VisitSites rs cx)
    (selected : BodyLimits.roots st = .ok rs) : RangeRecording rs cx := by
  intro i b l lo hi incl p sp w n j a t u hint path _ order
  have read := (sites path).rangeRead selected path order
  rw [bvAt,read]
  rfl

private theorem Compared.width (left : Compared k Φ Γ cx l τ)
    (bits : bvAt cx l.sp ≠ none) : ∃ s w, τ = .bv s w := by
  have read := left.1
  unfold RecordedLayout at read
  rw [bvAt,read] at bits
  cases τ <;> first | exact ⟨_,_,rfl⟩ | exact False.elim (bits rfl)

private theorem Descent.memberRight {j b a t u y z elem}
    (go : Descent rs d Φ Γ cx) (le : i ≤ d) (recording : LayoutRecording rs cx)
    (ranges : RangeRecording rs cx) (plain : cx.wantAtRec cx.unit sp = none)
    (path : ValuePath rs cx (i+4) before (.mk (.binary .in_ l r) sp) want (k+3))
    (order : MemberOrder i before l r j a t b u)
    (frame : Frame st b Γ cx) (left : Compared k Φ Γ cx l τ)
    (layout : Front.lay st Front.layDepth elem = some τ)
    (rhs : (Check.exprAt i r u).run b = .ok (y,z)) (same : LayoutEq y.ty (.set elem)) :
    ∃ a, tr (k+3) Φ Γ cx (.mk (.binary .in_ l r) sp) = .ok ⟨.bool,a⟩ := by
  obtain ⟨m,raw,mid,rfl,trace⟩ := traceExpr rhs
  have rawSame : LayoutEq raw.ty (.set elem) := by
    have finish : Finish rs cx k m b r u raw mid y z := .full trace
    exact fun st n => (finish.layout st n).symm.trans (same st n)
  have body := trace.body
  cases m with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ m =>
    by_cases interval : ∃ lo hi incl, r.k = .range lo hi incl
    · obtain ⟨lo,hi,incl,eq⟩ := interval
      obtain ⟨kind,p⟩ := r
      change kind = _ at eq
      subst kind
      obtain ⟨ty,_,mid,_,low,high⟩ := intervalRun body
      rw [ty] at rawSame
      have int := listElement rawSame layout
      change some Ty.int = some τ at int
      cases int
      have lp := VisitPath.memberBound (x := lo) (z := b) path plain order (.inl ⟨rfl,rfl⟩)
      have rp := VisitPath.memberBound (x := hi) (z := mid) path plain order (.inr ⟨rfl,_,low⟩)
      obtain ⟨_,lt⟩ := go.child (τ := .int) (by omega) lp frame low (fun _ _ _ tr => tr.intLayout)
      obtain ⟨_,ht⟩ := go.child (τ := .int) (by omega) rp (frame.transport (exprPreserves low))
        high (fun _ _ _ tr => tr.intLayout)
      exact memberRange plain (ranges path plain order) left ⟨_,intAt lt⟩ ⟨_,intAt ht⟩
    have interval : ∀ lo hi incl, r.k ≠ .range lo hi incl := fun lo hi incl eq => interval ⟨lo,hi,incl,eq⟩
    by_cases direct : bvAt cx l.sp ≠ none ∧ ∃ x xs, r.k = .set (x::xs)
    · obtain ⟨bits,x,xs,eq⟩ := direct
      obtain ⟨kind,p⟩ := r
      change kind = _ at eq
      subst kind
      obtain ⟨s,w,rfl⟩ := left.width bits
      obtain ⟨h,t,rfl,ty,schedule⟩ := setRun body
      rw [ty] at rawSame
      have room : (x::xs).length + 1 < k+3-2 := (go.budget path).2.2.2
      apply memberBits plain left
      apply memberList
      exact go.elements (by omega) schedule frame (by omega)
        (fun pos => ⟨_,_,_,_,_,_,path,plain,.member order bits pos⟩) (listElement rawSame layout)
    have rp := VisitPath.container path plain order interval
      (fun bits x xs eq => direct ⟨bits,x,xs,eq⟩)
    obtain ⟨σ,lay,right⟩ := go.compared (by omega) recording rp frame (.full trace)
    rw [same] at lay
    obtain ⟨ρ,rfl,elemLayout⟩ := setLayout lay
    rw [layout] at elemLayout
    cases elemLayout
    cases bits : bvAt cx l.sp with
    | none =>
      simp only [bits,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at right
      exact memberValue plain interval bits left right
    | some pair =>
      obtain ⟨s,w,rfl⟩ := left.width (by simp [bits])
      simp only [bits,Option.isSome_some,↓reduceIte] at right
      exact memberBits plain left right.2.2

/-- The checker determines both operand order and the probe type.
Only a nonempty literal set can stop the element probe at exprInnerAt. -/
theorem Descent.memberTerm (go : Descent rs d Φ Γ cx)
    (recording : LayoutRecording rs cx) (ranges : RangeRecording rs cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.binary .in_ l r) sp) want n)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary .in_ l r) sp) want).run before = .ok (v,after)) :
    v.ty = .bool ∧ ∃ a, tr n Φ Γ cx (.mk (.binary .in_ l r) sp) = .ok ⟨.bool,a⟩ := by
  obtain ⟨ty,i,j,a,t,b,u,rfl,order⟩ := memberRun run
  refine ⟨ty,?_⟩
  have lp := VisitPath.probe path plain order
  have pos := (go.budget lp).2.1
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  have schedule := order
  cases order with
  | @bits v y a z literal inner width rhs =>
    cases i with
    | zero => rw [Check.exprInnerAt] at inner; contradiction
    | succ i =>
      obtain ⟨_,body⟩ := innerRun inner
      obtain ⟨τ,lay,left⟩ := go.compared (by omega) recording lp frame
        (.probe path plain rfl literal body inner width rhs)
      have bv : ∃ sign size, v.ty = .bv sign size := by
        cases eq : v.ty <;> rw [eq] at width <;> first | contradiction | exact ⟨_,_,rfl⟩
      obtain ⟨_,_,eq⟩ := bv
      obtain ⟨s,w,rfl⟩ := bitsLayout lay eq
      rw [Check.literalSet.eq_def] at literal
      split at literal
      · rename_i xs p
        cases xs with
        | nil => contradiction
        | cons x xs =>
          have room : (x::xs).length + 1 < k+3-2 := (go.budget path).2.2.2
          apply memberBits plain left
          have all : ∀ e ∈ x::xs, Check.untypedLiteral e = true := by
            simpa [List.all_eq_true] using literal
          exact memberLiterals (by omega) all (go.bounds.member path plain inner rhs lay all)
      · contradiction
  | ints literal lhs rhs =>
    have next := frame.transport (exprPreserves lhs)
    obtain ⟨m,_,_,eq,trace⟩ := traceExpr lhs
    have eq' : i = m+1 := by omega
    subst i
    obtain ⟨τ,lay,left⟩ := go.compared (by omega) recording lp frame (.full trace)
    obtain ⟨_,_,_,_,rt⟩ := traceExpr rhs
    exact go.memberRight (by omega) recording ranges plain path schedule next left
      (trace.expectedLayout.symm.trans lay) rhs (fun _ _ => rt.expectedLayout)
  | context other probe lhs rhs =>
    have next := frame.transport (exprPreserves lhs)
    obtain ⟨m,_,_,rfl,trace⟩ := traceExpr lhs
    obtain ⟨τ,lay,left⟩ := go.compared (by omega) recording lp frame (.full trace)
    obtain ⟨_,_,_,_,rt⟩ := traceExpr rhs
    exact go.memberRight (by omega) recording ranges plain path schedule next left lay rhs
      (fun _ _ => rt.expectedLayout)
  | @container v y a z t other probe rhs ty lhs =>
    have next := frame.transport (exprPreserves rhs)
    obtain ⟨m,_,_,rfl,trace⟩ := traceExpr lhs
    obtain ⟨τ,lay,left⟩ := go.compared (by omega) recording lp next (.full trace)
    have elem : Front.lay st Front.layDepth t = some τ :=
      (TypedOp.operandLayout .sub t st _).symm.trans (trace.expectedLayout.symm.trans lay)
    exact go.memberRight (by omega) recording ranges plain path schedule frame left elem rhs
      (by rw [ty]; intro _ _; rfl)

end Membership

theorem Descent.setTerm {xs} (go : Descent rs d Φ Γ cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.set xs) sp) want (n+1))
    (run : (Check.exprBodyAt (d+1) (.mk (.set xs) sp) want).run before = .ok (v,after))
    (layout : Front.lay st Front.layDepth v.ty = some τ) (read : cx.tyAt sp = .ok τ) :
    Ready (n+1) Φ Γ cx (.mk (.set xs) sp) τ := by
  obtain ⟨room,empty⟩ := (go.budget path).2.2.2
  have enough : xs.length < n := Nat.lt_of_succ_lt_succ room
  cases xs with
  | nil =>
    refine setReady ?_ (fun _ _ _ ne => False.elim (ne rfl))
    cases n with
    | zero => contradiction
    | succ =>
      rw [tr,plain]
      rcases empty rfl τ read with ⟨_,rfl⟩ | ⟨_,_,rfl⟩
      · simp only [read,Bind.bind,Except.bind,Pure.pure,Except.pure,trListAt]
        exact ⟨_,rfl⟩
      · simp only [read,Bind.bind,Except.bind,Pure.pure,Except.pure]
        exact ⟨_,rfl⟩
  | cons x xs =>
    obtain ⟨i,t,rfl,ty,schedule⟩ := setRun run
    rw [ty] at layout
    obtain ⟨σ,rfl,elem⟩ := setLayout layout
    apply setReady
    · obtain ⟨_,terms⟩ := go.elements (Nat.le_succ _) schedule frame enough
        (fun pos => ⟨_,_,_,_,_,_,path,plain,.set pos (.inl rfl)⟩) elem
      rw [tr,plain]
      simp only [read,Bind.bind,Except.bind,Pure.pure,Except.pure,terms]
      exact ⟨_,rfl⟩
    · intro s w eq _
      cases eq
      exact go.elements (Nat.le_succ _) schedule frame (Nat.lt_succ_of_lt enough)
        (fun pos => ⟨_,_,_,_,_,_,path,plain,.set pos (.inr rfl)⟩) elem

theorem Descent.items {xs ws vs ts} (go : Descent rs d Φ Γ cx)
    (items : Items d before xs ws after vs)
    (frame : Frame st before Γ cx) (enough : xs.length < n)
    (sites : ∀ {u x t m}, Element d before xs ws n u x t m → ValuePath rs cx d u x t m)
    (le : i ≤ Front.layDepth) (layout : Front.layAll st i (vs.map (·.ty)) = some ts) :
    ∃ terms, trList n Φ Γ cx xs = .ok terms ∧ terms.map (·.ty) = ts := by
  induction items generalizing ts n i with
  | nil =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases i with
      | zero => contradiction
      | succ i => cases layout; exact ⟨[],by rw [trList]; rfl,rfl⟩
  | @cons b e w v a xs ws z vs run rest ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases i with
      | zero => contradiction
      | succ i =>
        simp only [List.map_cons] at layout
        obtain ⟨σ,tail,head,lay,rfl⟩ := layoutCons layout
        have p := sites .here
        have full := layoutMore (Nat.le_of_succ_le le) head
        obtain ⟨t,term⟩ := go.child (Nat.le_refl _) p frame run (fun _ _ _ _ => full)
        have next := frame.transport (exprPreserves run)
        obtain ⟨ts,more,types⟩ := ih next (Nat.lt_of_succ_lt_succ enough)
          (fun pos => sites (.later run pos)) (Nat.le_of_succ_le le) lay
        refine ⟨⟨σ,t⟩ :: ts,?_,by simp only [List.map_cons,types]⟩
        rw [trList,term,more]
        rfl

theorem Descent.tupleTerm {xs : List SExpr} (go : Descent rs d Φ Γ cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.tuple xs) sp) want (n+1))
    (run : (Check.exprBodyAt (d+1) (.mk (.tuple xs) sp) want).run before = .ok (v,after))
    (layout : Front.lay st Front.layDepth v.ty = some τ) :
    ∃ t, tr (n+1) Φ Γ cx (.mk (.tuple xs) sp) = .ok ⟨τ,t⟩ := by
  obtain ⟨_,items,ty⟩ := tupleRun run
  rw [ty] at layout
  obtain ⟨ts,lay,rfl⟩ := tupleLayout layout
  have enough : xs.length < n := Nat.lt_of_succ_lt_succ (go.budget path).2.2.2
  obtain ⟨terms,translated,types⟩ := go.items items frame enough
    (fun pos => .item path plain pos) (Nat.sub_le _ _) lay
  subst ts
  rw [tr,plain]
  simp only [translated]
  exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
