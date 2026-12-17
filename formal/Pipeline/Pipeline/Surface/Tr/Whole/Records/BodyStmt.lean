import Pipeline.Surface.Tr.Whole.Records.BodySites
import Pipeline.Surface.Tr.Expr

/-! F0019, #440. Induct on successful checker runs inside a lexical scope.
The checker's loop keeps its depth across statements. Translation spends
fuel on the suffix, which can resume in a larger environment. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k : Nat}
  {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {ss : List SStmt} {tail : SExpr}

/-- No prefix means no change of type, term or environment. -/
theorem valueNil {v : STm Φ Γ} (child : tr k Φ Γ cx tail = .ok v) :
    trBlock (k+1) Φ Γ cx [] tail = .ok v := by
  rw [trBlock.eq_def]
  exact child

theorem actionNil {a : F Γ} (child : trA k Φ Γ cx F alg out tail = .ok a) :
    trBlockA (k+1) Φ Γ cx F alg out [] tail = .ok a := by
  rw [trBlockA.eq_def]
  exact child

/-- A next-state leaf with no recursive translation premise. The receiver
may have any name or layout. No global restriction on coercions is used. -/
theorem returnSelf {S : Ty} {x : Var} (sp : Span)
    (plain : cx.wantAtRec cx.unit sp = none)
    (self : cx.self = some x) (bound : Γ x = some S) :
    trBlockA (k+3) Φ Γ cx _ (Alg.act Φ S) (Out.top S) [] (.mk .selfValue sp) =
      .ok (Ta.ret ⟨.var x,.var bound⟩) := by
  have read : tr (k+1) Φ Γ cx (.mk .selfValue sp) = .ok ⟨S,⟨.var x,.var bound⟩⟩ := by
    rw [tr,plain]
    simp only [self,Tm.var]
    split
    · rename_i t ht
      rw [bound] at ht
      cases ht
      rfl
    · rename_i h
      rw [bound] at h
      contradiction
  apply actionNil
  rw [trA.eq_def]
  simp [read,Out.top,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

theorem guardCons {c : SExpr} {t : Tm Φ Γ .bool} {a : F Γ} (sp : Span)
    (test : trAt k Φ Γ cx .bool c = .ok t)
    (rest : trBlockA k Φ Γ cx F alg out ss tail = .ok a) :
    trBlockA (k+1) Φ Γ cx F alg out (.require c sp :: ss) tail = .ok (alg.req t a) := by
  rw [trBlockA.eq_def]
  change (do return alg.req (← trAt k Φ Γ cx .bool c)
               (← trBlockA k Φ Γ cx F alg out ss tail)) = _
  rw [test,rest]
  rfl

theorem actionIf {c no : SExpr} {t : Tm Φ Γ .bool} {a b : F Γ} (s sp : Span)
    (test : trAt k Φ Γ cx .bool c = .ok t)
    (yes : trBlockA k Φ Γ cx F alg out ss tail = .ok a)
    (other : trA k Φ Γ cx F alg out no = .ok b) :
    trA (k+1) Φ Γ cx F alg out (.mk (.if_ c (.mk ss tail s) (some no)) sp) =
      .ok (alg.any [alg.req t a, alg.req (Tm.not t) b]) := by
  rw [trA.eq_def]
  simp only [test,yes,other]
  rfl

theorem actionBlock {a : F Γ} (s sp : Span)
    (child : trBlockA k Φ Γ cx F alg out ss tail = .ok a) :
    trA (k+1) Φ Γ cx F alg out (.mk (.block (.mk ss tail s)) sp) = .ok a := by
  rw [trA.eq_def]
  exact child

/-- Includes both construction and spread. The continuation receives the
whole record once, including when a bound action resumes its caller. -/
theorem returnStruct {p : _root_.Surface.Path} {args fields base sp} {v : STm Φ Γ} {a : F Γ}
    (value : tr k Φ Γ cx (.mk (.struct p args fields base) sp) = .ok v)
    (resume : out.k Γ v = .ok a) :
    trA (k+1) Φ Γ cx F alg out (.mk (.struct p args fields base) sp) = .ok a := by
  rw [trA.eq_def]
  change (do let t ← tr k Φ Γ cx (.mk (.struct p args fields base) sp)
             out.k Γ t) = _
  rw [value]
  exact resume

/-- At either action root a state term meets the top continuation directly. -/
theorem stateResult {S : Ty} {p : _root_.Surface.Path} {args fields base sp} {t : Tm Φ Γ S}
    (value : tr k Φ Γ cx (.mk (.struct p args fields base) sp) = .ok ⟨S,t⟩) :
    trBlockA (k+2) Φ Γ cx _ (Alg.act Φ S) (Out.top S) []
      (.mk (.struct p args fields base) sp) = .ok (Ta.ret t) := by
  apply actionNil
  apply returnStruct value
  simp [Out.top,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

/-- The loop inside stepBlockAt, after scope entry and before scope exit. -/
def steps (d : Nat) (state : Check.Ty) (ss : List SStmt) (tail : SExpr) : Check.M Unit := do
  for s in ss do Check.stepStmtAt d s
  Check.stepAt d tail state

variable {d : Nat} {state : Check.Ty} {before after : St}

private theorem bindOk {α β : Type} {x : α} {f : α → Except Check.Diag β} :
    (Except.ok x >>= f) = f x := rfl

theorem stepsCons {s : SStmt}
    (run : (steps d state (s :: ss) tail).run before = .ok ((),after)) :
    ∃ mid, (Check.stepStmtAt d s).run before = .ok ((),mid) ∧
      (steps d state ss tail).run mid = .ok ((),after) := by
  unfold steps at *
  cases h : (Check.stepStmtAt d s).run before with
  | error err =>
    simp only [List.forIn_cons, StateT.run_bind, h] at run
    contradiction
  | ok pair =>
    obtain ⟨⟨⟩,mid⟩ := pair
    refine ⟨mid,rfl,?_⟩
    simp only [List.forIn_cons, StateT.run_bind, h, bindOk] at run
    exact run

/-- The body of one iteration of blockAt. In particular the annotation is
resolved before the value, and the pattern is checked after it. -/
def binding (d : Nat) : SStmt → Check.M Unit
  | .require _ sp | .requireLet _ _ sp =>
    Check.err sp "`require` is a guard of an action; a function has no guards"
  | .let_ p t v _ => do
    let w ← t.mapM (Check.tyAt d)
    let vv ← Check.exprAt d v w
    Check.letPatternAt d p vv.ty vv.plain

def values (d : Nat) (want : Option Check.Ty) (ss : List SStmt) (tail : SExpr) : Check.M V := do
  for s in ss do binding d s
  Check.exprAt d tail want

variable {want : Option Check.Ty} {v : V} {sp : Span}

theorem blockRun :
    Check.blockAt (d+1) (.mk ss tail sp) want = Check.scope (do
      let r ← values d want ss tail
      return if ss.isEmpty then r else { ty := r.ty, plain := r.plain }) := by
  rw [Check.blockAt]
  unfold values
  simp only [bind_assoc]
  apply congrArg Check.scope
  congr 1
  congr 1
  funext s u
  cases s <;> simp only [binding, bind_assoc]

theorem stepBlockRun :
    Check.stepBlockAt (d+1) (.mk ss tail sp) state = Check.scope (steps d state ss tail) := by
  rw [Check.stepBlockAt]
  rfl

theorem valuesCons {s : SStmt}
    (run : (values d want (s :: ss) tail).run before = .ok (v,after)) :
    ∃ mid, (binding d s).run before = .ok ((),mid) ∧
      (values d want ss tail).run mid = .ok (v,after) := by
  unfold values at *
  cases h : (binding d s).run before with
  | error err =>
    simp only [List.forIn_cons, StateT.run_bind, h] at run
    contradiction
  | ok pair =>
    obtain ⟨⟨⟩,mid⟩ := pair
    refine ⟨mid,rfl,?_⟩
    simp only [List.forIn_cons, StateT.run_bind, h, bindOk] at run
    exact run

/-- The induction motive is left general so the suffix can quantify over
fresh extensions, including those introduced inside a bound action. -/
theorem stepsInduction {st : St} {rs : BodyLimits.RequestRoots st}
    (selected : BodyLimits.roots st = .ok rs)
    (run : (steps d state ss tail).run before = .ok ((),after))
    (P : St → List SStmt → Prop)
    (finish : ∀ b, (Check.stepAt d tail state).run b = .ok ((),after) → P b [])
    (bindCase : ∀ b m p t e s rest,
      (Check.stepStmtAt d (.let_ p t e s)).run b = .ok ((),m) →
      (steps d state rest tail).run m = .ok ((),after) →
      BodyLimits.SpanInjective st →
      P m rest → P b (.let_ p t e s :: rest))
    (guardCase : ∀ b m e s rest,
      (Check.stepStmtAt d (.require e s)).run b = .ok ((),m) →
      (steps d state rest tail).run m = .ok ((),after) →
      P m rest → P b (.require e s :: rest))
    (matchCase : ∀ b m p e s rest,
      (Check.stepStmtAt d (.requireLet p e s)).run b = .ok ((),m) →
      (steps d state rest tail).run m = .ok ((),after) →
      BodyLimits.SpanInjective st →
      P m rest → P b (.requireLet p e s :: rest)) :
    P before ss := by
  induction ss generalizing before with
  | nil =>
    simp only [steps,List.forIn_nil,pure_bind] at run
    exact finish before run
  | cons s rest ih =>
    obtain ⟨mid,head,next⟩ := stepsCons run
    cases s with
    | let_ p t e s =>
      exact bindCase _ _ _ _ _ _ _ head next (BodyLimits.roots_spanInjective selected) (ih next)
    | require e s => exact guardCase _ _ _ _ _ head next (ih next)
    | requireLet p e s =>
      exact matchCase _ _ _ _ _ _ head next (BodyLimits.roots_spanInjective selected) (ih next)

theorem valuesInduction {st : St} {rs : BodyLimits.RequestRoots st}
    (selected : BodyLimits.roots st = .ok rs)
    (run : (values d want ss tail).run before = .ok (v,after))
    (P : St → List SStmt → Prop)
    (finish : ∀ b, (Check.exprAt d tail want).run b = .ok (v,after) → P b [])
    (bindCase : ∀ b m p t e s rest,
      (binding d (.let_ p t e s)).run b = .ok ((),m) →
      (values d want rest tail).run m = .ok (v,after) →
      BodyLimits.SpanInjective st →
      P m rest → P b (.let_ p t e s :: rest)) :
    P before ss := by
  induction ss generalizing before with
  | nil =>
    simp only [values,List.forIn_nil,pure_bind] at run
    exact finish before run
  | cons s rest ih =>
    obtain ⟨mid,head,next⟩ := valuesCons run
    cases s with
    | let_ p t e s =>
      exact bindCase _ _ _ _ _ _ _ head next (BodyLimits.roots_spanInjective selected) (ih next)
    | require e s => contradiction
    | requireLet p e s => contradiction


/-- Unannotated value lets do no type lookup before checking the RHS.
The pattern receives exactly its type and opaque-field information. -/
theorem unannotatedRun {p : Pattern} {e : SExpr}
    (run : (binding d (.let_ p none e sp)).run before = .ok ((),after)) :
    ∃ w mid, (Check.exprAt d e none).run before = .ok (w,mid) ∧
      (Check.letPatternAt d p w.ty w.plain).run mid = .ok ((),after) := by
  change (do let w ← Check.exprAt d e none
             Check.letPatternAt d p w.ty w.plain : Check.M Unit).run before = _ at run
  rw [StateT.run_bind] at run
  cases h : (Check.exprAt d e none).run before with
  | error err => rw [h] at run; contradiction
  | ok pair =>
    obtain ⟨w,mid⟩ := pair
    rw [h,bindOk] at run
    exact ⟨w,mid,rfl,run⟩

/-- A name consumes the value before extending either environment. -/
theorem valueName {x : Ident} {t e} {u : STm Φ Γ}
    {r : STm Φ (Γ.extend (cx.name x.text) u.ty)} (path pat s : Span)
    (rhs : trLetValue k Φ Γ cx t e = .ok u)
    (rest : trBlock k Φ (Γ.extend (cx.name x.text) u.ty) (cx.bind x.text) ss tail = .ok r) :
    trBlock (k+1) Φ Γ cx (.let_ (.mk (.path ⟨[x],path⟩) pat) t e s :: ss) tail =
      .ok ⟨r.ty,Tm.letIn (cx.name x.text) u.tm r.tm⟩ := by
  rw [trBlock.eq_def]
  simp only [rhs,Bind.bind,Except.bind,rest]
  rfl

/-- The checker flattens else-if chains. A translation step still consumes
one condition, the corresponding block, and the ordered remainder. -/
theorem valueIf {c no : SExpr} {t : Tm Φ Γ .bool} {τ : Ty} {a b : Tm Φ Γ τ} (s sp : Span)
    (plain : cx.wantAtRec cx.unit sp = none)
    (ty : cx.tyAt sp = .ok τ)
    (test : trAt k Φ Γ cx .bool c = .ok t)
    (yes : trBlockAt k Φ Γ cx τ ss tail = .ok a)
    (other : trAt k Φ Γ cx τ no = .ok b) :
    tr (k+1) Φ Γ cx (.mk (.if_ c (.mk ss tail s) (some no)) sp) =
      .ok ⟨τ,Tm.ite t a b⟩ := by
  rw [tr,plain]
  simp only [ty,Bind.bind,Except.bind,test,yes,other]
  rfl

theorem valueBlock {u : STm Φ Γ} (s sp : Span)
    (plain : cx.wantAtRec cx.unit sp = none)
    (child : trBlock k Φ Γ cx ss tail = .ok u) :
    tr (k+1) Φ Γ cx (.mk (.block (.mk ss tail s)) sp) = .ok u := by
  rw [tr,plain]
  exact child

/-- Expose the actual Boolean child, including the state it leaves for
the suffix. The step statement itself contributes no further writes. -/
theorem guardRun {e : SExpr}
    (run : (Check.stepStmtAt (d+1) (.require e sp)).run before = .ok ((),after)) :
    ∃ w, (Check.exprAt d e (some .bool)).run before = .ok (w,after) := by
  rw [Check.stepStmtAt] at run
  cases h : (Check.exprAt d e (some .bool)).run before with
  | error err =>
    simp only [StateT.run_bind,h] at run
    contradiction
  | ok pair =>
    obtain ⟨w,m⟩ := pair
    simp only [StateT.run_bind,h,bindOk] at run
    change Except.ok (ε := Check.Diag) ((),m) = .ok ((),after) at run
    have hm : m = after := congrArg Prod.snd (Except.ok.inj run)
    subst m
    exact ⟨w,rfl⟩


/- Checkpoint instantiations. Keep these local until the environment and
budget invariant and the mutual child hypotheses are available from #440.
Live indexes a reached suffix by its checker state, remaining translation
fuel and target context. A guard preserves that context. A binding must
supply the suffix invariant in the extended context, not at block entry.
The fuel index k denotes k+1 available units at the block.

Open laws for round 8 (see docs/research/induct-stmt.md). Annotation
replay needs aliasTys and constTys hits to agree with fresh checks under
the active substitution, including range equality and the declaration
owner of each constant endpoint. Neither occurrence uniqueness nor a
matching cache key establishes these laws. -/
variable {st : St} {rs : BodyLimits.RequestRoots st}
  (Live : St → List SStmt → Nat → TyEnv → Cx → Prop)

example (selected : BodyLimits.roots st = .ok rs)
    (run : (steps (d+1) state ss tail).run before = .ok ((),after))
    (tailIH : ∀ b n Δ c, Live b [] n Δ c → c.st = st →
      (Check.stepAt (d+1) tail state).run b = .ok ((),after) →
      ∃ a, trA n Φ Δ c F alg out tail = .ok a)
    (guardIH : ∀ b m e s rest n Δ c w,
      Live b (.require e s :: rest) n Δ c → c.st = st →
      (Check.exprAt d e (some .bool)).run b = .ok (w,m) →
      ∃ j t, n = j+1 ∧ trAt n Φ Δ c .bool e = .ok t ∧ Live m rest j Δ c) :
    ∀ n Δ c, Live before ss n Δ c → c.st = st →
      ∃ a, trBlockA (n+1) Φ Δ c F alg out ss tail = .ok a := by
  refine stepsInduction selected run (fun b xs => ∀ n Δ c, Live b xs n Δ c → c.st = st →
    ∃ a, trBlockA (n+1) Φ Δ c F alg out xs tail = .ok a) ?_ ?_ ?_ ?_
  · intro b checked n Δ c live eq
    obtain ⟨a,h⟩ := tailIH b n Δ c live eq checked
    exact ⟨a,actionNil h⟩
  · intro b m p ann e s rest head next spans ih n Δ c live eq
    by_cases choice : ∃ path sp args, e.k = .call (.mk (.path path) sp) args ∧
        Check.pathText path = "one_of"
    · by_cases maps : ∃ f a i u v r t z, e.k = .call f [.mk a
          (.mk (.call (.mk (.path ⟨[i],u⟩) v) [r,t]) z)] ∧ i.text = "maps"
      · sorry -- maps: bound owner and range equality for closed keys, annotation replay
      · sorry -- one_of: set type lookup and annotation replay for annNoNat
    · by_cases action : ∃ w u call z,
          (ann.mapM (Check.tyAt d)).run b = .ok (w,u) ∧
          (Check.actionCallAt d e).run u = .ok (some call,z)
      · by_cases name : ∃ q pos, p = .mk (.path q) pos
        · sorry -- bound name: action resolution and signature lookup, annotation replay
        · sorry -- bound tuple: action resolution, signature and pattern lookup, annotation replay
      · by_cases name : ∃ x path pos, p = .mk (.path ⟨[x],path⟩) pos
        · sorry -- value name: negative action lookup and annotation replay
        · sorry -- value pattern: negative action lookup, pattern lookup and annotation replay
  · intro b m e s rest head next ih n Δ c live eq
    obtain ⟨w,read⟩ := guardRun head
    obtain ⟨j,t,rfl,test,more⟩ := guardIH b m e s rest n Δ c w live eq read
    obtain ⟨a,h⟩ := ih j Δ c more eq
    exact ⟨_,guardCons s test h⟩
  · intro b m p e s rest head next spans ih n Δ c live eq
    sorry -- require let: scrutinee and pattern lookup in the effective instance

example (selected : BodyLimits.roots st = .ok rs)
    (run : (values d want ss tail).run before = .ok (v,after))
    (τ : Ty)
    (tailIH : ∀ b n Δ c, Live b [] n Δ c → c.st = st →
      (Check.exprAt d tail want).run b = .ok (v,after) →
      ∃ t, tr n Φ Δ c tail = .ok ⟨τ,t⟩)
    (nameIH : ∀ b m (x : Ident) path pat e s rest n Δ c (w : V) mid,
      Live b (.let_ (.mk (.path ⟨[x],path⟩) pat) none e s :: rest) n Δ c → c.st = st →
      (Check.exprAt d e none).run b = .ok (w,mid) →
      (Check.letPatternAt d (.mk (.path ⟨[x],path⟩) pat) w.ty w.plain).run mid = .ok ((),m) →
      ∃ j u, n = j+1 ∧ tr j Φ Δ c e = .ok u ∧
        Live m rest j (Δ.extend (c.name x.text) u.ty) (c.bind x.text)) :
    ∀ n Δ c, Live before ss n Δ c → c.st = st →
      ∃ t, trBlock (n+1) Φ Δ c ss tail = .ok ⟨τ,t⟩ := by
  refine valuesInduction selected run (fun b xs => ∀ n Δ c, Live b xs n Δ c → c.st = st →
    ∃ t, trBlock (n+1) Φ Δ c xs tail = .ok ⟨τ,t⟩) ?_ ?_
  · intro b checked n Δ c live eq
    obtain ⟨t,h⟩ := tailIH b n Δ c live eq checked
    exact ⟨t,valueNil h⟩
  · intro b m p ann e s rest head next spans ih n Δ c live eq
    by_cases simple : ∃ x path pat, p = .mk (.path ⟨[x],path⟩) pat
    · obtain ⟨x,path,pat,rfl⟩ := simple
      cases ann with
      | some te =>
        sorry -- annotation replay, including Self owner and substitution cache agreement
      | none =>
        obtain ⟨w,mid,checked,pattern⟩ := unannotatedRun head
        obtain ⟨j,u,rfl,rhs,more⟩ := nameIH b m x path pat e s rest n Δ c w mid live eq checked pattern
        obtain ⟨r,h⟩ := ih j _ _ more eq
        have read : trLetValue (j+1) Φ Δ c none e = .ok u := by
          rw [trLetValue.eq_def]
          exact rhs
        exact ⟨_,valueName path pat s read h⟩
    · sorry -- pattern and tail type lookup, annotation replay if present

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
