import Pipeline.Surface.Tr.FragmentBlocks
import Pipeline.Surface.Tr.Whole.Records.BodyReached
import Pipeline.Surface.Tr.Whole.Records.JointTrace

/-! F0019, #440. Induction inside a checked binder scope. Keep checker
depth, translator fuel and the joint trace's work allowance separate. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat}
  {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {ss : List SStmt} {tail : SExpr} {bs : List SBinder}
  {st before after : St} {rs : BodyLimits.RequestRoots st}

/-- A domain in the pending queue has no single-visit certificate.
In particular a zero candidate here does not establish BodyFuel. -/
theorem domainInconclusive {w : Joint.Work} {b : SBinder} (site : w.part = .domain b) :
    Joint.problem st w = some (.inconclusive w.pos) ∧
      ∀ ws n xs, ¬ Joint.Visits st (w :: ws) n xs := by
  have hazard : Joint.singleVisit st w = false := by
    simp [Joint.singleVisit, site]
  exact ⟨by simp [Joint.problem, hazard], fun _ _ _ h => h.noUnsafe (.here hazard)⟩

/-- The cut is checked before entering the binder. -/
theorem binderBudget (sp : Span) (n : Nat) :
    BodyLimits.budget cx sp n "binder" = .ok () ↔ 0 < n := by
  cases n <;> simp [BodyLimits.budget, BodyLimits.stop, pure, Except.pure]

theorem boolDomain :
    typeDom (k+2) Φ Γ cx .bool =
      .ok ⟨.set .bool, setLit .bool [Tm.boolLit false, Tm.boolLit true]⟩ := by
  rw [typeDom.eq_def]
  change tyDom (k+1) Φ Γ cx .bool = _
  rw [tyDom.eq_def]
  rfl

theorem rangeValue {lo hi : SExpr} {l h : Tm Φ Γ .int} {sp : Span} (inclusive : Bool)
    (plain : cx.wantAtRec cx.unit sp = none)
    (low : trAt k Φ Γ cx .int lo = .ok l) (high : trAt k Φ Γ cx .int hi = .ok h) :
    tr (k+1) Φ Γ cx (.mk (.range lo hi inclusive) sp) =
      .ok ⟨.set .int, if inclusive then Tm.rangeSet l h else rangeExcl l h⟩ := by
  rw [tr, plain]
  simp only [low, high]
  rfl

theorem quantNil (all : Bool) {p : Tm Φ Γ .bool}
    (body : trBlockAt k Φ Γ cx .bool ss tail = .ok p) :
    trQuant (k+1) Φ Γ cx all [] ss tail = .ok p := by
  rw [trQuant.eq_def]
  exact body

theorem anyBlock {a : F Γ} (sp : Span)
    (body : trBlockA k Φ Γ cx F alg out ss tail = .ok a) :
    trAny (k+1) Φ Γ cx F alg out [] (.block (.mk ss tail sp)) = .ok a := by
  rw [trAny.eq_def]
  exact body

theorem anyEmpty :
    trAny (k+1) Φ Γ cx F alg out [] (.arms []) = .ok (alg.any []) := by
  rw [trAny.eq_def]
  rfl

theorem noUnion (τ : Ty) (x : SExpr) (f : Option SExpr) :
    trUnion (k+1) Φ Γ cx τ [] x f =
      .error "translator: a set comprehension without a binder" := by
  rw [trUnion.eq_def]
  rfl

theorem noQuantFuel (all : Bool) :
    trQuant 0 Φ Γ cx all bs ss tail = fuelErr := by rw [trQuant.eq_def]

theorem noAnyFuel (body : _root_.Surface.AnyBody) :
    trAny 0 Φ Γ cx F alg out bs body = fuelErr := by rw [trAny.eq_def]

theorem noPickFuel (x : String) (dom : TypedTLA.Expr) (kt vt : Ty)
    (r : SExpr) (is : List Nat) (rest : (Δ : TyEnv) → Cx → E (F Δ)) :
    trPicks 0 Φ Γ cx F alg x dom kt vt r is rest = fuelErr := by rw [trPicks.eq_def]

theorem emptySetElements (τ : Ty) :
    trListAt (k+1) Φ Γ cx τ [] = .ok [] := by
  rw [trListAt.eq_def] <;> rfl

theorem emptyMapEntries {kt vt : Ty} (m : Tm Φ Γ (.map kt vt)) :
    trEntries (k+1) Φ Γ cx kt vt [] m = .ok m := by
  rw [trEntries.eq_def] <;> rfl

/- The arm loop checks branches at the same depth. Only checker state
flows from one sibling to another. Each translation starts with k. -/
def branches (d : Nat) (state : Check.Ty) (xs : List SExpr) : Check.M Unit := do
  for e in xs do Check.stepBranchAt d e state

variable {state : Check.Ty} {xs : List SExpr} {sp : Span}

theorem armsRun :
    Check.stepAt (d+1) (.mk (.any bs (.arms xs)) sp) state = Check.scope (do
      let _ ← Check.bindersAt d bs false
      branches d state xs) := by
  rw [Check.stepAt]
  rfl

theorem anyBlockRun {b : SBlock} :
    Check.stepAt (d+1) (.mk (.any bs (.block b)) sp) state = Check.scope (do
      let _ ← Check.bindersAt d bs false
      Check.stepBlockAt d b state) := by
  rw [Check.stepAt]
  rfl

private theorem bindOk {α β : Type} {x : α} {f : α → Except Check.Diag β} :
    (Except.ok x >>= f) = f x := rfl

theorem branchesCons {e : SExpr}
    (run : (branches d state (e :: xs)).run before = .ok ((), after)) :
    ∃ mid, (Check.stepBranchAt d e state).run before = .ok ((), mid) ∧
      (branches d state xs).run mid = .ok ((), after) := by
  unfold branches at *
  cases h : (Check.stepBranchAt d e state).run before with
  | error err =>
    simp only [List.forIn_cons, StateT.run_bind, h] at run
    contradiction
  | ok pair =>
    obtain ⟨⟨⟩,mid⟩ := pair
    refine ⟨mid,rfl,?_⟩
    simp only [List.forIn_cons, StateT.run_bind, h, bindOk] at run
    exact run

/-- Preserve order and multiplicity, including repeated equal branches.
The mutual hypothesis applies to each actual checked child in its own
pre-state, with the same continuation and local budget. -/
theorem anyArms {rs' : BodyLimits.RequestRoots cx.st} (selected : BodyLimits.roots cx.st = .ok rs')
    (run : (branches d state xs).run before = .ok ((), after))
    (child : ∀ b m e, e ∈ xs →
      (Check.stepBranchAt d e state).run b = .ok ((), m) →
      BodyLimits.SpanInjective cx.st → BodyLimits.Declaration.Distinct cx.st →
      ∃ a, trA k Φ Γ cx F alg out e = .ok a) :
    ∃ as : List (F Γ), as.length = xs.length ∧
      trAny (k+1) Φ Γ cx F alg out [] (.arms xs) = .ok (alg.any as) := by
  have go (ys : List SExpr) (b : St) (sub : ∀ e ∈ ys, e ∈ xs)
      (ok : (branches d state ys).run b = .ok ((), after)) :
      ∃ as : List (F Γ), as.length = ys.length ∧
        ys.mapM (trA k Φ Γ cx F alg out) = .ok as := by
    induction ys generalizing b with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons e es ih =>
      obtain ⟨mid,head,rest⟩ := branchesCons ok
      obtain ⟨a,ha⟩ := child b mid e (sub e (.head _)) head
        (BodyLimits.roots_spanInjective selected) (BodyLimits.roots_distinctDeclarations selected)
      obtain ⟨as,len,hs⟩ := ih mid (fun x hx => sub x (.tail _ hx)) rest
      refine ⟨a :: as, by simp [len], ?_⟩
      rw [List.mapM_cons,ha,hs]
      rfl
  obtain ⟨as,len,hs⟩ := go xs before (fun _ hx => hx) run
  refine ⟨as,len,?_⟩
  rw [trAny.eq_def]
  simp only [hs]
  rfl

/-- Capture the scoped checker state before the body, including all
binder writes. The surrounding lexical scope is restored on exit. -/
theorem scopeBinders {α : Type} {a : α} {seq : Bool}
    {body : List Check.Ty × List String → Check.M α}
    (run : (Check.scope (Check.bindersAt d bs seq >>= body)).run before = .ok (a,after)) :
    ∃ r m z, (Check.bindersAt d bs seq).run
        {before with body := {before.body with scopes := [] :: before.body.scopes}} = .ok (r,m) ∧
      (body r).run m = .ok (a,z) ∧
      after = {z with body := {z.body with scopes := z.body.scopes.tail}} := by
  rw [arm_scope, StateT.run_bind] at run
  cases h : (Check.bindersAt d bs seq).run
      {before with body := {before.body with scopes := [] :: before.body.scopes}} with
  | error err => rw [h] at run; contradiction
  | ok pair =>
    obtain ⟨r,m⟩ := pair
    rw [h,bindOk] at run
    cases h' : (body r).run m with
    | error err => rw [h'] at run; contradiction
    | ok pair =>
      obtain ⟨v,z⟩ := pair
      rw [h'] at run
      cases run
      exact ⟨r,m,z,rfl,h',rfl⟩

/- The suffix of bindersAt has two live accumulators. Rechecking a tail
with bindersAt itself would forget which tuple projections are forbidden
in later domains. The entry equation below checks this loop against the
checker definition, including the order of the effects. -/
abbrev History := List Check.Ty × List String

def bindersFrom (d : Nat) (seq : Bool) (acc : History) (bs : List SBinder) :
    Check.M History := do
  let mut tys := acc.1
  let mut parts := acc.2
  for .mk pat dom _ in bs do
    let t ← match dom with
      | .in_ s => Check.valueDomainAt d s none seq
      | dom => Check.domainWantAt d dom none
    Check.notePat pat.sp t
    if let .in_ s := dom then
      if (Check.namesIn s).any parts.contains then
        Check.err pat.sp "this binder's domain uses a part of a tuple an earlier binder takes apart; bind that tuple by name"
    match pat with
    | .mk (.path p) _ =>
      if p.segments.length == 1 then Check.bind (Check.pathText p) t
      else Check.err pat.sp "a binder is a name or a tuple of names"
    | .mk (.tuple _) _ =>
      Check.bind "(tuple)" t
      Check.letPatternAt d pat t .none
      parts := parts ++ Check.patternNames pat
    | _ => Check.err pat.sp "a binder is a name or a tuple of names"
    tys := tys ++ [t]
  return (tys,parts)

variable {seq : Bool} {acc result : History}

theorem bindersRun :
    Check.bindersAt (d+1) bs seq = bindersFrom d seq ([],[]) bs := by
  rw [Check.bindersAt]
  rfl

/-- Distribute the loop continuation across the two binder checks. -/
private theorem bindIf {α β : Type} (p : Prop) [Decidable p] (x y : Check.M α)
    (f : α → Check.M β) :
    ((if p then x else y) >>= f) = (if p then x >>= f else y >>= f) := by
  split <;> rfl

private theorem splitLoop (b : SBinder) :
    bindersFrom d seq acc (b :: bs) =
      (bindersFrom d seq acc [b] >>= fun mid => bindersFrom d seq mid bs) := by
  -- Every branch yields the next accumulator. A generic forIn step
  -- could also stop early, in which case this equation would be false.
  obtain ⟨⟨kind,sp⟩,dom,pos⟩ := b
  cases dom <;> cases kind <;>
    simp only [bindersFrom, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind, bindIf] <;> rfl

theorem bindersCons {b : SBinder}
    (run : (bindersFrom d seq acc (b :: bs)).run before = .ok (result,after)) :
    ∃ next mid, (bindersFrom d seq acc [b]).run before = .ok (next,mid) ∧
      (bindersFrom d seq next bs).run mid = .ok (result,after) := by
  rw [splitLoop, StateT.run_bind] at run
  cases h : (bindersFrom d seq acc [b]).run before with
  | error err => rw [h] at run; contradiction
  | ok pair =>
    obtain ⟨next, mid⟩ := pair
    rw [h] at run
    exact ⟨next,mid,rfl,run⟩

/-- Induction on a successful binder check. The suffix hypothesis can be
instantiated at fresh variable and function environments, and at a smaller
translation budget. Both source domain constructors are required. -/
theorem bindersInduction (selected : BodyLimits.roots st = .ok rs)
    (run : (Check.bindersAt (d+1) bs seq).run before = .ok (result,after))
    (P : St → History → List SBinder → Prop)
    (nil : P after result [])
    (value : ∀ s m a r p e pos rest,
      (bindersFrom d seq a [.mk p (.in_ e) pos]).run s = .ok (r,m) →
      (bindersFrom d seq r rest).run m = .ok (result,after) →
      BodyLimits.SpanInjective st → P m r rest → P s a (.mk p (.in_ e) pos :: rest))
    (typed : ∀ s m a r p t pos rest,
      (bindersFrom d seq a [.mk p (.type t) pos]).run s = .ok (r,m) →
      (bindersFrom d seq r rest).run m = .ok (result,after) →
      BodyLimits.SpanInjective st → BodyLimits.Declaration.Distinct st →
      P m r rest → P s a (.mk p (.type t) pos :: rest)) :
    P before ([],[]) bs := by
  rw [bindersRun] at run
  generalize eq : (([],[]) : History) = start at run ⊢
  clear eq
  induction bs generalizing start before with
  | nil =>
    have eq : (start,before) = (result,after) := Except.ok.inj run
    cases eq
    exact nil
  | cons b bs ih =>
    obtain ⟨r,m,head,tailCheck⟩ := bindersCons run
    have rest : P m r bs := by apply ih; exact tailCheck
    cases b with
    | mk p dom pos =>
      cases dom with
      | in_ e =>
        exact value _ _ _ _ _ _ _ _ head tailCheck (BodyLimits.roots_spanInjective selected) rest
      | type t =>
        exact typed _ _ _ _ _ _ _ _ head tailCheck (BodyLimits.roots_spanInjective selected)
          (BodyLimits.roots_distinctDeclarations selected) rest

/-- The two Boolean quantifiers have the same checker continuation. -/
theorem booleanRun (all : Bool) (b : SBlock) (want : Option Check.Ty) :
    Check.exprBodyAt (d+1) (.mk (.quant (if all then .all else .exists_) bs b) sp) want =
      Check.scope (do
        let (_,_) ← Check.bindersAt d bs false
        let _ ← Check.blockAt d b (some .bool)
        return { ty := .bool }) := by
  cases all <;> rw [Check.exprBodyAt.eq_def] <;> rfl

theorem anyNotValue (body : _root_.Surface.AnyBody) (want : Option Check.Ty) (v : V) :
    (Check.exprBodyAt (d+1) (.mk (.any bs body) sp) want).run before ≠ .ok (v,after) := by
  cases bs <;> rw [Check.exprBodyAt.eq_def] <;> intro bad <;> contradiction

theorem booleanNotStep (all : Bool) (b : SBlock) :
    (Check.stepAt (d+1) (.mk (.quant (if all then .all else .exists_) bs b) sp) state).run
      before ≠ .ok ((),after) := by
  cases all <;> rw [Check.stepAt] <;> intro bad <;> contradiction

open BodyEntry (Extends)
open BodyStmt (ValueReached ActionReached)

/-- Take the committed visit from the same checker history as the
positional visit. RootLookup and declaration preservation are the
round 9 obligations, kept explicit while checker-lemmas is in draft. -/
theorem selectedTrace {g : Graph} {m : String}
    (hc : Check.checkModel g m true = .ok st) (selected : BodyLimits.roots st = .ok rs) :
    ∃ w : BodyHistory.History g m st, BodyStmt.RootLookup w →
      (∀ {i p}, BodyHistory.At w i p →
        BodyHistory.Declaration st p.key p.item p.start.cur p.sig) →
      ∀ {step r c sig}, BodyEntry.Requested rs step r c →
        BodyHistory.signature (st.callables.get? r.key) = some sig →
        ∃ j p, BodyHistory.At w j p ∧ p.key = r.key ∧ p.item = r.fn ∧
          p.start.cur = r.unit ∧ p.sig = sig ∧
          BodyEntry.CommittedEntry st r.key p.start (.graph g m) ∧ BodyStmt.BlockTrace p := by
  obtain ⟨w,visits⟩ := checkedReached hc
  refine ⟨w,?_⟩
  intro lookup preserve step r c sig requested found
  have link := lookup selected requested found
  obtain ⟨v,mem,hit⟩ := link.hit
  obtain ⟨i,pos⟩ := List.getElem?_of_mem mem
  obtain ⟨_,key,actual,a,read,trace⟩ := (visits i v).mp pos
  unfold BodyHistory.dispatched at hit
  rw [read] at hit
  cases actual with
  | none => contradiction
  | some actual =>
    have same : key = r.key := eq_of_beq hit
    subst key
    obtain ⟨_,j,p,visit,owner,committed,block⟩ := trace
    obtain ⟨item,unit,_⟩ := link.agree j p visit owner
    have signature := (preserve visit).callable
    rw [owner,found] at signature
    exact ⟨j,p,visit,owner,item,unit,(Option.some.inj signature).symm,committed,block⟩

/-- A draw spends one unit. Pick temporaries can extend the caller
before the chosen name is installed. The suffix retains its checked
state, output handler, final state and tail. -/
theorem choiceSuffix {x : _root_.Surface.Ident} {path pat ann e s σ Δ z}
    (reached : ActionReached rs d state before
      (.let_ (.mk (.path ⟨[x],path⟩) pat) ann e s :: ss) tail z (k+1) Γ cx alg out)
    (draw : BodyStmt.Draw (.mk (.path ⟨[x],path⟩) pat) e)
    (ext : BodyStmt.Preserves cx Γ Δ)
    (head : (Check.stepStmtAt d (.let_ (.mk (.path ⟨[x],path⟩) pat) ann e s)).run before =
      .ok ((),after))
    (post : BodyStmt.Post st after (Δ.extend (cx.name x.text) σ) (cx.bind x.text)) :
    ActionReached rs d state after ss tail z k (Δ.extend (cx.name x.text) σ)
      (cx.bind x.text) alg out := by
  obtain ⟨a,run,rest⟩ := BodyStmt.stepsCons reached.run
  rw [head] at run
  have eq := (Prod.mk.inj (Except.ok.inj run)).2
  subst a
  apply BodyStmt.actionSuffix (j := k) (cost := 1) reached head rest
    (.choice draw ext post.frame.scope) post
  exact Nat.lt_of_succ_lt_succ reached.site.budget

/-- Direct operands of reached statement suffixes. The caller supplies
the checked suffix, including the actual pre-state of a let after its
annotation and, for an ordinary step let, the negative action probe. -/
inductive Operand (rs : BodyLimits.RequestRoots st) (Γ : TyEnv) (c : Cx) :
    Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | predicate {d b e want v z n τ}
      (tail : ValueReached rs d want b [] e v z (n+1) Γ c τ) :
      Operand rs Γ c d b e want n
  | binding {d b p ann e s rest last result v z n τ w u}
      (suffix : ValueReached rs d result b (.let_ p ann e s :: rest) last v z (n+2) Γ c τ)
      (annotation : (ann.mapM (Check.tyAt d)).run b = .ok (w,u)) :
      Operand rs Γ c d u e w n
  | guard {Φ : FnTyEnv} {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
      {d state b e s rest last z n}
      (suffix : ActionReached rs (d+1) state b (.require e s :: rest) last z (n+2) Γ c alg out) :
      Operand rs Γ c d b e (some .bool) n
  | matching {Φ : FnTyEnv} {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
      {d state b p e s rest last z n}
      (suffix : ActionReached rs (d+1) state b (.requireLet p e s :: rest) last z (n+1) Γ c alg out) :
      Operand rs Γ c d b e none n
  | stepLet {Φ : FnTyEnv} {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
      {d state b p ann e s rest last z n w u a}
      (suffix : ActionReached rs (d+1) state b (.let_ p ann e s :: rest) last z (n+3) Γ c alg out)
      (plain : ¬ BodyStmt.Draw p e)
      (annotation : (ann.mapM (Check.tyAt d)).run b = .ok (w,u))
      (probe : (Check.actionCallAt d e).run u = .ok (none,a)) :
      Operand rs Γ c d a e w n
  | choice {Φ : FnTyEnv} {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
      {d state b p ann e s rest last z n w u one path fn label arg pos}
      (suffix : ActionReached rs (d+1) state b (.let_ p ann e s :: rest) last z (n+1) Γ c alg out)
      (call : e = .mk (.call (.mk (.path ⟨[one],path⟩) fn) [.mk label arg]) pos)
      (name : one.text = "one_of")
      (annotation : (ann.mapM (Check.tyAt d)).run b = .ok (w,u)) :
      Operand rs Γ c d u arg (w.map Check.Ty.set) n
  | stepValue {Φ : FnTyEnv} {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
      {d state b e z n u}
      (tail : ActionReached rs (d+1) state b [] e z (n+2) Γ c alg out)
      (probe : (Check.actionCallAt d e).run b = .ok (none,u))
      (value : ∃ v, (Check.exprAt d e (some state)).run u = .ok (v,z)) :
      Operand rs Γ c d u e (some state) n

/-- A Boolean quantifier in a guard consumes the guard check. The
remainder starts at exactly its post-state, even for an empty suffix. -/
theorem guardOperand {e : SExpr} {z : St}
    (h : ActionReached rs (d+1) state before (.require e sp :: ss) tail z (k+2) Γ cx alg out) :
    Operand rs Γ cx d before e (some .bool) k ∧
      ∃ v m, (Check.exprAt d e (some .bool)).run before = .ok (v,m) ∧
        BodyStmt.Suffixes (d+1) state tail z true none m ss := by
  obtain ⟨m,head,rest⟩ := BodyStmt.stepsCons h.run
  obtain ⟨v,check⟩ := BodyStmt.guardRun head
  exact ⟨.guard h,v,m,check,BodyStmt.actionSuffixes rest⟩

/-- Unpack the last step of the reached suffix before opening the
quantifier scope. Either body starts at the final binder state. -/
theorem anyVisit {b : _root_.Surface.AnyBody} {z : St}
    (h : ActionReached rs (d+1) state before [] (.mk (.any bs b) sp) z k Γ cx alg out) :
    ∃ s r a t, Check.enter.run before = .ok ((),s) ∧
      (Check.bindersAt d bs false).run s = .ok (r,a) ∧
      (match b with
       | .block body => (Check.stepBlockAt d body state).run a = .ok ((),t)
       | .arms es => (branches d state es).run a = .ok ((),t)) ∧
      Check.leave.run t = .ok ((),z) := by
  have suffix := BodyStmt.actionSuffixes h.run
  cases suffix with
  | action run =>
    cases b with
    | block body =>
      rw [anyBlockRun] at run
      obtain ⟨s,t,enter,inside,leave⟩ := BodyHistory.scopeRun run
      obtain ⟨r,a,binders,child⟩ := BodyHistory.bindRun inside
      exact ⟨s,r,a,t,enter,binders,child,leave⟩
    | arms es =>
      rw [armsRun] at run
      obtain ⟨s,t,enter,inside,leave⟩ := BodyHistory.scopeRun run
      obtain ⟨r,a,binders,child⟩ := BodyHistory.bindRun inside
      exact ⟨s,r,a,t,enter,binders,child,leave⟩

/-- The expected-value check runs after recording the intrinsic result.
Translation at the outer occurrence uses the effective result layout. -/
structure LocalValue (rs : BodyLimits.RequestRoots st) (d : Nat) (b : St)
    (e : SExpr) (want : Option Check.Ty) (raw : V) (mid : St)
    (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty) : Prop where
  operand : Operand rs Γ c (d+2) b e want n
  selected : BodyLimits.roots st = .ok rs
  sameState : c.st = st
  frame : BodyStmt.Frame b Γ c
  recursive : ∀ x a r, (x,a,r) ∈ c.recs → Φ x = some (a,r)
  fuel : 0 < n
  site : BodyLimits.site c e.sp = .ok ()
  body : (Check.exprBodyAt d e want).run b = .ok (raw,mid)
  accepts : ∀ t, want = some t → Check.compatible raw.ty t = true
  expected : ∃ recorded v z,
    (Check.exprInnerAt (d+1) e want).run b = .ok (raw,recorded) ∧
    (Check.expectedV e raw want).run recorded = .ok (v,z) ∧
    (Check.exprAt (d+2) e want).run b = .ok (v,z) ∧
    Front.lay st Front.layDepth v.ty = some τ

/-- The value block and its consumer have to agree, even if the tail's
intrinsic check ignores its expected type. -/
structure LocalBlock (d : Nat) (b : St) (block : SBlock) (t : Check.Ty) (τ : Ty)
    (st : St) : Prop where
  checked : ∃ v z, (Check.blockAt d block (some t)).run b = .ok (v,z) ∧
    Check.compatible v.ty t = true ∧ Front.lay st Front.layDepth v.ty = some τ
  result : Front.lay st Front.layDepth t = some τ

/-- A prefix visits actual binders, carries both checker accumulators, and
spends one unit per binder. The suffix is not a second root. -/
structure LocalBinders (rs : BodyLimits.RequestRoots st) (d : Nat)
    (start : St) (whole : List SBinder) (budget : Nat) (base : TyEnv) (parent : Cx)
    (b : St) (acc : History) (bs : List SBinder) (n : Nat)
    (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) : Prop where
  selected : BodyLimits.roots st = .ok rs
  scan : BodyLimits.scan st = .ok ()
  frame : BodyStmt.Frame b Γ c
  sameState : c.st = st
  recursive : ∀ x a r, (x,a,r) ∈ c.recs → Φ x = some (a,r)
  prefixRun : ∃ prior, whole = prior ++ bs ∧
    (bindersFrom d false ([],[]) prior).run start = .ok (acc,b) ∧
    n + prior.length = budget
  active : c.active = parent.active
  owner : c.key = parent.key
  environment : Extends base Γ
  remaining : bs.length ≤ n

/- Regression obligations for the three bad instantiations in #440. -/
theorem selfAvailable {v : V} {want : Option Check.Ty} {τ : Ty} {Δ : TyEnv}
    (h : LocalValue rs (d+1) before (.mk .selfValue sp) want v after k Φ Γ cx τ)
    (ext : Extends Γ Δ) :
    ∃ x σ, cx.self = some x ∧ Front.lay st Front.layDepth v.ty = some σ ∧ Δ x = some σ := by
  have run := h.body
  rw [Check.exprBodyAt.eq_def] at run
  cases has : before.body.hasSelf <;>
    simp only [_root_.Surface.Expr.k, StateT.run_bind, StateT.run_get, pure_bind, has] at run
  · contradiction
  · change Except.ok (ε := Check.Diag) (({ ty := before.body.selfTy } : V),before) =
      .ok (v,after) at run
    cases run
    obtain ⟨x,σ,name,layout,bound⟩ := (BodyEntry.scopeExtend h.frame.scope ext).receiver has
    rw [h.sameState] at layout
    exact ⟨x,σ,name,layout,bound⟩

theorem noMissingSelf {v : V} {want : Option Check.Ty} {τ : Ty}
    (h : LocalValue rs (d+1) before (.mk .selfValue sp) want v after k Φ Γ cx τ) :
    cx.self ≠ none := by
  obtain ⟨_,_,name,_,_⟩ := selfAvailable h (Δ := Γ) (fun _ _ eq => eq)
  rw [name]
  exact nofun

theorem noBoolBlockAtInt {b : SBlock} {τ : Ty} {v : V}
    (h : LocalBlock d before b .int τ st)
    (checked : (Check.blockAt d b (some .int)).run before = .ok (v,after)) : v.ty ≠ .bool := by
  obtain ⟨w,z,run,ok,_⟩ := h.checked
  rw [checked] at run
  cases run
  intro eq
  rw [eq] at ok
  change false = true at ok
  contradiction

theorem noBoolResultAtInt {b : SBlock} (h : LocalBlock d before b .bool .int st) : False := by
  have layout := h.result
  change some Ty.bool = some Ty.int at layout
  contradiction

theorem noBoolActionAtInt
    (h : ActionReached rs d .bool before ss tail after k Γ cx
      (Alg.act Φ .int) (Out.top .int)) : False :=
  BodyStmt.noBoolToIntReturn h

/- Each example is a local step of the pending mutual induction. The
checked consumer, target type and suffix are fixed before generalizing
over fresh environments and the remaining list. -/
section
variable {start mid finish : St} {raw : V} {want : Option Check.Ty} {τ : Ty}
  {base : TyEnv}

example (all : Bool) (blockSpan : Span) (selected : BodyLimits.roots st = .ok rs)
    (outer : LocalValue rs (d+2) start
      (.mk (.quant (if all then .all else .exists_) bs (.mk ss tail blockSpan)) sp) want raw mid
      (k+2) Φ base cx .bool)
    (enter : Check.enter.run start = .ok ((),before))
    (run : (Check.bindersAt (d+1) bs false).run before = .ok (result,after))
    (checked : LocalBlock (d+1) after (.mk ss tail blockSpan) .bool .bool st)
    (body : ∀ n Δ c, LocalBinders rs d before bs k base cx after result [] n Φ Δ c →
      LocalBlock (d+1) after (.mk ss tail blockSpan) .bool .bool st →
      ∃ p, trBlockAt n Φ Δ c .bool ss tail = .ok p) :
    ∀ n Δ c, LocalBinders rs d before bs k base cx before ([],[]) bs n Φ Δ c →
      ∃ p, trQuant (n+1) Φ Δ c all bs ss tail = .ok p := by
  refine bindersInduction selected run (fun s a xs => ∀ n Δ c,
    LocalBinders rs d before bs k base cx s a xs n Φ Δ c →
    ∃ p, trQuant (n+1) Φ Δ c all xs ss tail = .ok p) ?_ ?_ ?_
  · intro n Δ c reached
    obtain ⟨p,h⟩ := body n Δ c reached checked
    exact ⟨p,quantNil all h⟩
  · intro s m a r p e pos rest head next spans ih n Δ c reached
    sorry -- expression domain: effective pattern type after notePat, then quantScope
  · intro s m a r p t pos rest head next spans decls ih n Δ c reached
    sorry -- type domain: same pattern law and substitution-stable type lookup

example (b : _root_.Surface.AnyBody) (selected : BodyLimits.roots st = .ok rs)
    (outer : ActionReached rs (d+2) state start [] (.mk (.any bs b) sp) finish (k+3)
      base cx alg out)
    (enter : Check.enter.run start = .ok ((),before))
    (run : (Check.bindersAt (d+1) bs false).run before = .ok (result,after))
    (checked : match b with
      | .block z => ∃ last, (Check.stepBlockAt (d+1) z state).run after = .ok ((),last)
      | .arms es => ∃ last, (branches (d+1) state es).run after = .ok ((),last))
    (block : ∀ stmts last pos n Δ c, b = .block (.mk stmts last pos) →
      LocalBinders rs d before bs k base cx after result [] n Φ Δ c →
      ∀ τ, Front.lay st Front.layDepth state = some τ → BodyStmt.Handles Φ τ F alg out →
      ∀ z, (Check.stepBlockAt (d+1) (.mk stmts last pos) state).run after = .ok ((),z) →
      ∃ a, trBlockA n Φ Δ c F alg out stmts last = .ok a)
    (branch : ∀ es n Δ c, b = .arms es →
      LocalBinders rs d before bs k base cx after result [] n Φ Δ c →
      ∀ τ, Front.lay st Front.layDepth state = some τ → BodyStmt.Handles Φ τ F alg out →
      ∀ s m e, e ∈ es → (Check.stepBranchAt (d+1) e state).run s = .ok ((),m) →
        BodyLimits.SpanInjective st → BodyLimits.Declaration.Distinct st →
        ∃ a, trA n Φ Δ c F alg out e = .ok a) :
    ∀ n Δ c, LocalBinders rs d before bs k base cx before ([],[]) bs n Φ Δ c →
      ∃ a, trAny (n+1) Φ Δ c F alg out bs b = .ok a := by
  refine bindersInduction selected run (fun s a xs => ∀ n Δ c,
    LocalBinders rs d before bs k base cx s a xs n Φ Δ c →
    ∃ v, trAny (n+1) Φ Δ c F alg out xs b = .ok v) ?_ ?_ ?_
  · intro n Δ c reached
    obtain ⟨σ,layout,handles⟩ := outer.continuation
    cases b with
    | block z =>
      obtain ⟨stmts,last,pos⟩ := z
      obtain ⟨endState,hcheck⟩ := checked
      obtain ⟨v,h⟩ := block stmts last pos n Δ c rfl reached σ layout handles endState hcheck
      exact ⟨v,anyBlock pos h⟩
    | arms es =>
      obtain ⟨endState,hcheck⟩ := checked
      have eq := reached.sameState
      subst st
      obtain ⟨as,_,h⟩ := anyArms (cx := c) (alg := alg) (out := out) (Γ := Δ) (k := n)
        selected hcheck (branch es n Δ c rfl reached σ layout handles)
      exact ⟨alg.any as,h⟩
  · intro s m a r p e pos rest head next spans ih n Δ c reached
    cases mapsBinder (.mk p (.in_ e) pos) with
    | none => sorry -- effective pattern type and binding projections for oneOf
    | some args => sorry -- maps identity and closed keys, including repeated value reads
  · intro s m a r p t pos rest head next spans decls ih n Δ c reached
    sorry -- effective pattern type and finite type under the original substitution

example (selected : BodyLimits.roots st = .ok rs)
    (value : SExpr) (filter : Option SExpr)
    (outer : LocalValue rs (d+2) start (.mk (.setOf value bs filter) sp) want raw mid
      (k+2) Φ base cx (.set τ))
    (enter : Check.enter.run start = .ok ((),before))
    (run : (Check.bindersAt (d+1) bs false).run before = .ok (result,after))
    (projection : ∃ m v z,
      (match filter with
       | none => m = after
       | some f => ∃ p, (Check.exprAt (d+1) f (some .bool)).run after = .ok (p,m)) ∧
      (Check.exprAt (d+1) value (match want with
        | some (.set t) => some t | _ => none)).run m = .ok (v,z) ∧
      raw.ty = .set v.ty ∧ Front.lay st Front.layDepth v.ty = some τ) :
    ∀ n Δ c, LocalBinders rs d before bs k base cx before ([],[]) bs n Φ Δ c →
      bs = [] ∨ ∃ t, trUnion (n+1) Φ Δ c τ bs value filter = .ok t := by
  refine bindersInduction selected run (fun s a xs => ∀ n Δ c,
    LocalBinders rs d before bs k base cx s a xs n Φ Δ c →
    xs = [] ∨ ∃ t, trUnion (n+1) Φ Δ c τ xs value filter = .ok t) ?_ ?_ ?_
  · exact fun _ _ _ _ => .inl rfl -- EmptySetOf
  · intro s m a r p e pos rest head next spans ih n Δ c reached
    right
    cases rest with
    | nil => sorry -- final pattern type, optional filter and projection
    | cons b bs => sorry -- effective pattern type and closedValues agreement or symbolic union
  · intro s m a r p t pos rest head next spans decls ih n Δ c reached
    right
    cases rest with
    | nil => sorry -- substituted type and final pattern type
    | cons b bs => sorry -- type enumeration agreement or symbolic fallback
end

section
variable {want : Option Check.Ty} {v : V} {τ : Ty} {z : St}

example (items : List SExpr)
    (reached : LocalValue rs (d+1) before (.mk (.set items) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.set items) sp) = .ok ⟨τ,t⟩ := by
  cases items with
  | nil => sorry -- EmptyLiteralType excluded, effective set or map layout
  | cons e es => sorry -- common element type after sibling inference and narrowing

example (items : List (SExpr × SExpr))
    (reached : LocalValue rs (d+1) before (.mk (.map items) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.map items) sp) = .ok ⟨τ,t⟩ := by
  cases items with
  | nil => sorry -- effective contextual map layout
  | cons e es => sorry -- independent key and value joins and ordered entry writes

example (keys vals : SExpr) (id path call : Span)
    (run : (Check.callExprAt (d+1) (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call)
      [.mk none keys,.mk none vals] want sp).run before = .ok (v,after))
    (reached : LocalValue rs (d+2) before (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call)
      [.mk none keys,.mk none vals]) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call)
      [.mk none keys,.mk none vals]) sp) = .ok ⟨τ,t⟩ := by
  sorry -- intrinsic absence of a declaration write, key and value set layouts

example (q : _root_.Surface.Quant) (b : SBlock)
    (reached : LocalValue rs (d+1) before (.mk (.quant q bs b) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.quant q bs b) sp) = .ok ⟨τ,t⟩ := by
  cases q with
  | all => sorry -- effective coercion at the Boolean wrapper and the scoped block IH
  | exists_ => sorry -- same wrapper law, existential branch
  | choose => sorry -- QuantifierBinder excluded, head pattern type equals result type
  | sum => sorry -- QuantifierBinder and SequenceSum excluded, summand layout and enumeration

example (value : SExpr) (filter : Option SExpr)
    (reached : LocalValue rs (d+1) before (.mk (.setOf value bs filter) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.setOf value bs filter) sp) = .ok ⟨τ,t⟩ := by
  sorry -- effective result layout and coercion for trUnion, EmptySetOf excluded

example (key value : SExpr)
    (run : (Check.mapOfAt (d+1) key value bs want sp).run before = .ok (v,after))
    (reached : LocalValue rs (d+2) before (.mk (.mapOf key value bs) sp) want v after k Φ Γ cx τ) :
    BodyLimits.keyMatches key bs = false ∨ ∃ t, tr k Φ Γ cx (.mk (.mapOf key value bs) sp) = .ok ⟨τ,t⟩ := by
  cases h : BodyLimits.keyMatches key bs with
  | false => exact .inl rfl -- MapKey
  | true =>
    right
    by_cases one : bs.length = 1
    · sorry -- domainWant and the effective binder and result types
    · sorry -- tuple key and projection types across the two checker scopes

example (l r : SExpr)
    (run : (Check.binaryAt (d+1) .in_ l r want sp).run before = .ok (v,after))
    (reached : LocalValue rs (d+2) before (.mk (.binary .in_ l r) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.binary .in_ l r) sp) = .ok ⟨τ,t⟩ := by
  by_cases literal : Check.literalSet r = true
  · sorry -- effective fixed width or Int after the expectedV probe
  · by_cases infer : ∃ m, (Check.needsContextAt d r).run before = .ok (true,m)
    · sorry -- left-driven set element and coercion writes
    · by_cases range : ∃ lo hi inc, r.k = .range lo hi inc
      · sorry -- direct endpoint reads and absence of a fixed-width override
      · sorry -- right-driven element type, including the Nat probe

example (recv : SExpr) (m : _root_.Surface.Ident) (args : List SArg)
    (name : m.text = "contains" ∨ m.text = "contains_key")
    (run : (Check.methodExprAt (d+1) recv m args sp).run before = .ok (v,after))
    (reached : LocalValue rs (d+2) before (.mk (.method recv m args) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.method recv m args) sp) = .ok ⟨τ,t⟩ := by
  cases name with
  | inl h => sorry -- contains requires declared or pure method resolution in the checker
  | inr h => sorry -- contains_key dispatch, receiver owner and effective probe type

example (lo hi : SExpr) (inc : Bool)
    (reached : LocalValue rs (d+1) before (.mk (.range lo hi inc) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.range lo hi inc) sp) = .ok ⟨τ,t⟩ := by
  sorry -- effective endpoint and outer coercions for rangeValue

example (lo hi : SExpr) (inc : Bool) (l h : String)
    {start source : St} {budget : Nat} {base : TyEnv} {parent : Cx}
    (pattern : _root_.Surface.Pattern) (pos : Span) (rest whole : List SBinder)
    (body : _root_.Surface.AnyBody) (site : Span)
    (outer : ActionReached rs (d+4) state source [] (.mk (.any whole body) site) z
      (budget+3) base parent alg out)
    (entered : Check.enter.run source = .ok ((),start))
    (reached : LocalBinders rs (d+2) start whole budget base parent before acc
      (.mk pattern (.type (.mk (.range lo hi inc) sp)) pos :: rest) (k+1) Φ Γ cx)
    (run : (Check.tyAt (d+1) (.mk (.range lo hi inc) sp)).run before = .ok (.range l h,after))
    (bounds : ∃ m, (Check.boundConstAt d lo false).run before = .ok (l,m) ∧
      (Check.boundConstAt d hi (!inc)).run m = .ok (h,after)) :
    ∃ t, typeDom k Φ Γ cx (.range l h) = .ok ⟨.set .int,t⟩ := by
  sorry -- constant owner, normalized range equality and alias/const cache substitution

example (x : _root_.Surface.Ident) (set : SExpr) (b : SBlock)
    (run : (Check.stepAt (d+1) (.mk (.random x set b) sp) state).run before = .ok ((),after))
    (reached : ActionReached rs (d+1) state before [] (.mk (.random x set b) sp) after
      (k+1) Γ cx alg out) :
    ∃ a, trA k Φ Γ cx F alg out (.mk (.random x set b) sp) = .ok a := by
  sorry -- effective element type and block layout under the draw

example (pos : Span) (p : _root_.Surface.Pattern) (ann : Option _root_.Surface.TypeExpr)
    (path : _root_.Surface.Path) (callSite : Span) (arg : SExpr) (name : Check.pathText path = "one_of")
    (reached : ActionReached rs (d+1) state before (.let_ p ann
      (.mk (.call (.mk (.path path) callSite) [.mk none arg]) sp) pos :: ss) tail z (k+1)
      Γ cx alg out)
    (suffix : ∀ m Δ c, ActionReached rs (d+1) state m ss tail z k Δ c alg out →
      ∃ a, trBlockA k Φ Δ c F alg out ss tail = .ok a) :
    ∃ a, trBlockA (k+1) Φ Γ cx F alg out (.let_ p ann
      (.mk (.call (.mk (.path path) callSite) [.mk none arg]) sp) pos :: ss) tail = .ok a := by
  obtain ⟨m,run,rest⟩ := BodyStmt.stepsCons reached.run
  have head := BodyStmt.actionHead run
  have checked := BodyStmt.actionSuffixes rest
  by_cases maps : ∃ keys vals, BodyStmt.Maps arg keys vals
  · sorry -- annotation in original scope, closed-key agreement and continuation after each pick
  · sorry -- annotation in original scope, element layout and suffix under the chosen name
end

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
