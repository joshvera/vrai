import Pipeline.Surface.Tr.FragmentBlocks
import Pipeline.Surface.Tr.Whole.Records.BodySlot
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

/-- The checker has consumed exactly the arms before this suffix.
Equal expressions at different positions can have different pre-states. -/
def ArmPrefix (d : Nat) (state : Check.Ty) (start : St) (whole : List SExpr)
    (b : St) (rest : List SExpr) : Prop :=
  ∃ earlier, whole = earlier ++ rest ∧ (branches d state earlier).run start = .ok ((),b)

private theorem branchesPush {e : SExpr} {m : St}
    (first : (Check.stepBranchAt d e state).run before = .ok ((),m))
    (rest : (branches d state xs).run m = .ok ((),after)) :
    (branches d state (e :: xs)).run before = .ok ((),after) := by
  unfold branches at *
  simp only [List.forIn_cons,StateT.run_bind,first,bindOk] at rest ⊢
  exact rest

private theorem armsSnoc {e : SExpr} {m : St}
    (run : (branches d state xs).run before = .ok ((),m))
    (last : (Check.stepBranchAt d e state).run m = .ok ((),after)) :
    (branches d state (xs ++ [e])).run before = .ok ((),after) := by
  induction xs generalizing before with
  | nil =>
    cases run
    exact branchesPush last rfl
  | cons x xs ih =>
    obtain ⟨u,first,rest⟩ := branchesCons run
    exact branchesPush first (ih rest)

theorem ArmPrefix.advance {b : St} {e : SExpr} {rest : List SExpr}
    (prior : ArmPrefix d state before xs b (e :: rest))
    (head : (Check.stepBranchAt d e state).run b = .ok ((),after)) :
    ArmPrefix d state before xs after rest := by
  obtain ⟨earlier,rfl,run⟩ := prior
  exact ⟨earlier ++ [e],by simp,armsSnoc run head⟩

/-- Preserve order and multiplicity, including repeated equal branches.
The mutual hypothesis applies to each actual checked child in its own
pre-state, with the same continuation and local budget. -/
theorem anyArms {rs' : BodyLimits.RequestRoots cx.st} (selected : BodyLimits.roots cx.st = .ok rs')
    (run : (branches d state xs).run before = .ok ((), after))
    (child : ∀ b m e rest, ArmPrefix d state before xs b (e :: rest) →
      (Check.stepBranchAt d e state).run b = .ok ((), m) →
      (branches d state rest).run m = .ok ((),after) →
      BodyLimits.SpanInjective cx.st → BodyLimits.Declaration.Distinct cx.st →
      ∃ a, trA k Φ Γ cx F alg out e = .ok a) :
    ∃ as : List (F Γ), as.length = xs.length ∧
      trAny (k+1) Φ Γ cx F alg out [] (.arms xs) = .ok (alg.any as) := by
  have go (ys : List SExpr) (b : St) (prior : ArmPrefix d state before xs b ys)
      (ok : (branches d state ys).run b = .ok ((), after)) :
      ∃ as : List (F Γ), as.length = ys.length ∧
        ys.mapM (trA k Φ Γ cx F alg out) = .ok as := by
    induction ys generalizing b with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons e es ih =>
      obtain ⟨mid,head,rest⟩ := branchesCons ok
      obtain ⟨a,ha⟩ := child b mid e es prior head rest
        (BodyLimits.roots_spanInjective selected) (BodyLimits.roots_distinctDeclarations selected)
      obtain ⟨as,len,hs⟩ := ih mid (prior.advance head) rest
      refine ⟨a :: as, by simp [len], ?_⟩
      rw [List.mapM_cons,ha,hs]
      rfl
  obtain ⟨as,len,hs⟩ := go xs before ⟨[],rfl,rfl⟩ run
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
positional visit. The selected tables fix the declaration at each key. -/
theorem selectedTrace {g : Graph} {m : String}
    (hc : Check.checkModel g m true = .ok st) (selected : BodyLimits.roots st = .ok rs) :
    ∃ w : BodyHistory.History g m st, BodySound.Tables rs →
      ∀ {step r c sig}, BodyEntry.Requested rs step r c →
        BodyHistory.signature (st.callables.get? r.key) = some sig →
        ∃ j p, BodyHistory.At w j p ∧ p.key = r.key ∧ p.item = r.fn ∧
          p.start.cur = r.unit ∧ p.sig = sig ∧
          BodyEntry.CommittedEntry st r.key p.start (.graph g m) ∧ BodyStmt.BlockTrace p := by
  obtain ⟨w,visits⟩ := checkedReached hc
  refine ⟨w,?_⟩
  intro tables step r c sig requested found
  have link := BodySound.rootLookup w selected tables selected requested found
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
    have signature := (BodyHistory.declarationPreservation selected visit).callable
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
the checked suffix. Its index is the fuel inside the block wrapper.
Keep the actual pre-state of a let after its
annotation and, for an ordinary step let, the negative action probe. -/
inductive Operand (rs : BodyLimits.RequestRoots st) (Γ : TyEnv) (c : Cx) :
    Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | predicate {d b e want v z n τ}
      (tail : ValueReached rs d want b [] e v z n Γ c τ) :
      Operand rs Γ c d b e want n
  | binding {d b p ann e s rest last result v z n τ w u}
      (suffix : ValueReached rs d result b (.let_ p ann e s :: rest) last v z (n+1) Γ c τ)
      (annotation : (ann.mapM (Check.tyAt d)).run b = .ok (w,u)) :
      Operand rs Γ c d u e w n
  | guard {Φ : FnTyEnv} {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
      {d state b e s rest last z n}
      (suffix : ActionReached rs (d+1) state b (.require e s :: rest) last z (n+1) Γ c alg out) :
      Operand rs Γ c d b e (some .bool) n
  | matching {Φ : FnTyEnv} {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
      {d state b p e s rest last z n}
      (suffix : ActionReached rs (d+1) state b (.requireLet p e s :: rest) last z n Γ c alg out) :
      Operand rs Γ c d b e none n
  | stepLet {Φ : FnTyEnv} {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
      {d state b p ann e s rest last z n w u a}
      (suffix : ActionReached rs (d+1) state b (.let_ p ann e s :: rest) last z (n+2) Γ c alg out)
      (plain : ¬ BodyStmt.Draw p e)
      (annotation : (ann.mapM (Check.tyAt d)).run b = .ok (w,u))
      (probe : (Check.actionCallAt d e).run u = .ok (none,a)) :
      Operand rs Γ c d a e w n
  | choice {Φ : FnTyEnv} {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
      {d state b p ann e s rest last z n w u one path fn label arg pos}
      (suffix : ActionReached rs (d+1) state b (.let_ p ann e s :: rest) last z n Γ c alg out)
      (call : e = .mk (.call (.mk (.path ⟨[one],path⟩) fn) [.mk label arg]) pos)
      (name : one.text = "one_of")
      (annotation : (ann.mapM (Check.tyAt d)).run b = .ok (w,u)) :
      Operand rs Γ c d u arg (w.map Check.Ty.set) n
  | stepValue {Φ : FnTyEnv} {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
      {d state b e z n u}
      (tail : ActionReached rs (d+1) state b [] e z (n+1) Γ c alg out)
      (probe : (Check.actionCallAt d e).run b = .ok (none,u))
      (value : ∃ v, (Check.exprAt d e (some state)).run u = .ok (v,z)) :
      Operand rs Γ c d u e (some state) n

/-- A Boolean quantifier in a guard consumes the guard check. The
remainder starts at exactly its post-state, even for an empty suffix. -/
theorem guardOperand {e : SExpr} {z : St}
    (selected : BodyLimits.roots st = .ok rs)
    (h : ActionReached rs (d+1) state before (.require e sp :: ss) tail z (k+1) Γ cx alg out) :
    Operand rs Γ cx d before e (some .bool) k ∧
      ∃ v m, (Check.exprAt d e (some .bool)).run before = .ok (v,m) ∧
        BodyStmt.Suffixes (d+1) state tail z true none m ss := by
  obtain ⟨m,head,rest⟩ := BodyStmt.stepsCons h.run
  obtain ⟨v,check⟩ := BodyStmt.guardRun head
  have mode := (((BodyHistory.Pass.step (d+1)).stepStmtAt _).run (b := true) head).structLets
  exact ⟨.guard h,v,m,check,BodyStmt.actionSuffixes (mode.trans (h.site.plain selected)) rest⟩

/-- Unpack the last step of the reached suffix before opening the
quantifier scope. Either body starts at the final binder state. -/
theorem anyVisit {b : _root_.Surface.AnyBody} {z : St}
    (selected : BodyLimits.roots st = .ok rs)
    (h : ActionReached rs (d+1) state before [] (.mk (.any bs b) sp) z k Γ cx alg out) :
    ∃ s r a t, Check.enter.run before = .ok ((),s) ∧
      (Check.bindersAt d bs false).run s = .ok (r,a) ∧
      (match b with
       | .block body => (Check.stepBlockAt d body state).run a = .ok ((),t)
       | .arms es => (branches d state es).run a = .ok ((),t)) ∧
      Check.leave.run t = .ok ((),z) := by
  have suffix := BodyStmt.actionSuffixes (h.site.plain selected) h.run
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

/-- Replaying the same binder and ordered projections on both environments
preserves extension, even when a write shadows a name at another type. -/
theorem extendBinder {Δ : TyEnv} (ext : Extends Γ Δ) (x : Var) (τ : Ty)
    (lets : List (PLet Φ)) :
    Extends (BodyStmt.letEnv lets (Γ.extend x τ)) (BodyStmt.letEnv lets (Δ.extend x τ)) := by
  have write {A B : TyEnv} (h : Extends A B) (v : Var) (t : Ty) :
      Extends (A.extend v t) (B.extend v t) := by
    intro y σ read
    by_cases eq : y = v
    · simpa [TyEnv.extend, eq] using read
    · simp only [TyEnv.extend, ite_eq_right eq] at read ⊢
      exact h y σ read
  suffices go : ∀ A B : TyEnv, Extends A B →
      Extends (BodyStmt.letEnv lets A) (BodyStmt.letEnv lets B) from
    go _ _ (write ext x τ)
  induction lets with
  | nil => exact fun _ _ h => h
  | cons l ls ih => exact fun _ _ h => ih _ _ (write h l.x l.ty)

/-- The checked prefix consumes one unit per binder. At entry, `bound`
is the outer environment. Each recursive step replaces it with the
environment after that binder and its pattern lets. -/
structure LocalBinders (rs : BodyLimits.RequestRoots st) (d : Nat)
    (start : St) (whole : List SBinder) (budget : Nat) (bound : TyEnv) (parent : Cx)
    (b : St) (acc : History) (bs : List SBinder) (n : Nat)
    (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) : Prop where
  selected : BodyLimits.roots st = .ok rs
  scan : BodyLimits.scan st = .ok ()
  boundFrame : BodyStmt.Frame b bound c
  sameState : c.st = st
  recursive : ∀ x a r, (x,a,r) ∈ c.recs → Φ x = some (a,r)
  prefixRun : ∃ prior, whole = prior ++ bs ∧
    (bindersFrom d false ([],[]) prior).run start = .ok (acc,b) ∧
    n + prior.length = budget
  active : c.active = parent.active
  owner : c.key = parent.key
  environment : Extends bound Γ
  remaining : bs.length ≤ n

theorem LocalBinders.frame {start : St} {whole : List SBinder} {budget : Nat}
    {bound : TyEnv} {parent : Cx}
    (h : LocalBinders rs d start whole budget bound parent before acc bs k Φ Γ cx) :
    BodyStmt.Frame before Γ cx :=
  ⟨h.boundFrame.unit, h.boundFrame.owner, h.boundFrame.active, h.boundFrame.recording,
    BodyEntry.scopeExtend h.boundFrame.scope h.environment⟩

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

private theorem appendBinder {prior : List SBinder} {b : SBinder} {m : St}
    {mid : History} (prefixRun : (bindersFrom d false acc prior).run before = .ok (mid,m))
    (step : (bindersFrom d false mid [b]).run m = .ok (result,after)) :
    (bindersFrom d false acc (prior ++ [b])).run before = .ok (result,after) := by
  induction prior generalizing before acc with
  | nil =>
    have eq : (acc,before) = (mid,m) := Except.ok.inj prefixRun
    cases eq
    exact step
  | cons x xs ih =>
    obtain ⟨a,s,head,tail⟩ := bindersCons prefixRun
    rw [List.cons_append,splitLoop,StateT.run_bind,head,bindOk]
    exact ih tail

/-- Keep the checked prefix and change the reference environment at
the write. The suffix extends the newly bound names, even after a pick
temporary or a shadowing binder. -/
theorem LocalBinders.advance {start : St} {whole : List SBinder} {budget : Nat}
    {bound Δ : TyEnv} {parent next : Cx} {b : SBinder}
    (h : LocalBinders rs d start whole budget bound parent before acc (b :: bs) (k+1) Φ Γ cx)
    (step : (bindersFrom d false acc [b]).run before = .ok (result,after))
    (frame : BodyStmt.Frame after Δ next) (same : next.st = cx.st)
    (key : next.key = cx.key) (recs : next.recs = cx.recs) :
    LocalBinders rs d start whole budget Δ parent after result bs k Φ Δ next := by
  refine ⟨h.selected,h.scan,frame,same.trans h.sameState,?_,?_,?_,key.trans h.owner,
    fun _ _ eq => eq,Nat.le_of_succ_le_succ h.remaining⟩
  · rw [recs]
    exact h.recursive
  · obtain ⟨prior,split,run,cost⟩ := h.prefixRun
    refine ⟨prior ++ [b], by simp [split], appendBinder run step, ?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  · rw [frame.active,key,← h.boundFrame.active,h.active]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
