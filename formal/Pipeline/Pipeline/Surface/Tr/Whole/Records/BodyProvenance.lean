import Pipeline.Surface.Tr.Whole.Records.BodyStmt
import Pipeline.Surface.Tr.Whole.Records.BodyResultTrace

/-! F0019, #440. Statement visits in a successful recording run.
The source derivation uses neither a translation nor a fuel hypothesis. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun scopeRun)
open BodyBindings (Write push writes origins patternTrace Introduced stepRun)

variable {d : Nat} {s z : St} {ss : List SStmt} {tail : SExpr} {ret : Check.Ty}

/-- A successful head retains the exact point at which a pattern
introduces names. For a matching guard the pattern is refutable and
its post-state feeds the exhaustiveness check. -/
inductive Head (s z : St) : Bool → Nat → SStmt → Prop where
  | value {d p ann e sp w u v a}
      (annotation : (ann.mapM (Check.tyAt d)).run s = .ok (w,u))
      (rhs : (Check.exprAt d e w).run u = .ok (v,a))
      (pattern : (Check.letPatternAt d p v.ty v.plain).run a = .ok ((),z))
      (post : z = (writes d p v.ty v.plain).foldl push a)
      (order : (writes d p v.ty v.plain).map Write.origin = origins p) :
      Head s z false d (.let_ p ann e sp)
  | step {d p ann e sp w u bound a ws}
      (annotation : (ann.mapM (Check.tyAt d)).run s = .ok (w,u))
      (intro : Introduced d p e w u bound a ws)
      (post : z = ws.foldl push a) :
      Head s z true (d+1) (.let_ p ann e sp)
  | guard {d e sp v}
      (test : (Check.exprAt d e (some .bool)).run s = .ok (v,z)) :
      Head s z true (d+1) (.require e sp)
  | matching {d p e sp a b v pat missing}
      (rhs : (Check.exprAt d e none).run s = .ok (v,a))
      (pattern : (Check.patternAt d p v.ty none).run a = .ok (pat,b))
      (refutable : (Check.missing v.ty [pat]).run b = .ok (some missing,z)) :
      Head s z true (d+1) (.requireLet p e sp)

theorem bindingEffect {stmt} (head : (binding d stmt).run s = .ok ((),z)) :
    BodyHistory.Pass.Effect true s z := by
  cases stmt with
  | require | requireLet => contradiction
  | let_ =>
    obtain ⟨_,_,⟨_,_,_,read,expr,_,pat⟩⟩ := rhsRun head
    have safe := BodyHistory.Pass.step d
    exact ((BodyBindings.annotationPass read).trans ((safe.exprAt _ _).run expr)).trans
      ((safe.letPatternAt _ _ _).run pat)

theorem headEffect {step : Bool} {d stmt b u}
    (head : (if step then Check.stepStmtAt d stmt else binding d stmt).run b = .ok ((),u)) :
    BodyHistory.Pass.Effect true b u := by
  cases step with
  | true => exact ((BodyHistory.Pass.step d).stepStmtAt stmt).run head
  | false => exact bindingEffect head

theorem valueHead {stmt} (plain : s.structLets = false) (h : (binding d stmt).run s = .ok ((),z)) :
    Head s z false d stmt := by
  cases stmt with
  | require | requireLet => contradiction
  | let_ =>
    obtain ⟨w,t,⟨u,v,a,ann,rhs,_,pat⟩⟩ := rhsRun h
    have flag := (BodyBindings.annotationPass ann).structLets.trans plain
    have ordinary := (((BodyHistory.Pass.step d).exprAt _ _).run (b := true) rhs).structLets.trans flag
    exact .value ann rhs pat (patternTrace ordinary pat).1 (patternTrace ordinary pat).2

theorem actionHead {stmt} (plain : s.structLets = false) (h : (Check.stepStmtAt d stmt).run s = .ok ((),z)) :
    Head s z true d stmt := by
  cases d with
  | zero => rw [Check.stepStmtAt] at h; contradiction
  | succ d =>
    cases stmt with
    | let_ =>
      obtain ⟨_,_,_,_,_,ann,intro,post⟩ := stepRun plain h
      exact .step ann intro post
    | require =>
      obtain ⟨_,test⟩ := guardRun h
      exact .guard test
    | requireLet =>
      rw [Check.stepStmtAt] at h
      obtain ⟨v,a,rhs,h⟩ := bindRun h
      obtain ⟨pat,b,pattern,h⟩ := bindRun h
      obtain ⟨miss,t,missing,h⟩ := bindRun h
      cases miss with
      | none => contradiction
      | some _ => cases h; exact .matching rhs pattern missing

/-- Keep the original tail, expected type, result and final state at
every suffix, including the one after the last statement. -/
inductive Suffixes (d : Nat) (ret : Check.Ty) (tail : SExpr) (z : St) :
    Bool → Option V → St → List SStmt → Prop where
  | value {v} {s : St} (run : (Check.exprAt d tail (some ret)).run s = .ok (v,z)) :
      Suffixes d ret tail z false (some v) s []
  | action {s : St} (run : (Check.stepAt d tail ret).run s = .ok ((),z)) :
      Suffixes d ret tail z true none s []
  | cons {step : Bool} {v} {s a : St} {stmt rest}
      (run : (if step then Check.stepStmtAt d stmt else binding d stmt).run s = .ok ((),a))
      (head : Head s a step d stmt)
      (suffix : Suffixes d ret tail z step v a rest) :
      Suffixes d ret tail z step v s (stmt :: rest)

theorem valueSuffixes {v} (plain : s.structLets = false) (run : (values d (some ret) ss tail).run s = .ok (v,z)) :
    Suffixes d ret tail z false (some v) s ss := by
  induction ss generalizing s with
  | nil =>
    simp only [values,List.forIn_nil,pure_bind] at run
    exact .value run
  | cons _ _ ih =>
    obtain ⟨_,head,rest⟩ := valuesCons run
    exact .cons head (valueHead plain head) (ih ((bindingEffect head).structLets.trans plain) rest)

theorem actionSuffixes (plain : s.structLets = false) (run : (steps d ret ss tail).run s = .ok ((),z)) :
    Suffixes d ret tail z true none s ss := by
  induction ss generalizing s with
  | nil =>
    simp only [steps,List.forIn_nil,pure_bind] at run
    exact .action run
  | cons _ _ ih =>
    obtain ⟨_,head,rest⟩ := stepsCons run
    exact .cons head (actionHead plain head)
      (ih ((((BodyHistory.Pass.step d).stepStmtAt _).run (b := true) head).structLets.trans plain) rest)

/-- The scope brackets enclose the whole visit. The state after the
last head is the one in which the checker checks the return expression. -/
def OrdinaryTrace (p : BodyHistory.Block) : Prop :=
  ∃ xs e sp b a v t, p.item.body = .mk xs e sp ∧
    Check.enter.run p.start = .ok ((),b) ∧
    Suffixes (checkDepth-1) p.sig.result e a p.sig.action v b xs ∧
    Check.leave.run a = .ok ((),t)

/-- Only nominal return types with a propagating let use the separate
Result loop. All ordinary suffixes retain their original depth. -/
def BlockTrace (p : BodyHistory.Block) : Prop := OrdinaryTrace p ∨ ResultTrace p

theorem plainAt {g : Graph} {model : String} {st : St} {w : BodyHistory.History g model st}
    {i p} (pos : BodyHistory.At w i p) : p.start.structLets = false := by
  have eq := BodyHistory.Pass.modesAt pos
  rw [BodyHistory.recordingStartOfStable (w := w) (BodyHistory.resolvedInputStability w)] at eq
  exact congrArg (fun f => f.2.2) eq

theorem traceBlock {g : Graph} {model : String} {st : St} {w : BodyHistory.History g model st}
    {i p} (pos : BodyHistory.At w i p) : BlockTrace p := by
  have plain := plainAt pos
  obtain ⟨t,run⟩ := pos.checked
  cases body : p.item.body with
  | mk xs e sp =>
    rw [body] at run
    split at run
    · rename_i action
      rw [Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,stepBlockRun] at run
      obtain ⟨b,a,entered,loop,left⟩ := scopeRun run
      refine .inl ⟨xs,e,sp,b,a,none,t,body,entered,?_,left⟩
      rw [action]
      exact actionSuffixes (by cases entered; exact plain) loop
    · rename_i value
      obtain ⟨result,run⟩ := run
      have ordinary (check : (Check.block (.mk xs e sp) (some p.sig.result)).run p.start =
          .ok (result,t)) : BlockTrace p := by
        rw [Check.block,show checkDepth = (checkDepth-1)+1 from rfl,blockRun] at check
        obtain ⟨b,a,entered,check,left⟩ := scopeRun check
        obtain ⟨v,u,loop,last⟩ := bindRun check
        cases last
        refine .inl ⟨xs,e,sp,b,_,some v,t,body,entered,?_,left⟩
        rw [Bool.eq_false_iff.mpr value]
        exact valueSuffixes (by cases entered; exact plain) loop
      unfold Check.fnBlock at run
      split at run
      · rename_i id nominal
        cases has : Check.hasTryLet xs with
        | true => exact .inr (traceResult plain (Bool.eq_false_iff.mpr value) nominal body has run)
        | false =>
          apply ordinary
          simpa only [Check.resultBlock,has,Bool.false_eq_true,↓reduceIte,bind_pure] using run
      · exact ordinary run

theorem BlockTrace.ordinary {p} (trace : BlockTrace p)
    (mode : p.sig.action = true ∨ p.sig.result = .bool) : OrdinaryTrace p := by
  rcases trace with ok | ⟨act,_,nom,_⟩
  · exact ok
  · simp [act,nom] at mode

/-- Account for each position, even when several visits have the same
spelling. A non-body visit must supply the actual absent signature.
For functions and actions we get both the positional derivation and
the canonical committed entry for the dispatched key. -/
theorem checkedStatements {g : Graph} {m : String} {st : St}
    (hc : Check.checkModel g m true = .ok st) :
    ∃ w : BodyHistory.History g m st, ∀ i v, w.visits[i]? = some v →
      ∃ k sig a, BodyHistory.lookup v = .ok (k,sig,a) ∧
        match sig with
        | none => BodyHistory.blockAt v = none
        | some sig =>
          (∃ p, BodyHistory.At w i p ∧ p.key = k ∧ p.item = v.job.item ∧
            p.sig = sig ∧ BlockTrace p) ∧
          (∃ j q, BodyHistory.At w j q ∧ q.key = k ∧
            BodyEntry.CommittedEntry st k q.start (.graph g m) ∧ BlockTrace q) := by
  obtain ⟨w,entries⟩ := BodyEntry.checkedEntries hc
  refine ⟨w,?_⟩
  intro i v pos
  obtain ⟨k,sig,a,read,visit⟩ := BodyHistory.checkedAt w pos
  refine ⟨k,sig,a,read,?_⟩
  cases sig with
  | none => exact visit
  | some sig =>
    obtain ⟨p,here,key,item,fn⟩ := visit
    obtain ⟨j,q,first,eq,committed⟩ := entries k
      ⟨v,List.mem_of_getElem? pos,by simp [BodyHistory.dispatched,read]⟩
    exact ⟨⟨p,here,key,item,fn,traceBlock here⟩,
      ⟨j,q,first,eq,committed,traceBlock first⟩⟩

open TypedTLA
open BodyEntry (Scope)

/-- Only still-visible targets and the separate receiver must survive
a write. Allow a new binding to reuse the target of the name it shadows. -/
theorem writeScope {Γ Δ : TyEnv} {c : Cx} {x : Var} {w : Write} {τ : Ty}
    (scope : Scope s Γ c) (post : z = push s w)
    (layout : Front.lay c.st Front.layDepth w.ty = some τ)
    (bound : Δ x = some τ)
    (receiver : ∀ y, c.self = some y → Δ y = Γ y)
    (keep : ∀ n y, n ≠ w.origin.name → c.locals.lookup n = some y → Δ y = Γ y) :
    Scope z Δ (c.bindVar w.origin.name x) := by
  subst z
  constructor
  · intro has
    obtain ⟨y,σ,hy,lay,inScope⟩ := scope.receiver has
    exact ⟨y,σ,hy,lay,(receiver y hy).trans inScope⟩
  · intro n t o seen
    change BodyBindings.visible (push s w) n = some (t,o) at seen
    rw [BodyBindings.visiblePush] at seen
    by_cases eq : n = w.origin.name
    · rw [ite_eq_left eq] at seen
      cases seen
      exact ⟨x,τ,.inl (by simp [Cx.bindVar,eq]),layout,bound⟩
    · rw [ite_eq_right eq] at seen
      obtain ⟨y,σ,read,lay,inScope⟩ := scope.visible n t o seen
      have rest : (c.bindVar w.origin.name x).locals.lookup n = c.locals.lookup n := by
        simp [Cx.bindVar,List.lookup,beq_eq_false_iff_ne.mpr eq]
      rcases read with hit | ⟨miss,self,hy⟩
      · exact ⟨y,σ,.inl (rest.trans hit),lay,(keep n y eq hit).trans inScope⟩
      · exact ⟨y,σ,.inr ⟨rest.trans miss,self,hy⟩,lay,(receiver y hy).trans inScope⟩

theorem nameScope {Γ Δ : TyEnv} {c : Cx} {name : String} {t info τ}
    (scope : Scope s Γ c) (post : z = push s ⟨.source name,t,info⟩)
    (layout : Front.lay c.st Front.layDepth t = some τ)
    (receiver : ∀ y, c.self = some y → (Δ.extend (c.name name) τ) y = Γ y)
    (keep : ∀ n y, n ≠ name → c.locals.lookup n = some y →
      (Δ.extend (c.name name) τ) y = Γ y) :
    Scope z (Δ.extend (c.name name) τ) (c.bind name) :=
  writeScope scope post layout (by simp [TyEnv.extend]) receiver keep

private theorem expectBoolean {t sp}
    (ok : (Check.expectTy t .bool sp).run s = .ok ((),z)) : t = .bool := by
  unfold Check.expectTy at ok
  split at ok
  · cases t <;> first | rfl | contradiction
  · obtain ⟨_,_,_,rest⟩ := bindRun ok
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

private theorem expectedBoolean {e v r}
    (ok : (Check.expectedV e v (some .bool)).run s = .ok (r,z)) : r.ty = .bool := by
  have narrow : Check.narrowsToNat v.ty .bool = false := by cases v.ty <;> rfl
  have coerce : Check.needsCoerce v.ty .bool = false := by cases v.ty <;> rfl
  simp only [Check.expectedV,show (Check.Ty.bool == .nat) = false from rfl,
    narrow,coerce,Bool.false_and,Bool.false_eq_true,↓reduceIte,Check.coerce,
    Bool.not_false] at ok
  split at ok
  split at ok
  · obtain ⟨_,_,_,rest⟩ := bindRun ok
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction
  all_goals
    obtain ⟨_,_,h,rest⟩ := bindRun ok
    have ty := expectBoolean h
    rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
    repeat' first | solve | cases rest; exact ty
                  | split at rest

/-- A guard uses the same expected-value check as a predicate tail. -/
theorem guardBoolean {e v}
    (h : (Check.exprAt d e (some .bool)).run s = .ok (v,z)) : v.ty = .bool := by
  cases d with
  | zero => rw [Check.exprAt] at h; contradiction
  | succ d =>
    rw [Check.exprAt] at h
    obtain ⟨_,_,_,finish⟩ := bindRun h
    exact expectedBoolean finish

/-- A successful check with a Boolean expectation returns Bool, including
after the literal flag is discarded on a nonempty block. -/
theorem predicateResult {body result}
    (ok : (Check.block body (some .bool)).run s = .ok (result,z)) :
    result.ty = .bool := by
  obtain ⟨xs,e,sp⟩ := body
  rw [Check.block,show checkDepth = (checkDepth-1)+1 from rfl,blockRun] at ok
  obtain ⟨_,_,_,run,_⟩ := scopeRun ok
  obtain ⟨v,u,loop,last⟩ := bindRun run
  have ending {d : Nat} {b : St} {ss : List SStmt}
      (h : (values d (some .bool) ss e).run b = .ok (v,u)) : v.ty = .bool := by
    induction ss generalizing b with
    | cons _ _ ih =>
      obtain ⟨_,_,rest⟩ := valuesCons h
      exact ih rest
    | nil =>
      simp only [values,List.forIn_nil,pure_bind] at h
      exact guardBoolean h
  have ty := ending loop
  cases last
  split <;> exact ty

variable {g : Graph} {model : String} {st : St} {rs : BodyLimits.RequestRoots st}
  {r : BodyLimits.Root} {c : Cx} {step : Bool}

/-- Compare the whole typed argument list with the selected signature.
A state argument is either the sole receiver or the sole source parameter.
There is no restriction on the spelling of a source parameter. -/
def rootArguments (f : FnItem) (expected actual : List Check.Ty) : Bool :=
  actual == expected && match expected,f.selfParam,f.params with
    | [],none,[] | [_],some _,[] | [_],none,[_] => true
    | _,_,_ => false

/-- Correspondence at a selected declaration, before inspecting its body.
The two lists count a receiver as an argument, never as a named parameter. -/
structure RootDeclaration (w : BodyHistory.History g model st)
    (r : BodyLimits.Root) (sig : BodyHistory.Signature) : Prop where
  installed : st.fnDefs.get? r.key = some (r.fn,r.unit)
  hit : ∃ v ∈ w.visits, BodyHistory.dispatched r.key v = true
  agree : ∀ i p, BodyHistory.At w i p → p.key = r.key →
    p.item = r.fn ∧ p.start.cur = r.unit ∧
    p.item.kind = (if sig.action then .action else .fn) ∧
    p.sig.action = sig.action ∧ p.sig.result = sig.result ∧
    rootArguments p.item sig.params p.sig.params = true

/-- The open lookup law only ranges over actual selected roots. Keeping
a key while substituting another item in a request cannot justify a visit. -/
def RootLookup (w : BodyHistory.History g model st) : Prop :=
  ∀ {rs : BodyLimits.RequestRoots st} {step r c sig},
    BodyLimits.roots st = .ok rs → BodyEntry.Requested rs step r c →
    BodyHistory.signature (st.callables.get? r.key) = some sig → RootDeclaration w r sig

private theorem requestedSignature (req : BodyEntry.Requested rs step r c) :
    ∃ args, BodyHistory.signature (st.callables.get? r.key) =
      some ⟨args,step,if step then rs.state else .bool⟩ ∧
      ((args = [] ∧ c = Cx.forCall st r.unit r.key r.fn.name.text) ∨
       (args = [rs.state] ∧ c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn)) := by
  cases step with
  | true =>
    rcases req with ⟨_,init,ctx⟩ | ⟨_,next,ctx⟩
    · exact ⟨[],by rw [init]; rfl,.inl ⟨rfl,ctx⟩⟩
    · exact ⟨[rs.state],by rw [next]; rfl,.inr ⟨rfl,ctx⟩⟩
  | false =>
    obtain ⟨⟨_,test,_,rfl⟩,ctx⟩ := req
    have sig := test.property
    unfold BodyLimits.BooleanAt at sig
    exact ⟨[rs.state],by rw [sig]; rfl,.inr ⟨rfl,ctx⟩⟩

/-- A second request can repeat a key, but cannot change its declaration
or unit. Both occurrences must come from the selected roots. -/
theorem selectedKeyUnique {w : BodyHistory.History g model st} {step' r' c'}
    (law : RootLookup w) (selected : BodyLimits.roots st = .ok rs)
    (left : BodyEntry.Requested rs step r c) (right : BodyEntry.Requested rs step' r' c')
    (same : r.key = r'.key) : r.fn = r'.fn ∧ r.unit = r'.unit := by
  obtain ⟨_,sig,_⟩ := requestedSignature left
  obtain ⟨_,sig',_⟩ := requestedSignature right
  have a := (law selected left sig).installed
  have b := (law selected right sig').installed
  rw [same] at a
  exact Prod.mk.inj (Option.some.inj (a.symm.trans b))

private theorem initArguments {f ps} (ok : rootArguments f [] ps = true) :
    ps = [] ∧ f.selfParam = none ∧ f.params = [] := by
  obtain ⟨args,h⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨eq_of_beq args,?_⟩
  split at h <;> first | contradiction | exact ⟨by assumption,by assumption⟩

private theorem stateArguments {f ps t} (ok : rootArguments f [t] ps = true) :
    ps = [t] ∧ (f.selfParam = none → f.params.length = 1) ∧
      (f.selfParam.isSome = true → f.params = []) := by
  obtain ⟨args,h⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨eq_of_beq args,?_⟩
  split at h <;> simp_all

/-- The local state-only path is the specialization where reconstructing
the resolved input from the final units, model and plain bindings agrees
with the input of checkModel. -/
theorem stateEntry {b : St} (w : BodyHistory.History g model st)
    (same : w.source = BodyEntry.recordingStart st)
    (entry : BodyEntry.Entry rs step r b c (.graph g model)) :
    BodyEntry.Entry rs step r b c := by
  obtain ⟨start,finish,committed,rest⟩ := entry.block
  refine ⟨entry.requested,entry.installed,start,finish,?_,rest⟩
  refine ⟨⟨_,w.info,w.final,rfl,?_,w.output⟩,?_⟩
  · rw [← same]; exact w.run
  · have h := committed.atEntry
    rw [BodyEntry.entryAt,BodyEntry.Recording.input,w.input,BodyHistory.okBind] at h
    rw [BodyEntry.entryAt,BodyEntry.Recording.input,BodyHistory.okBind,← same]
    exact h

/-- The sole target obligation for a state argument is the state layout
and variable. Both parameter shapes follow from the correspondence. -/
def StateBinding (rs : BodyLimits.RequestRoots st) (r : BodyLimits.Root)
    (c : Cx) (Γ : TyEnv) : Prop :=
  c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn →
    ∃ τ, Front.lay st Front.layDepth rs.state = some τ ∧ Γ "self" = some τ

theorem checkedRoot (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) :
    ∃ w : BodyHistory.History g model st, RootLookup w → ∀ {step r c},
      BodyEntry.Requested rs step r c →
      ∃ b, BodyEntry.Entry rs step r b c (.graph g model) ∧
        (w.source = BodyEntry.recordingStart st → BodyEntry.Entry rs step r b c) ∧
        ∀ Γ, StateBinding rs r c Γ → Scope b Γ c := by
  obtain ⟨w,entries⟩ := BodyEntry.checkedEntries hc
  refine ⟨w,?_⟩
  intro lookup step r c requested
  obtain ⟨args,sig,calling⟩ := requestedSignature requested
  have link := lookup selected requested sig
  obtain ⟨i,p,visit,key,committed⟩ := entries r.key link.hit
  obtain ⟨item,unit,_,mode,result,params⟩ := link.agree i p visit key
  dsimp only at mode result params
  have installed := visit.installed
  have self := installed.self.trans (by rw [item])
  obtain ⟨_,_,_,b,_,_,_,_,entered,_⟩ := (traceBlock visit).ordinary (by
    rw [mode,result]; cases step <;> simp)
  have receiver : p.start.body.hasSelf = true → p.start.body.selfTy = rs.state := by
    intro has
    rcases calling with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · rw [installed.self,(initArguments params).2.1] at has
      contradiction
    · rw [installed.receiver has,(stateArguments params).1]; rfl
  have scope : ∀ Γ, StateBinding rs r c Γ → Scope b Γ c := by
    intro Γ state
    rcases calling with ⟨rfl,ctx⟩ | ⟨rfl,ctx⟩
    · obtain ⟨ps,noSelf,_⟩ := initArguments params
      rw [ctx,← key,← item]
      exact BodyEntry.initScope visit ps noSelf entered r.unit
    · obtain ⟨ps,named,_⟩ := stateArguments params
      obtain ⟨τ,layout,bound⟩ := state ctx
      rw [ctx,← key,← item]
      exact BodyEntry.stateScope visit ps named entered layout bound r.unit
  suffices entry : BodyEntry.Entry rs step r b c (.graph g model) from
    ⟨b,entry,(fun same => stateEntry w same entry),scope⟩
  obtain ⟨finish,checked⟩ := visit.checked
  refine ⟨requested,link.installed,p.start,finish,committed,unit,
    visit.owner.trans (by rw [key]),self,receiver,entered,?_⟩
  rw [mode,result,item] at checked
  cases step with
  | true => exact checked
  | false =>
    obtain ⟨v,run⟩ := checked
    exact ⟨v,run,predicateResult run⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
