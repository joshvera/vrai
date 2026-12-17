import Pipeline.Surface.Tr.Whole.Records.BodyStmt
import Pipeline.Surface.Tr.Whole.Records.BodyBindings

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

theorem valueHead {stmt} (h : (binding d stmt).run s = .ok ((),z)) :
    Head s z false d stmt := by
  cases stmt with
  | require | requireLet => contradiction
  | let_ =>
    obtain ⟨w,t,⟨u,v,a,ann,rhs,_,pat⟩⟩ := rhsRun h
    exact .value ann rhs pat (patternTrace pat).1 (patternTrace pat).2

theorem actionHead {stmt} (h : (Check.stepStmtAt d stmt).run s = .ok ((),z)) :
    Head s z true d stmt := by
  cases d with
  | zero => rw [Check.stepStmtAt] at h; contradiction
  | succ d =>
    cases stmt with
    | let_ =>
      obtain ⟨_,_,_,_,_,ann,intro,post⟩ := stepRun h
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

theorem valueSuffixes {v} (run : (values d (some ret) ss tail).run s = .ok (v,z)) :
    Suffixes d ret tail z false (some v) s ss := by
  induction ss generalizing s with
  | nil =>
    simp only [values,List.forIn_nil,pure_bind] at run
    exact .value run
  | cons _ _ ih =>
    obtain ⟨_,head,rest⟩ := valuesCons run
    exact .cons head (valueHead head) (ih rest)

theorem actionSuffixes (run : (steps d ret ss tail).run s = .ok ((),z)) :
    Suffixes d ret tail z true none s ss := by
  induction ss generalizing s with
  | nil =>
    simp only [steps,List.forIn_nil,pure_bind] at run
    exact .action run
  | cons _ _ ih =>
    obtain ⟨_,head,rest⟩ := stepsCons run
    exact .cons head (actionHead head) (ih rest)

/-- The scope brackets enclose the whole visit. The state after the
last head is the one in which the checker checks the return expression. -/
def BlockTrace (p : BodyHistory.Block) : Prop :=
  ∃ xs e sp b a v t, p.item.body = .mk xs e sp ∧
    Check.enter.run p.start = .ok ((),b) ∧
    Suffixes (checkDepth-1) p.sig.result e a p.sig.action v b xs ∧
    Check.leave.run a = .ok ((),t)

theorem traceBlock {p : BodyHistory.Block} (ok : BodyHistory.CheckedBlock p) :
    BlockTrace p := by
  obtain ⟨t,run⟩ := ok
  cases body : p.item.body with
  | mk xs e sp =>
    rw [body] at run
    split at run
    · rename_i action
      rw [Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,stepBlockRun] at run
      obtain ⟨b,a,entered,loop,left⟩ := scopeRun run
      refine ⟨xs,e,sp,b,a,none,t,body,entered,?_,left⟩
      rw [action]
      exact actionSuffixes loop
    · rename_i value
      obtain ⟨result,run⟩ := run
      rw [Check.block,show checkDepth = (checkDepth-1)+1 from rfl,blockRun] at run
      obtain ⟨b,a,entered,run,left⟩ := scopeRun run
      obtain ⟨v,u,loop,last⟩ := bindRun run
      cases last
      refine ⟨xs,e,sp,b,_,some v,t,body,entered,?_,left⟩
      rw [Bool.eq_false_iff.mpr value]
      exact valueSuffixes loop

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
    exact ⟨⟨p,here,key,item,fn,traceBlock here.checked⟩,
      ⟨j,q,first,eq,committed,traceBlock first.checked⟩⟩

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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
