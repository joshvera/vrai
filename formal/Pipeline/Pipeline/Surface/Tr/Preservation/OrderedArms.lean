import Pipeline.Surface.Tr.Preservation.GuardEvents
import Pipeline.Surface.Tr.Preservation.Cases

/-! # Experimental #249, source arm order through next-action lowering

Keep the outcomes of individual arms before the source and typed folds
erase error positions. The IR side is the actual program of the lowered
action, before either collecting successors or checking enabledness.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface TypedTLA Ordered
open Pipeline.IR (lowerA lowerAs RecTable selfScope)
open SpockIR (outs stepD anyD sem maxDepth)

namespace Order

def label : SExpr → Option Int
  | .mk (.struct _ [] [(_,some e)] none) _ => arithmetic e
  | _ => none

def raw (i : Int) : Raw := if i64 i then ([row "n" i],false) else ([],true)

def typed (i : Int) : List Val × Bool := if i64 i then ([.int i],false) else ([],true)

def event (i : Int) : Option (Composed.Out SpockIR.Val SpockIR.Err Unit) :=
  if i64 i then some (.ok () (.int i)) else some (.err (Ordered.overflow i) default)

def events (c : SpockIR.Ctx) (env : SpockIR.Env) (st : SpockIR.Step) :=
  outs (stepD (sem c maxDepth) env st)

variable {s : Schema} {id : Nat} {cx : Cx} {e : SExpr} {i : Int}

private theorem observations {Δ d k t ρ η p sp} {x : Ident}
    (layout : Layout s id cx "n") (name : x.text = "n")
    (num : Number id cx "n" Δ d k e t)
    (valueEq : ∀ η, evalM elabCfg .empty η t.e = elabCfg.ints.chk i)
    (env : RelatedEnv "n" cx ρ η) :
    action s true (d+1) ρ (.mk (.struct p [] [(x,some e)] none) sp) = raw i ∧
      evalActionM elabCfg η (Ta.ret t).a = typed i := by
  have agree := num.evaluate s env (some .int)
  rw [valueEq] at agree
  change IntegerResult _ (if i64 i then .ok (.int i) else .err) at agree
  have chk : elabCfg.ints.chk i = if i64 i then .ok (.int i) else .err := rfl
  cases h : i64 i <;> simp only [h,Bool.false_eq_true,↓reduceIte] at agree <;>
    rcases agree.casesOf with ⟨v,w⟩ | ⟨j,v,w⟩ <;> cases w <;>
    simp [action, value, buildRecord, layout.fields, List.lookup, name, v, Ta.ret,
      evalActionM,valueEq,chk,raw,typed,h,row]

/-- Only a true condition takes the continuation.
An error keeps its own overflow label. -/
def gate : Except Int Bool → Option Int → Option Int
  | .error i, _ => some i
  | .ok false, _ => none
  | .ok true, tail => tail

/-- Outer none refuses unsupported syntax. Inner none means disabled. -/
def scan : Nat → List SStmt → SExpr → Option (Option Int)
  | d, .require c _ :: ss, e => do return gate (← test c) (← scan d ss e)
  | d+1, [], .mk (.block (.mk ss e _)) _ => scan d ss e
  | _+1, [], e => (label e).map some
  | _, _, _ => none
termination_by d ss _ => (d,ss.length)

def sourcePart : Option Int → Raw
  | none => ([],false)
  | some i => raw i

def typedPart : Option Int → List Val × Bool
  | none => ([],false)
  | some i => typed i

def emitted (o : Option Int) := o.toList.map event

private theorem guard_events {c env x g st o}
    (ev : SpockIR.evalF (SpockIR.budget - 1) c maxDepth env x = irTest g)
    (bad : ∀ i, g = .error i → i64 i = false)
    (rest : events c env st = emitted o) :
    events c env (.ite x st .stop) = emitted (gate g o) := by
  unfold events at *
  rw [stepD]
  change outs (SpockIR.Prog.lift (do (← SpockIR.evalF (SpockIR.budget - 1) c maxDepth env x).asBool)
    (fun b => if b then stepD (sem c maxDepth) env st else stepD (sem c maxDepth) env .stop)) = _
  rw [ev]
  cases g with
  | error i =>
    simp only [gate,emitted,Option.toList_some,List.map_cons,List.map_nil,event,bad i rfl,
      Bool.false_eq_true,↓reduceIte]
    rfl
  | ok b =>
    cases b
    · rfl
    · exact rest

/-- Guard statements keep the same expression fuel. Blocks consume one
level. Even a disabled continuation must translate and lower. -/
theorem guarded_body {cx Δ d k ss e o} (form : Body id "n" cx Δ d k ss e)
    (layout : Layout s id cx "n") (shape : scan d ss e = some o)
    (depth : d ≤ SpockIR.budget - 1) (N : Nat) (T : RecTable) :
    ∃ a : Ta .empty Δ .int, blockTr Δ cx k ss e = .ok a ∧
      (∀ ρ η, RelatedEnv "n" cx ρ η → execute s d ρ ss e = sourcePart o ∧
        evalActionM elabCfg η a.a = typedPart o) ∧
      Pipeline.IR.recsA a.a = [] ∧
      ∃ st, lowerA N T selfScope a.a = some st ∧ ∀ c env, events c env st = emitted o := by
  induction form generalizing o with
  | @ret cx Δ d k e t sp p x name hit num =>
    simp only [scan,label,Option.map_eq_some_iff] at shape
    obtain ⟨i,matchNum,rfl⟩ := shape
    obtain ⟨valueEq,u,lower,run⟩ := lower_number num matchNum N T
    refine ⟨Ta.ret t, Witness.Action.return_field k p layout.target name hit (num.term layout),
      fun _ _ env => observations layout name num valueEq env, ?_, .yield u, ?_, ?_⟩
    · exact no_recs num
    · simp only [Ta.ret,lowerA,lower]; rfl
    · intro c env
      have eq := run (SpockIR.budget - 1) (by omega) c maxDepth env
      change outs (SpockIR.Prog.lift (SpockIR.evalF (SpockIR.budget - 1) c maxDepth env u)
        Composed.Act.set) = _
      rw [eq,checked_ir]
      cases h : i64 i <;>
        simp only [emitted,Option.toList_some,List.map_cons,List.map_nil,event,h,
          Bool.false_eq_true,↓reduceIte] <;> rfl
  | @require cx Δ d k c t ss tail sp check _ ih =>
    rw [scan] at shape
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at shape
    obtain ⟨g,cond,r,tailShape,rfl⟩ := shape
    obtain ⟨a,body,rest,recs,st,lower,run⟩ := ih layout tailShape depth
    obtain ⟨bad,closed,truth,x,lx,eval⟩ := lower_guard check cond N T
    refine ⟨Ta.req t a, ?_, ?_, ?_, .ite x st .stop, ?_, ?_⟩
    · unfold blockTr at *
      rw [trBlockA.eq_def]
      simp only [check.translate layout,body]
      rfl
    · intro ρ η env
      have h := check.evaluate s env
      rw [truth] at h
      unfold execute
      rw [statements,Ta.req,evalActionM,truth]
      generalize value s true d ρ (some .bool) c = v at h ⊢
      cases g with
      | error i =>
        cases h
        simp [gate,typedTest,sourcePart,typedPart,raw,typed,bad i rfl]
      | ok b =>
        cases h
        cases b
        · exact ⟨rfl,rfl⟩
        · exact rest _ _ env
    · simp [Ta.req,Pipeline.IR.recsA,closed,recs]
    · simp only [Ta.req,lowerA,lx,lower]; rfl
    · exact fun ctx env => guard_events (eval _ depth ctx maxDepth env) bad (run ctx env)
  | bind => simp [scan] at shape
  | block _ _ _ ih =>
    rw [scan] at shape
    obtain ⟨a,built,obs,closed,lower⟩ := ih layout shape (by omega)
    refine ⟨a, ?_, ?_,closed,lower⟩
    · unfold blockTr
      rw [trBlockA.eq_def]
      simp only [trA.eq_def]
      exact built
    · intro ρ η env
      simp only [execute,statements,action]
      exact obs _ _ env
  | any => simp [scan,label] at shape

private theorem outs_or (p q : SpockIR.Prog) : outs (p.or q) = outs p ++ outs q := by
  change outs p ++ (outs q ++ []) = _
  rw [List.append_nil]

variable {es : List SExpr} {is : List Int}
variable {os : List (Option Int)}

def live (os : List (Option Int)) := os.filterMap (fun o => o)

/-- Preserve arm indices through translation. Only disabled arms
disappear from the IR stream. No assumption of clean evaluation. -/
theorem guarded_branches (layout : Layout s id cx "n")
    (forms : ∀ a ∈ es, Body id "n" cx Γ 15 998 [] a)
    (shape : es.mapM (scan 15 []) = some os) (N : Nat) (T : RecTable) :
    ∃ ts : List Step, es.mapM (stepTr Γ cx 997) = .ok ts ∧
      (∀ ρ η, RelatedEnv "n" cx ρ η → es.map (action s true 15 ρ) = os.map sourcePart ∧
        (Ta.branches ts).val.map (evalActionM elabCfg η) = os.map typedPart) ∧
      Pipeline.IR.recsAs (Ta.branches ts).val = [] ∧
      ∃ bs, lowerAs N T selfScope (Ta.branches ts).val = some bs ∧
        ∀ c env, outs (anyD (sem c maxDepth) env bs) = (live os).map event := by
  induction es generalizing os with
  | nil =>
    obtain rfl := Option.some.inj shape
    exact ⟨[], rfl, fun _ _ _ => ⟨rfl,rfl⟩, rfl, [], rfl, fun _ _ => rfl⟩
  | cons a rest ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at shape
    obtain ⟨i,head,js,tail,rfl⟩ := shape
    obtain ⟨t,first,h,closed,st,l,r⟩ :=
      guarded_body (forms a (.head _)) layout head (by decide) N T
    unfold blockTr at first
    rw [trBlockA.eq_def] at first
    obtain ⟨ts,later,hs,more,bs,ls,rs⟩ := ih (fun b mem => forms b (.tail _ mem)) tail
    refine ⟨t :: ts, ?_, ?_, ?_, st :: bs, ?_, ?_⟩
    · rw [List.mapM_cons,show stepTr Γ cx 997 a = .ok t from first,later]; rfl
    · intro ρ η env
      obtain ⟨src,dst⟩ := h ρ η env
      obtain ⟨srcs,dsts⟩ := hs ρ η env
      simp only [execute,statements] at src srcs
      simp only [List.map_cons,Ta.branches,src,dst,srcs,dsts,and_self]
    · simp only [Ta.branches,Pipeline.IR.recsAs,closed,more,List.nil_append]
    · simp only [Ta.branches,lowerAs,l,ls]; rfl
    · intro c env
      rw [anyD,outs_or,rs]
      unfold events at r
      rw [r]
      cases i <;> rfl

theorem scan_returns (shape : es.mapM label = some is) :
    es.mapM (scan 15 []) = some (is.map some) := by
  induction es generalizing is with
  | nil => obtain rfl := Option.some.inj shape; rfl
  | cons a rest ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at shape
    obtain ⟨i,head,js,tail,rfl⟩ := shape
    have arm : scan 15 [] a = some (some i) := by
      cases a with | mk k sp =>
        cases k <;> first | (simp [label] at head; done) | simp [scan,head]
    rw [List.mapM_cons,arm,ih tail]; rfl

theorem live_some (is : List Int) : live (is.map some) = is := by
  induction is <;> simp_all [live]

theorem branches (layout : Layout s id cx "n")
    (forms : ∀ a ∈ es, Body id "n" cx Γ 15 998 [] a)
    (shape : es.mapM label = some is) (N : Nat) (T : RecTable) :
    ∃ ts : List Step, es.mapM (stepTr Γ cx 997) = .ok ts ∧
      (∀ ρ η, RelatedEnv "n" cx ρ η → es.map (action s true 15 ρ) = is.map raw ∧
        (Ta.branches ts).val.map (evalActionM elabCfg η) = is.map typed) ∧
      ∃ bs, lowerAs N T selfScope (Ta.branches ts).val = some bs ∧
        ∀ c env, outs (anyD (sem c maxDepth) env bs) = is.map event := by
  obtain ⟨ts,tr,obs,_,bs,lower,run⟩ := guarded_branches layout forms (scan_returns shape) N T
  rw [live_some] at run
  refine ⟨ts,tr,?_,bs,lower,run⟩
  intro ρ η env
  have h := obs ρ η env
  simp only [List.map_map] at h
  exact h

theorem guarded_aggregate {ρ} (parts : es.map (action s true 15 ρ) = os.map sourcePart) :
    action s true 16 ρ (choice es) =
      (((live os).filter i64).map (row "n"), (live os).any (fun i => !i64 i)) := by
  change (es.foldr (fun a r => combine (action s true 15 ρ a) r) ([],false)) = _
  rw [← List.foldr_map,parts]
  clear parts
  induction os with
  | nil => rfl
  | cons o rest ih =>
    unfold live at *
    cases o with
    | none => simp [sourcePart,combine,ih]
    | some i => cases h : i64 i <;> simp [sourcePart,raw,combine,h,ih]

theorem aggregate {ρ} (parts : es.map (action s true 15 ρ) = is.map raw) :
    action s true 16 ρ (choice es) =
      ((is.filter i64).map (row "n"), is.any (fun i => !i64 i)) := by
  have lifted : es.map (action s true 15 ρ) = (is.map some).map sourcePart := by
    rw [parts,List.map_map]; rfl
  simpa only [live_some] using guarded_aggregate lifted

end Order
end Pipeline.Surface.Tr.Fragment.Preservation.Cases
