import Pipeline.Surface.Tr.Preservation.OrderedNumbers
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

private theorem observations {d k t ρ η p sp} {x : Ident}
    (layout : Layout s id cx "n") (name : x.text = "n")
    (num : Number id cx "n" Γ d k e t)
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

private theorem arm (layout : Layout s id cx "n")
    (form : Body id "n" cx Γ 15 998 [] e) (shape : label e = some i) (N : Nat) (T : RecTable) :
    ∃ a : Step, stepTr Γ cx 997 e = .ok a ∧
      (∀ ρ η, RelatedEnv "n" cx ρ η → action s true 15 ρ e = raw i ∧
        evalActionM elabCfg η a.a = typed i) ∧
      ∃ st, lowerA N T selfScope a.a = some st ∧ ∀ c env, events c env st = [event i] := by
  cases form with
  | block | any => simp [label] at shape
  | @ret _ _ _ _ expr t sp p x name hit num =>
    obtain ⟨valueEq,u,lower,run⟩ := lower_number num shape N T
    refine ⟨Ta.ret t, ?_, ?_, .yield u, ?_, ?_⟩
    · have block := Witness.Action.return_field 992 p layout.target name hit (num.term layout)
      rw [trBlockA.eq_def] at block
      exact block
    · exact fun _ _ env => observations layout name num valueEq env
    · simp only [Ta.ret,lowerA,lower]; rfl
    · intro c env
      have eq := run (SpockIR.budget - 1) (by decide) c maxDepth env
      change outs (SpockIR.Prog.lift (SpockIR.evalF (SpockIR.budget - 1) c maxDepth env u) Composed.Act.set) = _
      rw [eq,checked_ir]
      cases h : i64 i <;> simp only [event,h,Bool.false_eq_true,↓reduceIte] <;> rfl

private theorem outs_or (p q : SpockIR.Prog) : outs (p.or q) = outs p ++ outs q := by
  change outs p ++ (outs q ++ []) = _
  rw [List.append_nil]

variable {es : List SExpr} {is : List Int}

/-- The same list induction as alternatives, retaining the per-arm
observations and constructing the lowered branches in lockstep. -/
theorem branches (layout : Layout s id cx "n")
    (forms : ∀ a ∈ es, Body id "n" cx Γ 15 998 [] a)
    (shape : es.mapM label = some is) (N : Nat) (T : RecTable) :
    ∃ ts : List Step, es.mapM (stepTr Γ cx 997) = .ok ts ∧
      (∀ ρ η, RelatedEnv "n" cx ρ η → es.map (action s true 15 ρ) = is.map raw ∧
        (Ta.branches ts).val.map (evalActionM elabCfg η) = is.map typed) ∧
      ∃ bs, lowerAs N T selfScope (Ta.branches ts).val = some bs ∧
        ∀ c env, outs (anyD (sem c maxDepth) env bs) = is.map event := by
  induction es generalizing is with
  | nil =>
    obtain rfl := Option.some.inj shape
    exact ⟨[], rfl, fun _ _ _ => ⟨rfl,rfl⟩, [], rfl, fun _ _ => rfl⟩
  | cons a rest ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at shape
    obtain ⟨i,head,js,tail,rfl⟩ := shape
    obtain ⟨t,first,h,st,l,r⟩ := arm layout (forms a (.head _)) head N T
    obtain ⟨ts,later,hs,bs,ls,rs⟩ := ih (fun b mem => forms b (.tail _ mem)) tail
    refine ⟨t :: ts, ?_, ?_, st :: bs, ?_, ?_⟩
    · rw [List.mapM_cons,first,later]; rfl
    · intro ρ η env
      obtain ⟨src,dst⟩ := h ρ η env
      obtain ⟨srcs,dsts⟩ := hs ρ η env
      simp only [List.map_cons,Ta.branches,src,dst,srcs,dsts,and_self]
    · simp only [Ta.branches,lowerAs,l,ls]; rfl
    · intro c env
      rw [anyD,outs_or,rs]
      unfold events at r
      rw [r]; rfl

theorem aggregate {ρ} (parts : es.map (action s true 15 ρ) = is.map raw) :
    action s true 16 ρ (choice es) =
      ((is.filter i64).map (row "n"), is.any (fun i => !i64 i)) := by
  change (es.foldr (fun a r => combine (action s true 15 ρ a) r) ([],false)) = _
  rw [← List.foldr_map,parts]
  clear parts
  induction is with
  | nil => rfl
  | cons i rest ih =>
    cases h : i64 i <;> simp [raw,combine,h,ih]

end Order
end Pipeline.Surface.Tr.Fragment.Preservation.Cases
