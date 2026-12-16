import Pipeline.Surface.Tr.Preservation.ReceiverSafety

/-! # Experimental F0019 / #249, slices of a retained choice

Cut by the number of syntactic alternatives, before disabled arms disappear
and nested choices expand. A failing prefix must not suppress later siblings.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open TypedTLA

namespace Reuse

variable {s : Schema} {id : Nat} {st : _root_.Surface.Check.St}
  {es : List SExpr} {src : Source} {ps : TypeWrites} {xs : LocalWrites}

/-- Run at the fuel of the surrounding choice. The default is the original
top-level arm budget. Nested choices supply the smaller budget explicitly. -/
def segment (s : Schema) (n : Int) (es : List SExpr) (d : Nat := 15) : Raw :=
  es.foldr (fun e acc => combine (action s true d (receiver "n" n) e) acc) ([],false)

def Cuts (s : Schema) (cfg : Cfg) (es : List SExpr) (as : List TypedTLA.Action) (d : Nat := 15) : Prop :=
  as.length = es.length ∧ ∀ (n : Int) (i : Nat),
    Same "n" (segment s n (es.take i) d) (evalActionsM cfg (targetEnv n) (as.take i)) ∧
    Same "n" (segment s n (es.drop i) d) (evalActionsM cfg (targetEnv n) (as.drop i))

/-- Match each syntactic alternative with one retained action. Store the
error bit here, before disjunction can mask it on both sides of a cut. -/
inductive Arms (s : Schema) (cfg : Cfg) : List SExpr → List TypedTLA.Action → (d : Nat := 15) → Prop where
  | nil {d} : Arms s cfg [] [] d
  | cons {d e a es as} (head : ∀ n, Same "n" (action s true d (receiver "n" n) e)
      (evalActionM cfg (targetEnv n) a)) (tail : Arms s cfg es as d) :
      Arms s cfg (e :: es) (a :: as) d

variable {d k : Nat} {cfg : Cfg} {as : List TypedTLA.Action}

theorem Arms.cuts (h : Arms s cfg es as d) : Cuts s cfg es as d := by
  induction h with
  | nil =>
    refine ⟨rfl,fun n i => ?_⟩
    simp only [List.take_nil,List.drop_nil]
    exact ⟨⟨[],rfl,rfl,rfl⟩,⟨[],rfl,rfl,rfl⟩⟩
  | cons head _ ih =>
    refine ⟨congrArg Nat.succ ih.1,fun n i => ?_⟩
    cases i with
    | zero => exact ⟨⟨[],rfl,rfl,rfl⟩,(head n).append (ih.2 n 0).2⟩
    | succ i => exact ⟨(head n).append (ih.2 n i).1,(ih.2 n i).2⟩

/-- Skipping arms preserves the alignment, including past the end. -/
theorem Arms.drop (h : Arms s cfg es as d) (i : Nat) : Arms s cfg (es.drop i) (as.drop i) d := by
  induction h generalizing i with
  | nil => simp only [List.drop_nil]; exact .nil
  | cons head tail ih =>
    cases i with
    | zero => exact .cons head tail
    | succ i => exact ih i

/-- A slice counts top-level arms, including disabled and failing ones.
The start and width are unrestricted, with the usual List truncation. -/
theorem Arms.slice (h : Arms s cfg es as d) (n : Int) (i j : Nat) :
    Same "n" (segment s n ((es.drop i).take j) d)
      (evalActionsM cfg (targetEnv n) ((as.drop i).take j)) :=
  ((h.drop i).cuts.2 n j).1

private theorem translate (layout : Layout s id (Capture.stepCx st) "n")
    (forms : ∀ e ∈ es, Body id "n" (Capture.stepCx st) Γ d (k+1) [] e) :
    ∃ ts : List Step, es.mapM (stepTr Γ (Capture.stepCx st) k) = .ok ts ∧
      Arms s elabCfg es (Ta.branches ts).val d ∧
      ∀ (i : Nat) e, es[i]? = some e → ∃ a : Step, stepTr Γ (Capture.stepCx st) k e = .ok a ∧
        (Ta.branches ts).val[i]? = some a.a := by
  induction es with
  | nil => exact ⟨[],rfl,.nil,by simp⟩
  | cons e es ih =>
    obtain ⟨a,first,ok⟩ := (forms e (.head _)).preserves layout
    obtain ⟨ts,rest,tail,lookup⟩ := ih (fun b mem => forms b (.tail _ mem))
    unfold blockTr at first
    rw [trBlockA.eq_def] at first
    have hit : stepTr Γ (Capture.stepCx st) k e = .ok a := first
    refine ⟨a :: ts,?_,.cons (fun n => ok (RelatedEnv.start "n" n st)) tail,?_⟩
    · rw [List.mapM_cons,hit,rest]
      rfl
    intro i x pos
    cases i with
    | zero =>
      obtain rfl := Option.some.inj pos
      exact ⟨a,hit,rfl⟩
    | succ i => exact lookup i x pos

private theorem retained {req : InputFile} (trace : Trace [] (choice es) ps xs)
    (v : Valid (graphAt req [] (choice es)) req.key src) :
    ∃ t as, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧
      t.model.M.next = .any as ∧ Arms src.layout t.model.M.cfg es as ∧
      t.model.M.cfg = elabCfg ∧ ∃ last id, Layout src.layout id (Capture.stepCx last) "n" ∧
        ∀ (i : Nat) e, es[i]? = some e → ∃ a : Step,
          Body id "n" (Capture.stepCx last) Γ 15 998 [] e ∧
          stepTr Γ (Capture.stepCx last) 997 e = .ok a ∧ as[i]? = some a.a := by
  obtain ⟨last,id,front,_,layout,reads,_,_,_,dispatch,locals,_⟩ := trace.front v
  have sel := Witness.select_methods (i := implementation [] (choice es)) (template v)
  have l : Layout src.layout id (Capture.stepCx last) "n" := by
    refine ⟨sel.fields,⟨layout.plain,?_⟩,rfl⟩
    rw [sel.state]
    exact layout.slot
  have forms : ∀ a ∈ es, Body id "n" (Capture.stepCx last) Γ 15 998 [] a := by
    cases trace.form reads.1 dispatch locals with | any _ _ hs => exact hs
  obtain ⟨ts,tr,arms,lookup⟩ := translate l forms
  have built : stepActOf last .int src.next.resolved Γ true = .ok (Ta.any ts) := by
    have decl := next_decl (ss := []) (e := choice es) v
    rw [selected_block (st := last) (i := implementation [] (choice es))
      (ss := []) (e := choice es) (sp := ⟨112,233⟩) v (by rw [decl]; rfl)
      (by rw [decl]) layout.plain.effects]
    unfold blockTr choice
    rw [trBlockA.eq_def]
    simp only [trA.eq_def,trAny.eq_def]
    unfold stepTr at tr
    rw [tr]
    rfl
  obtain ⟨t,c⟩ := trace.accepted v
  refine ⟨t,(Ta.branches ts).val,c,?_⟩
  obtain ⟨other,_,run,_,_,_,_,_,_,kept,ty,_⟩ := c
  obtain rfl := Except.ok.inj (front.symm.trans run)
  obtain ⟨a,next,p,r,_,hit,_,_,model,_⟩ := kept
  generalize t.model.S = S at ty a next p r hit model
  subst S
  obtain rfl := Except.ok.inj (hit.symm.trans built)
  rw [model]
  refine ⟨rfl,arms,rfl,last,id,l,fun i e pos => ?_⟩
  obtain ⟨a,hit,atIndex⟩ := lookup i e pos
  exact ⟨a,forms e (List.mem_of_getElem? pos),hit,atIndex⟩

/-- The per-arm witnesses belong to the actual accepted next action. -/
theorem retained_arms {req : InputFile} (trace : Trace [] (choice es) ps xs)
    (v : Valid (graphAt req [] (choice es)) req.key src) :
    ∃ t as, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧
      t.model.M.next = .any as ∧ Arms src.layout t.model.M.cfg es as := by
  obtain ⟨t,as,c,next,arms,_⟩ := retained trace v
  exact ⟨t,as,c,next,arms⟩

/-- Recover both sides of every cut from the checker trace. In particular
a disabled arm still occupies one slot in the retained action list. -/
theorem retained_cuts {req : InputFile} (trace : Trace [] (choice es) ps xs)
    (v : Valid (graphAt req [] (choice es)) req.key src) :
    ∃ t as, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧
      t.model.M.next = .any as ∧ Cuts src.layout t.model.M.cfg es as := by
  obtain ⟨t,as,c,next,arms⟩ := retained_arms trace v
  exact ⟨t,as,c,next,arms.cuts⟩

end Reuse

namespace ReceiverSafety.Flat.Recursive
open Reuse

variable {w : Nat → Nat} {left right : List SExpr} {ps qs : TypeWrites}
  {f g : Labels} {src : Source}

/-- The checker records in reverse visit order. Candidate labels go forward. -/
theorem CheckedBranches.append (a : CheckedBranches w left ps f)
    (b : CheckedBranches w right qs g) :
    CheckedBranches w (left ++ right) (qs ++ ps) (fun n => f n ++ g n) := by
  induction a with
  | nil => simpa using b
  | leaf arm _ ih =>
    rw [← List.append_assoc]
    exact .leaf arm ih
  | guard p r c inner _ _ ih =>
    simp only [List.cons_append,List.append_assoc]
    rw [← List.append_assoc]
    exact .guard p r c inner ih

/-- Only the assembled request needs to be valid. Each group may contain
nested arithmetic guards and contribute both errors and repeated rows. -/
theorem compose {req : InputFile} (a : CheckedBranches w left ps f) (b : CheckedBranches w right qs g)
    (v : Valid (graphAt req [] (choice (left ++ right))) req.key src) :
    ∃ t as, Corresponds (name := req.key) (graphAt req [] (choice (left ++ right))) src (qs ++ ps) t ∧
      t.model.M.next = .any as ∧ Cuts src.layout t.model.M.cfg (left ++ right) as ∧
      ∀ n, let ns := (outputs (f n)).1 ++ (outputs (g n)).1
           let err := (outputs (f n)).2 || (outputs (g n)).2
           successors src (row "n" n) = (ns.map (row "n"),err) ∧
           t.model.M.evA (targetEnv n) t.model.M.next = (ns.map Val.int,err) := by
  have shape := a.append b
  obtain ⟨t,as,c,next,cuts⟩ := retained_cuts (checked_traversal shape v) v
  refine ⟨t,as,c,next,cuts,fun n => ?_⟩
  have raw := (checked_raw shape v n).2
  simp only [outputs,List.filter_append,List.any_append] at raw
  exact ⟨raw,c.outcome raw⟩

section Nested

variable {es cs : List SExpr} {p r i : Nat} {b : Limit}
  {s : Schema} {cfg : Cfg} {test : TypedTLA.Expr} {bs : List TypedTLA.Action}

/-- Opening the block spends one source level. Opening its tail choice
spends another. Preserve the guard separately from the child results. -/
structure Guarded (s : Schema) (cfg : Cfg) (p : Nat) (b : Limit) (cs : List SExpr)
    (test : TypedTLA.Expr) (bs : List TypedTLA.Action) : Prop where
  condition : ∀ n, BooleanResult (value s true 14 (receiver "n" n) (some .bool) (b.term p))
    (evalM cfg .empty (targetEnv n) test)
  children : Arms s cfg cs bs 13

private def Slots (id : Nat) (last : _root_.Surface.Check.St) (d k : Nat)
    (es : List SExpr) (as : List TypedTLA.Action) : Prop :=
  ∀ (i : Nat) e, es[i]? = some e → ∃ a : Step,
    Body id "n" (Capture.stepCx last) Γ d (k+1) [] e ∧
    stepTr Γ (Capture.stepCx last) k e = .ok a ∧ as[i]? = some a.a

/-- Invert the selected body at its existing budgets. The children inherit
the same layout and their own positional translation witnesses. -/
private theorem open_guard {last id d k as}
    (layout : Layout s id (Capture.stepCx last) "n")
    (lookup : Slots id last d k es as) (pos : es[i]? = some (guardedAt p r b cs)) :
    ∃ d' k' test bs, d = d'+2 ∧ k = k'+5 ∧ as[i]? = some (.req test (.any bs)) ∧
      (∀ n, BooleanResult (value s true (d'+1) (receiver "n" n) (some .bool) (b.term p))
        (evalM elabCfg .empty (targetEnv n) test)) ∧
      Arms s elabCfg cs bs d' ∧ Slots id last d' k' cs bs := by
  obtain ⟨a,form,hit,slot⟩ := lookup i _ pos
  unfold guardedAt ChoiceList.blockAt at form
  cases form with
  | block _ _ body =>
    cases body with
    | require _ guard tail =>
      cases tail with
      | any _ _ children =>
        rename_i term depth fuel
        obtain ⟨us,sub,arms,indices⟩ := Reuse.translate layout children
        have build : stepTr Γ (Capture.stepCx last) (fuel+5) (guardedAt p r b cs) =
            .ok (Ta.req term (Ta.any us)) := by
          unfold stepTr guardedAt ChoiceList.blockAt ChoiceList.anyAt
          simp only [trA.eq_def,trBlockA.eq_def,trAny.eq_def,guard.translate layout]
          unfold stepTr at sub
          rw [sub]
          rfl
        obtain rfl := Except.ok.inj (hit.symm.trans build)
        refine ⟨depth,fuel,term.e,(Ta.branches us).val,rfl,rfl,slot,
          fun n => guard.evaluate _ (RelatedEnv.start "n" n last),arms,fun j e h => ?_⟩
        obtain ⟨a,tr,index⟩ := indices j e h
        exact ⟨a,children e (List.mem_of_getElem? h),tr,index⟩

/-- Find the retained guard and children by slot, using only the source
grammar, validity and position in the outer choice. -/
theorem retained_guard {req : InputFile} (shape : CheckedBranches w es ps f)
    (v : Valid (graphAt req [] (choice es)) req.key src)
    (pos : es[i]? = some (guardedAt p r b cs)) :
    ∃ t as test bs, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧
      t.model.M.next = .any as ∧ as[i]? = some (.req test (.any bs)) ∧
      Guarded src.layout t.model.M.cfg p b cs test bs := by
  obtain ⟨t,as,c,next,_,cfg,last,id,layout,lookup⟩ :=
    Reuse.retained (checked_traversal shape v) v
  obtain ⟨d,_,test,bs,depth,_,slot,cond,arms,_⟩ :=
    open_guard (d := 15) (k := 997) layout lookup pos
  have eq : d = 13 := by omega
  subst d
  refine ⟨t,as,test,bs,c,next,slot,?_⟩
  rw [cfg]
  exact ⟨cond,arms⟩

private theorem under_guard {d n} (r : Nat)
    (cond : BooleanResult (value s true (d+1) (receiver "n" n) (some .bool) (b.term p))
      (evalM cfg .empty (targetEnv n) test))
    (child : Same "n" (segment s n cs d) (evalActionsM cfg (targetEnv n) bs)) :
    Same "n" (action s true (d+2) (receiver "n" n) (guardedAt p r b cs))
      (evalActionM cfg (targetEnv n) (.req test (.any bs))) := by
  unfold guardedAt ChoiceList.blockAt
  rw [action,statements,evalActionM]
  generalize value s true (d+1) (receiver "n" n) (some .bool) (b.term p) = x at cond ⊢
  generalize evalM cfg .empty (targetEnv n) test = y at cond ⊢
  cases cond with
  | error => exact ⟨[],rfl,rfl,rfl⟩
  | ok flag =>
    cases flag
    · exact ⟨[],rfl,rfl,rfl⟩
    · exact child

/-- Slice the actual child lists under the original guard. A false guard
contributes nothing. A failed test contributes an error even on an empty
slice. Only a successful true test exposes the child results. -/
theorem Guarded.slice (h : Guarded s cfg p b cs test bs) (r : Nat) (n : Int) (i j : Nat) :
    Same "n" (action s true 15 (receiver "n" n) (guardedAt p r b ((cs.drop i).take j)))
      (evalActionM cfg (targetEnv n) (.req test (.any ((bs.drop i).take j)))) :=
  under_guard r (h.condition n) (h.children.slice n i j)

/-- Follow zero-based guard positions in the source. Retain each enclosing
require and slice only the final siblings. No evaluation premise. -/
inductive GuardPath : List SExpr → List Nat → (Nat → Nat → List SExpr) → Prop where
  | here {es : List SExpr} : GuardPath es [] (fun i j => (es.drop i).take j)
  | step {es i p r b cs path pick} (pos : es[i]? = some (guardedAt p r b cs))
      (rest : GuardPath cs path pick) :
      GuardPath es (i :: path) (fun u v => [guardedAt p r b (pick u v)])

/-- Each selected slot is a require in the retained action. Keep guard
agreement even below a disabled ancestor. -/
inductive Along (s : Schema) (cfg : Cfg) : Nat → List SExpr → List TypedTLA.Action →
    List Nat → (Nat → Nat → List SExpr) → (Nat → Nat → List TypedTLA.Action) → Prop where
  | here {d es as} (arms : Arms s cfg es as d) :
      Along s cfg d es as [] (fun i j => (es.drop i).take j) (fun i j => (as.drop i).take j)
  | step {d es as i p r b cs test bs path pick out}
      (pos : es[i]? = some (guardedAt p r b cs))
      (slot : as[i]? = some (.req test (.any bs)))
      (cond : ∀ n, BooleanResult (value s true (d+1) (receiver "n" n) (some .bool) (b.term p))
        (evalM cfg .empty (targetEnv n) test))
      (siblings : Cuts s cfg es as (d+2))
      (rest : Along s cfg d cs bs path pick out) :
      Along s cfg (d+2) es as (i :: path) (fun u v => [guardedAt p r b (pick u v)])
        (fun u v => [.req test (.any (out u v))])

variable {path : List Nat} {pick : Nat → Nat → List SExpr}

private theorem follow {last id d k as} (layout : Layout s id (Capture.stepCx last) "n")
    (sel : GuardPath es path pick) (arms : Arms s elabCfg es as d)
    (slots : Slots id last d k es as) : ∃ out, Along s elabCfg d es as path pick out := by
  induction sel generalizing d k as with
  | here => exact ⟨_,.here arms⟩
  | step pos _ ih =>
    obtain ⟨d',k',test,bs,rfl,_,slot,cond,children,sub⟩ := open_guard layout slots pos
    obtain ⟨out,h⟩ := ih children sub
    exact ⟨_,.step pos slot cond arms.cuts h⟩

theorem retained_path {req : InputFile} (shape : CheckedBranches w es ps f)
    (v : Valid (graphAt req [] (choice es)) req.key src) (sel : GuardPath es path pick) :
    ∃ t as out, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧
      t.model.M.next = .any as ∧ Along src.layout t.model.M.cfg 15 es as path pick out := by
  obtain ⟨t,as,c,next,arms,cfg,last,id,layout,lookup⟩ :=
    Reuse.retained (checked_traversal shape v) v
  rw [cfg] at arms
  obtain ⟨out,h⟩ := follow layout sel arms (k := 997) lookup
  exact ⟨t,as,out,c,next,by rw [cfg]; exact h⟩

/-- Enclosing guards act from the outside in. False and error branches
stop before the inner result, even when the selected slice is empty. -/
theorem Along.slice {d as out} (h : Along s cfg d es as path pick out) (n : Int) (i j : Nat) :
    Same "n" (segment s n (pick i j) d) (evalActionsM cfg (targetEnv n) (out i j)) := by
  induction h with
  | here arms => exact arms.slice n i j
  | @step d es as k p r b cs test bs path pick out _ _ cond _ _ ih =>
    have arm := under_guard r (cond n) ih
    exact arm.append (show Same "n" ([],false) ([],false) from ⟨[],rfl,rfl,rfl⟩)

end Nested

namespace CutExample
open SpockIR (i64min)

def firstGroup := [result 115 7,
  guardedAt 125 190 (.direct 0) [result 141 2, shifted 151 i64min]]

def secondGroup := [guardedAt 191 218 (.direct 1) [result 207 7], result 219 3]

def request := graph [] (choice (firstGroup ++ secondGroup))

private theorem readSegment {x : Raw} {y : List Val × Bool} {ns : List Int} {err}
    (agree : Same "n" x y) (seen : x = (ns.map (row "n"),err)) :
    y = (ns.map Val.int,err) := by
  obtain ⟨ms,rows,vals,flag⟩ := agree
  rw [seen] at rows flag
  have eq : ns = ms := (List.map_inj_right (f := row "n") (by simp [row])).mp rows
  exact Prod.ext (eq.symm ▸ vals) flag.symm

/-- At -1 the first guard permits a successful return and an underflow.
The second group still runs. At equality only the first guard disables. -/
theorem control :
    ∃ src t as, Valid request "demo" src ∧ accept request "demo" = .ok t ∧
      t.model.M.next = .any as ∧
      evalActionsM t.model.M.cfg (targetEnv (-1)) (as.take 2) = ([.int 7,.int 2],true) ∧
      evalActionsM t.model.M.cfg (targetEnv (-1)) (as.drop 2) = ([.int 7,.int 3],false) ∧
      successors src (row "n" (-1)) = ([7,2,7,3].map (row "n"),true) ∧
      t.model.M.evA (targetEnv (-1)) t.model.M.next = ([.int 7,.int 2,.int 7,.int 3],true) ∧
      successors src (row "n" 0) = ([7,7,3].map (row "n"),false) ∧
      t.model.M.evA (targetEnv 0) t.model.M.next = ([.int 7,.int 7,.int 3],false) := by
  have parts : (bounded request "demo").map (fun s =>
      [segment s.layout (-1) firstGroup,segment s.layout (-1) secondGroup]) =
      some [([7,2].map (row "n"),true),([7,3].map (row "n"),false)] := by decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  obtain ⟨l,r⟩ := List.cons.inj hits
  have v := bounded_iff.mp bound
  have a := CheckedBranches.leaf (w := fun _ => 19) (.lit 115 7)
    (.guard 125 190 (.direct 0) (.leaf (.lit 141 2) (.leaf (.shift 151 i64min) .nil)) .nil)
  have b := CheckedBranches.guard (w := fun _ => 19) 191 218 (.direct 1)
    (.leaf (.lit 207 7) .nil) (.leaf (.lit 219 3) .nil)
  obtain ⟨t,as,c,next,cuts,all⟩ := compose a b v
  obtain ⟨_,_,_,_,_,_,_,accepted,_⟩ := c
  obtain ⟨left,right⟩ := cuts.2 (-1) 2
  exact ⟨src,t,as,v,accepted,next,readSegment left l,readSegment right (List.cons.inj r).1,
    (all (-1)).1,(all (-1)).2,(all 0).1,(all 0).2⟩

end CutExample

namespace SliceExample
open SpockIR (i64min)

def steps := [shiftSite 115 1 (-1),
  guardedAt 135 173 (.direct 0) [shiftSite 151 1 (-1)],
  result 174 7,result 184 2,result 194 7,shiftSite 204 1 (-1)]

def request := graph [] (choice steps)

def Sees (s : Schema) (cfg : Cfg) (as : List TypedTLA.Action)
    (n : Int) (i j : Nat) (ns : List Int) (err : Bool) : Prop :=
  segment s n ((steps.drop i).take j) = (ns.map (row "n"),err) ∧
  evalActionsM cfg (targetEnv n) ((as.drop i).take j) = (ns.map Val.int,err)

/-- The guarded arm underflows between two failing segments. At equality
it is disabled, still occupying the same slot before the repeated 7s. -/
theorem control :
    ∃ src t as, Valid request "demo" src ∧ accept request "demo" = .ok t ∧
      t.model.M.next = .any as ∧ Arms src.layout t.model.M.cfg steps as ∧
      Sees src.layout t.model.M.cfg as i64min 0 1 [] true ∧
      Sees src.layout t.model.M.cfg as i64min 1 1 [] true ∧
      Sees src.layout t.model.M.cfg as i64min 2 4 [7,2,7] true ∧
      Sees src.layout t.model.M.cfg as i64min 2 3 [7,2,7] false ∧
      Sees src.layout t.model.M.cfg as 0 1 1 [] false ∧
      Sees src.layout t.model.M.cfg as 0 1 4 [7,2,7] false := by
  have parts : (bounded request "demo").map (fun s =>
      let read := fun n i j => segment s.layout n ((steps.drop i).take j)
      [read i64min 0 1,read i64min 1 1,read i64min 2 4,read i64min 2 3,read 0 1 1,read 0 1 4]) =
      some [([],true),([],true),([7,2,7].map (row "n"),true),
        ([7,2,7].map (row "n"),false),([],false),([7,2,7].map (row "n"),false)] := by
    decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  have v := bounded_iff.mp bound
  have shape := CheckedBranches.leaf (w := fun _ => 1) (.shift 115 (-1))
    (.guard 135 173 (.direct 0) (.leaf (.shift 151 (-1)) .nil)
      (.leaf (.lit 174 7) (.leaf (.lit 184 2) (.leaf (.lit 194 7) (.leaf (.shift 204 (-1)) .nil)))))
  obtain ⟨t,as,c,next,arms⟩ := retained_arms (checked_traversal shape v) v
  obtain ⟨_,_,_,_,_,_,_,accepted,_⟩ := c
  have read {n i j ns err} (h : segment src.layout n ((steps.drop i).take j) =
      (List.map (row "n") ns,err)) : Sees src.layout t.model.M.cfg as n i j ns err :=
    ⟨h,CutExample.readSegment (arms.slice n i j) h⟩
  simp only [List.cons.injEq] at hits
  obtain ⟨l,m,r,dup,off,rest,_⟩ := hits
  exact ⟨src,t,as,v,accepted,next,arms,read l,read m,read r,
    read dup,read off,read rest⟩

/-- A same-length evaluator mutant replaces the second arm with an empty
choice. At the failing input every prefix and suffix still matches, even
the whole list. The singleton slice detects the lost error. -/
theorem dropped_error :
    ∃ src t as, Valid request "demo" src ∧ accept request "demo" = .ok t ∧
      t.model.M.next = .any as ∧ Arms src.layout t.model.M.cfg steps as ∧
      let bad := as.set 1 (.any [])
      let run := evalActionsM t.model.M.cfg (targetEnv i64min)
      (∀ i, run (bad.take i) = run (as.take i) ∧ run (bad.drop i) = run (as.drop i)) ∧
      ¬ Same "n" (segment src.layout i64min ((steps.drop 1).take 1))
        (run ((bad.drop 1).take 1)) := by
  obtain ⟨src,t,as,v,ok,next,arms,l,m,r,_⟩ := control
  refine ⟨src,t,as,v,ok,next,arms,?_⟩
  have len : as.length = 6 := arms.cuts.1
  rcases as with _ | ⟨a,_ | ⟨b,rest⟩⟩
  · contradiction
  · contradiction
  have left := l.2
  have mid := m.2
  have right := r.2
  have size : rest.length = 4 := Nat.succ.inj (Nat.succ.inj len)
  have full : rest.take 4 = rest := List.take_of_length_le (Nat.le_of_eq size)
  open Pipeline.SymEval in
    simp [evalActionsM_cons,evalActionsM_nil] at left mid
  simp only [List.drop_succ_cons,List.drop_zero,full] at right
  constructor
  · intro i
    open Pipeline.SymEval in
      match i with
      | 0 | 1 | i+2 =>
        simp [List.set,evalActionsM_cons,evalActionM_any,evalActionsM_nil,
          left.1,left.2,mid.1,mid.2,right]
  · rintro ⟨_,_,_,flag⟩
    rw [m.1] at flag
    contradiction

end SliceExample

namespace NestedExample
open SpockIR (i64min i64max)

def children := [shiftSite 158 1 (-1),shiftSite 178 1 (-2),shiftSite 198 1 (-1)]

def steps := [guardedAt 115 225 (.add 1 1) children]

def nestedFor (req : InputFile) := graphAt req [] (choice steps)

def request := nestedFor .demo

def runSource (s : Schema) (n : Int) (i j : Nat) :=
  action s true 15 (receiver "n" n)
    (guardedAt 115 225 (.add 1 1) ((children.drop i).take j))

def runTarget (cfg : Cfg) (test : TypedTLA.Expr) (bs : List TypedTLA.Action)
    (n : Int) (i j : Nat) :=
  evalActionM cfg (targetEnv n) (.req test (.any ((bs.drop i).take j)))

def Sees (s : Schema) (cfg : Cfg) (test : TypedTLA.Expr) (bs : List TypedTLA.Action)
    (n : Int) (i j : Nat) (ns : List Int) (err : Bool) : Prop :=
  runSource s n i j = (ns.map (row "n"),err) ∧
  runTarget cfg test bs n i j = (ns.map Val.int,err)

private theorem determined {v x y} (a : BooleanResult v x) (b : BooleanResult v y) : x = y := by
  cases a <;> cases b <;> rfl

/-- n + 1 < 1 enables the three shifts at the minimum and at -1,
disables at zero, and fails before any child runs at the maximum. -/
theorem control (req : InputFile := .demo) :
    ∃ src t as test bs, Valid (nestedFor req) req.key src ∧ accept (nestedFor req) req.key = .ok t ∧
      t.model.M.next = .any as ∧ as[0]? = some (.req test (.any bs)) ∧
      Guarded src.layout t.model.M.cfg 115 (.add 1 1) children test bs ∧
      evalM t.model.M.cfg .empty (targetEnv i64min) test = .ok (.bool true) ∧
      evalM t.model.M.cfg .empty (targetEnv 0) test = .ok (.bool false) ∧
      evalM t.model.M.cfg .empty (targetEnv i64max) test = .err ∧
      let seen := Sees src.layout t.model.M.cfg test bs
      seen i64min 0 1 [] true ∧ seen i64min 1 1 [] true ∧ seen i64min 2 1 [] true ∧
      seen (-1) 0 3 [-2,-3,-2] false ∧ seen 0 0 3 [] false ∧
      seen i64max 0 3 [] true ∧ seen i64max 1 0 [] true := by
  have parts : (bounded (nestedFor req) req.key).map (fun s =>
      let read := runSource s.layout
      [read i64min 0 1,read i64min 1 1,read i64min 2 1,read (-1) 0 3,
        read 0 0 3,read i64max 0 3,read i64max 1 0]) =
      some [([],true),([],true),([],true),([-2,-3,-2].map (row "n"),false),
        ([],false),([],true),([],true)] := by
    rw [nestedFor,bounded_at]
    decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  have v := bounded_iff.mp bound
  have shape := CheckedBranches.guard (w := fun _ => 1) 115 225 (.add 1 1)
    (.leaf (.shift 158 (-1)) (.leaf (.shift 178 (-2)) (.leaf (.shift 198 (-1)) .nil))) .nil
  obtain ⟨t,as,test,bs,c,next,slot,g⟩ := retained_guard (i := 0) (p := 115) (r := 225)
    (b := .add 1 1) (cs := children) shape v rfl
  obtain ⟨_,_,_,_,_,_,_,accepted,_⟩ := c
  have read {n i j ns err} (h : runSource src.layout n i j = (List.map (row "n") ns,err)) :
      Sees src.layout t.model.M.cfg test bs n i j ns err :=
    ⟨h,CutExample.readSegment (g.slice 225 n i j) h⟩
  simp only [List.cons.injEq] at hits
  obtain ⟨l,m,r,dup,off,fail,empty,_⟩ := hits
  exact ⟨src,t,as,test,bs,v,accepted,next,slot,g,
    determined (g.condition i64min) (.ok true),determined (g.condition 0) (.ok false),
    determined (g.condition i64max) .error,read l,read m,read r,
    read dup,read off,read fail,read empty⟩

/-- The enabled guard does not hide the mutation. Both adjacent failures
mask it on every cut, but taking just the second child exposes the change. -/
theorem dropped_error (req : InputFile := .demo) :
    ∃ src t as test bs, Valid (nestedFor req) req.key src ∧ accept (nestedFor req) req.key = .ok t ∧
      t.model.M.next = .any as ∧ as[0]? = some (.req test (.any bs)) ∧
      Guarded src.layout t.model.M.cfg 115 (.add 1 1) children test bs ∧
      evalM t.model.M.cfg .empty (targetEnv i64min) test = .ok (.bool true) ∧
      let bad := bs.set 1 (.any [])
      let run := fun xs => evalActionM t.model.M.cfg (targetEnv i64min) (.req test (.any xs))
      (∀ i, run (bad.take i) = run (bs.take i) ∧ run (bad.drop i) = run (bs.drop i)) ∧
      runTarget t.model.M.cfg test bad i64min 1 1 = ([],false) ∧
      ¬ Same "n" (runSource src.layout i64min 1 1)
        (runTarget t.model.M.cfg test bad i64min 1 1) := by
  obtain ⟨src,t,as,test,bs,v,ok,next,slot,g,on,_,_,l,m,r,_⟩ := control req
  refine ⟨src,t,as,test,bs,v,ok,next,slot,g,on,?_⟩
  have len : bs.length = 3 := g.children.cuts.1
  rcases bs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩
  · simp at len
  · simp at len
  · simp at len
  · have left := l.2
    have mid := m.2
    have right := r.2
    open Pipeline.SymEval in
      simp [runTarget,evalActionM_req,on,evalActionM_any,evalActionsM_cons,evalActionsM_nil]
        at left mid right
    have clean : runTarget t.model.M.cfg test ([a,b,c].set 1 (.any [])) i64min 1 1 =
        ([],false) := by
      open Pipeline.SymEval in
        simp [runTarget,List.set,evalActionM_req,on,evalActionM_any,evalActionsM_cons,evalActionsM_nil]
    refine ⟨?_,clean,?_⟩
    · intro i
      open Pipeline.SymEval in
        match i with
        | 0 | 1 | 2 | i+3 =>
          simp [List.set,evalActionM_req,on,evalActionM_any,evalActionsM_cons,evalActionsM_nil,
            left.1,left.2,mid.1,mid.2,right.1,right.2]
    · rintro ⟨_,_,_,flag⟩
      rw [m.1,clean] at flag
      contradiction
  · simp at len

end NestedExample

namespace PathExample
open SpockIR (i64min i64max)

/-- The inner guard is the second child. Its successful sibling belongs
to the full graph, but is outside the path. -/
def steps (b : Limit) (cs : List SExpr) :=
  [guardedAt 115 225 (.direct 2) [result 131 6,guardedAt 142 220 b cs]]

def pick (b : Limit) (cs : List SExpr) (i j : Nat) :=
  [guardedAt 115 225 (.direct 2) [guardedAt 142 220 b ((cs.drop i).take j)]]

def request (b : Limit) (cs : List SExpr) := graph [] (choice (steps b cs))

def Seen (s : Schema) (cfg : Cfg) (b : Limit) (cs : List SExpr)
    (out : Nat → Nat → List TypedTLA.Action) (n : Int) (i j : Nat)
    (ns : List Int) (err : Bool) : Prop :=
  segment s n (pick b cs i j) = (ns.map (row "n"),err) ∧
  evalActionsM cfg (targetEnv n) (out i j) = (ns.map Val.int,err)

private theorem selected {req : InputFile} (b : Limit) {cs qs g} (children : CheckedBranches w cs qs g)
    (v : Valid (graphAt req [] (choice (steps b cs))) req.key src) :
    ∃ t as out, accept (graphAt req [] (choice (steps b cs))) req.key = .ok t ∧ t.model.M.next = .any as ∧
      Along src.layout t.model.M.cfg 15 (steps b cs) as [0,1] (pick b cs) out := by
  have shape := CheckedBranches.guard 115 225 (.direct 2)
    (.leaf (.lit 131 6) (.guard 142 220 b children .nil)) .nil
  have sel : GuardPath (steps b cs) [0,1] (pick b cs) :=
    .step (p := 115) (r := 225) (b := .direct 2) (cs := [result 131 6,guardedAt 142 220 b cs])
      rfl (.step (p := 142) (r := 220) (b := b) (cs := cs) rfl .here)
  obtain ⟨t,as,out,c,next,h⟩ := retained_path shape v sel
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := c
  exact ⟨t,as,out,ok,next,h⟩

private theorem read {s cfg b cs as out n i j ns err}
    (h : Along s cfg 15 (steps b cs) as [0,1] (pick b cs) out)
    (obs : segment s n (pick b cs i j) = (List.map (row "n") ns,err)) :
    Seen s cfg b cs out n i j ns err :=
  ⟨obs,CutExample.readSegment (h.slice n i j) obs⟩

def literals := [result 185 7,result 195 2,result 205 7]

/-- With the outer guard open, n - 1 < 0 fails at the minimum, disables
at one and admits repeated results at zero. Failure survives an empty slice. -/
theorem control :
    let b := Limit.sub 1 0
    ∃ src t as out, Valid (request b literals) "demo" src ∧
      accept (request b literals) "demo" = .ok t ∧ t.model.M.next = .any as ∧
      Along src.layout t.model.M.cfg 15 (steps b literals) as [0,1] (pick b literals) out ∧
      let seen := Seen src.layout t.model.M.cfg b literals out
      seen i64min 0 3 [] true ∧ seen i64min 1 0 [] true ∧ seen 1 0 3 [] false ∧
      seen 0 0 3 [7,2,7] false ∧ seen 0 1 2 [2,7] false := by
  let b := Limit.sub 1 0
  have parts : (bounded (request b literals) "demo").map (fun s =>
      let run := fun n i j => segment s.layout n (pick b literals i j)
      [run i64min 0 3,run i64min 1 0,run 1 0 3,run 0 0 3,run 0 1 2]) =
      some [([],true),([],true),([],false),([7,2,7].map (row "n"),false),
        ([2,7].map (row "n"),false)] := by decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  have v := bounded_iff.mp bound
  have kids := CheckedBranches.leaf (w := fun _ => 0) (.lit 185 7)
    (.leaf (.lit 195 2) (.leaf (.lit 205 7) .nil))
  obtain ⟨t,as,out,ok,next,h⟩ := selected b (cs := literals) kids v
  simp only [List.cons.injEq] at hits
  obtain ⟨fail,empty,off,dup,tail,_⟩ := hits
  exact ⟨src,t,as,out,v,ok,next,h,read h fail,read h empty,read h off,read h dup,read h tail⟩

/-- The outer guard disables at the maximum. The inner addition would
overflow if evaluated in isolation, even without children. -/
theorem short_circuit :
    let b := Limit.add 1 1
    ∃ src t as out, Valid (request b literals) "demo" src ∧
      accept (request b literals) "demo" = .ok t ∧ t.model.M.next = .any as ∧
      Along src.layout t.model.M.cfg 15 (steps b literals) as [0,1] (pick b literals) out ∧
      segment src.layout i64max [guardedAt 142 220 b []] 13 = ([],true) ∧
      Seen src.layout t.model.M.cfg b literals out i64max 0 3 [] false := by
  let b := Limit.add 1 1
  have parts : (bounded (request b literals) "demo").map (fun s =>
      [segment s.layout i64max [guardedAt 142 220 b []] 13,
       segment s.layout i64max (pick b literals 0 3)]) =
      some [([],true),([],false)] := by decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  have v := bounded_iff.mp bound
  have kids := CheckedBranches.leaf (w := fun _ => 0) (.lit 185 7)
    (.leaf (.lit 195 2) (.leaf (.lit 205 7) .nil))
  obtain ⟨t,as,out,ok,next,h⟩ := selected b (cs := literals) kids v
  simp only [List.cons.injEq] at hits
  obtain ⟨inner,outer,_⟩ := hits
  exact ⟨src,t,as,out,v,ok,next,h,inner,read h outer⟩

def shifts := [shiftSite 158 1 (-1),shiftSite 178 1 (-2),shiftSite 198 1 (-1)]

/-- A same-length source evaluator mutation. Keep both guards, but replace
the middle child by an empty choice. -/
def erased := shifts.set 1 (ChoiceList.anyAt ⟨178,198⟩ [])

private theorem hidden (s : Schema)
    (front : segment s i64min (pick (.direct 0) erased 0 2) =
      segment s i64min (pick (.direct 0) shifts 0 2))
    (whole : segment s i64min (pick (.direct 0) erased 0 3) =
      segment s i64min (pick (.direct 0) shifts 0 3))
    (back : segment s i64min (pick (.direct 0) erased 1 3) =
      segment s i64min (pick (.direct 0) shifts 1 3)) (i : Nat) :
    let run := fun cs u v => segment s i64min (pick (.direct 0) cs u v)
    run erased 0 i = run shifts 0 i ∧ run erased i 3 = run shifts i 3 := by
  match i with
  | 0 => exact ⟨rfl,whole⟩
  | 1 => exact ⟨rfl,back⟩
  | 2 => exact ⟨front,rfl⟩
  | k+3 =>
    simp only [pick,erased,shifts,List.set,List.take_succ_cons,List.drop_succ_cons,
      List.take_nil,List.drop_nil,List.drop_zero] at whole ⊢
    exact ⟨whole,trivial⟩

/-- All three shifts underflow. The neighboring failures hide the lost
error at every prefix and suffix, but not at the guarded middle slice. -/
theorem dropped_error :
    let b := Limit.direct 0
    ∃ src t as out, Valid (request b shifts) "demo" src ∧
      accept (request b shifts) "demo" = .ok t ∧ t.model.M.next = .any as ∧
      Along src.layout t.model.M.cfg 15 (steps b shifts) as [0,1] (pick b shifts) out ∧
      let seen := Seen src.layout t.model.M.cfg b shifts out
      let agrees := fun i j => Same "n" (segment src.layout i64min (pick b erased i j))
        (evalActionsM t.model.M.cfg (targetEnv i64min) (out i j))
      seen i64min 0 1 [] true ∧ seen i64min 1 1 [] true ∧ seen i64min 2 1 [] true ∧
      seen (-1) 0 3 [-2,-3,-2] false ∧
      (∀ i, agrees 0 i ∧ agrees i 3) ∧ ¬ agrees 1 1 := by
  let b := Limit.direct 0
  have parts : (bounded (request b shifts) "demo").map (fun s =>
      let run := fun n i j => segment s.layout n (pick b shifts i j)
      [run i64min 0 1,run i64min 1 1,run i64min 2 1,run (-1) 0 3,
        segment s.layout i64min (pick b erased 1 1),
        run i64min 0 2,segment s.layout i64min (pick b erased 0 2),
        run i64min 0 3,segment s.layout i64min (pick b erased 0 3),
        run i64min 1 3,segment s.layout i64min (pick b erased 1 3)]) =
      some [([],true),([],true),([],true),([-2,-3,-2].map (row "n"),false),([],false),
        ([],true),([],true),([],true),([],true),([],true),([],true)] := by
    decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  have v := bounded_iff.mp bound
  have kids := CheckedBranches.leaf (w := fun _ => 1) (.shift 158 (-1))
    (.leaf (.shift 178 (-2)) (.leaf (.shift 198 (-1)) .nil))
  obtain ⟨t,as,out,ok,next,h⟩ := selected b (cs := shifts) kids v
  simp only [List.cons.injEq] at hits
  obtain ⟨l,m,r,dup,clean,x,x',y,y',z,z',_⟩ := hits
  have mid := read (ns := []) (err := true) h m
  refine ⟨src,t,as,out,v,ok,next,h,read h l,mid,read h r,read h dup,fun i => ?_,?_⟩
  · obtain ⟨left,right⟩ := hidden src.layout (x'.trans x.symm)
      (y'.trans y.symm) (z'.trans z.symm) i
    dsimp only at left right ⊢
    rw [left,right]
    exact ⟨h.slice i64min 0 i,h.slice i64min i 3⟩
  · rintro ⟨_,_,_,flag⟩
    rw [clean,mid.2] at flag
    contradiction

end PathExample

section Reconstruction
variable {s : Schema} {cfg : Cfg} {es : List SExpr}
  {path : List Nat} {pick : Nat → Nat → List SExpr}

/-- Reinsert a result between its original siblings. Empty expansions still
occupy their syntax positions, and every error bit participates. -/
def surround {α β : Type} (run : List α → List β × Bool) (xs : List α)
    (i j : Nat) (middle : List β × Bool) : List β × Bool :=
  let l := run (xs.take i)
  let r := run (xs.drop (i+j))
  (l.1 ++ (middle.1 ++ r.1), l.2 || (middle.2 || r.2))

private theorem rejoin {α β : Type} (run : List α → List β × Bool)
    (append : ∀ xs ys, run (xs ++ ys) =
      ((run xs).1 ++ (run ys).1,(run xs).2 || (run ys).2))
    (xs : List α) (i j : Nat) :
    surround run xs i j (run ((xs.drop i).take j)) = run xs := by
  unfold surround
  dsimp only
  have left := append (xs.take i) (xs.drop i)
  have right := append ((xs.drop i).take j) ((xs.drop i).drop j)
  rw [List.take_append_drop] at left
  rw [List.take_append_drop,List.drop_drop] at right
  rw [left]
  conv => rhs; rw [right]

private theorem raw_append (s : Schema) (n : Int) (d : Nat) (xs ys : List SExpr) :
    segment s n (xs ++ ys) d = combine (segment s n xs d) (segment s n ys d) := by
  induction xs with
  | nil => simp [segment,combine]
  | cons e es ih =>
    change combine _ (segment s n (es ++ ys) d) = combine (combine _ (segment s n es d)) _
    rw [ih]
    simp [combine,List.append_assoc,Bool.or_assoc]

private theorem typed_append (cfg : Cfg) (n : Int) (xs ys : List TypedTLA.Action) :
    let run := evalActionsM cfg (targetEnv n)
    run (xs ++ ys) = ((run xs).1 ++ (run ys).1,(run xs).2 || (run ys).2) := by
  open Pipeline.SymEval in
    induction xs with
    | nil => simp [evalActionsM_nil]
    | cons a as ih =>
      dsimp only at ih ⊢
      simp only [List.cons_append,evalActionsM_cons,ih,List.append_assoc,Bool.or_assoc]

private theorem single {α : Type} {xs : List α} {i : Nat} {x : α} (pos : xs[i]? = some x) :
    (xs.drop i).take 1 = [x] := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp pos
  rw [List.drop_eq_getElem_cons lt,eq]
  rfl

/-- Source reconstruction starts with a terminal slice. Each guard filters
the rebuilt child group before its outside siblings are restored. -/
def rebuildSource (s : Schema) (n : Int) (i j : Nat) :
    Nat → List SExpr → List Nat → Option Raw
  | d, es, [] =>
    let run := fun xs => segment s n xs d
    some (surround run es i j (run ((es.drop i).take j)))
  | d+2, es, k :: rest =>
    match es[k]? with
    | some (.mk (.block (.mk [.require c _] (.mk (.any [] (.arms cs)) _) _)) _) =>
      (rebuildSource s n i j d cs rest).map fun inner =>
        surround (fun xs => segment s n xs (d+2)) es k 1
          (match value s true (d+1) (receiver "n" n) (some .bool) c with
           | some (.scalar (.bool true)) => inner
           | some (.scalar (.bool false)) => ([],false)
           | _ => ([],true))
    | _ => none
  | _, _, _ => none

/-- The typed side uses the actual retained guard and the same slot indices.
A missing slot or non-guard is distinct from an execution error. -/
def rebuildTarget (cfg : Cfg) (n : Int) (i j : Nat) :
    List TypedTLA.Action → List Nat → Option (List Val × Bool)
  | as, [] =>
    let run := evalActionsM cfg (targetEnv n)
    some (surround run as i j (run ((as.drop i).take j)))
  | as, k :: rest =>
    match as[k]? with
    | some (.req test (.any bs)) =>
      (rebuildTarget cfg n i j bs rest).map fun inner =>
        surround (evalActionsM cfg (targetEnv n)) as k 1
          (Pipeline.SymEval.reqR (evalM cfg .empty (targetEnv n) test) inner)
    | _ => none

private theorem pieces {d as} (cuts : Cuts s cfg es as d) (n : Int) (i j : Nat)
    (middle : Same "n" (segment s n ((es.drop i).take j) d)
      (evalActionsM cfg (targetEnv n) ((as.drop i).take j))) :
    let raw := fun xs => segment s n xs d
    let typed := evalActionsM cfg (targetEnv n)
    surround raw es i j (raw ((es.drop i).take j)) = raw es ∧
    surround typed as i j (typed ((as.drop i).take j)) = typed as ∧
    Same "n" (raw es) (typed as) := by
  let raw := fun xs => segment s n xs d
  let typed := evalActionsM cfg (targetEnv n)
  have l := rejoin raw (raw_append s n d) es i j
  have r := rejoin typed (typed_append cfg n) as i j
  have h : Same "n" (surround raw es i j (raw ((es.drop i).take j)))
      (surround typed as i j (typed ((as.drop i).take j))) :=
    (cuts.2 n i).1.append (middle.append (cuts.2 n (i+j)).2)
  rw [l,r] at h
  exact ⟨l,r,h⟩

/-- Rebuild inside out. A disabled guard masks all child results, but its
siblings still run. A failing guard contributes its own error. -/
theorem Along.reconstruct {d as out} (h : Along s cfg d es as path pick out)
    (n : Int) (i j : Nat) :
    rebuildSource s n i j d es path = some (segment s n es d) ∧
    rebuildTarget cfg n i j as path = some (evalActionsM cfg (targetEnv n) as) ∧
    Same "n" (segment s n es d) (evalActionsM cfg (targetEnv n) as) := by
  induction h with
  | here arms =>
    obtain ⟨l,r,same⟩ := pieces arms.cuts n i j (arms.slice n i j)
    rw [rebuildSource,rebuildTarget]
    exact ⟨congrArg some l,congrArg some r,same⟩
  | @step d es as k p r b cs test bs path pick out pos slot cond siblings _ ih =>
    obtain ⟨srcRun,tgtRun,inside⟩ := ih
    have arm := under_guard r (cond n) inside
    have mid : Same "n" (segment s n ((es.drop k).take 1) (d+2))
        (evalActionsM cfg (targetEnv n) ((as.drop k).take 1)) := by
      rw [single pos,single slot]
      exact arm.append (show Same "n" ([],false) ([],false) from ⟨[],rfl,rfl,rfl⟩)
    obtain ⟨l,t,same⟩ := pieces siblings n k 1 mid
    rw [single pos] at l
    rw [single slot] at t
    refine ⟨?_,?_,same⟩
    · rw [rebuildSource,pos]
      simp only [guardedAt,ChoiceList.blockAt,ChoiceList.anyAt,srcRun,Option.map_some]
      have one : segment s n [guardedAt p r b cs] (d+2) =
          action s true (d+2) (receiver "n" n) (guardedAt p r b cs) := by
        simp [segment,combine]
      dsimp only at l
      rw [one] at l
      unfold guardedAt ChoiceList.blockAt at l
      rw [action,statements] at l
      exact congrArg some l
    · rw [rebuildTarget,slot]
      simp only [tgtRun,Option.map_some]
      open Pipeline.SymEval in
        simp only [evalActionsM_cons,evalActionsM_nil,evalActionM_req,evalActionM_any,
          List.append_nil,Bool.or_false] at t
      exact congrArg some t

/-- Recover the original step on both sides for every slice at the end
of the selected path, including empty or truncated slices. -/
theorem reconstructed_step {req : InputFile} (shape : CheckedBranches w es ps f)
    (v : Valid (graphAt req [] (choice es)) req.key src) (sel : GuardPath es path pick) :
    ∃ t as out, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧
      t.model.M.next = .any as ∧ Along src.layout t.model.M.cfg 15 es as path pick out ∧
      ∀ n i j, let x := successors src (row "n" n)
               let y := t.model.M.evA (targetEnv n) t.model.M.next
               rebuildSource src.layout n i j 15 es path = some x ∧
               rebuildTarget t.model.M.cfg n i j as path = some y ∧ Same "n" x y := by
  obtain ⟨t,as,out,c,next,h⟩ := retained_path shape v sel
  refine ⟨t,as,out,c,next,h,fun n i j => ?_⟩
  rw [selected_execute (ss := []) (e := choice es) v,next]
  exact h.reconstruct n i j

end Reconstruction

namespace RebuildExample

def leaves := [result 167 7,result 177 2,result 187 7]
def kids := [result 141 5,guardedAt 151 201 (.direct 1) leaves,result 202 6]
def steps := [result 115 4,guardedAt 125 216 (.direct 2) kids,result 217 8]
def request := graph [] (choice steps)

def pick (i j : Nat) :=
  [guardedAt 125 216 (.direct 2) [guardedAt 151 201 (.direct 1) ((leaves.drop i).take j)]]

def Seen (s : Schema) (cfg : Cfg) (as : List TypedTLA.Action) (n : Int) (ns : List Int) : Prop :=
  rebuildSource s n 1 1 15 steps [1,1] = some (ns.map (row "n"),false) ∧
  rebuildTarget cfg n 1 1 as [1,1] = some (ns.map Val.int,false)

/-- Both guards have siblings on either side. At equality each guard
removes its own children, leaving the outside siblings in place. -/
theorem control :
    ∃ src t as out, Valid request "demo" src ∧ accept request "demo" = .ok t ∧
      t.model.M.next = .any as ∧ Along src.layout t.model.M.cfg 15 steps as [1,1] pick out ∧
      let seen := Seen src.layout t.model.M.cfg as
      seen 0 [4,5,7,2,7,6,8] ∧ seen 1 [4,5,6,8] ∧ seen 2 [4,8] := by
  have parts : (bounded request "demo").map (fun s =>
      [successors s (row "n" 0),successors s (row "n" 1),successors s (row "n" 2)]) =
      some [([4,5,7,2,7,6,8].map (row "n"),false),([4,5,6,8].map (row "n"),false),
        ([4,8].map (row "n"),false)] := by decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  have v := bounded_iff.mp bound
  have shape := CheckedBranches.leaf (w := fun _ => 0) (.lit 115 4)
    (.guard 125 216 (.direct 2) (.leaf (.lit 141 5)
      (.guard 151 201 (.direct 1) (.leaf (.lit 167 7) (.leaf (.lit 177 2) (.leaf (.lit 187 7) .nil)))
        (.leaf (.lit 202 6) .nil))) (.leaf (.lit 217 8) .nil))
  have sel : GuardPath steps [1,1] pick :=
    .step (p := 125) (r := 216) (b := .direct 2) (cs := kids) rfl
      (.step (p := 151) (r := 201) (b := .direct 1) (cs := leaves) rfl .here)
  obtain ⟨t,as,out,c,next,h,all⟩ := reconstructed_step (es := steps) shape v sel
  have read {n : Int} {ns : List Int} (obs : successors src (row "n" n) = (ns.map (row "n"),false)) :
      Seen src.layout t.model.M.cfg as n ns :=
    ⟨(all n 1 1).1.trans (congrArg some obs),
     (all n 1 1).2.1.trans (congrArg some (CutExample.readSegment (all n 1 1).2.2 obs))⟩
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := c
  simp only [List.cons.injEq] at hits
  obtain ⟨on,one,off,_⟩ := hits
  exact ⟨src,t,as,out,v,ok,next,h,read on,read one,read off⟩

end RebuildExample

section Replacement
variable {s : Schema} {cfg : Cfg} {es : List SExpr} {as : List TypedTLA.Action}
  {path : List Nat} {pick : Nat → Nat → List SExpr} {out : Nat → Nat → List TypedTLA.Action}

/-- Remove the original width even when the replacement has a different length. -/
def splice {α : Type} (xs : List α) (i j : Nat) (ys : List α) :=
  xs.take i ++ (ys ++ xs.drop (i+j))

/-- Find the unguarded terminal slice and the function putting new syntax
in its place. Every enclosing slot keeps its own guard and all surrounding siblings. -/
def locate {α : Type} (unpack : α → Option (List α × (List α → α))) (i j : Nat) :
    List α → List Nat → Option (List α × (List α → List α))
  | xs, [] => some ((xs.drop i).take j,splice xs i j)
  | xs, k :: rest =>
    (xs[k]?.bind unpack).bind fun arm =>
      (locate unpack i j arm.1 rest).map fun inner =>
        (inner.1,fun zs => splice xs k 1 [arm.2 (inner.2 zs)])

def sourceFrame : SExpr → Option (List SExpr × (List SExpr → SExpr))
  | .mk (.block (.mk [.require c u] (.mk (.any [] (.arms cs)) v) w)) z =>
    some (cs,fun xs => .mk (.block (.mk [.require c u] (.mk (.any [] (.arms xs)) v) w)) z)
  | _ => none

def targetFrame : TypedTLA.Action →
    Option (List TypedTLA.Action × (List TypedTLA.Action → TypedTLA.Action))
  | .req test (.any bs) => some (bs,fun ys => .req test (.any ys))
  | _ => none

private theorem locate_step {α : Type} {unpack : α → Option (List α × (List α → α))}
    {xs cs zs : List α} {i j k : Nat} {a : α} {wrap : List α → α} {put : List α → List α}
    (pos : xs[k]? = some a) (frame : unpack a = some (cs,wrap))
    (hit : locate unpack i j cs path = some (zs,put)) :
    locate unpack i j xs (k :: path) =
      some (zs,fun ws => splice xs k 1 [wrap (put ws)]) := by
  rw [locate,pos]
  simp only [Option.bind,frame,hit,Option.map]

private theorem splice_eq {α β : Type} (run : List α → List β × Bool)
    (append : ∀ xs ys, run (xs ++ ys) =
      ((run xs).1 ++ (run ys).1,(run xs).2 || (run ys).2))
    (xs : List α) (i j : Nat) {ys : List α}
    (equal : run ys = run ((xs.drop i).take j)) :
    run (splice xs i j ys) = run xs := by
  unfold splice
  rw [append,append ys,equal]
  exact rejoin run append xs i j

private theorem guard_eq {d n cs zs} (p r : Nat) (b : Limit)
    (equal : segment s n zs d = segment s n cs d) :
    segment s n [guardedAt p r b zs] (d+2) = segment s n [guardedAt p r b cs] (d+2) := by
  have run (xs : List SExpr) :
      action s true (d+2) (receiver "n" n) (guardedAt p r b xs) =
        match value s true (d+1) (receiver "n" n) (some .bool) (b.term p) with
        | some (.scalar (.bool true)) => segment s n xs d
        | some (.scalar (.bool false)) => ([],false)
        | _ => ([],true) := by
    unfold guardedAt ChoiceList.blockAt
    rw [action,statements] <;> rfl
  change combine (action s true (d+2) (receiver "n" n) (guardedAt p r b zs)) ([],false) =
    combine (action s true (d+2) (receiver "n" n) (guardedAt p r b cs)) ([],false)
  rw [run,run,equal]

/-- The terminal equality is checked at the actual remaining depth, before
any sibling errors or enclosing guards can mask a difference. Either side
may be edited independently. No validity of the edited syntax is implied. -/
theorem Along.replacement {d} (h : Along s cfg d es as path pick out) (i j : Nat) :
    ∃ depth xs ys putS putT,
      locate sourceFrame i j es path = some (xs,putS) ∧
      locate targetFrame i j as path = some (ys,putT) ∧
      depth + path.length * 2 = d ∧ ys.length = xs.length ∧
      ∀ n, Same "n" (segment s n xs depth) (evalActionsM cfg (targetEnv n) ys) ∧
        (∀ zs, segment s n zs depth = segment s n xs depth →
          segment s n (putS zs) d = segment s n es d) ∧
        (∀ ts, evalActionsM cfg (targetEnv n) ts = evalActionsM cfg (targetEnv n) ys →
          evalActionsM cfg (targetEnv n) (putT ts) = evalActionsM cfg (targetEnv n) as) := by
  induction h with
  | @here d es as arms =>
    refine ⟨d,(es.drop i).take j,(as.drop i).take j,splice es i j,splice as i j,
      rfl,rfl,rfl,?_,fun n => ⟨arms.slice n i j,?_,?_⟩⟩
    · simp only [List.length_take,List.length_drop,arms.cuts.1]
    · exact fun _ eq => splice_eq (fun xs => segment s n xs d) (raw_append s n d) es i j eq
    · exact fun _ eq => splice_eq (evalActionsM cfg (targetEnv n)) (typed_append cfg n) as i j eq
  | @step d es as k p r b cs test bs path pick out pos slot _ _ _ ih =>
    obtain ⟨depth,xs,ys,putS,putT,left,right,fuel,len,inside⟩ := ih
    have l := locate_step (unpack := sourceFrame) (cs := cs) (wrap := guardedAt p r b) pos rfl left
    have t := locate_step (unpack := targetFrame) (cs := bs)
      (wrap := fun zs => TypedTLA.Action.req test (.any zs)) slot rfl right
    refine ⟨depth,xs,ys,_,_,l,t,?_,len,fun n => ⟨(inside n).1,?_,?_⟩⟩
    · rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc,fuel]
    · intro zs eq
      apply splice_eq (fun us => segment s n us (d+2)) (raw_append s n (d+2)) es k 1
      rw [single pos]
      exact guard_eq p r b ((inside n).2.1 zs eq)
    · intro ts eq
      apply splice_eq (evalActionsM cfg (targetEnv n)) (typed_append cfg n) as k 1
      rw [single slot]
      open Pipeline.SymEval in
        simp only [evalActionsM_cons,evalActionM_req,evalActionM_any,(inside n).2.2 ts eq]

/-- Lift local replacement to the original source successors and the
accepted model's step. The replacement lists need not have the same size. -/
theorem replacement_step {req : InputFile} (shape : CheckedBranches w es ps f)
    (v : Valid (graphAt req [] (choice es)) req.key src) (sel : GuardPath es path pick) :
    ∃ t as out, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧
      t.model.M.next = .any as ∧ Along src.layout t.model.M.cfg 15 es as path pick out ∧
      ∀ i j, ∃ depth xs ys putS putT,
        locate sourceFrame i j es path = some (xs,putS) ∧
        locate targetFrame i j as path = some (ys,putT) ∧ depth + path.length * 2 = 15 ∧
        ∀ n, let run := evalActionsM t.model.M.cfg (targetEnv n)
             Same "n" (segment src.layout n xs depth) (run ys) ∧
             ∀ zs ts, segment src.layout n zs depth = segment src.layout n xs depth →
               run ts = run ys →
               segment src.layout n (putS zs) = successors src (row "n" n) ∧
               run (putT ts) = t.model.M.evA (targetEnv n) t.model.M.next ∧
               Same "n" (segment src.layout n (putS zs)) (run (putT ts)) := by
  obtain ⟨t,as,out,c,next,h⟩ := retained_path shape v sel
  refine ⟨t,as,out,c,next,h,fun i j => ?_⟩
  obtain ⟨depth,xs,ys,putS,putT,l,r,fuel,_,inside⟩ := h.replacement i j
  refine ⟨depth,xs,ys,putS,putT,l,r,fuel,fun n => ⟨(inside n).1,?_⟩⟩
  intro zs ts left right
  change segment src.layout n (putS zs) = successors src (row "n" n) ∧
    evalActionsM t.model.M.cfg (targetEnv n) (putT ts) = t.model.M.evA (targetEnv n) t.model.M.next ∧
    Same "n" (segment src.layout n (putS zs)) (evalActionsM t.model.M.cfg (targetEnv n) (putT ts))
  rw [selected_execute (ss := []) (e := choice es) v,next,(inside n).2.1 zs left,
    (inside n).2.2 ts right]
  exact ⟨rfl,rfl,(h.reconstruct n i j).2.2⟩

end Replacement

namespace RebuildExample

def withLeaves (zs : List SExpr) :=
  [result 115 4,guardedAt 125 216 (.direct 2) [result 141 5,
    guardedAt 151 201 (.direct 1) (splice leaves 0 3 zs),result 202 6],result 217 8]

private theorem literals {req : InputFile} (v : Valid (graphAt req [] (choice steps)) req.key src) (n : Int) (d : Nat) :
    segment src.layout n leaves (d+2) = ([7,2,7].map (row "n"),false) := by
  have fields := (Witness.select_methods (i := implementation [] (choice steps)) (template v)).fields
  have lit (p : Nat) (z : Int) (ok : i64 z = true) :
      action src.layout true (d+2) (receiver "n" n) (result p z) = ([row "n" z],false) := by
    change (match buildRecord src.layout (value src.layout true (d+1)) (receiver "n" n)
        [(Witness.ident "n" (p+4),some (.mk (.int z) ⟨p+7,p+8⟩))] with
      | some (.state r) => ([r],false)
      | _ => ([],true)) = _
    have run : value src.layout true (d+1) (receiver "n" n) (some .int)
        (.mk (.int z) ⟨p+7,p+8⟩) = checked z := rfl
    simp only [buildRecord,fields,Witness.ident,List.mapM_cons,List.mapM_nil,
      List.lookup,beq_self_eq_true,Option.bind_eq_bind,Option.bind_some,pure]
    rw [run]
    unfold checked
    rw [ok]
    rfl
  simp only [segment,leaves,List.foldr_cons,List.foldr_nil,lit 167 7 rfl,lit 177 2 rfl,lit 187 7 rfl]
  rfl

/-- Replace three arms by a single nested choice on each side. The typed
arms come from the accepted graph. The source grouping costs one level. -/
theorem regroup :
    ∃ src t as ys put, Valid request "demo" src ∧ accept request "demo" = .ok t ∧
      t.model.M.next = .any as ∧
      locate sourceFrame 0 3 steps [1,1] = some (leaves,withLeaves) ∧
      locate targetFrame 0 3 as [1,1] = some (ys,put) ∧ ys.length = 3 ∧
      ∀ n, let run := evalActionsM t.model.M.cfg (targetEnv n)
           segment src.layout n [choice leaves] 11 = ([7,2,7].map (row "n"),false) ∧
           run [.any ys] = ([.int 7,.int 2,.int 7],false) ∧
           segment src.layout n (withLeaves [choice leaves]) = successors src (row "n" n) ∧
           run (put [.any ys]) = t.model.M.evA (targetEnv n) t.model.M.next := by
  obtain ⟨src,t,as,out,v,ok,next,h,_⟩ := control
  obtain ⟨depth,xs,ys,putS,put,l,r,fuel,len,inside⟩ := h.replacement 0 3
  have found : locate sourceFrame 0 3 steps [1,1] = some (leaves,withLeaves) := rfl
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (l.symm.trans found))
  change depth + 4 = 15 at fuel
  have dep : depth = 11 := by omega
  subst depth
  refine ⟨src,t,as,ys,put,v,ok,next,found,r,len,fun n => ?_⟩
  have raw := literals v n 9
  have grouped : segment src.layout n [choice leaves] 11 = segment src.layout n leaves 11 := by
    change combine (segment src.layout n leaves 10) ([],false) = _
    rw [literals v n 8,raw]
    rfl
  have typed : evalActionsM t.model.M.cfg (targetEnv n) [.any ys] =
      evalActionsM t.model.M.cfg (targetEnv n) ys := by
    open Pipeline.SymEval in
      simp only [evalActionsM_cons,evalActionsM_nil,evalActionM_any,List.append_nil,Bool.or_false]
  have obs := CutExample.readSegment (inside n).1 raw
  refine ⟨grouped.trans raw,typed.trans obs,?_,?_⟩
  · rw [selected_execute (ss := []) (e := choice steps) v]
    exact (inside n).2.1 _ grouped
  · rw [next]
    exact (inside n).2.2 _ typed

end RebuildExample

namespace PathExample
open SpockIR (i64min)

def middle := [shiftSite 178 1 (-2)]
def twice := [shiftSite 158 1 (-1),shiftSite 198 1 (-1)]
def withMiddle (xs : List SExpr) := steps (.direct 0) (splice shifts 1 1 xs)

/-- At the minimum, two underflows replace one. The equality is pointwise.
At -1 the same replacement would return two rows instead of one. -/
theorem repeat_failure :
    ∃ src t as ys put, Valid (request (.direct 0) shifts) "demo" src ∧
      accept (request (.direct 0) shifts) "demo" = .ok t ∧ t.model.M.next = .any as ∧
      locate sourceFrame 1 1 (steps (.direct 0) shifts) [0,1] = some (middle,withMiddle) ∧
      locate targetFrame 1 1 as [0,1] = some (ys,put) ∧ ys.length = 1 ∧
      let raw := fun xs => segment src.layout i64min xs 11
      let run := evalActionsM t.model.M.cfg (targetEnv i64min)
      raw middle = ([],true) ∧ raw twice = ([],true) ∧
      run ys = ([],true) ∧ run [.any ys,.any ys] = ([],true) ∧
      segment src.layout i64min (withMiddle twice) = successors src (row "n" i64min) ∧
      run (put [.any ys,.any ys]) = t.model.M.evA (targetEnv i64min) t.model.M.next := by
  obtain ⟨src,t,as,out,v,ok,next,h,a,b,c,_⟩ := dropped_error
  have expose (i : Nat) :
      segment src.layout i64min (pick (.direct 0) shifts i 1) =
        segment src.layout i64min ((shifts.drop i).take 1) 11 := by
    change combine (combine (segment src.layout i64min ((shifts.drop i).take 1) 11)
      ([],false)) ([],false) = _
    simp [combine]
  have first : segment src.layout i64min [shiftSite 158 1 (-1)] 11 = ([],true) :=
    (expose 0).symm.trans a.1
  have old : segment src.layout i64min middle 11 = ([],true) := (expose 1).symm.trans b.1
  have last : segment src.layout i64min [shiftSite 198 1 (-1)] 11 = ([],true) :=
    (expose 2).symm.trans c.1
  have two : segment src.layout i64min twice 11 = ([],true) := by
    change segment src.layout i64min ([shiftSite 158 1 (-1)] ++ [shiftSite 198 1 (-1)]) 11 = _
    rw [raw_append,first,last]
    rfl
  obtain ⟨depth,xs,ys,putS,put,l,r,fuel,len,inside⟩ := h.replacement 1 1
  have found : locate sourceFrame 1 1 (steps (.direct 0) shifts) [0,1] = some (middle,withMiddle) := rfl
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (l.symm.trans found))
  change depth + 4 = 15 at fuel
  have dep : depth = 11 := by omega
  subst depth
  have one := CutExample.readSegment (ns := []) (err := true) (inside i64min).1 old
  have doubled : evalActionsM t.model.M.cfg (targetEnv i64min) [.any ys,.any ys] = ([],true) := by
    open Pipeline.SymEval in
      simp [evalActionsM_cons,evalActionsM_nil,evalActionM_any,one]
  refine ⟨src,t,as,ys,put,v,ok,next,found,r,len,old,two,one,doubled,?_,?_⟩
  · rw [selected_execute (ss := []) (e := choice (steps (.direct 0) shifts)) v]
    exact (inside i64min).2.1 _ (two.trans old.symm)
  · rw [next]
    exact (inside i64min).2.2 _ (doubled.trans one.symm)

end PathExample

end ReceiverSafety.Flat.Recursive
end Pipeline.Surface.Tr.Fragment.Preservation.Cases
