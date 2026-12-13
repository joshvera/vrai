import Pipeline.Surface.Tr.FragmentJointWitness

/-! # Experimental F0019 / #248, grouped names on either side of equality -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Parens
open _root_.Surface Inventory
open Links (count)
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

inductive Site where
  | left | right | both | literal | sum | diff

structure Args where
  site : Site
  name : String
  groups : Nat

def sample : Args := ⟨.left,"None",2⟩

variable (u : Args)

def seed : Sequential.Binding :=
  ⟨ident "None" 391,⟨391,395⟩,⟨391,395⟩,.mk (.int 7) ⟨397,398⟩,⟨387,399⟩⟩
def second : Sequential.Binding :=
  ⟨ident "Some" 403,⟨403,407⟩,⟨403,407⟩,.mk (.int 3) ⟨409,410⟩,⟨399,411⟩⟩

def wrap (p : Nat) (x : String) : Nat → SExpr
  | 0 => (useAt x p).name
  | d+1 =>
    let sp := Span.mk (p-(d+1)) (p+x.utf8ByteSize+(d+1))
    .mk (.block (.mk [] (wrap p x d) sp)) sp

def chain (op : _root_.Surface.BinaryOp) : SExpr :=
  .mk (.binary op (.mk (.binary op (wrap 425 u.name u.groups) (count 440)) ⟨412,449⟩)
    (useAt "Some" 451).name) ⟨412,455⟩

def test : SExpr :=
  let pair : SExpr → SExpr → SExpr := fun l r => .mk (.binary .eq l r) ⟨412,485⟩
  match u.site with
  | .left => pair (wrap 425 u.name u.groups) (count 476)
  | .right => pair (count 412) (wrap 465 u.name u.groups)
  | .both => pair (wrap 425 "None" u.groups) (wrap 465 u.name u.groups)
  | .literal => pair (.mk (.int 1) ⟨412,413⟩) (wrap 465 u.name u.groups)
  | .sum => pair (chain u .add) (.mk (.int 1) ⟨484,485⟩)
  | .diff => pair (chain u .sub) (.mk (.int 1) ⟨484,485⟩)

def safe := { Weave.safe Weave.sample with
  body := .mk [seed.stmt,second.stmt] (test u) ⟨386,487⟩ }
def impl := { Scopes.impl with items := [Sums.allow Copies.sample,safe u], span := ⟨255,489⟩ }

def file : SourceFile := ⟨"parens.spock",some "parens",⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100,ty "Int" 107,⟨100,110⟩⟩],[],⟨87,112⟩⟩,
  .fn Mono.reset,.fn Mono.advance,.impl (impl u),.spec Frames.spec,
  .type ⟨ident "E" 570, [], .variant [⟨ident "None" 576,.none,⟨576,580⟩⟩,
    ⟨ident "Some" 583,.none,⟨583,587⟩⟩,⟨ident "B" 590,.none,⟨590,591⟩⟩],⟨565,592⟩⟩]⟩⟩

def graph : Graph := ⟨"parens.spock",".",["tiny"],[("tiny",none)],[file u]⟩

theorem valid : ∃ src, Valid (graph sample) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

theorem positions (site : Site) : ∃ src, Valid (graph {sample with site}) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  cases site <;> decide +kernel

theorem boundary :
    (bounded (graph {sample with groups := 5}) "tiny").map (·.size) = some ⟨87,16⟩ ∧
    wellFormed (graph {sample with groups := 6}) = true ∧
    (read (graph {sample with groups := 6}) "tiny").map (·.size) = some ⟨89,18⟩ ∧
    bounded (graph {sample with groups := 6}) "tiny" = none := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem refused :
    bounded (graph ⟨.left,"B",2⟩) "tiny" = none ∧
    bounded (graph ⟨.right,"B",2⟩) "tiny" = none ∧
    bounded (graph ⟨.left,"arg",2⟩) "tiny" = none ∧
    bounded (graph ⟨.right,"arg",2⟩) "tiny" = none ∧
    bounded (graph ⟨.left,"lost",2⟩) "tiny" = none ∧
    bounded (graph ⟨.right,"lost",2⟩) "tiny" = none := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- None asks for context through nested groups even when locally bound.
The other locally bound constructor spelling does not. -/
theorem directions :
    needsContext 15 (wrap 425 "None" 2) = true ∧
    needsContext 15 (wrap 425 "Some" 2) = false ∧
    needsContext 15 (count 476) = false ∧
    LocalTail.context (wrap 425 "None" 2) = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def groupedLeft : SExpr → Bool
  | .mk (.binary _ (.mk (.block (.mk [] _ _)) _) _) _ => true
  | _ => false

private theorem old_tree {ns ss e w} (v : Many.Tree ns ss e w) : groupedLeft e = false := by
  induction v with
  | step _ _ _ _ ih => exact ih
  | done test =>
    cases test with
    | compare _ _ left _ =>
      cases left with
      | base a =>
        cases a with
        | base b => cases b <;> rfl
        | _ => rfl
      | _ => rfl

private theorem old_body {ns ss e} (v : Many.Body ns ss e) : groupedLeft e = false := by
  induction v with
  | step _ _ _ _ ih => exact ih
  | copyLt => rfl
  | compare _ _ left _ => cases left <;> rfl

private theorem old_copy {s h ns ss e} (v : Copy.Body s h ns ss e) : groupedLeft e = false := by
  induction v with
  | done test => exact old_body test
  | step _ _ _ _ ih | copy _ _ _ _ _ ih => exact ih

private theorem old_stack {s h ns ss e} (v : Stack.Body s h ns ss e) : groupedLeft e = false := by
  induction v with
  | old prior =>
    induction prior with
    | old test => exact old_copy test
    | step _ _ _ ih => exact ih
  | step _ _ _ ih => exact ih

private theorem old_joint {s h ns ss e} (v : Joint.Body s h ns ss e) : groupedLeft e = false := by
  induction v with
  | old prior =>
    induction prior with
    | old prior => exact old_stack prior
    | step _ _ _ ih | math _ _ _ _ ih => exact ih
    | compare _ _ left _ =>
      cases left with
      | base a => cases a <;> rfl
      | _ => rfl
  | step _ _ _ ih => exact ih
  | compare _ _ left _ =>
    cases left with
    | base a =>
      cases a with
      | base b => cases b <;> rfl
      | _ => rfl
    | _ => rfl

theorem outside (s : Schema) : ¬ WithJoint s (some (impl sample).ty,safe sample) := by
  let check := fun (b : _root_.Surface.Block) => match b with | .mk _ e _ => groupedLeft e
  rintro (((old | ⟨_,shape,_,_,tree⟩) | ⟨_,_,_,shape,body⟩) | ⟨_,_,_,shape,body⟩)
  · exact Links.excludes_direct rfl rfl old
  · have bad : true = false := (congrArg check shape).trans (old_tree tree)
    contradiction
  · have bad : true = false := (congrArg check shape).trans (old_body body)
    contradiction
  · have bad : true = false := (congrArg check shape).trans (old_joint body)
    contradiction

theorem grouped (s : Schema) (h : Header) (ns : List String) (p : Nat) (x : String) (d : Nat) :
    Wrapped.Form s h ns (wrap p x d) := by
  induction d with
  | zero => exact .base (.base (.base (.use (useAt x p))))
  | succ _ ih => exact .group _ _ ih

theorem anchored (p d : Nat) : Wrapped.Fixed ["Some","None"] (wrap p "None" d) := by
  induction d with
  | zero => exact .base (.base (.use (useAt "None" p)) (by change "None" ∈ ["Some","None"]; decide))
  | succ _ ih => exact .group _ _ ih

theorem invariant (s : Schema) (h : Header) :
    Wrapped.Body s h [] [seed.stmt,second.stmt] (test u) := by
  have field (p) : Wrapped.Form s h ["Some","None"] (count p) :=
    .base (.base (.base (.field (Numbers.arg p) _ _ _)))
  have fixed (p) : Wrapped.Fixed ["Some","None"] (count p) :=
    .base (.base (.field (Numbers.arg p) _ _ _) trivial)
  have lit (sp) : Wrapped.Form s h ["Some","None"] (.mk (.int 1) sp) :=
    .base (.base (.base (.lit _ _)))
  have num (sp) : Wrapped.Fixed ["Some","None"] (.mk (.int 1) sp) :=
    .base (.base (.lit _ _) trivial)
  have math (op) (kind : op = _root_.Surface.BinaryOp.add ∨ op = .sub) :
      Wrapped.Form s h ["Some","None"] (chain u op) :=
    .arith _ kind (.arith _ kind (grouped s h _ _ _ _) (field _))
      (.base (.base (.base (.use (useAt "Some" 451)))))
  refine .step seed (.init (.leaf (.old trivial (.lit _ _))))
    (.step second (.init (.leaf (.old trivial (.lit _ _)))) ?_)
  cases site : u.site <;> simp only [test,site]
  · exact .compare _ (.inr ⟨rfl,.inr (fixed _)⟩) (grouped s h _ _ _ _) (field _)
  · exact .compare _ (.inr ⟨rfl,.inl (fixed _)⟩) (field _) (grouped s h _ _ _ _)
  · exact .compare _ (.inr ⟨rfl,.inl (anchored _ _)⟩) (grouped s h _ _ _ _) (grouped s h _ _ _ _)
  · exact .compare _ (.inr ⟨rfl,.inl (num _)⟩) (lit _) (grouped s h _ _ _ _)
  · exact .compare _ (.inr ⟨rfl,.inr (num _)⟩) (math _ (.inl rfl)) (lit _)
  · exact .compare _ (.inr ⟨rfl,.inr (num _)⟩) (math _ (.inr rfl)) (lit _)

theorem forms (s : Schema) :
    ∀ f ∈ (graph u).files, ∀ h ∈ f.ast.items.flatMap headers, WithWrapped s h := by
  intro f hf
  obtain rfl : f = file u := List.mem_singleton.mp hf
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some (impl u).ty,Sums.allow Copies.sample),
    (some (impl u).ty,safe u)] : List Header), WithWrapped s h
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have old := List.forall_mem_cons.mp (Weave.forms Weave.sample s _ (.head _))
  have rest := List.forall_mem_cons.mp old.2
  exact ⟨old.1.wrapped,rest.1.wrapped,(List.forall_mem_cons.mp rest.2).1.wrapped,
    .inr ⟨_,_,_,rfl,invariant u s _⟩,fun _ bad => bad.elim⟩

end Pipeline.Surface.Tr.Fragment.Witness.Parens
