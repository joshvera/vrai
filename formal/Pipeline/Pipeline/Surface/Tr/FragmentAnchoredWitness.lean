import Pipeline.Surface.Tr.FragmentGroupedWitness

/-! # Experimental F0019 / #248, equality anchored by a scoped integer tail -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Pivots
open _root_.Surface Inventory
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)
open Parens (wrap seed second)

inductive Site where
  | both | left | right | reverse

structure Args where
  site : Site
  plus : Bool
  nested : Bool
  name : String
  groups : Nat
  exit : String

def sample : Args := ⟨.both,false,false,"None",1,"arg"⟩

variable (u : Args)

def core : Shadows.Args := ⟨.left,u.plus,u.nested,u.name,u.groups,u.exit⟩

/-- Read the outer None before binding the inner one. The result is
the new local even if the caller asks for the enumeration. -/
def copy (x : String) : Sequential.Binding :=
  ⟨ident "y" 479,⟨479,480⟩,⟨479,480⟩,wrap 481 x 1,⟨478,486⟩⟩
def rebind : Sequential.Binding :=
  ⟨ident "None" 486,⟨486,490⟩,⟨486,490⟩,(useAt "y" 490).name,⟨486,491⟩⟩
def localBlock (x : String) : SExpr :=
  .mk (.block (.mk [(copy x).stmt,rebind.stmt] (useAt "None" 491).name ⟨477,496⟩)) ⟨477,496⟩

def test : SExpr := match u.site with
  | .both => .mk (.binary .eq (Shadows.outer (core u)) (localBlock "None")) ⟨418,496⟩
  | .left => .mk (.binary .eq (Shadows.outer (core u)) (Links.count 486)) ⟨418,495⟩
  | .right => .mk (.binary .eq (wrap 412 "Some" 1) (Shadows.outer (core u))) ⟨411,477⟩
  | .reverse => .mk (.binary .eq (wrap 412 "None" 1) (Shadows.outer (core u))) ⟨411,477⟩

def safe := { Shadows.safe (core u) with body := .mk [seed.stmt,second.stmt] (test u) ⟨386,497⟩ }
def impl := { Shadows.impl (core u) with items := [Sums.allow Copies.sample,safe u] }
def file : SourceFile := ⟨"pivots.spock",some "pivots",⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100,ty "Int" 107,⟨100,110⟩⟩],[],⟨87,112⟩⟩,
  .fn Mono.reset,.fn Mono.advance,.impl (impl u),.spec Frames.spec,
  .type ⟨ident "E" 570, [], .variant [⟨ident "None" 576,.none,⟨576,580⟩⟩,
    ⟨ident "Some" 583,.none,⟨583,587⟩⟩,⟨ident "B" 590,.none,⟨590,591⟩⟩],⟨565,592⟩⟩]⟩⟩

def graph : Graph := ⟨"pivots.spock",".",["tiny"],[("tiny",none)],[file u]⟩

theorem valid : ∃ src, Valid (graph sample) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

theorem positions (site : Site) (nested : Bool) :
    ∃ src, Valid (graph {sample with site, nested}) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  cases site <;> cases nested <;> decide +kernel

theorem boundary :
    (bounded (graph {sample with nested := true}) "tiny").map (·.size) = some ⟨114,16⟩ ∧
    wellFormed (graph {sample with groups := 2}) = true ∧
    (read (graph {sample with groups := 2}) "tiny").map (·.size) = some ⟨111,17⟩ ∧
    bounded (graph {sample with groups := 2}) "tiny" = none := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

/-- Merely having statements and a local tail is insufficient. The same
shadowing binder can copy a tag, including under an integer expectation. -/
theorem selection :
    let s : Schema := ⟨"Box",[("E",["None","Some","B"])],[("count",.int)]⟩
    let check := fun x want =>
      (expr s true 15 [("Some",.int),("None",.int),("arg",.state)] false want
        (localBlock x)).map (·.ty)
    check "None" (some (.tag "E")) = some .int ∧ check "None" none = some .int ∧
    check "B" (some .int) = some (.tag "E") ∧ check "lost" none = none := by
  decide +kernel

/-- An integer initializer says nothing about the result of an unbound
tail. In B == { let k = 0; None }, erasing the enum expectation fails. -/
theorem enumTail :
    let s : Schema := ⟨"Box",[("E",["None","B"])],[("count",.int)]⟩
    let k : Sequential.Binding :=
      ⟨ident "k" 5,⟨5,6⟩,⟨5,6⟩,.mk (.int 0) ⟨7,8⟩,⟨4,9⟩⟩
    let rhs : SExpr := .mk (.block (.mk [k.stmt] (useAt "None" 9).name ⟨3,14⟩)) ⟨3,14⟩
    let pair : SExpr := .mk (.binary .eq (useAt "B" 0).name rhs) ⟨0,14⟩
    (expr s true 16 [] false (some .bool) pair).map (·.ty) = some .bool ∧
    (expr s true 15 [] false (some (.tag "E")) rhs).map (·.ty) = some (.tag "E") ∧
    (expr s true 15 [] false none rhs).map (·.ty) = none := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem timing :
    (∃ src, Valid (graph {sample with name := "Some"}) "tiny" src) ∧
    bounded (graph {sample with nested := true, name := "k"}) "tiny" = none ∧
    bounded (graph {sample with nested := true, exit := "k"}) "tiny" = none ∧
    bounded (graph {sample with name := "B"}) "tiny" = none ∧
    bounded (graph {sample with name := "lost"}) "tiny" = none := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

private theorem missing {ns} :
    ¬ (Wrapped.Fixed ns (Shadows.outer (core sample)) ∨ Wrapped.Fixed ns (localBlock "None")) := by
  have blocked {e} (mark : Folds.marked 0 e = true) (v : Operands.Fixed ns e) : False := by
    cases v with
    | base value _ =>
      obtain ⟨_,_,_,tree⟩ := value.traces
      exact Bool.noConfusion (mark.symm.trans (Folds.layer tree 0))
    | arith => contradiction
  rintro (l | r)
  · cases l with
    | base old => cases old with | base value _ => cases value
    | group _ _ inner => cases inner with | base old => exact blocked rfl old
  · cases r with | base old => exact blocked rfl old

private theorem terminal {s h ns ss e} (body : Grouped.Body s h ns ss e) :
    e ≠ test sample := by
  induction body with
  | old prev =>
    induction prev with
    | old prior =>
      rintro rfl
      have bad : true = false := Parens.old_joint prior
      contradiction
    | step _ _ _ ih => exact ih
    | compare _ cmp _ _ =>
      intro eq
      cases eq
      exact missing (cmp.resolve_left (by intro impossible; cases impossible)).2
  | step _ _ _ ih => exact ih
  | compare _ cmp _ _ =>
    intro eq
    cases eq
    exact missing (cmp.resolve_left (by intro impossible; cases impossible)).2

theorem outside (s : Schema) : ¬ WithGrouped s (some (impl sample).ty,safe sample) := by
  let check := fun (b : _root_.Surface.Block) => match b with | .mk _ e _ => Parens.groupedLeft e
  rintro (((old | ⟨_,shape,_,_,tree⟩) | ⟨_,_,_,shape,body⟩) | ⟨_,_,_,shape,body⟩)
  · exact Links.excludes_block rfl rfl old
  · have bad : true = false := (congrArg check shape).trans (Parens.old_tree tree)
    contradiction
  · have bad : true = false := (congrArg check shape).trans (Parens.old_body body)
    contradiction
  · cases shape
    exact terminal body rfl

theorem outer (s : Schema) (h : Header) (ns : List String) :
    Anchored.Fixed s h none ns (Shadows.outer (core u)) := by
  have inner : Anchored.Fixed s h none ns (Shadows.inner (core u)) :=
    .block _ _ (.step Shadows.project
      (.init (.init (.leaf (.group _ _ (.old trivial (.field (Numbers.arg 426) _ _ _))))))
      (.step (Shadows.shadow (core u)) (Shadows.initializer _ s h _ _)
        (.tail (.old (.base (.arith _ (.inr rfl)))))))
  unfold Shadows.outer
  split
  · exact inner
  · exact .block _ _ (.tail inner)

theorem localTail (s : Schema) (h : Header) :
    Anchored.Fixed s h none ["Some","None"] (localBlock "None") ∧
    Grouped.Form s h .operand ["Some","None"] True (localBlock "None") := by
  have first (later : Prop) :
      Grouped.Form s h .value ["Some","None"] later (copy "None").value :=
    .init (.init (.leaf (.group _ _ (.copy (useAt "None" 481)
      (.inr (.inr (by change "None" ∈ ["Some","None"]; decide)))))))
  have next (later : Prop) :
      Grouped.Form s h .value ["y","Some","None"] later rebind.value :=
    .init (.init (.leaf (.copy (useAt "y" 490) (.inr (.inr (.head _))))))
  constructor
  · exact .block _ _ (.step (copy "None") (first _) (.step rebind (next _)
      (.tail (.old (.base (.base (.use (useAt "None" 491)) (.head _)))))))
  · exact .block _ _ (.step (copy "None") (first _) (.step rebind (next _)
      (.last (.take (.base (Parens.grouped _ _ _ 491 "None" 0))))))

theorem invariant (s : Schema) (h : Header) :
    Anchored.Body s h [] [seed.stmt,second.stmt] (test u) := by
  refine .step seed (.init (.init (.leaf (.old trivial (.lit _ _)))))
    (.step second (.init (.init (.leaf (.old trivial (.lit _ _))))) ?_)
  have block := Shadows.enclosing (core u) s h ["Some","None"] True
  have fix := outer u s h ["Some","None"]
  cases site : u.site <;> simp only [test,site]
  · exact .eq _ (.inr (localTail s h).1) block (localTail s h).2
  · exact .eq _ (.inl fix) block (.base (.base (.base (.base (.field (Numbers.arg 486) _ _ _)))))
  · exact .eq _ (.inr fix) (.base (Parens.grouped _ _ _ 412 "Some" 1)) block
  · exact .eq _ (.inr fix) (.base (Parens.grouped _ _ _ 412 "None" 1)) block

theorem forms (s : Schema) :
    ∀ f ∈ (graph u).files, ∀ h ∈ f.ast.items.flatMap headers, WithAnchored s h := by
  intro f hf
  obtain rfl : f = file u := List.mem_singleton.mp hf
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some (impl u).ty,Sums.allow Copies.sample),
    (some (impl u).ty,safe u)] : List Header), WithAnchored s h
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have old := List.forall_mem_cons.mp (Parens.forms Parens.sample s _ (.head _))
  have rest := List.forall_mem_cons.mp old.2
  exact ⟨old.1.grouped.anchored,rest.1.grouped.anchored,(List.forall_mem_cons.mp rest.2).1.grouped.anchored,
    .inr ⟨_,_,_,rfl,invariant u s _⟩,fun _ bad => bad.elim⟩

end Pipeline.Surface.Tr.Fragment.Witness.Pivots
