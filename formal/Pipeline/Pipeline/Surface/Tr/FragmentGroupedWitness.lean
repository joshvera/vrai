import Pipeline.Surface.Tr.FragmentWrappedWitness

/-! # Experimental F0019 / #248, shadowing in grouped integer initializers -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Shadows
open _root_.Surface Inventory
open Links (count)
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)
open Parens (wrap seed)

inductive Site where
  | init | left | right | reverse

structure Args where
  site : Site
  plus : Bool
  nested : Bool
  name : String
  groups : Nat
  exit : String

def sample : Args := ⟨.init,false,false,"None",1,"arg"⟩

variable (u : Args)

/-- The field uses the incoming parameter. The subsequent chain sees
an integer called arg and the preceding None. -/
def project : Sequential.Binding :=
  ⟨ident "arg" 421,⟨421,424⟩,⟨421,424⟩,
    .mk (.block (.mk [] (count 426) ⟨425,436⟩)) ⟨425,436⟩,⟨420,437⟩⟩
def op : _root_.Surface.BinaryOp := if u.plus then .add else .sub
def chain : SExpr := .mk (.binary (op u)
  (.mk (.binary (op u) (wrap 446 u.name u.groups) (useAt "arg" 452).name) ⟨444,455⟩)
  (.mk (.int 1) ⟨457,458⟩)) ⟨444,458⟩
def relay : Sequential.Binding :=
  ⟨ident "k" 443,⟨443,444⟩,⟨443,444⟩,chain u,⟨443,459⟩⟩
def value : SExpr := if u.nested then
    .mk (.block (.mk [(relay u).stmt] (wrap 460 "k" 1) ⟨442,463⟩)) ⟨442,463⟩
  else chain u
def shadow : Sequential.Binding :=
  ⟨ident "None" 438,⟨438,442⟩,⟨438,442⟩,value u,⟨437,464⟩⟩
def tail : SExpr := .mk (.binary .sub (wrap 465 "None" 1) (useAt u.exit 471).name)
  ⟨464,471+u.exit.utf8ByteSize⟩
def inner : SExpr := .mk (.block (.mk [project.stmt,(shadow u).stmt] (tail u) ⟨419,476⟩)) ⟨419,476⟩
def outer : SExpr := if u.nested then inner u else .mk (.block (.mk [] (inner u) ⟨418,477⟩)) ⟨418,477⟩
def second : Sequential.Binding := match u.site with
  | .init => {Parens.second with value := outer u, span := ⟨399,478⟩}
  | _ => Parens.second

def test : SExpr := match u.site with
  | .init => .mk (.binary .eq (wrap 479 "Some" 1) (count 486)) ⟨478,495⟩
  | .left => .mk (.binary .eq (outer u) (count 486)) ⟨418,495⟩
  | .right => .mk (.binary .eq (wrap 412 "Some" 1) (outer u)) ⟨411,477⟩
  | .reverse => .mk (.binary .eq (wrap 412 "None" 1) (outer u)) ⟨411,477⟩

def safe := { Parens.safe Parens.sample with
  body := .mk [seed.stmt,(second u).stmt] (test u) ⟨386,497⟩, span := ⟨358,497⟩ }
def impl := { Scopes.impl with items := [Sums.allow Copies.sample,safe u], span := ⟨255,499⟩ }

def file : SourceFile := ⟨"shadows.spock",some "shadows",⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100,ty "Int" 107,⟨100,110⟩⟩],[],⟨87,112⟩⟩,
  .fn Mono.reset,.fn Mono.advance,.impl (impl u),.spec Frames.spec,
  .type ⟨ident "E" 570, [], .variant [⟨ident "None" 576,.none,⟨576,580⟩⟩,
    ⟨ident "Some" 583,.none,⟨583,587⟩⟩,⟨ident "B" 590,.none,⟨590,591⟩⟩],⟨565,592⟩⟩]⟩⟩

def graph : Graph := ⟨"shadows.spock",".",["tiny"],[("tiny",none)],[file u]⟩

theorem valid : ∃ src, Valid (graph sample) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

theorem positions (site : Site) (nested : Bool) :
    ∃ src, Valid (graph {sample with site, nested}) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  cases site <;> cases nested <;> decide +kernel

theorem boundary :
    (bounded (graph {sample with nested := true}) "tiny").map (·.size) = some ⟨107,16⟩ ∧
    wellFormed (graph {sample with groups := 2}) = true ∧
    (read (graph {sample with groups := 2}) "tiny").map (·.size) = some ⟨104,17⟩ ∧
    bounded (graph {sample with groups := 2}) "tiny" = none := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

/-- Some is not visible in its own initializer. The relay k is visible
only in the tail of its own block. -/
theorem timing :
    (∃ src, Valid (graph {sample with site := .right, name := "Some"}) "tiny" src) ∧
    bounded (graph {sample with name := "Some"}) "tiny" = none ∧
    bounded (graph {sample with nested := true, name := "k"}) "tiny" = none ∧
    bounded (graph {sample with nested := true, exit := "k"}) "tiny" = none ∧
    bounded (graph {sample with name := "B"}) "tiny" = none ∧
    bounded (graph {sample with name := "lost"}) "tiny" = none := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- The old initializer cannot enclose a nonempty block with a grouped
first assignment inside another empty group. -/
private theorem missing {s h ns later} : ¬ Joint.Form s h .value ns later (outer sample) := by
  intro form
  cases form with
  | init old =>
    cases old with
    | leaf value =>
      cases value with
      | old _ old => cases old
      | group _ _ child =>
        cases child with
        | old _ value =>
          obtain ⟨_,_,_,tree⟩ := value.traces
          have bad : true = false := Folds.layer tree 0
          contradiction
  | take tree =>
    cases tree with
    | base old =>
      cases old with
      | base value => cases value

theorem outside (s : Schema) : ¬ WithWrapped s (some (impl sample).ty,safe sample) := by
  let check := fun (b : _root_.Surface.Block) => match b with | .mk _ e _ => Parens.groupedLeft e
  rintro (((old | ⟨_,shape,_,_,tree⟩) | ⟨_,_,_,shape,body⟩) | ⟨_,_,_,shape,body⟩)
  · exact Links.excludes_direct rfl rfl old
  · have bad : true = false := (congrArg check shape).trans (Parens.old_tree tree)
    contradiction
  · have bad : true = false := (congrArg check shape).trans (Parens.old_body body)
    contradiction
  · cases shape
    generalize seed.stmt = a at body
    generalize eq : (second sample).stmt = b at body
    cases body with
    | old old =>
      have bad : true = false := Parens.old_joint old
      contradiction
    | step _ _ rest =>
      cases rest with
      | old old =>
        have bad : true = false := Parens.old_joint old
        contradiction
      | step t init _ =>
        have rhs : t.value = outer sample :=
          congrArg (fun st => match st with | .let_ _ _ v _ => v | _ => outer sample) eq.symm
        rw [rhs] at init
        exact missing init

theorem arithmetic (s : Schema) (h : Header) (ns : List String) (later : Prop) :
    Grouped.Form s h .value ns later (chain u) := by
  have kind : op u = .add ∨ op u = .sub := by unfold op; split <;> simp
  exact .take (.arith _ kind
    (.arith _ kind (.base (Parens.grouped s h _ _ _ _))
      (.base (Parens.grouped s h ns 452 "arg" 0)))
    (.base (.base (.base (.base (.lit _ _))))))

theorem initializer (s : Schema) (h : Header) (ns : List String) (later : Prop) :
    Grouped.Form s h .value ns later (value u) := by
  unfold value
  split
  · refine .take (.block _ _ (.step (relay u) (arithmetic u s h _ _) (.last ?_)))
    have live : "k" ∈ (relay u).binder.text :: ns := .head _
    exact .init (.init (.leaf (.group _ _ (.copy (useAt "k" 460) (.inr (.inr live))))))
  · exact arithmetic u s h ns later

theorem enclosing (s : Schema) (h : Header) (ns : List String) (later : Prop) :
    Grouped.Form s h .operand ns later (outer u) := by
  have body : Grouped.Form s h .operand ns later (inner u) :=
    .block _ _ (.step project
      (.init (.init (.leaf (.group _ _ (.old trivial (.field (Numbers.arg 426) _ _ _))))))
      (.step (shadow u) (initializer u s h _ _)
        (.last (.take (.arith _ (.inr rfl) (.base (Parens.grouped s h _ _ _ _))
          (.base (Parens.grouped s h _ 471 u.exit 0)))))))
  unfold outer
  split
  · exact body
  · exact .group _ _ body

theorem invariant (s : Schema) (h : Header) :
    Grouped.Body s h [] [seed.stmt,(second u).stmt] (test u) := by
  have field : Grouped.Form s h .operand ["Some","None"] True (count 486) :=
    .base (.base (.base (.base (.field (Numbers.arg 486) _ _ _))))
  have fixed : Wrapped.Fixed ["Some","None"] (count 486) :=
    .base (.base (.field (Numbers.arg 486) _ _ _) trivial)
  have bound : Wrapped.Fixed ["Some","None"] (wrap 412 "Some" 1) :=
    .group _ _ (.base (.base (.use (useAt "Some" 412)) (by change "Some" ∈ ["Some","None"]; decide)))
  refine .step seed (.init (.init (.leaf (.old trivial (.lit _ _))))) ?_
  cases site : u.site <;> simp only [second,test,site]
  · exact .step _ (.take (enclosing u s h _ _))
      (.compare _ (.inr ⟨rfl,.inr fixed⟩) (.base (Parens.grouped s h _ _ _ _)) field)
  · exact .step _ (.init (.init (.leaf (.old trivial (.lit _ _)))))
      (.compare _ (.inr ⟨rfl,.inr fixed⟩) (enclosing u s h _ _) field)
  · exact .step _ (.init (.init (.leaf (.old trivial (.lit _ _)))))
      (.compare _ (.inr ⟨rfl,.inl bound⟩) (.base (Parens.grouped s h _ _ _ _)) (enclosing u s h _ _))
  · exact .step _ (.init (.init (.leaf (.old trivial (.lit _ _)))))
      (.compare _ (.inr ⟨rfl,.inl (Parens.anchored _ _)⟩)
        (.base (Parens.grouped s h _ _ _ _)) (enclosing u s h _ _))

theorem forms (s : Schema) :
    ∀ f ∈ (graph u).files, ∀ h ∈ f.ast.items.flatMap headers, WithGrouped s h := by
  intro f hf
  obtain rfl : f = file u := List.mem_singleton.mp hf
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some (impl u).ty,Sums.allow Copies.sample),
    (some (impl u).ty,safe u)] : List Header), WithGrouped s h
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have old := List.forall_mem_cons.mp (Parens.forms Parens.sample s _ (.head _))
  have rest := List.forall_mem_cons.mp old.2
  exact ⟨old.1.grouped,rest.1.grouped,(List.forall_mem_cons.mp rest.2).1.grouped,
    .inr ⟨_,_,_,rfl,invariant u s _⟩,fun _ bad => bad.elim⟩

end Pipeline.Surface.Tr.Fragment.Witness.Shadows
