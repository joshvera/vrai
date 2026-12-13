import Pipeline.Surface.Tr.FragmentStackWitness

/-! # Experimental F0019 / #248, scope restoration at operand boundaries -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Folds
open _root_.Surface Inventory LocalTail
open Links (count binding)
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

open Frames (shadow add relay inner alias result inward)

inductive Site where
  | chain | init | left | right

structure Args extends Frames.Args where
  site : Site
  plus : Bool

def sample : Args := ⟨Frames.sample,.chain,false⟩

variable (u : Args)

def seed := binding 387 7 "A" (match u.first with
  | none => .mk (.int 7) ⟨393,394⟩
  | some x => (useAt x 393).name)

def op : _root_.Surface.BinaryOp := if u.plus then .add else .sub

/-- Addition and subtraction use different first visits when flattened.
Both must close the nested scopes before the last read of A. -/
def chain : SExpr := .mk (.binary (op u)
  (.mk (.binary (op u) (.mk (.int 1) ⟨401,402⟩) (result u.toArgs).value) ⟨401,467⟩)
  (useAt u.exit 469).name) ⟨401,469+u.exit.utf8ByteSize⟩

def second := match u.site with
  | .init => binding 394 79 "y" (chain u)
  | _ => binding 394 7 "y" (.mk (.int 3) ⟨400,401⟩)

def test : SExpr := match u.site with
  | .chain => .mk (.binary .lt (chain u) (count 476)) ⟨401,485⟩
  | .init => .mk (.binary .lt (useAt "y" 474).name (count 476)) ⟨474,485⟩
  | .left => .mk (.binary .eq (result u.toArgs).value (count 476)) ⟨402,485⟩
  | .right => .mk (.binary .eq (useAt "A" 401).name (result u.toArgs).value) ⟨401,467⟩

def safe := { Sums.safe Copies.sample with
  body := .mk [(seed u).stmt,(second u).stmt] (test u) ⟨386,487⟩, span := ⟨358,487⟩ }

def impl := { Scopes.impl with items := [Sums.allow Copies.sample,safe u], span := ⟨255,489⟩ }

def file : SourceFile := ⟨"folds.spock",some "folds",⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100,ty "Int" 107,⟨100,110⟩⟩],[],⟨87,112⟩⟩,
  .fn Mono.reset,.fn Mono.advance,.impl (impl u),.spec Frames.spec,
  .type ⟨ident "E" 570, [], .variant [⟨ident "A" 576,.none,⟨576,577⟩⟩,
    ⟨ident "B" 580,.none,⟨580,581⟩⟩],⟨565,581⟩⟩]⟩⟩

def graph : Graph := ⟨"folds.spock",".",["tiny"],[("tiny",none)],[file u]⟩

theorem valid : ∃ src, Valid (graph sample) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

theorem positions (p : Site) : ∃ src, Valid (graph {sample with site := p}) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  cases p <;> decide +kernel

/-- A local is visible to a later chain, including within its nested
operand, but cannot be read in that same chain as its own initializer. -/
def later := {sample with relay := "y", plus := true}

theorem timing : (∃ src, Valid (graph later) "tiny" src) ∧
    bounded (graph {later with site := .init}) "tiny" = none := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  constructor <;> decide +kernel

theorem refused :
    bounded (graph {sample with first := some "A"}) "tiny" = none ∧
    bounded (graph {sample with first := some "q"}) "tiny" = none ∧
    bounded (graph {sample with relay := "arg"}) "tiny" = none ∧
    bounded (graph {sample with relay := "z"}) "tiny" = none ∧
    bounded (graph {sample with relay := "B"}) "tiny" = none ∧
    bounded (graph {sample with exit := "k"}) "tiny" = none ∧
    bounded (graph {sample with exit := "z"}) "tiny" = none ∧
    bounded (graph {sample with exit := "arg"}) "tiny" = none ∧
    bounded (graph {sample with exit := "B"}) "tiny" = none := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

private def grouped : SExpr → Bool
  | .mk (.block (.mk [] _ _)) _ => true
  | _ => false

private def nestedGroup : SExpr → Bool
  | .mk (.block (.mk (.let_ _ _ e _ :: rest) _ _)) _ => grouped e && !rest.isEmpty
  | _ => false

private def marked : Nat → SExpr → Bool
  | n+1, .mk (.binary _ l r) _ => marked n l || marked n r
  | _, e => nestedGroup e

private theorem simple {rule e w flat n} (v : Scope.Number rule e w flat n) :
    ∀ d, marked d e = false := by
  induction v with
  | pair _ _ _ _ _ il ir | more _ _ _ _ _ il ir =>
    intro d
    cases d <;> simp [marked,nestedGroup,il,ir]
  | _ => intro d; cases d <;> rfl

private theorem single {rule ns e w flat n} (v : Inner.Number rule ns e w flat n) :
    ∀ d, marked d e = false := by
  induction v with
  | base old => exact simple old
  | block => intro d; cases d <;> simp [marked,nestedGroup,Sequential.Binding.stmt]
  | pair _ _ _ _ _ il ir | more _ _ _ _ _ il ir =>
    intro d
    cases d <;> simp [marked,nestedGroup,il,ir]

private theorem layer {rule k ns e w flat n} (v : Many.Layer rule k ns e w flat n) :
    Many.Cases k (∀ d, marked d e = false) (fun _ => True) := by
  induction v with
  | base old => exact single old
  | @block ns st ss e w n body sp steps =>
    intro d
    have no : nestedGroup (.mk (.block (.mk (st :: ss) e body)) sp) = false := by
      cases steps with
      | step b _ init =>
        unfold Sequential.Binding.stmt
        generalize b.value = q at *
        cases init with
        | base old => cases old with
          | base number => cases number <;> rfl
          | _ => rfl
        | _ => rfl
    cases d <;> exact no
  | pair _ _ _ _ _ il ir | more _ _ _ _ _ il ir =>
    intro d
    simp only [Many.Cases] at il ir
    cases d <;> simp [marked,nestedGroup,il,ir]
  | _ => trivial

private theorem old_tree {ns ss e w} (v : Many.Tree ns ss e w) : marked 3 e = false := by
  induction v with
  | done test =>
    cases test with
    | compare _ _ l r => simp only [marked,layer l 2,layer r 2,Bool.or_self]
  | step _ _ _ _ ih => exact ih

private theorem old_body {ns ss e} (v : Many.Body ns ss e) : marked 3 e = false := by
  induction v with
  | compare _ _ l r =>
    obtain ⟨_,_,_,a⟩ := l.traces
    obtain ⟨_,_,_,b⟩ := r.traces
    simp only [marked,layer a 2,layer b 2,Bool.or_self]
  | copyLt b src lhs sp eq used r =>
    obtain ⟨_,_,_,a⟩ := r.traces
    simp only [marked,layer a 2,Bool.or_false]
    rfl
  | step _ _ _ _ ih => exact ih

private theorem old_copy {s h ns ss e} (v : Copy.Body s h ns ss e) : marked 3 e = false := by
  induction v with
  | done test => exact old_body test
  | step _ _ _ _ ih | copy _ _ _ _ _ ih => exact ih

private theorem old_stack {s h ns ss e} (v : Stack.Body s h ns ss e) : marked 3 e = false := by
  induction v with
  | old prior =>
    induction prior with
    | old test => exact old_copy test
    | step _ _ _ ih => exact ih
  | step _ _ _ ih => exact ih

/-- The old nested initializer rule cannot reach the grouped copy
under the flattened subtraction in the comparison. -/
theorem outside (s : Schema) : ¬ WithStack s (some (impl sample).ty,safe sample) := by
  let check := fun (b : _root_.Surface.Block) => match b with | .mk _ e _ => marked 3 e
  rintro (((old | ⟨f,shape,_,_,tree⟩) | ⟨_,_,_,shape,body⟩) | ⟨_,_,_,shape,body⟩)
  · exact Links.excludes_direct rfl rfl old
  · have bad : true = false := (congrArg check shape).trans (old_tree tree)
    contradiction
  · have bad : true = false := (congrArg check shape).trans (old_body body)
    contradiction
  · have bad : true = false := (congrArg check shape).trans (old_stack body)
    contradiction

theorem nested (s : Schema) (h : Header) (ns : List String) :
    Operands.Value s h ns (result u.toArgs).value := by
  have outer : Stack.Need True "arg" [] (useAt "arg" 462).name :=
    ⟨false,.tail (.use (.read (useAt "arg" 462))),.inr trivial⟩
  have middle : Stack.Need True "z" [alias.stmt] (useAt "arg" 462).name :=
    ⟨false,.via alias (.use (.read (useAt "z" 459)))
      (.tail (.use (.read (useAt "arg" 462)))),.inr trivial⟩
  refine .scope _ _ ?_
  exact .block _ _ (.step shadow
    (.leaf (.group _ _ (.copy (useAt "A" 411) (.inl ⟨true,inward u.toArgs,.inl rfl⟩))))
    (.step (inner u.toArgs)
      (.block _ _ (.step add
        (.leaf (.old trivial (.arith _ (.inl rfl) (.use (useAt "A" 429)) (.lit _ _))))
        (.step (relay u.toArgs) (.leaf (.copy (useAt u.relay 441)
          (.inl ⟨false,.tail (.use (.read (useAt "arg" 445))),.inr middle⟩)))
          (.last (.leaf (.copy (useAt "arg" 445) (.inl middle)))))))
      (.step alias (.leaf (.copy (useAt "z" 459) (.inl outer)))
        (.last (.leaf (.copy (useAt "arg" 462) (.inl trivial)))))))

private theorem kind : op u = .add ∨ op u = .sub := by
  unfold op
  split <;> simp

theorem arithmetic (s : Schema) (h : Header) (ns : List String) :
    Operands.Value s h ns (chain u) :=
  .arith _ (kind u)
    (.arith _ (kind u) (.base (.lit _ _)) (nested u s h ns)) (.base (.use (useAt u.exit 469)))

theorem demand : Stack.Need False "A" [(second u).stmt] (test u) := by
  have through : Stack.PathTo "A" none (result u.toArgs).value true :=
    .block _ _ (.via shadow (.use (.group _ _ (.read (useAt "A" 411)))) (inward u.toArgs))
  have edge : Flow.Edge (op u) true := .inr (.inr (.inr rfl))
  have arithmetic : Stack.PathTo "A" none (chain u) true :=
    .left _ edge (.right _ edge through)
  refine ⟨true,?_,.inl rfl⟩
  cases pos : u.site <;> simp only [second,test,pos]
  · exact .skip _ (by decide) (.tail (.left _ (.inr (.inr (.inl rfl))) arithmetic))
  · exact .init _ arithmetic
  · exact .skip _ (by decide) (.tail (.left _ (.inr (.inr (.inr rfl))) through))
  · exact .skip _ (by decide) (.tail (.right _ (.inr (.inr (.inr rfl))) through))

theorem invariant (s : Schema) (h : Header) :
    Operands.Body s h [] [(seed u).stmt,(second u).stmt] (test u) := by
  refine .step (seed u) ?_ ?_
  · cases eq : u.first with
    | none =>
      simp only [seed,eq,binding]
      exact .leaf (.old trivial (.lit _ _))
    | some x =>
      simp only [seed,eq,binding]
      exact .leaf (.copy (useAt x 393) (.inl (demand u)))
  · cases pos : u.site <;> simp only [second,test,pos]
    · exact .step _ (.leaf (.old trivial (.lit _ _))) (.compare _ (.inl rfl) (arithmetic u s h _)
        (.base (.field (Numbers.arg 476) _ _ _)))
    · exact .math _ (.arith _ (kind u)) (arithmetic u s h _)
        (.compare _ (.inl rfl) (.base (.use (useAt "y" 474))) (.base (.field (Numbers.arg 476) _ _ _)))
    · have field : Many.Value none ["y","A"] (count 476) := .field (Numbers.arg 476) _ _ _
      exact .step _ (.leaf (.old trivial (.lit _ _)))
        (.compare _ (.inr ⟨rfl,.inr (.base field trivial)⟩) (nested u s h _) (.base field))
    · have localA : Many.Value none ["y","A"] (useAt "A" 401).name := .use (useAt "A" 401)
      have hit : Scope.Anchor ["y","A"] (useAt "A" 401).name := by
        change "A" ∈ ["y","A"]
        decide
      exact .step _ (.leaf (.old trivial (.lit _ _)))
        (.compare _ (.inr ⟨rfl,.inl (.base localA hit)⟩) (.base localA) (nested u s h _))

theorem forms (s : Schema) :
    ∀ f ∈ (graph u).files, ∀ h ∈ f.ast.items.flatMap headers, WithOperands s h := by
  intro f hf
  obtain rfl : f = file u := List.mem_singleton.mp hf
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some (impl u).ty,Sums.allow Copies.sample),
    (some (impl u).ty,safe u)] : List Header), WithOperands s h
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have old := List.forall_mem_cons.mp (Sums.forms Copies.sample s _ (.head _))
  have rest := List.forall_mem_cons.mp old.2
  exact ⟨old.1.stack.operands,rest.1.stack.operands,(List.forall_mem_cons.mp rest.2).1.stack.operands,
    .inr ⟨_,_,_,rfl,invariant u s _⟩,fun _ bad => bad.elim⟩

end Pipeline.Surface.Tr.Fragment.Witness.Folds
