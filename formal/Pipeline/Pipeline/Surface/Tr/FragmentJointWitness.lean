import Pipeline.Surface.Tr.FragmentOperandsWitness

/-! # Experimental F0019 / #248, alternating scopes at the independent depth limit -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Weave
open _root_.Surface Inventory LocalTail
open Links (count binding)
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

structure Args where
  inTail : Bool
  plus : Bool
  relay : String
  sibling : String
  finish : Option String

def sample : Args := ⟨false,false,"k","A",none⟩
def tailSite : Args := ⟨true,true,"z","A",some "A"⟩
def extra := {sample with finish := some "A"}

variable (u : Args)

def seed := Folds.seed Folds.sample
def second := Folds.second Folds.sample
def copy := binding 426 12 "k"
  (.mk (.block (.mk [] (useAt "A" 434).name ⟨432,437⟩)) ⟨432,437⟩)
def relay : Sequential.Binding :=
  ⟨ident "arg" 442,⟨442,445⟩,⟨442,445⟩,(useAt u.relay 446).name,⟨438,450⟩⟩
def inner : SExpr := .mk (.block (.mk [copy.stmt,(relay u).stmt]
  (useAt "arg" 450).name ⟨425,454⟩)) ⟨425,454⟩

def op : _root_.Surface.BinaryOp := if u.plus then .add else .sub
def chain : SExpr := .mk (.binary (op u)
  (.mk (.binary (op u) (.mk (.int 1) ⟨424,425⟩) (inner u)) ⟨424,454⟩)
  (useAt u.sibling 455).name) ⟨424,455+u.sibling.utf8ByteSize⟩

/-- Moving the same chain to the tail makes z visible inside its
nested operand. Both reads of A after a pop use the enclosing scope. -/
def assign := if u.inTail then binding 416 8 "z" (.mk (.int 9) ⟨422,423⟩)
  else binding 416 43 "z" (chain u)
def tail := if u.inTail then chain u else (useAt "z" 461).name
def outer : SExpr := .mk (.block (.mk [Frames.shadow.stmt,(assign u).stmt]
  (tail u) ⟨402,465⟩)) ⟨402,465⟩
def lhs : SExpr := match u.finish with
  | none => outer u
  | some x => .mk (.binary .sub (outer u) (useAt x 469).name) ⟨402,469+x.utf8ByteSize⟩
def test : SExpr := .mk (.binary .lt (lhs u) (count 476)) ⟨402,485⟩
def safe := { Folds.safe Folds.sample with
  body := .mk [seed.stmt,second.stmt] (test u) ⟨386,487⟩ }
def impl := { Scopes.impl with items := [Sums.allow Copies.sample,safe u], span := ⟨255,489⟩ }

def file : SourceFile := ⟨"weave.spock",some "weave",⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100,ty "Int" 107,⟨100,110⟩⟩],[],⟨87,112⟩⟩,
  .fn Mono.reset,.fn Mono.advance,.impl (impl u),.spec Frames.spec,
  .type ⟨ident "E" 570, [], .variant [⟨ident "A" 576,.none,⟨576,577⟩⟩,
    ⟨ident "B" 580,.none,⟨580,581⟩⟩],⟨565,581⟩⟩]⟩⟩

def graph : Graph := ⟨"weave.spock",".",["tiny"],[("tiny",none)],[file u]⟩

theorem valid : ∃ src, Valid (graph sample) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

theorem tail_valid : ∃ src, Valid (graph tailSite) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

theorem boundary :
    (bounded (graph sample) "tiny").map (·.size) = some ⟨100,16⟩ ∧
    (bounded (graph tailSite) "tiny").map (·.size) = some ⟨102,16⟩ ∧
    wellFormed (graph extra) = true ∧
    (read (graph extra) "tiny").map (·.size) = some ⟨102,17⟩ ∧
    bounded (graph extra) "tiny" = none := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem refused :
    bounded (graph {sample with relay := "z"}) "tiny" = none ∧
    bounded (graph {sample with relay := "arg"}) "tiny" = none ∧
    bounded (graph {sample with relay := "B"}) "tiny" = none ∧
    bounded (graph {sample with sibling := "k"}) "tiny" = none ∧
    bounded (graph {sample with sibling := "arg"}) "tiny" = none ∧
    bounded (graph {tailSite with finish := some "z"}) "tiny" = none ∧
    bounded (graph {tailSite with finish := some "k"}) "tiny" = none ∧
    bounded (graph {tailSite with finish := some "arg"}) "tiny" = none := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

private theorem unmarked {ns e} (old : Many.Value none ns e) :
    Folds.marked 2 e = false := by
  obtain ⟨_,_,_,v⟩ := old.traces
  exact Folds.layer v 2

/-- At the old operand boundary the outer block must be a Stack.Form.
Its second initializer would then require a Many.Value for the chain.
The grouped first copy inside each of the two blocks excludes both
fallbacks to Many.Value. -/
private theorem missing {s h ns} : ¬ Operands.Value s h ns (outer sample) := by
  intro v
  cases v with
  | base old =>
    have bad : true = false := unmarked old
    contradiction
  | scope _ _ form =>
    cases form with
    | leaf old =>
      cases old with
      | old _ value =>
        have bad : true = false := unmarked value
        contradiction
    | block _ _ steps =>
      generalize Frames.shadow.stmt = a at steps
      generalize eq : (assign sample).stmt = b at steps
      cases steps with
      | step _ _ rest =>
        cases rest with
        | step t init _ =>
          have rhs : t.value = chain sample :=
            congrArg (fun st => match st with | .let_ _ _ v _ => v | _ => chain sample) eq.symm
          rw [rhs] at init
          cases init with
          | leaf value =>
            cases value with
            | old _ old =>
              have bad : true = false := unmarked old
              contradiction

private theorem terminal {s h ns ss e} (v : Operands.Body s h ns ss e) : e ≠ test sample := by
  induction v with
  | old prior =>
    intro eq
    rw [eq] at prior
    have bad : true = false := Folds.old_stack prior
    contradiction
  | step _ _ _ ih | math _ _ _ _ ih => exact ih
  | compare _ _ left _ =>
    intro eq
    cases eq
    exact missing left

theorem outside (s : Schema) : ¬ WithOperands s (some (impl sample).ty,safe sample) := by
  let check := fun (b : _root_.Surface.Block) => match b with | .mk _ e _ => Folds.marked 3 e
  rintro (((old | ⟨_,shape,_,_,tree⟩) | ⟨_,_,_,shape,body⟩) | ⟨_,_,_,shape,body⟩)
  · exact Links.excludes_direct rfl rfl old
  · have bad : true = false := (congrArg check shape).trans (Folds.old_tree tree)
    contradiction
  · have bad : true = false := (congrArg check shape).trans (Folds.old_body body)
    contradiction
  · cases shape
    exact terminal body rfl

/-- The second local is demanded by the return of the inner block.
The nested copy of A uses the incoming frame even if z is also live. -/
theorem nested (s : Schema) (h : Header) (ns : List String) (hit : "A" ∈ ns) :
    Joint.Form s h .operand ns True (inner u) := by
  have need : Stack.Need True "arg" [] (useAt "arg" 450).name :=
    ⟨false,.tail (.use (.read (useAt "arg" 450))),.inr trivial⟩
  exact .block _ _ (.step copy
    (.init (.leaf (.group _ _ (.copy (useAt "A" 434) (.inr (.inr hit))))))
    (.step (relay u) (.init (.leaf (.copy (useAt u.relay 446) (.inl need))))
      (.last (.init (.leaf (.copy (useAt "arg" 450) (.inl trivial)))))))

theorem arithmetic (s : Schema) (h : Header) (ns : List String) (hit : "A" ∈ ns) (later : Prop) :
    Joint.Form s h .value ns later (chain u) := by
  have kind : op u = .add ∨ op u = .sub := by unfold op; split <;> simp
  exact .take (.arith _ kind
    (.arith _ kind (.base (.base (.lit _ _))) (nested u s h ns hit))
    (.base (.base (.use (useAt u.sibling 455)))))

theorem enclosing (s : Schema) (h : Header) :
    Joint.Form s h .operand ["y","A"] True (outer u) := by
  refine .block _ _ (.step Frames.shadow ?_ ?_)
  · exact .init (.leaf (.group _ _ (.copy (useAt "A" 411) (.inr (.inr (by decide))))))
  · cases eq : u.inTail <;> simp only [assign,tail,eq,Bool.false_eq_true,↓reduceIte]
    · exact .step _ (arithmetic u s h _ (by decide) _)
        (.last (.init (.leaf (.copy (useAt "z" 461) (.inl trivial)))))
    · exact .step _ (.init (.leaf (.old trivial (.lit _ _))))
        (.last (arithmetic u s h _ (by decide) _))

theorem invariant (s : Schema) (h : Header) :
    Joint.Body s h [] [seed.stmt,second.stmt] (test u) := by
  have left : Joint.Form s h .operand ["y","A"] True (lhs u) := by
    cases eq : u.finish with
    | none => simp only [lhs,eq]; exact enclosing u s h
    | some x =>
      simp only [lhs,eq]
      exact .arith _ (.inr rfl) (enclosing u s h) (.base (.base (.use (useAt x 469))))
  exact .step seed (.init (.leaf (.old trivial (.lit _ _))))
    (.step second (.init (.leaf (.old trivial (.lit _ _))))
      (.compare _ (.inl rfl) left (.base (.base (.field (Numbers.arg 476) _ _ _)))))

theorem forms (s : Schema) :
    ∀ f ∈ (graph u).files, ∀ h ∈ f.ast.items.flatMap headers, WithJoint s h := by
  intro f hf
  obtain rfl : f = file u := List.mem_singleton.mp hf
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some (impl u).ty,Sums.allow Copies.sample),
    (some (impl u).ty,safe u)] : List Header), WithJoint s h
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have old := List.forall_mem_cons.mp (Sums.forms Copies.sample s _ (.head _))
  have rest := List.forall_mem_cons.mp old.2
  exact ⟨old.1.stack.operands.joint,rest.1.stack.operands.joint,(List.forall_mem_cons.mp rest.2).1.stack.operands.joint,
    .inr ⟨_,_,_,rfl,invariant u s _⟩,fun _ bad => bad.elim⟩

end Pipeline.Surface.Tr.Fragment.Witness.Weave
