import Pipeline.Surface.Tr.FragmentCopyWitness

/-! # Experimental F0019 / #248, arithmetic demand at a shadow and below equality -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Sums
open _root_.Surface Inventory LocalTail
open Links (count binding)
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

open Copies (Args sample seed project shadow special)

variable (u : Args)

def diff := binding 309 26 "A" (.mk (.block (.mk []
  (.mk (.binary .sub (.mk (.binary .sub (useAt "A" 317).name (count 319)) ⟨317,328⟩)
    (useAt u.grouped 329).name) ⟨317,329 + u.grouped.utf8ByteSize⟩) ⟨315,334⟩)) ⟨315,334⟩)

def comparison : SExpr := .mk (.binary .lt (useAt "A" 336).name (count 338)) ⟨336,347⟩

def allow := { Copies.allow u with
  body := .mk [(seed u).stmt,(diff u).stmt] comparison ⟨295,349⟩, span := ⟨266,349⟩ }

def rhs := binding 432 14 "y"
  (.mk (.binary .sub (useAt "None" 438).name (.mk (.int u.limit) ⟨443,444⟩)) ⟨438,444⟩)
def finalCopy := binding 446 8 "z" (useAt "y" 452).name
def test : SExpr := .mk (.binary .eq (useAt "None" 455).name
  (.mk (.binary .add (useAt "z" 461).name (useAt "y" 463).name) ⟨461,464⟩)) ⟨455,464⟩

def safe := { Copies.safe u with
  body := .mk [project.stmt,(shadow u).stmt,special.stmt,(rhs u).stmt,finalCopy.stmt]
    test ⟨386,466⟩, span := ⟨358,466⟩ }

def impl := { Scopes.impl with items := [allow u,safe u], span := ⟨255,468⟩ }

def spec : SpecItem := ⟨ident "pathfinder" 485, [
  .set (ident "next" 498) (ref "__law_advance" 505) ⟨498,519⟩,
  .set (ident "init" 520) (ref "__law_reset" 527) ⟨520,542⟩], ⟨480,544⟩⟩

def file : SourceFile := ⟨"sums.spock",some "sums",⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100,ty "Int" 107,⟨100,110⟩⟩],[],⟨87,112⟩⟩,
  .fn Mono.reset,.fn Mono.advance,.impl (impl u),.spec spec,
  .type ⟨ident "E" 550, [], .variant [⟨ident "A" 556,.none,⟨556,557⟩⟩,
    ⟨ident "B" 560,.none,⟨560,561⟩⟩],⟨545,561⟩⟩]⟩⟩

def graph : Graph := ⟨"sums.spock",".",["tiny"],[("tiny",none)],[file u]⟩

theorem valid : ∃ src, Valid (graph sample) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

private def groupedMath : SExpr → Bool
  | .mk (.block (.mk [] (.mk (.binary ..) _) _)) _ => true
  | _ => false

private def secondGroup : _root_.Surface.Block → Bool
  | .mk (_ :: .let_ _ _ e _ :: _) _ _ => groupedMath e
  | _ => false

private theorem old_tree {f : Sequential.Form} {w}
    (tree : Many.Tree [f.first.binder.text] f.rest f.test w) : secondGroup f.body = false := by
  obtain ⟨b,rest,e,p⟩ := f
  simp only [Sequential.Form.body] at tree ⊢
  cases tree with
  | done => rfl
  | step a _ t =>
    unfold Sequential.Binding.stmt
    generalize a.value = v at *
    cases t with
    | base old => cases old with
      | base number => cases number <;> rfl
      | _ => rfl
    | _ => rfl

private theorem old_body {ss e p} (body : Many.Body [] ss e) :
    secondGroup (.mk ss e p) = false := by
  cases body with
  | step b _ _ tail =>
    cases tail with
    | step a _ init =>
      unfold Sequential.Binding.stmt
      generalize a.value = v at *
      cases init <;> rfl
    | copyLt a src _ _ eq =>
      unfold Sequential.Binding.stmt
      rw [eq]; rfl
    | compare => rfl
  | _ => rfl

private theorem old_read {r e} (read : Copy.Read r e) : groupedMath e = false := by
  cases read with
  | bare => rfl
  | group _ _ inner => cases inner <;> rfl

private theorem old_copy {s h ss e p} (body : Copy.Body s h [] ss e) :
    secondGroup (.mk ss e p) = false := by
  cases body with
  | done => rfl
  | step _ _ _ tail | copy _ _ _ _ tail =>
    cases tail with
    | done => rfl
    | step a _ init =>
      unfold Sequential.Binding.stmt
      generalize a.value = v at *
      cases init <;> rfl
    | copy _ _ read => exact old_read read

theorem outside (s : Schema) : ¬ WithCopy s (some (impl u).ty,allow u) := by
  rintro (((old | ⟨f,shape,_,_,tree⟩) | ⟨_,_,_,shape,body⟩) | ⟨_,_,_,shape,body⟩)
  · exact Links.excludes_direct rfl rfl old
  · have bad : true = false := (congrArg secondGroup shape).trans (old_tree tree)
    contradiction
  · have bad : true = false := (congrArg secondGroup shape).trans (old_body body)
    contradiction
  · have bad : true = false := (congrArg secondGroup shape).trans (old_copy body)
    contradiction

theorem refused :
    bounded (graph {sample with first := some "A"}) "tiny" = none ∧
    bounded (graph {sample with first := some "arg"}) "tiny" = none ∧
    bounded (graph {sample with first := some "q"}) "tiny" = none ∧
    bounded (graph {sample with grouped := "B"}) "tiny" = none ∧
    bounded (graph {sample with grouped := "arg"}) "tiny" = none ∧
    bounded (graph {sample with again := "A"}) "tiny" = none ∧
    bounded (graph {sample with again := "z"}) "tiny" = none := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- An enum local can participate in equality directly. It can also
be shadowed by an integer that is used in arithmetic. Neither use
demands that the earlier binding be numeric. -/
theorem passive :
    let eq : SExpr := .mk (.binary .eq (useAt "A" 455).name (useAt "A" 458).name) ⟨455,459⟩
    (¬ Flow.Need "A" [] eq) ∧ ¬ Flow.Need "A" [(seed sample).stmt,(diff sample).stmt] comparison := by
  let layout : Schema := ⟨"Box",[("E",["A","B"])],[("count",.int)]⟩
  have passive (ss e)
      (ok : (Sequential.scanAt 16 layout true [("A",.tag "E"),("arg",.state)] false
        (some .bool) [] ss e).isSome = true) : ¬ Flow.Need "A" ss e := by
    obtain ⟨_,run⟩ := Option.isSome_iff_exists.mp ok
    intro need
    have bad := need.integer (a := .tag "E") rfl run
    contradiction
  exact ⟨passive _ _ (by decide +kernel),passive _ _ (by decide +kernel)⟩

theorem beyond_lt : ¬ Copy.Demand "z" [] test := by
  intro old
  generalize ("z" : String) = x at old
  cases old

/-- Demand crosses the group and the flattened left subtraction. The
new A is still out of scope on both sides of the subtraction. -/
theorem constraint (s : Schema) (h : Header) :
    Flow.Body s h [] [(seed u).stmt,(diff u).stmt] comparison := by
  have arithmetic : Flow.Use "A" (diff u).value true := .group _ _
    (.left _ (.inr (.inl rfl)) (.left _ (.inr (.inl rfl)) (.read (useAt "A" 317))))
  have tail : Flow.Body s h ["A"] [(diff u).stmt] comparison :=
    .step (diff u) (.group _ _ (.old trivial
      (.arith _ (.inr rfl) (.arith _ (.inr rfl) (.use (useAt "A" 317))
        (.field (Numbers.arg 319) _ _ _)) (.use (useAt u.grouped 329)))))
      (.old (.done (.compare _ (.inl rfl) (.use (useAt "A" 336))
        (.field (Numbers.arg 338) _ _ _))))
  refine .step (seed u) ?_ tail
  cases eq : u.first with
  | none =>
    simp only [seed,eq,binding]
    exact .old trivial (.lit _ _)
  | some x =>
    simp only [seed,eq,binding]
    exact .copy (useAt x 303) (.inl (.init (diff u) arithmetic))

/-- The alias of arg is forced by subtraction in a later initializer.
The last copy is forced by addition below equality. -/
theorem invariant (s : Schema) (h : Header) :
    Flow.Body s h [] [project.stmt,(shadow u).stmt,special.stmt,(rhs u).stmt,finalCopy.stmt]
      test := by
  have now : Flow.Need "None" [(rhs u).stmt,finalCopy.stmt] test :=
    .init (rhs u) (.left _ (.inr (.inl rfl)) (.read (useAt "None" 438)))
  have endUse : Flow.Need "z" [] test :=
    .tail (.right _ (.inr (.inr (.inr rfl))) (.left _ (.inl rfl) (.read (useAt "z" 461))))
  exact .step project (.old trivial (.field (Numbers.arg 396) _ _ _))
    (.step (shadow u) (.copy (useAt u.again 414) (.inl (.via special (useAt "arg" 428) .bare now)))
      (.step special (.copy (useAt "arg" 428) (.inl now))
        (.step (rhs u) (.old trivial (.arith _ (.inr rfl) (.use (useAt "None" 438)) (.lit _ _)))
          (.step finalCopy (.copy (useAt "y" 452) (.inl endUse))
            (.old (.done (.compare _ (.inr ⟨rfl,.inr trivial⟩) (.use (useAt "None" 455))
              (.arith _ (.inl rfl) (.use (useAt "z" 461)) (.use (useAt "y" 463))))))))))

theorem forms (s : Schema) :
    ∀ f ∈ (graph u).files, ∀ h ∈ f.ast.items.flatMap headers, WithDemand s h := by
  intro f hf
  obtain rfl : f = file u := List.mem_singleton.mp hf
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some (impl u).ty,allow u),
    (some (impl u).ty,safe u)] : List Header), WithDemand s h
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have old := List.forall_mem_cons.mp (Copies.forms sample s _ (.head _))
  exact ⟨old.1.demand,(List.forall_mem_cons.mp old.2).1.demand,
    .inr ⟨_,_,_,rfl,constraint u s _⟩,.inr ⟨_,_,_,rfl,invariant u s _⟩,fun _ bad => bad.elim⟩

end Pipeline.Surface.Tr.Fragment.Witness.Sums
