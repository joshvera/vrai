import Pipeline.Surface.Tr.FragmentDemandWitness

/-! # Experimental F0019 / #248, demand into and out of nonempty scopes -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Frames
open _root_.Surface Inventory LocalTail
open Links (count binding)
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

structure Args where
  first : Option String
  relay : String
  exit : String

def sample : Args := ⟨none,"k","A"⟩

variable (u : Args)

def seed := binding 388 8 "A" (match u.first with
  | none => .mk (.int 7) ⟨394,395⟩
  | some x => (useAt x 394).name)

def shadow := binding 403 13 "A"
  (.mk (.block (.mk [] (useAt "A" 411).name ⟨409,415⟩)) ⟨409,415⟩)

def add := binding 423 10 "k"
  (.mk (.binary .add (useAt "A" 429).name (.mk (.int 1) ⟨431,432⟩)) ⟨429,432⟩)

def relay : Sequential.Binding :=
  ⟨ident "arg" 437,⟨437,440⟩,⟨437,440⟩,(useAt u.relay 441).name,⟨433,445⟩⟩

def inner := binding 416 35 "z" (.mk (.block (.mk [add.stmt,(relay u).stmt]
  (useAt "arg" 445).name ⟨422,450⟩)) ⟨422,450⟩)

def alias : Sequential.Binding :=
  ⟨ident "arg" 455,⟨455,458⟩,⟨455,458⟩,(useAt "z" 459).name,⟨451,461⟩⟩

def result := binding 396 72 "y" (.mk (.block (.mk [shadow.stmt,(inner u).stmt,alias.stmt]
  (useAt "arg" 462).name ⟨402,467⟩)) ⟨402,467⟩)

def test : SExpr := .mk (.binary .lt
  (.mk (.binary .add (useAt "y" 469).name (useAt u.exit 471).name) ⟨469,471+u.exit.utf8ByteSize⟩)
  (count 476)) ⟨469,485⟩

def safe := { Sums.safe Copies.sample with
  body := .mk [(seed u).stmt,(result u).stmt] (test u) ⟨386,487⟩, span := ⟨358,487⟩ }

def impl := { Scopes.impl with items := [Sums.allow Copies.sample,safe u], span := ⟨255,489⟩ }

def spec : SpecItem := ⟨ident "pathfinder" 505, [
  .set (ident "next" 518) (ref "__law_advance" 525) ⟨518,539⟩,
  .set (ident "init" 540) (ref "__law_reset" 547) ⟨540,562⟩], ⟨500,564⟩⟩

def file : SourceFile := ⟨"frames.spock",some "frames",⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100,ty "Int" 107,⟨100,110⟩⟩],[],⟨87,112⟩⟩,
  .fn Mono.reset,.fn Mono.advance,.impl (impl u),.spec spec,
  .type ⟨ident "E" 570, [], .variant [⟨ident "A" 576,.none,⟨576,577⟩⟩,
    ⟨ident "B" 580,.none,⟨580,581⟩⟩],⟨565,581⟩⟩]⟩⟩

def graph : Graph := ⟨"frames.spock",".",["tiny"],[("tiny",none)],[file u]⟩

theorem valid : ∃ src, Valid (graph sample) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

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

private def first : List SStmt → Bool
  | .let_ _ _ e _ :: _ => nestedGroup e
  | _ => false

private def second : _root_.Surface.Block → Bool
  | .mk (_ :: ss) _ _ => first ss
  | _ => false

private theorem old_value {ns e} (v : Many.Value none ns e) : nestedGroup e = false := by
  cases v with
  | block _ _ inner =>
    cases inner with
    | step b _ init =>
      unfold Sequential.Binding.stmt
      generalize b.value = a at *
      cases init <;> rfl
  | _ => rfl

private theorem old_tree {f : Sequential.Form} {w}
    (tree : Many.Tree [f.first.binder.text] f.rest f.test w) : second f.body = false := by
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
      | block => simp [second,first,nestedGroup,Sequential.Binding.stmt]
      | _ => rfl
    | block _ _ steps =>
      cases steps with
      | step b _ init =>
        unfold Sequential.Binding.stmt
        generalize b.value = q at *
        cases init with
        | base old => cases old with
          | base number => cases number <;> rfl
          | _ => rfl
        | _ => rfl
    | _ => rfl

private theorem old_body {ss e p} (body : Many.Body [] ss e) :
    second (.mk ss e p) = false := by
  cases body with
  | step b _ _ tail =>
    cases tail with
    | step _ _ init => exact old_value init
    | copyLt a src _ _ eq =>
      unfold Sequential.Binding.stmt
      rw [eq]; rfl
    | compare => rfl
  | _ => rfl

private theorem old_copy {s h ns ss e} (body : Copy.Body s h ns ss e) :
    first ss = false := by
  cases body with
  | done => rfl
  | step _ _ init => exact old_value init
  | copy b _ read =>
    unfold Sequential.Binding.stmt
    generalize b.value = v at *
    cases read <;> rfl

private theorem old_demand {s h ss e p} (body : Flow.Body s h [] ss e) :
    second (.mk ss e p) = false := by
  cases body with
  | old prior =>
    cases prior with
    | done => rfl
    | step _ _ _ tail | copy _ _ _ _ tail => exact old_copy tail
  | step _ _ tail =>
    cases tail with
    | old prior => exact old_copy prior
    | step b init =>
      unfold Sequential.Binding.stmt
      generalize b.value = v at *
      cases init with
      | old _ value => exact old_value value
      | _ => rfl

theorem outside (s : Schema) : ¬ WithDemand s (some (impl u).ty,safe u) := by
  rintro (((old | ⟨f,shape,_,_,tree⟩) | ⟨_,_,_,shape,body⟩) | ⟨_,_,_,shape,body⟩)
  · exact Links.excludes_direct rfl rfl old
  · have bad : true = false := (congrArg second shape).trans (old_tree tree)
    contradiction
  · have bad : true = false := (congrArg second shape).trans (old_body body)
    contradiction
  · have bad : true = false := (congrArg second shape).trans (old_demand body)
    contradiction

def alternate := {sample with relay := "A"}

theorem alternate_valid : ∃ src, Valid (graph alternate) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

/-- The same local can be returned through both blocks. The inner
binding of k is skipped without disturbing the older A. -/
theorem returned : Stack.PathTo "A" none (result alternate).value false :=
  .block _ _ (.via shadow (.use (.group _ _ (.read (useAt "A" 411))))
    (.via (inner alternate)
      (.block _ _ (.skip add (by change "A" ≠ "k"; decide)
        (.via (relay alternate) (.use (.read (useAt "A" 441)))
          (.tail (.use (.read (useAt "arg" 445)))))))
      (.via alias (.use (.read (useAt "z" 459))) (.tail (.use (.read (useAt "arg" 462)))))))

/-- Both uses of arg within the blocks see integer aliases. Neither
can impose an integer demand on the outer state parameter. -/
theorem protected_parameter (f : Bool) : ¬ Stack.PathTo "arg" none (result sample).value f := by
  let layout : Schema := ⟨"Box",[("E",["A","B"])],[("count",.int)]⟩
  have ok : (expr layout true 16 [("A",.int),("arg",.state)] false none (result sample).value).map
      (·.ty) = some .int := by decide +kernel
  obtain ⟨_,run,ty⟩ := Option.map_eq_some_iff.mp ok
  intro path
  have bad : SortTy.state = .int := path.integer layout true (by rfl) run (.inr ty)
  contradiction

/-- The addition in z forces the grouped copy in the enclosing frame. -/
theorem inward : Stack.PathTo "A" (some [(inner u).stmt,alias.stmt])
    (useAt "arg" 462).name true :=
  .init (inner u) (.block _ _ (.init add
    (.use (.left _ (.inl rfl) (.read (useAt "A" 429))))))

/-- The use of y after both frames pop demands each returned alias.
No membership evidence for the relay is supplied. -/
theorem nested (s : Schema) (h : Header) :
    Stack.Form s h none ["A"] (Stack.Need False "y" [] (test u)) (result u).value := by
  have useY : Stack.Need False "y" [] (test u) :=
    ⟨true,.tail (.use (.left _ (.inr (.inr (.inl rfl)))
      (.left _ (.inl rfl) (.read (useAt "y" 469))))),.inl rfl⟩
  have outer : Stack.Need (Stack.Need False "y" [] (test u)) "arg" [] (useAt "arg" 462).name :=
    ⟨false,.tail (.use (.read (useAt "arg" 462))),.inr useY⟩
  have middle : Stack.Need (Stack.Need False "y" [] (test u)) "z" [alias.stmt]
      (useAt "arg" 462).name :=
    ⟨false,.via alias (.use (.read (useAt "z" 459)))
      (.tail (.use (.read (useAt "arg" 462)))),.inr useY⟩
  exact .block _ _ (.step shadow
    (.leaf (.group _ _ (.copy (useAt "A" 411) (.inl ⟨true,inward u,.inl rfl⟩))))
    (.step (inner u)
      (.block _ _ (.step add
        (.leaf (.old trivial (.arith _ (.inl rfl) (.use (useAt "A" 429)) (.lit _ _))))
        (.step (relay u) (.leaf (.copy (useAt u.relay 441)
          (.inl ⟨false,.tail (.use (.read (useAt "arg" 445))),.inr middle⟩)))
          (.last (.leaf (.copy (useAt "arg" 445) (.inl middle)))))))
      (.step alias (.leaf (.copy (useAt "z" 459) (.inl outer)))
        (.last (.leaf (.copy (useAt "arg" 462) (.inl useY)))))))

theorem invariant (s : Schema) (h : Header) :
    Stack.Body s h [] [(seed u).stmt,(result u).stmt] (test u) := by
  refine .step (seed u) ?_ (.step (result u) (nested u s h)
    (.old (.old (.done (.compare _ (.inl rfl)
      (.arith _ (.inl rfl) (.use (useAt "y" 469)) (.use (useAt u.exit 471)))
      (.field (Numbers.arg 476) _ _ _))))))
  cases eq : u.first with
  | none =>
    simp only [seed,eq,binding]
    exact .leaf (.old trivial (.lit _ _))
  | some x =>
    simp only [seed,eq,binding]
    exact .leaf (.copy (useAt x 394) (.inl ⟨true,
      .init (result u) (.block _ _ (.via shadow
        (.use (.group _ _ (.read (useAt "A" 411)))) (inward u))),.inl rfl⟩))

theorem forms (s : Schema) :
    ∀ f ∈ (graph u).files, ∀ h ∈ f.ast.items.flatMap headers, WithStack s h := by
  intro f hf
  obtain rfl : f = file u := List.mem_singleton.mp hf
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some (impl u).ty,Sums.allow Copies.sample),
    (some (impl u).ty,safe u)] : List Header), WithStack s h
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have old := List.forall_mem_cons.mp (Sums.forms Copies.sample s _ (.head _))
  have rest := List.forall_mem_cons.mp old.2
  exact ⟨old.1.stack,rest.1.stack,(List.forall_mem_cons.mp rest.2).1.stack,
    .inr ⟨_,_,_,rfl,invariant u s _⟩,fun _ bad => bad.elim⟩

end Pipeline.Surface.Tr.Fragment.Witness.Frames
