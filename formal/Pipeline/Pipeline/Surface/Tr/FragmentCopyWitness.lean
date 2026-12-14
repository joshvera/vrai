import Pipeline.Surface.Tr.FragmentEntryWitness

/-! # Experimental F0019 / #248, copies across collisions and repeated shadowing -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Copies
open _root_.Surface Inventory LocalTail
open Links (count binding)
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

structure Args where
  first : Option String
  grouped : String
  initial : Int
  again : String
  limit : Int

def sample : Args := ⟨none,"A",7,"arg",2⟩

variable (u : Args)

def seed := binding 297 12 "A" (match u.first with
  | none => .mk (.int u.initial) ⟨303,304⟩
  | some x => (useAt x 303).name)

def source := if u.first.isSome then "A" else u.grouped

def grouped := binding 309 16 "A"
  (.mk (.block (.mk [] (.mk (.block (.mk [] (useAt (source u) 319).name ⟨317,323⟩))
    ⟨317,323⟩) ⟨315,324⟩)) ⟨315,324⟩)

def comparison : SExpr := .mk (.binary .lt (useAt "A" 326).name (count 328)) ⟨326,337⟩

def allow := { Scopes.allow with
  body := .mk [(seed u).stmt,(grouped u).stmt] comparison ⟨295,339⟩, span := ⟨266,339⟩ }

def project : Sequential.Binding :=
  ⟨ident "arg" 392,⟨392,395⟩,⟨392,395⟩,count 396,⟨388,406⟩⟩
def shadow : Sequential.Binding :=
  ⟨ident "arg" 410,⟨410,413⟩,⟨410,413⟩,(useAt u.again 414).name,⟨406,419⟩⟩
def special : Sequential.Binding :=
  ⟨ident "None" 423,⟨423,427⟩,⟨423,427⟩,(useAt "arg" 428).name,⟨419,432⟩⟩
def other := binding 432 8 "y" (.mk (.int u.limit) ⟨438,439⟩)
def finalCopy := binding 440 11 "z" (useAt "None" 446).name
def test : SExpr := .mk (.binary .lt (useAt "y" 452).name (useAt "z" 454).name) ⟨452,455⟩

def safe := { Entry.safe Entry.sample with
  body := .mk [project.stmt,(shadow u).stmt,special.stmt,(other u).stmt,finalCopy.stmt]
    test ⟨386,457⟩, span := ⟨358,457⟩ }

def impl := { Scopes.impl with items := [allow u,safe u], span := ⟨255,459⟩ }

def spec : SpecItem := ⟨ident "pathfinder" 465, [
  .set (ident "next" 478) (ref "__law_advance" 485) ⟨478,499⟩,
  .set (ident "init" 500) (ref "__law_reset" 507) ⟨500,522⟩], ⟨460,524⟩⟩

def file : SourceFile := ⟨"copies.spock",some "copies",⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100,ty "Int" 107,⟨100,110⟩⟩],[],⟨87,112⟩⟩,
  .fn Mono.reset,.fn Mono.advance,.impl (impl u),.spec spec,
  .type ⟨ident "E" 530, [], .variant [⟨ident "A" 536,.none,⟨536,537⟩⟩,
    ⟨ident "B" 540,.none,⟨540,541⟩⟩],⟨525,541⟩⟩]⟩⟩

def graph : Graph := ⟨"copies.spock",".",["tiny"],[("tiny",none)],[file u]⟩

theorem valid : ∃ src, Valid (graph sample) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

private def secondGroup : _root_.Surface.Block → Bool
  | .mk (_ :: .let_ _ _ (.mk (.block (.mk [] _ _)) _) _ :: _) _ _ => true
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

theorem outside : ¬ WithEntry (some (impl u).ty,allow u) := by
  rintro ((old | ⟨f,shape,_,_,tree⟩) | ⟨_,_,_,shape,body⟩)
  · exact Links.excludes_direct rfl rfl old
  · have bad : true = false := (congrArg secondGroup shape).trans (old_tree tree)
    contradiction
  · have bad : true = false := (congrArg secondGroup shape).trans (old_body body)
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

/-- The negative neighbors also have these shapes. In particular,
the first read has no supplied membership or resolution evidence. -/
theorem constraint (s : Schema) (h : Header) :
    Copy.Body s h [] [(seed u).stmt,(grouped u).stmt] comparison := by
  have terminal : Copy.Demand "A" [] comparison := .left (useAt "A" 326) _
  have read : Copy.Read (useAt (source u) 319) (grouped u).value := .group _ _ (.group _ _ .bare)
  have tail : Copy.Body s h ["A"] [(grouped u).stmt] comparison :=
    .copy (grouped u) _ read (.inl terminal)
      (.done (.compare _ (.inl rfl) (.use (useAt "A" 326)) (.field (Numbers.arg 328) _ _ _)))
  cases eq : u.first with
  | none =>
    apply Copy.Body.step (seed u) _ _ tail
    · simp only [seed,eq,binding,Scope.Anchor]
    · simp only [seed,eq,binding]
      exact .lit _ _
  | some x =>
    refine .copy (seed u) (useAt x 303) ?_ (.inl ?_) tail
    · simp only [seed,eq,binding]
      exact .bare
    · have needs := Copy.Demand.via (grouped u) _ read terminal
      have name : (useAt (source u) 319).use.text = "A" := by simp [useAt,source,eq,ident]
      rw [name] at needs
      exact needs

/-- arg is a parameter at the projection, then an integer in both
initializers. The demand crosses y but follows both arg bindings and
the local None, ending on the right of the comparison. -/
theorem invariant (s : Schema) (h : Header) :
    Copy.Body s h [] [project.stmt,(shadow u).stmt,special.stmt,(other u).stmt,finalCopy.stmt]
      test := by
  have endUse : Copy.Demand "z" [] test := .right (useAt "z" 454) _
  have next : Copy.Demand "None" [(other u).stmt,finalCopy.stmt] test :=
    .skip (other u) (by change "None" ≠ "y"; decide) (.via finalCopy (useAt "None" 446) .bare endUse)
  exact .step project trivial (.field (Numbers.arg 396) _ _ _)
    (.copy (shadow u) (useAt u.again 414) .bare
      (.inl (.via special (useAt "arg" 428) .bare next))
      (.copy special (useAt "arg" 428) .bare (.inl next)
        (.step (other u) trivial (.lit _ _)
          (.copy finalCopy (useAt "None" 446) .bare (.inl endUse)
            (.done (.compare _ (.inl rfl) (.use (useAt "y" 452)) (.use (useAt "z" 454))))))))

theorem forms (s : Schema) :
    ∀ f ∈ (graph u).files, ∀ h ∈ f.ast.items.flatMap headers, WithCopy s h := by
  intro f hf
  obtain rfl : f = file u := List.mem_singleton.mp hf
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some (impl u).ty,allow u),
    (some (impl u).ty,safe u)] : List Header), WithCopy s h
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have old := List.forall_mem_cons.mp (Entry.forms Entry.sample _ (.head _))
  exact ⟨.inl old.1,.inl (List.forall_mem_cons.mp old.2).1,
    .inr ⟨_,_,_,rfl,constraint u s _⟩,.inr ⟨_,_,_,rfl,invariant u s _⟩,fun _ bad => bad.elim⟩

/-- An intervening shadow breaks the chain even when the terminal
use has the right spelling. -/
theorem shadow_breaks : ¬ Copy.Demand "A" [(seed sample).stmt] comparison := by
  intro needs
  generalize eq : (seed sample).stmt = stmt at needs
  generalize spell : ("A" : String) = x at needs
  cases needs with
  | via b r read =>
    have eqv : (seed sample).value = b.value := by
      simp [Sequential.Binding.stmt] at eq
      exact eq.2.1
    rw [← eqv] at read
    cases read
  | skip b other =>
    have name : (seed sample).binder = b.binder := by
      simp [Sequential.Binding.stmt] at eq
      exact eq.1.1.1
    exact other (spell.symm.trans (congrArg Ident.text name))

/-- The same path resolves to a constructor before the binding, to
the nearest integer after it, and to the formal for a different name.
A missing name can still be used in a dead copy after it is bound. -/
theorem collisions :
    let s : Schema := ⟨"Box",[("E",["A","B"])],[("count",.int)]⟩
    let h : Header := (some (impl sample).ty,allow sample)
    let resolve := fun ns x => resolveValue s (Sequential.locals h ns) ⟨[ident x 0],⟨0,1⟩⟩ none
    resolve [] "A" = some (.tag "E") ∧ resolve ["A"] "A" = some .int ∧
      resolve [] "arg" = some .state ∧ resolve ["arg"] "arg" = some .int ∧
      resolve [] "q" = none ∧ resolve ["q"] "q" = some .int ∧
      Copy.NoFallback s h (useAt "q" 0) ∧ ¬ Copy.NoFallback s h (useAt "arg" 0) ∧
      ¬ Copy.NoFallback s h (useAt "A" 0) := by
  unfold Copy.NoFallback
  decide +kernel

def start := binding 297 12 "x" (.mk (.int 7) ⟨303,304⟩)
def dead (name : String) := binding 309 16 "y" (useAt name 315).name
def finish (last : String) : SExpr :=
  .mk (.binary .lt (useAt last 326).name (count 332)) ⟨326,341⟩

/-- A dead copy has no demand path. Excluding nonlocal
fallback suffices even when its source name is left arbitrary. -/
theorem unused (s : Schema) (h : Header) (name : String)
    (absent : Copy.NoFallback s h (useAt name 315)) :
    Copy.Body s h [] [start.stmt,(dead name).stmt] (finish "x") :=
  .step start trivial (.lit _ _)
    (.copy (dead name) (useAt name 315) .bare (.inr (.inl absent))
      (.done (.compare _ (.inl rfl) (.use (useAt "x" 326)) (.field (Numbers.arg 332) _ _ _))))

def variant (first second : Sequential.Binding) (last : String) : Graph :=
  let a := {allow sample with
    body := .mk [first.stmt,second.stmt] (finish last) ⟨295,343⟩,
    span := ⟨266,343⟩}
  let i := {impl sample with items := [a,safe sample]}
  let f := file sample
  {graph sample with files := [{f with ast := ⟨f.ast.items.map fun
    | .impl _ => .impl i
    | item => item⟩}]}

/-- Rebinding to an integer severs the demand on a nonnumeric first
initializer. Conversely the terminal read must itself be numeric. -/
theorem terminal :
    let rebind := binding 309 16 "A" (.mk (.int 3) ⟨315,316⟩)
    let initial := fun x => seed {sample with first := some x}
    let finish := variant (seed sample) (grouped sample)
    (bounded (variant (initial "A") rebind "A") "tiny").isSome = true ∧
    (bounded (variant (initial "arg") rebind "A") "tiny").isSome = true ∧
    (bounded (variant start (dead "x") "x") "tiny").isSome = true ∧
    (bounded (finish "A") "tiny").isSome = true ∧
    bounded (finish "B") "tiny" = none ∧ bounded (finish "arg") "tiny" = none ∧
    bounded (finish "q") "tiny" = none := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Pipeline.Surface.Tr.Fragment.Witness.Copies
