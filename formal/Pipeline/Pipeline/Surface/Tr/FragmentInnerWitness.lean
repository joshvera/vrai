import Pipeline.Surface.Tr.FragmentScopeWitness

/-! # Experimental F0019 / #248, restoring a shadowed parameter and local -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Shadow
open _root_.Surface Inventory LocalTail
open Links (count binding)
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

/-- The binder list runs from the outermost operand to its innermost
initializer. Names need not be distinct or fresh for the surrounding lets. -/
structure Args where
  names : List String
  start : Int
  delta : Int

def sample : Args := ⟨["x"],1,1⟩

def wrapped (v : Int) : List String → Nat → SExpr
  | [],p => .mk (.binary .sub (useAt "y" p).name (.mk (.int v) ⟨p+2,p+3⟩)) ⟨p,p+3⟩
  | x :: xs,p =>
    let n := 10 * xs.length
    let b := binding (p+1) (10+n) x (wrapped v xs (p+7))
    let sp := Span.mk p (p+13+n)
    .mk (.block (.mk [b.stmt] (useAt x (p+11+n)).name sp)) sp

def shadow : Sequential.Binding :=
  ⟨ident "arg" 318,⟨318,321⟩,⟨318,321⟩,
    .mk (.binary .add (useAt "x" 322).name (count 324)) ⟨322,333⟩,⟨314,334⟩⟩

def operand : SExpr :=
  .mk (.block (.mk [shadow.stmt] (useAt "arg" 334).name ⟨313,338⟩)) ⟨313,338⟩

def second : Sequential.Binding :=
  binding 305 36 "y" (.mk (.binary .sub
    (.mk (.binary .sub (useAt "x" 311).name operand) ⟨311,338⟩)
    (useAt "x" 339).name) ⟨311,340⟩)

variable (u : Args)

def stop := 333 + 10 * u.names.length

def less : SExpr :=
  let p := stop u
  .mk (.binary .lt
    (.mk (.binary .add (wrapped u.delta u.names 341) (useAt "x" (p+12)).name) ⟨341,p+13⟩)
    (count (p+14))) ⟨341,p+23⟩

def constraint : Sequential.Form :=
  ⟨binding 297 8 "x" (.mk (.int u.start) ⟨303,304⟩),[second.stmt],
    less u,⟨295,stop u+27⟩⟩

def invariant : Sequential.Form :=
  let p := stop u+57
  ⟨binding p 8 "z" (.mk (.int 2) ⟨p+6,p+7⟩),[],Links.same Links.sample p,⟨stop u+55,p+32⟩⟩

def allow := { Scopes.allow with body := (constraint u).body, span := ⟨266,stop u+27⟩ }

def safe : _root_.Surface.FnItem :=
  let p := stop u
  ⟨false,.fn,ident "plain" (p+31),none,
    [⟨ident "arg" (p+37),ty "Box" (p+42),⟨p+37,p+45⟩⟩],ty "Bool" (p+50),
    (invariant u).body,⟨p+28,p+89⟩,[]⟩

def impl := { Scopes.impl with items := [allow u,safe u], span := ⟨255,stop u+91⟩ }

def spec : SpecItem :=
  let p := stop u
  ⟨ident "pathfinder" (p+97), [
    .set (ident "next" (p+110)) (ref "__law_advance" (p+117)) ⟨p+110,p+131⟩,
    .set (ident "init" (p+132)) (ref "__law_reset" (p+139)) ⟨p+132,p+151⟩], ⟨p+92,p+153⟩⟩

def file : SourceFile := ⟨"inner.spock", some "inner", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl (impl u), .spec (spec u)]⟩⟩

def graph : Graph := ⟨"inner.spock", ".", ["tiny"], [("tiny", none)], [file u]⟩

theorem wraps (xs : List String) (p : Nat) (ns : List String) (v : Int) :
    Scope.Anchor ns (wrapped v xs p) ∧
    ∃ w flat n, Inner.Number Inner.syntaxRules ns (wrapped v xs p) w flat n := by
  induction xs generalizing p with
  | nil =>
    exact ⟨trivial,_,_,_,.base (.pair _ (.inr rfl) rfl (.use (useAt "y" p) trivial) (.lit v _))⟩
  | cons x xs ih =>
    obtain ⟨a,_,_,_,init⟩ := ih (p+7)
    let b := binding (p+1) (10+10*xs.length) x (wrapped v xs (p+7))
    exact ⟨trivial,_,_,_,.block b _ _ a (List.Mem.head _)
      init (.base (.use (useAt x (p+11+10*xs.length)) trivial))⟩

theorem forms : ∀ f ∈ (graph u).files, ∀ h ∈ f.ast.items.flatMap headers, WithInner h := by
  intro f hf
  obtain rfl : f = file u := List.mem_singleton.mp hf
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some (impl u).ty,allow u),
    (some (impl u).ty,safe u)] : List Header), WithInner h
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have old := List.forall_mem_cons.mp (Sides.forms Sides.sample _ (.head _))
  refine ⟨.inl old.1,.inl (List.forall_mem_cons.mp old.2).1,
    .inr ⟨constraint u,rfl,⟨_,_,_,_,.base (.plain (.lit u.start _))⟩,?_⟩,
    .inr ⟨invariant u,rfl,⟨_,_,_,_,.base (.plain (.lit 2 _))⟩,?_⟩,fun _ bad => bad.elim⟩
  · let p := stop u
    obtain ⟨_,_,_,_,init⟩ := wraps u.names 341 ["y","x"] u.delta
    exact ⟨_,.step second trivial
      (.more _ (.inr rfl) rfl
        (.pair _ (.inr rfl) rfl (.base (.use (useAt "x" 311) trivial))
          (.block shadow _ _ trivial (List.Mem.head _)
            (.base (.pair _ (.inl rfl) rfl (.use (useAt "x" 322) trivial)
              (.field (Numbers.arg 324) _ _ _ trivial)))
            (.base (.use (useAt "arg" 334) trivial))))
        (.base (.use (useAt "x" 339) trivial)))
      (.done (.compare _ (.inl rfl)
        (.pair _ (.inl rfl) (by cases u with | mk xs _ _ => cases xs <;> rfl)
          init (.base (.use (useAt "x" (p+12)) trivial)))
        (.base (.field (Numbers.arg (p+14)) _ _ _ trivial))))⟩
  · let p := stop u+57
    exact ⟨_,.done (.compare _ (.inr ⟨rfl,.inr (by trivial)⟩)
      (.base (.use (useAt "z" (p+8)) trivial))
      (.base (.pair _ (.inl rfl) rfl (.field (Numbers.arg (p+11)) _ _ _ trivial)
        (.use (useAt "z" (p+21)) trivial))))⟩

theorem valid : ∃ src, Valid (graph sample) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

private def startsBlock : SExpr → Bool
  | .mk (.binary _ (.mk (.block _) _) _) _ => true
  | _ => false

private theorem plain {rule e u flat n} (t : Scope.Number rule e u flat n) :
    startsBlock e = false := by
  cases t with
  | pair _ _ _ left _ | more _ _ _ left _ => cases left <;> rfl
  | _ => rfl

private def innerLeft : SExpr → Bool
  | .mk (.binary _ lhs _) _ => startsBlock lhs
  | _ => false

private theorem old {ns ss e w} (t : Scope.Tree ns ss e w) :
    innerLeft e = false := by
  induction t with
  | done test =>
    cases test with
    | compare _ _ left _ => exact plain left
  | step _ _ _ _ ih => exact ih

theorem outside : ¬ WithScope (some (impl sample).ty,allow sample) := by
  rintro (prior | ⟨f,shape,_,_,tree⟩)
  · exact Links.excludes_direct rfl rfl prior
  have eq : less sample = f.test := congrArg (fun | .mk _ e _ => e) shape
  have nope := old tree
  rw [← eq] at nope
  contradiction

def tail : Writes :=
  ⟨[(⟨341,366⟩,.flag),(⟨357,366⟩,.number),(⟨357,360⟩,.state),
    (⟨341,356⟩,.number),(⟨355,356⟩,.number),(⟨341,354⟩,.number),
    (⟨352,353⟩,.number),(⟨348,351⟩,.number),(⟨350,351⟩,.number),(⟨348,349⟩,.number),
    (⟨311,340⟩,.number),(⟨339,340⟩,.number),(⟨313,338⟩,.number),(⟨334,337⟩,.number),
    (⟨322,333⟩,.number),(⟨324,333⟩,.number),(⟨324,327⟩,.state),
    (⟨322,323⟩,.number),(⟨311,312⟩,.number)],
   [(⟨357,360⟩,"arg"),(⟨355,356⟩,"x"),(⟨352,353⟩,"x"),(⟨348,349⟩,"y"),
    (⟨339,340⟩,"x"),(⟨334,337⟩,"arg"),(⟨324,327⟩,"arg"),(⟨322,323⟩,"x"),(⟨311,312⟩,"x")]⟩

def first := tail.types ++ [(⟨303,304⟩,.number)]
def xs := tail.names

theorem comparison : Inner.Tree ["x"] (constraint sample).rest (constraint sample).test tail :=
  .step second trivial
    (.more _ (.inr rfl) rfl
      (.pair _ (.inr rfl) rfl (.base (.use (useAt "x" 311) trivial))
        (.block shadow _ _ trivial (List.Mem.head _)
          (.base (.pair _ (.inl rfl) rfl (.use (useAt "x" 322) trivial)
            (.field (Numbers.arg 324) _ _ _ trivial)))
          (.base (.use (useAt "arg" 334) trivial))))
      (.base (.use (useAt "x" 339) trivial)))
    (.done (.compare _ (.inl rfl)
      (.pair _ (.inl rfl) rfl
        (.block (e := (useAt "x" 352).name) (binding 342 10 "x" (wrapped 1 [] 348)) _ _ trivial (List.Mem.head _)
          (.base (.pair _ (.inr rfl) rfl (.use (useAt "y" 348) trivial) (.lit 1 _)))
          (.base (.use (useAt "x" 352) trivial)))
        (.base (.use (useAt "x" 355) trivial)))
      (.base (.field (Numbers.arg 357) _ _ _ trivial))))

/-- The complete trace includes the shadowing local and both reads
of the parameter. Neither binding site creates a use, and the inner
subtraction on the flattened left spine has no type entry. -/
theorem recordings :
    ∃ last id, Front.run (graph sample) "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let cx := NamedLt.bound (some (impl sample).ty,allow sample) last
      Mixed.Reads id cx first ∧ Mixed.Names cx xs ∧
      cx.tyAtRec cx.unit ⟨311,338⟩ = none ∧ cx.resAtRec cx.unit ⟨318,321⟩ = none ∧
      cx.resAtRec cx.unit ⟨346,347⟩ = none := by
  obtain ⟨src,v⟩ := valid
  have mem : (some (impl sample).ty,allow sample) ∈ (file sample).ast.items.flatMap headers :=
    .tail _ (.tail _ (.head _))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,gap⟩ :=
    inner_reads (constraint sample) v (f := file sample) (.head _) (forms sample) mem rfl
      (.base (.plain (.lit 1 _))) comparison
  refine ⟨last,id,front,state,hit,names,miss _ ?_ ?_,gap _ ?_ ?_,gap _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [tail]

end Pipeline.Surface.Tr.Fragment.Witness.Shadow
