import Pipeline.Surface.Tr.FragmentInnerWitness

/-! # Experimental F0019 / #248, repeated shadowing inside a comparison operand -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Series
open _root_.Surface Inventory LocalTail
open Links (count binding Link steps)
open Shadow (second shadow)
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

abbrev Args := List Link

def sample : Args := [.add "x" "x" 1]

def initial := binding 342 10 "x" (Shadow.wrapped 1 [] 348)

variable (u : Args)

def stop := 343 + (u.map Link.width).sum

def operand : SExpr :=
  let sp := Span.mk 341 (stop u+11)
  .mk (.block (.mk (initial.stmt :: steps 352 u) (useAt "x" (stop u+9)).name sp)) sp

def less : SExpr :=
  let p := stop u
  .mk (.binary .lt
    (.mk (.binary .add (operand u) (useAt "x" (p+12)).name) ⟨341,p+13⟩)
    (count (p+14))) ⟨341,p+23⟩

def constraint : Sequential.Form :=
  ⟨binding 297 8 "x" (.mk (.int 1) ⟨303,304⟩),[second.stmt],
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

def file : SourceFile := ⟨"series.spock", some "series", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl (impl u), .spec (spec u)]⟩⟩

def graph : Graph := ⟨"series.spock", ".", ["tiny"], [("tiny", none)], [file u]⟩

/-- Insert a variable list before a use of a still-visible name.
A later binding can shadow that name any number of times. -/
theorem prepend (links : Args) (p : Nat) (ns : List String) (q : Nat) (hit : "x" ∈ ns) :
    ∃ w n, Many.Layer Inner.syntaxRules (some (steps p links)) ns
      (useAt "x" q).name w ⟨[],[]⟩ n := by
  induction links generalizing ns p with
  | nil => exact ⟨_,_,.last hit (.base (.base (.use (useAt "x" q) trivial)))⟩
  | cons a as ih =>
    obtain ⟨_,_,rest⟩ := ih (p+a.width) ((a.atPos p).binder.text :: ns) (.tail _ hit)
    cases a with
    | diff x y z =>
      exact ⟨_,_,.step ((Link.diff x y z).atPos p) trivial
        (.base (.base (.more _ (.inr rfl) rfl
          (.pair _ (.inr rfl) rfl (.use (useAt y (p+6)) trivial)
            (.field (Numbers.arg (p+8)) _ _ _ trivial))
          (.use (useAt z (p+18)) trivial)))) rest⟩
    | add x y i =>
      exact ⟨_,_,.step ((Link.add x y i).atPos p) trivial
        (.base (.base (.pair _ (.inl rfl) rfl (.use (useAt y (p+6)) trivial) (.lit i _)))) rest⟩

theorem forms : ∀ f ∈ (graph u).files, ∀ h ∈ f.ast.items.flatMap headers, WithMany h := by
  intro f hf
  obtain rfl : f = file u := List.mem_singleton.mp hf
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some (impl u).ty,allow u),
    (some (impl u).ty,safe u)] : List Header), WithMany h
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have old := List.forall_mem_cons.mp (Sides.forms Sides.sample _ (.head _))
  refine ⟨.inl old.1,.inl (List.forall_mem_cons.mp old.2).1,
    .inr ⟨constraint u,rfl,⟨_,_,_,_,.base (.plain (.lit 1 _))⟩,?_⟩,
    .inr ⟨invariant u,rfl,⟨_,_,_,_,.base (.plain (.lit 2 _))⟩,?_⟩,fun _ bad => bad.elim⟩
  · let p := stop u
    obtain ⟨_,_,rest⟩ := prepend u 352 ["x","y","x"] (p+9) (.head _)
    exact ⟨_,.step second trivial
      (.base (.more _ (.inr rfl) rfl
        (.pair _ (.inr rfl) rfl (.base (.use (useAt "x" 311) trivial))
          (.block shadow _ _ trivial (List.Mem.head _)
            (.base (.pair _ (.inl rfl) rfl (.use (useAt "x" 322) trivial)
              (.field (Numbers.arg 324) _ _ _ trivial)))
            (.base (.use (useAt "arg" 334) trivial))))
        (.base (.use (useAt "x" 339) trivial))))
      (.done (.compare _ (.inl rfl)
        (.pair _ (.inl rfl) rfl
          (.block _ _ (.step initial trivial
            (.base (.base (.pair _ (.inr rfl) rfl (.use (useAt "y" 348) trivial) (.lit 1 _)))) rest))
          (.base (.base (.use (useAt "x" (p+12)) trivial))))
        (.base (.base (.field (Numbers.arg (p+14)) _ _ _ trivial)))))⟩
  · let p := stop u+57
    exact ⟨_,.done (.compare _ (.inr ⟨rfl,.inr (by trivial)⟩)
      (.base (.base (.use (useAt "z" (p+8)) trivial)))
      (.base (.base (.pair _ (.inl rfl) rfl (.field (Numbers.arg (p+11)) _ _ _ trivial)
        (.use (useAt "z" (p+21)) trivial)))))⟩

theorem valid : ∃ src, Valid (graph sample) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

private def multiple : SExpr → Bool
  | .mk (.block (.mk (_ :: _ :: _) _ _)) _ => true
  | _ => false

private def startsMany : SExpr → Bool
  | .mk (.binary _ lhs _) _ => multiple lhs
  | _ => false

private theorem single {ns rule e u flat n} (t : Inner.Number rule ns e u flat n) :
    startsMany e = false := by
  cases t with
  | base old =>
    cases old with
    | pair _ _ _ left _ | more _ _ _ left _ => cases left <;> rfl
    | _ => rfl
  | pair _ _ _ left _ | more _ _ _ left _ =>
    cases left with
    | base old => cases old <;> rfl
    | _ => rfl
  | block => rfl

private def innerLeft : SExpr → Bool
  | .mk (.binary _ lhs _) _ => startsMany lhs
  | _ => false

private theorem old {ns ss e w} (t : Inner.Tree ns ss e w) :
    innerLeft e = false := by
  induction t with
  | done test =>
    cases test with
    | compare _ _ left _ => exact single left
  | step _ _ _ _ ih => exact ih

theorem outside : ¬ WithInner (some (impl sample).ty,allow sample) := by
  rintro (prior | ⟨f,shape,_,_,tree⟩)
  · exact Links.excludes_direct rfl rfl prior
  have eq : less sample = f.test := congrArg (fun | .mk _ e _ => e) shape
  have nope := old tree
  rw [← eq] at nope
  contradiction

def tail : Writes :=
  ⟨[(⟨341,376⟩,.flag),(⟨367,376⟩,.number),(⟨367,370⟩,.state),
    (⟨341,366⟩,.number),(⟨365,366⟩,.number),(⟨341,364⟩,.number),
    (⟨362,363⟩,.number),(⟨358,361⟩,.number),(⟨360,361⟩,.number),(⟨358,359⟩,.number),
    (⟨348,351⟩,.number),(⟨350,351⟩,.number),(⟨348,349⟩,.number),
    (⟨311,340⟩,.number),(⟨339,340⟩,.number),(⟨313,338⟩,.number),(⟨334,337⟩,.number),
    (⟨322,333⟩,.number),(⟨324,333⟩,.number),(⟨324,327⟩,.state),
    (⟨322,323⟩,.number),(⟨311,312⟩,.number)],
   [(⟨367,370⟩,"arg"),(⟨365,366⟩,"x"),(⟨362,363⟩,"x"),(⟨358,359⟩,"x"),(⟨348,349⟩,"y"),
    (⟨339,340⟩,"x"),(⟨334,337⟩,"arg"),(⟨324,327⟩,"arg"),(⟨322,323⟩,"x"),(⟨311,312⟩,"x")]⟩

def first := tail.types ++ [(⟨303,304⟩,.number)]
def xs := tail.names

theorem comparison : Many.Tree ["x"] (constraint sample).rest (constraint sample).test tail :=
  .step second trivial
    (.base (.more _ (.inr rfl) rfl
      (.pair _ (.inr rfl) rfl (.base (.use (useAt "x" 311) trivial))
        (.block shadow _ _ trivial (List.Mem.head _)
          (.base (.pair _ (.inl rfl) rfl (.use (useAt "x" 322) trivial)
            (.field (Numbers.arg 324) _ _ _ trivial)))
          (.base (.use (useAt "arg" 334) trivial))))
      (.base (.use (useAt "x" 339) trivial))))
    (.done (.compare _ (.inl rfl)
      (.pair _ (.inl rfl) rfl
        (.block _ _ (.step initial trivial
          (.base (.base (.pair _ (.inr rfl) rfl (.use (useAt "y" 348) trivial) (.lit 1 _))))
          (.step ((Link.add "x" "x" 1).atPos 352) trivial
            (.base (.base (.pair _ (.inl rfl) rfl (.use (useAt "x" 358) trivial) (.lit 1 _))))
            (.last (e := (useAt "x" 362).name) (List.Mem.head _) (.base (.base (.use (useAt "x" 362) trivial)))))))
        (.base (.base (.use (useAt "x" 365) trivial))))
      (.base (.base (.field (Numbers.arg 367) _ _ _ trivial)))))

/-- Reads in the second initializer, tail and sibling all survive.
Neither shadowing binder nor the flattened subtraction adds a read. -/
theorem recordings :
    ∃ last id, Front.run (graph sample) "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let cx := NamedLt.bound (some (impl sample).ty,allow sample) last
      Mixed.Reads id cx first ∧ Mixed.Names cx xs ∧
      cx.tyAtRec cx.unit ⟨311,338⟩ = none ∧ cx.resAtRec cx.unit ⟨318,321⟩ = none ∧
      cx.resAtRec cx.unit ⟨346,347⟩ = none ∧ cx.resAtRec cx.unit ⟨356,357⟩ = none := by
  obtain ⟨src,v⟩ := valid
  have mem : (some (impl sample).ty,allow sample) ∈ (file sample).ast.items.flatMap headers :=
    .tail _ (.tail _ (.head _))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,gap⟩ :=
    many_reads (constraint sample) v (f := file sample) (.head _) (forms sample) mem rfl
      (.base (.plain (.lit 1 _))) comparison
  refine ⟨last,id,front,state,hit,names,miss _ ?_ ?_,gap _ ?_ ?_,gap _ ?_ ?_,gap _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [tail]

end Pipeline.Surface.Tr.Fragment.Witness.Series
