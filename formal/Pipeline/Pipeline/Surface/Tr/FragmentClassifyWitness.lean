import Pipeline.Surface.Tr.FragmentClassifyInputs
import Pipeline.Surface.Tr.FragmentVariantNested

/-! # Experimental F0019 / #248, same spelling at two different sorts -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Lexical
open _root_.Surface Variant
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)
open Tags.Nested (localCopy)

inductive Sample where
  | boundB | bareB | nestedE

def bindB : Sequential.Binding :=
  ⟨ident "B" 300,⟨300,301⟩,⟨300,301⟩,.mk (.int 0) ⟨304,305⟩,⟨296,306⟩⟩

def outer : Sample → List SStmt
  | .bareB => []
  | _ => [bindB.stmt]

def left : Sample → SExpr
  | .nestedE => .mk (.path ⟨[ident "E" 307,ident "B" 310],⟨307,311⟩⟩) ⟨307,311⟩
  | _ => (useAt "B" 307).name

def right : Sample → SExpr
  | .nestedE =>
    let last := Expr.mk (.block (.mk [(localCopy "z" 327 "k" 335).stmt]
      (useAt "None" 338).name ⟨326,343⟩)) ⟨326,343⟩
    .mk (.block (.mk [(localCopy "k" 315 "B" 323).stmt] last ⟨314,344⟩)) ⟨314,344⟩
  | _ => (useAt "B" 312).name

def test (u : Sample) : SExpr := .mk (.binary .eq (left u) (right u)) ⟨307,344⟩
def guardFn (u : Sample) :=
  {Sums.allow Copies.sample with body := .mk (outer u) (test u) ⟨295,349⟩}
def first (u : Sample) : Header := ((Tags.Nested.header true).1,guardFn u)
def later := Tags.Nested.header true
def withGuard (fn : _root_.Surface.FnItem) : SourceFile :=
  let f := Tags.Nested.file true
  let impl := {Trial.impl (Tags.Nested.body true) with items := [fn,later.2]}
  {f with ast := ⟨f.ast.items.take 4 ++ [.impl impl] ++ f.ast.items.drop 5⟩}
def file (u : Sample) := withGuard (guardFn u)
def graph (u : Sample) := {Tags.Nested.graph true with files := [file u]}

def expected : Sample → Variant.Site
  | .boundB => none
  | u => some ("E",left u,right u)

theorem valid (u : Sample) : ∃ src, Valid (graph u) "tiny" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases u <;> decide +kernel

theorem coverage (u : Sample) : Classify.Coverage (graph u) := by
  intro f mem
  change f ∈ [file u] at mem
  obtain rfl := List.mem_singleton.mp mem
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),first u,later] : List Header), _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  refine ⟨.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩,
    .inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩,
    .inr ⟨rfl,?_⟩,.inr ⟨rfl,rfl⟩,fun _ bad => bad.elim⟩
  cases u <;> rfl

/-- A fixed empty environment would classify the two B occurrences
as constructors even when the lexical binding is present. -/
theorem falsifier :
    left .boundB = left .bareB ∧ right .boundB = right .bareB ∧
    (bounded (graph .boundB) "tiny").map (fun src =>
      let inspect := fun ns => anchor src.layout (first .boundB) ns 15 (left .boundB) (right .boundB)
      (inspect [],inspect (Classify.extend [] (outer .boundB)),
        (Classify.site src.layout (first .boundB)).isSome)) =
      some (some (.tag "E"),some .int,false) := by
  exact ⟨rfl,rfl,by decide +kernel⟩

def expectedSort : Sample → SortTy
  | .boundB => .int
  | _ => .tag "E"

theorem selected (u : Sample) {src : Source} (v : Valid (graph u) "tiny" src) :
    Classify.site src.layout (first u) = expected u ∧
    Classify.site src.layout later = some ("E",Tags.Nested.left true,Tags.Nested.right true) := by
  have pair : (bounded (graph u) "tiny").map (fun src =>
      (anchor src.layout (first u) (Classify.extend [] (outer u)) 15 (left u) (right u),
       anchor src.layout later ["x"] 15 (Tags.Nested.left true) (Tags.Nested.right true))) =
      some (some (expectedSort u),some (.tag "E")) := by
    cases u <;> decide +kernel
  rw [bounded_iff.mpr v,Option.map_some,Option.some.injEq,Prod.mk.injEq] at pair
  constructor
  · have ok : Classify.residual (first u).2.body = [] := by cases u <;> rfl
    rw [Classify.site,show (first u).2.kind = .fn from rfl,ok]
    change (match anchor src.layout (first u) (Classify.extend [] (outer u)) 15 (left u) (right u) with
      | some (.tag owner) => some (owner,left u,right u)
      | _ => none) = _
    rw [pair.1]
    cases u <;> rfl
  · change (match anchor src.layout later ["x"] 15 (Tags.Nested.left true) (Tags.Nested.right true) with
      | some (.tag owner) => some (owner,Tags.Nested.left true,Tags.Nested.right true)
      | _ => none) = _
    rw [pair.2]

def conflict :=
  let eq := Expr.mk (.binary .eq (left .nestedE) (right .boundB)) ⟨307,344⟩
  {guardFn .boundB with body := .mk [bindB.stmt] eq ⟨295,349⟩}

def copyB :=
  let b := {bindB with value := (useAt "B" 304).name}
  {guardFn .boundB with body := .mk [b.stmt] (test .boundB) ⟨295,349⟩}

def replaceGuard (fn : _root_.Surface.FnItem) : Graph :=
  {graph .boundB with files := [withGuard fn]}

/-- Passing the syntax scan does not settle the sort of B. Here the
qualified left operand and the local right operand disagree. -/
theorem mixed_refused :
    Classify.residual conflict.body = [] ∧ wellFormed (replaceGuard conflict) = true ∧
    ¬ ∃ src, Valid (replaceGuard conflict) "tiny" src := by
  refine ⟨rfl,by decide +kernel,?_⟩
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

/-- The initializer sees the constructor before it creates a local of
the same name. Variant-valued locals still need another producer. -/
theorem outside :
    Classify.residual copyB.body ≠ [] ∧ ∃ src, Valid (replaceGuard copyB) "tiny" src := by
  refine ⟨by intro bad; contradiction,?_⟩
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

theorem missing_producer : ¬ Classify.Coverage (replaceGuard copyB) := by
  intro covers
  have form := covers (withGuard copyB) (.head _) ((first .boundB).1,copyB)
    (.tail _ (.tail _ (.head _)))
  rcases form with old | ⟨_,seen⟩
  · obtain ⟨c⟩ := old
    cases c with
    | visit v =>
      cases v with
      | predicate _ shape _ => cases shape
      | receiver | parameter => contradiction
    | comparison _ shape =>
      obtain ⟨_,eq⟩ := shape.body
      cases eq
    | literal | binding | copy => contradiction
  · exact outside.1 seen

end Pipeline.Surface.Tr.Fragment.Witness.Lexical
