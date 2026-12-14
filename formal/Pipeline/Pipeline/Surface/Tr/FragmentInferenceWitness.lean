import Pipeline.Surface.Tr.FragmentAnchoredWitness
import Pipeline.Surface.Tr.FragmentInferred

/-! # Experimental F0019 / #248, consuming traces without selecting an integer grammar -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Trial
open _root_.Surface Inference
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)
open Parens (wrap)

/-- Both projections use the incoming parameter. The first block
shadows it until that block returns. -/
def project (p : Nat) (x : String) : SExpr :=
  let name := Span.mk (p+5) (p+5+x.utf8ByteSize)
  let group := Span.mk (p+10) (p+21)
  let b : Sequential.Binding := ⟨ident x (p+5),name,name,
    .mk (.block (.mk [] (Links.count (p+11)) group)) group,⟨p+1,p+22⟩⟩
  let sp := Span.mk p (p+30)
  .mk (.block (.mk [b.stmt] (wrap (p+24) x 1) sp)) sp

/-- The RHS runs first. Its initializer reads the old None. Its tail
reads the new None. On returning the LHS sees the old binding again. -/
def shadow (op : _root_.Surface.BinaryOp) : SExpr :=
  let start : SExpr := .mk (.binary op (wrap 425 "None" 1) (Links.count 433)) ⟨424,442⟩
  let b : Sequential.Binding := ⟨ident "None" 418,⟨418,422⟩,⟨418,422⟩,
    .mk (.binary op start (.mk (.int 1) ⟨445,446⟩)) ⟨424,446⟩,⟨414,447⟩⟩
  .mk (.block (.mk [b.stmt] (wrap 450 "None" 1) ⟨413,457⟩)) ⟨413,457⟩

inductive Site where
  | projections | plus | minus | boundary

def body : Site → _root_.Surface.Block
  | .projections => .mk [] (.mk (.binary .eq (project 390 "arg") (project 423 "x"))
      ⟨390,453⟩) ⟨386,497⟩
  | .plus => .mk [Parens.seed.stmt] (.mk (.binary .eq (wrap 402 "None" 1) (shadow .add))
      ⟨401,457⟩) ⟨386,497⟩
  | .minus => .mk [Parens.seed.stmt] (.mk (.binary .eq (wrap 402 "None" 1) (shadow .sub))
      ⟨401,457⟩) ⟨386,497⟩
  | .boundary => (Pivots.safe {Pivots.sample with nested := true}).body

def safe (b : _root_.Surface.Block) := { Pivots.safe Pivots.sample with body := b }
def impl (b : _root_.Surface.Block) :=
  { Pivots.impl Pivots.sample with items := [Sums.allow Copies.sample,safe b] }
def file (b : _root_.Surface.Block) :=
  let f := Pivots.file Pivots.sample
  { f with ast := ⟨f.ast.items.take 4 ++ [_root_.Surface.Item.impl (impl b)] ++ f.ast.items.drop 5⟩ }
def graph (b : _root_.Surface.Block) := { Pivots.graph Pivots.sample with files := [file b] }

def variant : _root_.Surface.Block :=
  let k : Sequential.Binding :=
    ⟨ident "k" 411,⟨411,412⟩,⟨411,412⟩,.mk (.int 0) ⟨415,416⟩,⟨407,417⟩⟩
  let rhs : SExpr := .mk (.block (.mk [k.stmt] (useAt "None" 418).name ⟨405,424⟩)) ⟨405,424⟩
  .mk [] (.mk (.binary .eq (useAt "B" 400).name rhs) ⟨400,424⟩) ⟨386,497⟩

theorem valid (site : Site) : ∃ src, Valid (graph (body site)) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  cases site <;> decide +kernel

theorem numeric (site : Site) : residual (body site) = [] := by cases site <;> rfl

/-- Both source occurrences are outside the local scope, despite an
integer initializer. This is a valid input outside the numeric case. -/
theorem constructors :
    (∃ src, Valid (graph variant) "tiny" src) ∧
    residual variant = [.name (ident "B" 400),.name (ident "None" 418)] := by
  refine ⟨?_,rfl⟩
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

theorem limits :
    (bounded (graph (body .boundary)) "tiny").map (·.size) = some ⟨114,16⟩ ∧
    (let b := (Pivots.safe {Pivots.sample with groups := 2}).body
     residual b = [] ∧ wellFormed (graph b) = true ∧
       (read (graph b) "tiny").map (·.size) = some ⟨111,17⟩ ∧
       bounded (graph b) "tiny" = none) := by
  refine ⟨?_,rfl,?_,?_,?_⟩ <;> decide +kernel

/-- The actions use the old producer. Both numeric predicates, including
the synthetic constraint, use direct inversion. -/
theorem inputs {b} (seen : residual b = []) :
    ∀ h ∈ (file b).ast.items.flatMap headers,
      Nonempty (CoveredBody h) ∨ h.2.kind = .fn ∧ residual h.2.body = [] := by
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some (impl b).ty,Sums.allow Copies.sample),
    (some (impl b).ty,safe b)] : List Header), _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  exact ⟨.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩,
    .inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩,
    .inr ⟨rfl,rfl⟩,.inr ⟨rfl,seen⟩,fun _ bad => bad.elim⟩

/-- The two predicates precede the model writes and a late initializer.
Neither uses the old named-comparison alternative. -/
theorem split_inputs :
    ∀ h ∈ splitFile.ast.items.flatMap headers,
      Nonempty (CoveredBody h) ∨ h.2.kind = .fn ∧ residual h.2.body = [] := by
  change ∀ h ∈ ([(firstVisits 1)[0]'(by decide) |>.1,limitHeader,shadowHeader,lateHeader] :
    List Header), _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  exact ⟨.inl ⟨((firstVisits 1)[0]'(by decide)).2⟩,.inr ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩,
    .inl ⟨.literal lateInit rfl (sp := ⟨369,383⟩) rfl⟩,fun _ bad => bad.elim⟩

end Pipeline.Surface.Tr.Fragment.Witness.Trial
