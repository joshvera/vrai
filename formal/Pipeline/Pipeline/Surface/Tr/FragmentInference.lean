import Pipeline.Surface.Tr.FragmentGrouped

/-! # Experimental F0019 / #248, direct inversion of independent numeric inference -/

namespace Pipeline.Surface.Tr.Fragment.Inference
open _root_.Surface Mixed LocalTail Sequential
open Grouped (Trace Checked)

/-- Source occurrences still requiring another proof. A bare name outside
the current let scope can resolve to a formal or a constructor. A direct
projection has its own rule for its base. -/
inductive Gap where
  | name (x : Ident)
  | expression (e : SExpr)
  | statement (st : SStmt)
  | comparison (e : SExpr)

abbrev Inspect := List String → SExpr → List Gap

/-- Inspect each initializer before extending the lexical scope. -/
def walk (visit finish : Inspect) (ns : List String) : List SStmt → SExpr → List Gap
  | [], e => finish ns e
  | .let_ (.mk (.path ⟨[x],_⟩) _) none v _ :: ss, e =>
    visit ns v ++ walk visit finish (x.text :: ns) ss e
  | st :: _, _ => [.statement st]

def children (visit : Inspect) : Inspect := fun ns e =>
  match e with
  | .mk (.int _) _ | .mk (.unary .neg (.mk (.int _) _)) _ => []
  | .mk (.path ⟨[x],_⟩) _ => if x.text ∈ ns then [] else [.name x]
  | .mk (.field (.mk .selfValue _) _) _
  | .mk (.field (.mk (.path ⟨[_],_⟩) _) _) _ => []
  | .mk (.binary .add l r) _ | .mk (.binary .sub l r) _ => visit ns l ++ visit ns r
  | .mk (.block (.mk ss tail _)) _ => walk visit visit ns ss tail
  | _ => [.expression e]

/-- Zero depth has no successful source run. This scan reports syntax
only and cannot justify skipping the independent inference premise. -/
def gaps : Nat → Inspect
  | 0 => fun _ _ => []
  | d+1 => children (gaps d)

def comparison : Inspect := fun ns e =>
  match e with
  | .mk (.binary .eq l r) _ | .mk (.binary .lt l r) _ => gaps 15 ns l ++ gaps 15 ns r
  | _ => [.comparison e]

def residual (b : _root_.Surface.Block) : List Gap :=
  match b with
  | .mk ss tail _ => walk (gaps 16) comparison [] ss tail

variable {s : Schema} {h : Header} {e : SExpr} {ns : List String} {d : Nat}

def OperandsAt (s : Schema) (h : Header) (d : Nat) : Prop :=
  ∀ {ns e want t}, expr s h.1.isSome d (Sequential.locals h ns) false want e = some t →
    gaps d ns e = [] → t.ty = .int ∧
      ∃ w flat n, Trace s h .operand ns d e w flat n ∧ n ≤ t.size.nodes + 16

def StepsAt (s : Schema) (h : Header) (d : Nat) : Prop :=
  ∀ {ns ss e want sizes t},
    scanAt d s h.1.isSome (Sequential.locals h ns) false want sizes ss e = some t →
    walk (gaps d) (gaps d) ns ss e = [] → t.ty = .int ∧
      ∃ w n, Trace s h (.steps ss) ns d e w ⟨[],[]⟩ n ∧
        max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16

/-- Both an inner block and a predicate charge the same statement
visits. Neither increases the inference depth between siblings. -/
private theorem suffix (values : OperandsAt s h d) (finish : Inspect)
    (R : List String → List SStmt → SExpr → Writes → Nat → Prop) (result : SortTy)
    (last : ∀ {ns e want t},
      expr s h.1.isSome d (Sequential.locals h ns) false want e = some t →
      finish ns e = [] → t.ty = result ∧ ∃ w n, R ns [] e w n ∧ n ≤ t.size.nodes + 16)
    (step : ∀ (b : Sequential.Binding) {ns ss e u v i j},
      Trace s h .value ns d b.value u ⟨[],[]⟩ i →
      R (b.binder.text :: ns) ss e v j → R ns (b.stmt :: ss) e (u.thenWrite v) (max i j + 1))
    {ss want sizes t}
    (run : scanAt d s h.1.isSome (Sequential.locals h ns) false want sizes ss e = some t)
    (seen : walk (gaps d) finish ns ss e = []) :
    t.ty = result ∧ ∃ w n, R ns ss e w n ∧
      max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16 := by
  induction ss generalizing ns sizes with
  | nil =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,tail,rfl⟩ := run
    obtain ⟨ty,_,_,tree,lim⟩ := last tail seen
    exact ⟨ty,_,_,tree,by simp [node]; omega⟩
  | cons st ss ih =>
    generalize eq : st :: ss = all at seen
    unfold walk at seen
    split at seen <;> try contradiction
    rename_i _ x path pat val span rest
    cases eq
    let b : Sequential.Binding := ⟨x,path,pat,val,span⟩
    obtain ⟨first,later⟩ := List.append_eq_nil_iff.mp seen
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    obtain ⟨num,_,_,_,tree,lim⟩ := values init first
    rw [num] at rest
    obtain ⟨ty,_,_,ok,bound⟩ := ih (ns := b.binder.text :: ns) rest later
    exact ⟨ty,_,_,step b (.take tree) ok,Operands.charge lim bound⟩

private theorem steps (values : OperandsAt s h d) : StepsAt s h d := by
  intro ns ss e want sizes t run seen
  refine suffix values (gaps d) (fun ns ss e w n => Trace s h (.steps ss) ns d e w ⟨[],[]⟩ n)
    .int ?_ (fun b {_ _ _ _ _ _ _} a z => .step b a z) run seen
  intro ns e want t run seen
  obtain ⟨ty,_,_,_,tree,lim⟩ := values run seen
  exact ⟨ty,_,_,.last (.take tree),lim⟩

private theorem number {label w flat n want t}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)]) (lim : d+1 ≤ 16)
    (run : expr s h.1.isSome (d+1) (Sequential.locals h ns) false want e = some t)
    (leaf : Scope.Number Scope.syntaxRule e w flat n) (localName : Scope.Anchor ns e) :
    t.ty = .int ∧ ∃ w flat n, Trace s h .operand ns (d+1) e w flat n ∧ n ≤ t.size.nodes + 16 := by
  obtain ⟨small,ty,resolve⟩ := leaf.derive placed sig kind fields run
  have num := ty localName
  exact ⟨num,_,_,_,.base (.base (.base (.base (.base (.base (resolve num)))))),by omega⟩

/-- Keep the actual source expectations on both operands. In particular,
an equality on variants need not infer either operand as an integer. -/
private theorem binary_inputs {l r sp op want t} (values : OperandsAt s h d)
    (run : expr s h.1.isSome (d+1) (Sequential.locals h ns) false want
      (.mk (.binary op l r) sp) = some t)
    (seen : gaps d ns l ++ gaps d ns r = []) :
    binary op .int .int = some t.ty ∧
    ∃ u v lf rf a b, Trace s h .operand ns d l u lf a ∧ Trace s h .operand ns d r v rf b ∧
      max a b + 1 ≤ t.size.nodes + 16 := by
  obtain ⟨left,right⟩ := List.append_eq_nil_iff.mp seen
  obtain ⟨_,_,_,_,lrun,rrun,ok,size,_⟩ := Operands.sizes_of run
  obtain ⟨lt,_,_,_,a,la⟩ := values lrun left
  obtain ⟨rt,_,_,_,b,lb⟩ := values rrun right
  rw [lt,rt] at ok
  exact ⟨ok,_,_,_,_,_,_,a,b,by simp [size,node]; omega⟩

private theorem arithmetic {l r sp want t} {op : _root_.Surface.BinaryOp}
    (arith : op = .add ∨ op = .sub) (values : OperandsAt s h d)
    (run : expr s h.1.isSome (d+1) (Sequential.locals h ns) false want
      (.mk (.binary op l r) sp) = some t)
    (seen : gaps d ns l ++ gaps d ns r = []) :
    t.ty = .int ∧ ∃ w flat n, Trace s h .operand ns (d+1) (.mk (.binary op l r) sp) w flat n ∧
      n ≤ t.size.nodes + 16 := by
  obtain ⟨ok,_,_,_,_,_,_,a,b,lim⟩ := binary_inputs values run seen
  have num := (ints arith ok).2.2
  cases chain : leftChain op l with
  | false => exact ⟨num,_,_,_,.pair sp arith chain a b,lim⟩
  | true => exact ⟨num,_,_,_,.more sp arith chain a b,lim⟩

theorem source_traces {label} (placed : Syntax.Placed h.2) (sig : Signature s h)
    (kind : h.2.kind = .fn) (fields : s.fields = [(label,.int)]) (d : Nat) (lim : d ≤ 16) :
    OperandsAt s h d ∧ StepsAt s h d := by
  suffices values : OperandsAt s h d from ⟨values,steps values⟩
  induction d with
  | zero => intro ns e want t run; contradiction
  | succ d ih =>
    have values : OperandsAt s h d := ih (by omega)
    intro ns e want t run seen
    rw [gaps] at seen
    unfold children at seen
    split at seen <;> try contradiction
    · exact number placed sig kind fields lim run (.lit _ _) trivial
    · exact number placed sig kind fields lim run (.negative _ _ _) trivial
    · split at seen
      · rename_i x path sp mem
        exact number placed sig kind fields lim run (.use ⟨x,path,sp⟩ trivial) mem
      · contradiction
    · exact number placed sig kind fields lim run (.field .receiver _ _ _ trivial) trivial
    · exact number placed sig kind fields lim run (.field (.named _ _) _ _ _ trivial) trivial
    · exact arithmetic (.inl rfl) values run seen
    · exact arithmetic (.inr rfl) values run seen
    · rename_i ss tail body sp
      cases ss with
      | nil =>
        obtain ⟨_,child,ty,size⟩ := Copy.group_input run
        obtain ⟨num,_,_,_,tree,bound⟩ := values child seen
        exact ⟨ty.trans num,_,_,_,.group body sp tree,by omega⟩
      | cons st rest =>
        obtain ⟨_,_,eq,scan,ty,size⟩ := Nested.inner_input_at run
        cases eq
        obtain ⟨num,_,_,tree,bound⟩ := steps values scan seen
        exact ⟨ty.trans num,_,_,_,.block body sp tree,by omega⟩

private theorem compare {l r sp want t} {op : _root_.Surface.BinaryOp}
    (cmp : op = .lt ∨ op = .eq) (values : OperandsAt s h 15)
    (run : expr s h.1.isSome 16 (Sequential.locals h ns) false want
      (.mk (.binary op l r) sp) = some t)
    (seen : gaps 15 ns l ++ gaps 15 ns r = []) :
    t.ty = .bool ∧ ∃ w n, Checked s h ns [] (.mk (.binary op l r) sp) w n ∧
      n ≤ t.size.nodes + 16 := by
  obtain ⟨ok,_,_,_,_,_,_,a,b,lim⟩ := binary_inputs values run seen
  refine ⟨?_,_,_,.done (.compare sp cmp a b),lim⟩
  rcases cmp with rfl | rfl <;> exact (Option.some.inj ok).symm

theorem source_checked {label ss want sizes t} (placed : Syntax.Placed h.2)
    (sig : Signature s h) (kind : h.2.kind = .fn) (fields : s.fields = [(label,.int)])
    (run : scanAt 16 s h.1.isSome (Sequential.locals h ns) false want sizes ss e = some t)
    (seen : walk (gaps 16) comparison ns ss e = []) :
    t.ty = .bool ∧ ∃ w n, Checked s h ns ss e w n ∧
      max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16 := by
  have values := source_traces placed sig kind fields
  refine suffix (values 16 (by decide)).1 comparison (Checked s h) .bool ?_
    Checked.step run seen
  intro ns e want t run seen
  unfold comparison at seen
  split at seen
  · exact compare (.inr rfl) (values 15 (by decide)).1 run seen
  · exact compare (.inl rfl) (values 15 (by decide)).1 run seen
  · contradiction

/-- Independent validity supplies all runs and the visit budget. No
resolved trace, name proof or choice of equality anchor is an input. -/
theorem of_valid {g : Graph} {m : String} {src : Source} {f : SourceFile}
    {ss outer label} (v : Valid g m src) (hf : g.files = [f])
    (mem : h ∈ f.ast.items.flatMap headers) (shape : h.2.body = .mk ss e outer)
    (kind : h.2.kind = .fn) (fields : src.layout.fields = [(label,.int)])
    (seen : residual h.2.body = []) :
    ∃ w n, Checked src.layout h [] ss e w n ∧ n ≤ 272 := by
  obtain ⟨t,run,_⟩ := body_inputs v hf h mem
  have bound := budgets v hf h mem t run
  rw [shape] at seen run
  change scanAt 16 src.layout h.1.isSome (Sequential.locals h []) (h.2.kind == .action)
    (some (resultSort h.2)) [] ss e = some t at run
  rw [kind] at run
  obtain ⟨_,_,_,ok,small⟩ := source_checked ((header_ranges v.2.1 hf).1 h mem)
    ((signature_inputs v hf).typed h mem) kind fields run seen
  exact ⟨_,_,ok,by omega⟩

end Pipeline.Surface.Tr.Fragment.Inference
