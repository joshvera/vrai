import Pipeline.Surface.Tr.FragmentVariantJoin

/-! # Experimental F0019 / #248, derive both continuations from source inference -/

namespace Pipeline.Surface.Tr.Fragment.Variant.Deep
open _root_.Surface LocalTail Sequential

/-- A variant operand ends in a path after any number of blocks.
Only the initializers use the numeric inspection. -/
def gaps : Nat → Inference.Inspect
  | 0 => fun _ e => [.expression e]
  | d+1 => fun ns e => match e with
    | .mk (.path _) _ => []
    | .mk (.block (.mk ss tail _)) _ => Inference.walk (Inference.gaps d) (gaps d) ns ss tail
    | _ => [.expression e]

/-- Classify the independently inferred operand under the locals in
scope *after* the enclosing prefix. The other operand uses its result. -/
def ends (s : Schema) (h : Header) (owner : String) (l r : SExpr) : Inference.Inspect :=
  fun ns e => if anchor s h ns 15 l r = some (.tag owner)
    then gaps 15 ns l ++ gaps 15 ns r else [.comparison e]

def SourceCase (s : Schema) (h : Header) : Site → Prop
  | none => Variant.SourceCase s h none
  | some (owner,l,r) => ∃ ss sp outer, h.2.body = .mk ss (.mk (.binary .eq l r) sp) outer ∧
      h.2.kind = .fn ∧ Inference.walk (Inference.gaps 16) (ends s h owner l r) [] ss
        (.mk (.binary .eq l r) sp) = []

variable {s : Schema} {h : Header} {e l r : SExpr} {ns : List String} {ss : List SStmt}
  {d : Nat} {t : Typed} {sel : Bool} {owner label : String}

theorem deriveChain {sizes want} {test : SortTy → Prop} {finish : Inference.Inspect}
    {K : List String → Nat → Prop} (placed : Syntax.Placed h.2)
    (sig : Signature s h) (kind : h.2.kind = .fn) (fields : s.fields = [(label,.int)])
    (lim : d ≤ 16)
    (endpt : ∀ {ys v}, expr s h.1.isSome d (Sequential.locals h ys) false want e = some v →
      test v.ty → finish ys e = [] → ∃ n, K ys n ∧ n ≤ v.size.nodes + 16)
    (run : scanAt d s h.1.isSome (Sequential.locals h ns) false want sizes ss e = some t)
    (ty : test t.ty) (seen : Inference.walk (Inference.gaps d) finish ns ss e = []) :
    ∃ n, Chain s h d K ns ss n ∧ max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16 := by
  induction ss generalizing ns sizes with
  | nil =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,input,rfl⟩ := run
    obtain ⟨_,ok,bound⟩ := endpt input ty seen
    exact ⟨_,.done ok,by simp [node]; omega⟩
  | cons st ss ih =>
    generalize eq : st :: ss = all at seen
    unfold Inference.walk at seen
    split at seen <;> try contradiction
    rename_i _ x lhs pat val span rest
    cases eq
    let b : Sequential.Binding := ⟨x,lhs,pat,val,span⟩
    obtain ⟨first,later⟩ := List.append_eq_nil_iff.mp seen
    obtain ⟨_,init,tail⟩ := scanAt_step b run
    obtain ⟨num,_,_,_,tree,small⟩ :=
      (Inference.source_traces placed sig kind fields d lim).1 init first
    rw [num] at tail
    obtain ⟨_,ok,bound⟩ := ih (ns := b.binder.text :: ns) tail later
    exact ⟨_,.step b (.take tree) ok,Operands.charge small bound⟩

theorem deriveTree (placed : Syntax.Placed h.2) (sig : Signature s h)
    (kind : h.2.kind = .fn) (fields : s.fields = [(label,.int)]) (lim : d ≤ 16)
    (run : expr s h.1.isSome d (Sequential.locals h ns) false (expect sel (.tag owner)) e = some t)
    (ty : t.ty = .tag owner) (seen : gaps d ns e = []) :
    ∃ n, Tree s h ns owner sel d e n ∧ n ≤ t.size.nodes + 16 := by
  induction d generalizing ns e t with
  | zero => contradiction
  | succ d ih =>
    simp only [gaps] at seen
    split at seen
    · exact ⟨_,direct (of_expr run ty),by omega⟩
    · rename_i ss tail outer sp
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨v,body,rfl⟩ := run
      obtain ⟨_,tree,bound⟩ := deriveChain (d := d) (sizes := []) (t := v) (test := (· = .tag owner))
        (K := fun ys n => Tree s h ys owner sel d tail n) placed sig kind fields (by omega)
        (fun input => ih (by omega) input) body ty seen
      exact ⟨_,wrap tree (by omega),by simp [node]; omega⟩
    · contradiction

theorem derive {g : Graph} {m : String} {src : Source} {f : SourceFile} {sp outer}
    (v : Valid g m src) (hf : g.files = [f]) (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = .mk ss (.mk (.binary .eq l r) sp) outer)
    (kind : h.2.kind = .fn) (fields : src.layout.fields = [(label,.int)])
    (seen : Inference.walk (Inference.gaps 16) (ends src.layout h owner l r) [] ss
      (.mk (.binary .eq l r) sp) = []) :
    ∃ n, Chain src.layout h 16 (fun ys n => ∀ id, TailRun src.layout h ys id n
      (comparison h owner l r) (.mk (.binary .eq l r) sp)) [] ss n ∧ n ≤ 272 := by
  obtain ⟨t,run,_⟩ := body_inputs v hf h mem
  have bound := budgets v hf h mem t run
  rw [shape] at run
  change scanAt 16 src.layout h.1.isSome (Sequential.locals h []) (h.2.kind == .action)
    (some (resultSort h.2)) [] ss (.mk (.binary .eq l r) sp) = some t at run
  rw [kind] at run
  have placed := (header_ranges v.2.1 hf).1 h mem
  have sig := (signature_inputs v hf).typed h mem
  suffices ∃ n, Chain src.layout h 16 (fun ys n => ∀ id, TailRun src.layout h ys id n
      (comparison h owner l r) (.mk (.binary .eq l r) sp)) [] ss n ∧
      max 16 n + (([] : List Size).map (·.nodes)).sum ≤ t.size.nodes + 16 by
    obtain ⟨_,tree,small⟩ := this
    exact ⟨_,tree,by omega⟩
  refine deriveChain (test := fun _ => True) placed sig kind fields (by decide) ?_ run trivial seen
  intro ys v input _ ok
  unfold ends at ok
  split at ok <;> try contradiction
  rename_i tag
  obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp ok
  obtain ⟨_,_,left,right,small⟩ := equality_cases
    (P := fun sel e n => Tree src.layout h ys owner sel 15 e n)
    (supported := fun e => gaps 15 ys e = [])
    (fun x => deriveTree placed sig kind fields (by decide) x) input tag a b
  exact ⟨_,fun _ => join left right,small⟩

end Pipeline.Surface.Tr.Fragment.Variant.Deep
