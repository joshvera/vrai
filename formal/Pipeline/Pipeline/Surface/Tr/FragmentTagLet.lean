import Pipeline.Surface.Tr.FragmentClassifyInputs

/-! # Experimental F0019 / #248, infer a variant before introducing its local -/

namespace Pipeline.Surface.Tr.Fragment.TagLet
open _root_.Surface Variant Sequential

structure Copy where
  binding : Sequential.Binding
  left : LocalRef
  right : LocalRef
  sp : Span
  outer : Span

def Copy.test (c : Copy) : SExpr := .mk (.binary .eq c.left.name c.right.name) c.sp

structure Shape (h : Header) (c : Copy) : Prop where
  kind : h.2.kind = .fn
  body : h.2.body = .mk [c.binding.stmt] c.test c.outer
  left : c.left.use.text = c.binding.binder.text
  right : c.right.use.text = c.binding.binder.text
  seen : Deep.gaps 16 [] c.binding.value = []
  outside : Inference.gaps 16 [] c.binding.value ≠ []

variable {h : Header} {c a : Copy}

theorem Shape.unique (u : Shape h c) (v : Shape h a) : c = a := by
  have eq := u.body.symm.trans v.body
  cases c with | mk b l r =>
    cases a with | mk i j k =>
      cases b; cases l; cases r; cases i; cases j; cases k
      cases eq
      rfl

theorem Shape.excludes (u : Shape h c) : ¬ Classify.Form h := by
  intro form
  have kind := u.kind
  have body := u.body
  rcases form with old | ⟨_,seen⟩
  · obtain ⟨t⟩ := old
    cases t with
    | visit v =>
      cases v with
      | predicate _ shape _ => rw [body] at shape; cases shape
      | receiver | parameter => simp_all
    | comparison _ shape =>
      obtain ⟨_,eq⟩ := shape.body
      rw [body] at eq
      cases eq
    | literal | binding | copy => simp_all
  rw [body] at seen
  exact u.outside (List.append_eq_nil_iff.mp seen).1

theorem local_sort {s m d env ty want i} (r : LocalRef)
    (run : expr s m (d+1) ((r.use.text,ty) :: env) false want r.name = some i) :
    i.ty = ty := by
  rw [LocalRef.name,expr] at run
  simp [resolveValue] at run
  cases run
  rfl

/-- The source lookup in the tail excludes state equality. The initializer
is inferred without the new binder, even if it spells a constructor. -/
theorem derive {g : Graph} {m : String} {src : Source} {f : SourceFile} {label}
    (v : Valid g m src) (hf : g.files = [f]) (mem : h ∈ f.ast.items.flatMap headers)
    (fields : src.layout.fields = [(label,.int)]) (u : Shape h c) :
    ∃ owner n, Deep.Tree src.layout h [] owner false 16 c.binding.value n ∧ n ≤ 272 := by
  obtain ⟨t,run,_⟩ := body_inputs v hf h mem
  have bound := budgets v hf h mem t run
  rw [u.body] at run
  change scanAt 16 src.layout h.1.isSome (Sequential.locals h []) (h.2.kind == .action)
    (some (resultSort h.2)) [] [c.binding.stmt] c.test = some t at run
  rw [u.kind] at run
  obtain ⟨i,init,tail⟩ := scanAt_step c.binding run
  simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.some.injEq] at tail
  obtain ⟨z,last,rfl⟩ := tail
  obtain ⟨x,y,_,_,l,_,ok,_⟩ := Operands.sizes_of (d := 15) last
  rw [← u.left] at l
  have ty := local_sort _ l
  have placed := (header_ranges v.2.1 hf).1 h mem
  have sig := (signature_inputs v hf).typed h mem
  obtain ⟨nb,num⟩ := Classify.path_tail placed sig u.kind fields (by decide) init u.seen
  cases hit : i.ty with
  | bool => exact (nb hit).elim
  | int => exact (u.outside (num hit)).elim
  | state =>
    rw [← same_sort ok,ty,hit] at ok
    contradiction
  | tag owner =>
    obtain ⟨n,tree,lim⟩ := Deep.deriveTree (sel := false) placed sig u.kind fields
      (by decide) init hit u.seen
    exact ⟨_,_,tree,by simp [node] at bound; omega⟩

end Pipeline.Surface.Tr.Fragment.TagLet
