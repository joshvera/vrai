import Pipeline.Surface.Tr.FragmentAnySites

/-! Experimental F0019 / #248. Structural predicate coverage for both selected
requests. The independent reader still checks every type, field, span and
lexical resolution, including the choice of equality operand to infer first. -/

namespace Pipeline.Surface.Tr.Fragment.Reuse.Comparison
open _root_.Surface
open Inference (walk gaps)

/-- A path in an equality operand may resolve to a constructor. Arithmetic,
less-than and let initializers use only the numeric syntax. -/
inductive Position where
  | number
  | side
  | test

/-- Source syntax only. A binder is visible in the suffix but not in its
initializer or in the sibling of its containing block. There is no cost,
scanner output, field table, expected type or enum owner in this grammar. -/
inductive Form : Position → List String → List SStmt → SExpr → Prop where
  | lit {ns} (i : Int) (p : Span) : Form .number ns [] (.mk (.int i) p)
  | minus {ns} (i : Int) (p q : Span) :
      Form .number ns [] (.mk (.unary .neg (.mk (.int i) p)) q)
  | ref {ns} (x : Ident) (p q : Span) (bound : x.text ∈ ns) :
      Form .number ns [] (.mk (.path ⟨[x],p⟩) q)
  | field {ns} (x : Ident) (p q : Span) :
      Form .number ns [] (.mk (.field (.mk .selfValue p) x) q)
  | named {ns} (x y : Ident) (p q r : Span) :
      Form .number ns [] (.mk (.field (.mk (.path ⟨[x],p⟩) q) y) r)
  | add {ns l r} (p : Span) (a : Form .number ns [] l) (b : Form .number ns [] r) :
      Form .number ns [] (.mk (.binary .add l r) p)
  | sub {ns l r} (p : Span) (a : Form .number ns [] l) (b : Form .number ns [] r) :
      Form .number ns [] (.mk (.binary .sub l r) p)
  | numeric {ns e} (a : Form .number ns [] e) : Form .side ns [] e
  | path {ns} (x : _root_.Surface.Path) (p : Span) : Form .side ns [] (.mk (.path x) p)
  | group {ns ss e} (p q : Span) (a : Form .number ns ss e) :
      Form .number ns [] (.mk (.block (.mk ss e p)) q)
  | operand {ns ss e} (p q : Span) (a : Form .side ns ss e) :
      Form .side ns [] (.mk (.block (.mk ss e p)) q)
  | lt {ns l r} (p : Span) (a : Form .number ns [] l) (b : Form .number ns [] r) :
      Form .test ns [] (.mk (.binary .lt l r) p)
  | eq {ns l r} (p : Span) (a : Form .side ns [] l) (b : Form .side ns [] r) :
      Form .test ns [] (.mk (.binary .eq l r) p)
  | bind {k ns ss e} (b : Sequential.Binding) (a : Form .number ns [] b.value)
      (tail : Form k (b.binder.text :: ns) ss e) : Form k ns (b.stmt :: ss) e

private def Clear (d : Nat) (finish : Inference.Inspect) (ns : List String)
    (ss : List SStmt) (e : SExpr) : Prop :=
  walk (gaps d) finish ns ss e = []

private def Seen (k : Position) (ns : List String) (ss : List SStmt) (e : SExpr) : Prop :=
  match k with
  | .number => ∀ d, Clear d (gaps d) ns ss e
  | .side => ∀ d, Clear d (gaps d) ns ss e ∨ Clear d (Variant.Deep.gaps d) ns ss e
  | .test => Clear 16 Classify.comparison ns ss e

private theorem prepend {ns ss e d finish} (b : Sequential.Binding)
    (value : gaps d ns b.value = [])
    (tail : Clear d finish (b.binder.text :: ns) ss e) :
    Clear d finish ns (b.stmt :: ss) e := by
  change gaps d ns b.value ++ walk (gaps d) finish (b.binder.text :: ns) ss e = []
  rw [value, List.nil_append]
  exact tail

-- Only entering an expression spends depth. In particular, the numeric
-- prefix of a path-valued block does not choose the path's nominal owner.
private theorem seen {k ns ss e} (form : Form k ns ss e) : Seen k ns ss e := by
  induction form with
  | lit | minus | field | named => intro d; cases d <;> rfl
  | @ref ns x _ _ bound =>
    intro d
    cases d with
    | zero => rfl
    | succ d =>
      change (if x.text ∈ ns then [] else [Inference.Gap.name x]) = []
      exact ite_eq_left bound
  | @add ns l r _ _ _ il ir =>
    intro d
    cases d with
    | zero => rfl
    | succ d =>
      change gaps d ns l ++ gaps d ns r = []
      exact List.append_eq_nil_iff.mpr ⟨il d,ir d⟩
  | @sub ns l r _ _ _ il ir =>
    intro d
    cases d with
    | zero => rfl
    | succ d =>
      change gaps d ns l ++ gaps d ns r = []
      exact List.append_eq_nil_iff.mpr ⟨il d,ir d⟩
  | numeric _ ih => exact fun d => .inl (ih d)
  | path =>
    intro d
    cases d with
    | zero => exact .inl rfl
    | succ => exact .inr rfl
  | group _ _ _ ih =>
    intro d
    cases d with
    | zero => rfl
    | succ d => exact ih d
  | operand _ _ _ ih =>
    intro d
    cases d with
    | zero => exact .inl rfl
    | succ d => exact ih d
  | @lt ns l r _ _ _ il ir =>
    change gaps 15 ns l ++ gaps 15 ns r = []
    exact List.append_eq_nil_iff.mpr ⟨il 15,ir 15⟩
  | @eq ns l r _ _ _ il ir =>
    change Classify.side 15 ns l ++ Classify.side 15 ns r = []
    exact List.append_eq_nil_iff.mpr ⟨Classify.side_iff.mpr (il 15),Classify.side_iff.mpr (ir 15)⟩
  | @bind k _ _ _ b _ _ init rest =>
    cases k with
    | number => exact fun d => prepend b (init d) (rest d)
    | side =>
      intro d
      rcases rest d with left | right
      · exact .inl (prepend b (init d) left)
      · exact .inr (prepend b (init d) right)
    | test => exact prepend b (init 16) rest

theorem residual {ss e outer} (form : Form .test [] ss e) :
    Classify.residual (.mk ss e outer) = [] :=
  seen form

/-- Boolean nests remain admissible. The named-field comparison is now
one instance of the structural comparison rule. -/
def Body (b : _root_.Surface.Block) : Prop :=
  (∃ e outer ps, b = .mk [] e outer ∧ BoolNest e ps) ∨
  ∃ ss e outer, b = .mk ss e outer ∧ Form .test [] ss e

theorem of_predicate {b} (old : Predicate b) : Body b := by
  rcases old with nest | ⟨r,outer,shape⟩
  · exact .inl nest
  exact .inr ⟨[],r.term r.kind,outer,shape,
    .lt r.root (.named r.use r.field r.path r.base r.proj) (.lit r.value r.rhs)⟩

private theorem prior {h : Header} (form : Classify.Form h) : Guarded.Prior h :=
  .inl (.inl (.inl (.inl form)))

theorem predicate {h : Header} (kind : h.2.kind = .fn) (body : Body h.2.body) :
    Guarded.Prior h := by
  rcases body with ⟨_,_,_,shape,nest⟩ | ⟨ss,e,outer,shape,form⟩
  · exact prior (.inl ⟨.visit (.predicate kind shape nest)⟩)
  · exact prior (.inr ⟨kind,by rw [shape]; exact residual form⟩)

theorem headers {g : Graph} {m : String} {src : Source}
    (v : Valid g m src) (init : Initialization src.init.decl.body)
    (allow : Body src.constraint.decl.body) (inv : Body src.invariant.decl.body) :
    ∃ f n, g.files = [f] ∧ (n, src.next.decl) ∈ f.ast.items.flatMap headers ∧
      headerPath (n, src.next.decl) = src.next.path ∧ src.next.decl.kind = .action ∧
      ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ h = (n, src.next.decl) := by
  obtain ⟨f,i,n,c,a,hf,mem,path,kinds,all⟩ := selected_headers v
  refine ⟨f,n,hf,mem,path,kinds.next,?_⟩
  intro h hm
  rcases all h hm with rfl | rfl | rfl | rfl
  · rcases init with ⟨r,sp,body⟩ | ⟨r,sp,body⟩
    · exact .inl (prior (.inl ⟨.literal r kinds.init body⟩))
    · exact .inl (prior (.inl ⟨.binding r kinds.init body⟩))
  · exact .inr rfl
  · exact .inl (predicate kinds.allow allow)
  · exact .inl (predicate kinds.safe inv)

end Pipeline.Surface.Tr.Fragment.Reuse.Comparison

namespace Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice
open _root_.Surface

/-- Neither selected predicate has to be statement-free. The two selections
may coincide. Source validity supplies the choice locations as before. -/
theorem complete_with_comparisons {g : Graph} {m : String} {src : Source} {sp outer : Span}
    {first : IntRecord} {rest : List IntRecord}
    (v : Valid g m src) (init : Initialization src.init.decl.body)
    (allow : Comparison.Body src.constraint.decl.body) (inv : Comparison.Body src.invariant.decl.body)
    (shape : src.next.decl.body = .mk [] (choice (first::rest) sp) outer) :
    ∃ n last t, Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
      t.model.M.next = action (first::rest) ∧
      CompareGuards.Recorded src.layout (n,src.next.decl) (marks (first::rest)) last :=
  complete_with_headers v (Comparison.headers v init allow inv) shape (sites_of_valid v shape)

end Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice
