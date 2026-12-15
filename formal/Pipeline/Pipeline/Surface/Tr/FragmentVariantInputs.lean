import Pipeline.Surface.Tr.FragmentVariantScope

/-! # Experimental F0019 / #248, preserving the selected tag on either side of equality -/

namespace Pipeline.Surface.Tr.Fragment.Variant
open _root_.Surface LocalTail Sequential
variable {s : Schema} {h : Header} {ns : List String} {owner : String} {selected : Bool}
  {l r e : SExpr} {sp : Span} {d : Nat}

/-- This residual inspects only the statement prefixes. The terminal
paths may be bare, reserved or qualified. -/
def gaps (d : Nat) (ns : List String) : SExpr → List Inference.Gap
  | .mk (.path _) _ => []
  | .mk (.block (.mk ss (.mk (.path path) sp) _)) _ =>
    Inference.walk (Inference.gaps (d-1)) (fun _ _ => []) ns ss (.mk (.path path) sp)
  | e => [.expression e]

inductive Operand (s : Schema) (h : Header) (ns : List String) (owner : String)
    (selected : Bool) : Nat → SExpr → Writes → Nat → Prop where
  | direct {d path sp} (tree : Trace s (Sequential.locals h ns) owner selected path) :
      Operand s h ns owner selected d (.mk (.path path) sp) ⟨[],[]⟩ 1
  | enclosed {d path sp ss body outer w n} (tree : Tail s h d owner selected path sp ns ss w n) :
      Operand s h ns owner selected (d+1) (.mk (.block (.mk ss (.mk (.path path) sp) body)) outer)
        w (n+1)

theorem of_operand {label t} (placed : Syntax.Placed h.2) (sig : Signature s h)
    (kind : h.2.kind = .fn) (fields : s.fields = [(label,.int)]) (lim : d ≤ 16)
    (run : expr s h.1.isSome d (Sequential.locals h ns) false (expect selected (.tag owner)) e = some t)
    (ty : t.ty = .tag owner) (seen : gaps d ns e = []) :
    ∃ w n, Operand s h ns owner selected d e w n ∧ n ≤ t.size.nodes + 16 := by
  unfold gaps at seen
  split at seen
  · exact ⟨_,_,.direct (of_expr run ty),by omega⟩
  · cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨v,body,rfl⟩ := run
      obtain ⟨_,_,tree,bound⟩ := of_scan (depth := d) (sizes := []) (t := v) placed sig kind fields
        (by omega) body ty seen
      exact ⟨_,_,.enclosed tree,by simp [node]; omega⟩
  · contradiction

def rhsFirst (d : Nat) (l r : SExpr) := needsContext d l && !needsContext d r

/-- A successful equality can also compare integers or booleans. Classify
only the first (unselected) result using independent inference. -/
def anchor (s : Schema) (h : Header) (ns : List String) (d : Nat) (l r : SExpr) :=
  (expr s h.1.isSome d (Sequential.locals h ns) false none
    (if rhsFirst d l r then r else l)).map (·.ty)

theorem same_sort {i j t} (ok : binary .eq i j = some t) : i = j := by
  obtain ⟨_,same,_⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at same
  split at same <;> try contradiction
  rename_i eq
  cases i <;> cases j <;> try contradiction
  all_goals try rfl
  change (_ == _ : Bool) = true at eq
  exact congrArg SortTy.tag (eq_of_beq eq)

theorem equality_cases {want t} {supported : SExpr → Prop} {P : Bool → SExpr → Nat → Prop}
    (produce : ∀ {sel e t},
      expr s h.1.isSome d (Sequential.locals h ns) false (expect sel (.tag owner)) e = some t →
      t.ty = .tag owner → supported e → ∃ n, P sel e n ∧ n ≤ t.size.nodes + 16)
    (run : expr s h.1.isSome (d+1) (Sequential.locals h ns) false want
      (.mk (.binary .eq l r) sp) = some t)
    (tag : anchor s h ns d l r = some (.tag owner))
    (left : supported l) (right : supported r) :
    ∃ a b, P (rhsFirst d l r) l a ∧ P (!rhsFirst d l r) r b ∧
      max a b + 1 ≤ t.size.nodes + 16 := by
  rw [expr] at run
  dsimp only at run
  unfold anchor at tag
  unfold rhsFirst at tag ⊢
  simp only [show (_root_.Surface.BinaryOp.eq == .eq) = true from rfl,Bool.true_and] at run
  cases dir : needsContext d l && !needsContext d r <;>
    simp only [dir,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,
      Option.bind_eq_some_iff,pure,Option.some.injEq] at run tag ⊢
  · obtain ⟨i,hi,j,hj,_,rfl,_,ok,rfl⟩ := run
    rw [hi] at tag
    have li : i.ty = .tag owner := Option.some.inj tag
    have rj := (same_sort ok).symm.trans li
    rw [li] at hj
    obtain ⟨_,x,a⟩ := produce (sel := false) hi li left
    obtain ⟨_,y,b⟩ := produce (sel := true) hj rj right
    exact ⟨_,_,x,y,by simp [node]; omega⟩
  · obtain ⟨j,hj,i,hi,_,rfl,_,ok,rfl⟩ := run
    rw [hj] at tag
    have rj : j.ty = .tag owner := Option.some.inj tag
    have li := (same_sort ok).trans rj
    rw [rj] at hi
    obtain ⟨_,x,a⟩ := produce (sel := true) hi li left
    obtain ⟨_,y,b⟩ := produce (sel := false) hj rj right
    exact ⟨_,_,x,y,by simp [node]; omega⟩

theorem of_equality {label want t} (placed : Syntax.Placed h.2) (sig : Signature s h)
    (kind : h.2.kind = .fn) (fields : s.fields = [(label,.int)]) (lim : d ≤ 16)
    (run : expr s h.1.isSome (d+1) (Sequential.locals h ns) false want
      (.mk (.binary .eq l r) sp) = some t)
    (tag : anchor s h ns d l r = some (.tag owner))
    (seen : gaps d ns l ++ gaps d ns r = []) :
    ∃ u v a b, Operand s h ns owner (rhsFirst d l r) d l u a ∧
      Operand s h ns owner (!rhsFirst d l r) d r v b ∧ max a b + 1 ≤ t.size.nodes + 16 := by
  obtain ⟨left,right⟩ := List.append_eq_nil_iff.mp seen
  obtain ⟨a,b,⟨u,x⟩,⟨v,y⟩,lim⟩ := equality_cases
    (P := fun sel e n => ∃ w, Operand s h ns owner sel d e w n)
    (supported := fun e => gaps d ns e = []) (fun {_ _ _} input ty seen => by
      obtain ⟨w,n,x,b⟩ := of_operand placed sig kind fields lim input ty seen
      exact ⟨n,⟨w,x⟩,b⟩) run tag left right
  exact ⟨u,v,a,b,x,y,lim⟩

theorem of_valid {g : Graph} {m : String} {src : Source} {f : SourceFile}
    {outer label} (v : Valid g m src) (hf : g.files = [f])
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = .mk [] (.mk (.binary .eq l r) sp) outer)
    (kind : h.2.kind = .fn) (fields : src.layout.fields = [(label,.int)])
    (tag : anchor src.layout h [] 15 l r = some (.tag owner))
    (seen : gaps 15 [] l ++ gaps 15 [] r = []) :
    ∃ u w a b, Operand src.layout h [] owner (rhsFirst 15 l r) 15 l u a ∧
      Operand src.layout h [] owner (!rhsFirst 15 l r) 15 r w b ∧ max a b + 1 ≤ 272 := by
  obtain ⟨t,run,_⟩ := body_inputs v hf h mem
  have bound := budgets v hf h mem t run
  rw [shape,kind] at run
  simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨_,input,rfl⟩ := run
  obtain ⟨_,_,_,_,left,right,small⟩ := of_equality ((header_ranges v.2.1 hf).1 h mem)
    ((signature_inputs v hf).typed h mem) kind fields (by decide) input tag seen
  exact ⟨_,_,_,_,left,right,by simp [node] at bound; omega⟩

open _root_.Surface.Check Mixed

def terminal : SExpr → Option (_root_.Surface.Path × Span × Option Span)
  | .mk (.path p) sp => some (p,sp,none)
  | .mk (.block (.mk _ (.mk (.path p) sp) _)) outer => some (p,sp,some outer)
  | _ => none

def emit (st : St) (key : String) (p sp : Span) (outer : Option Span) (eid i : Nat) :=
  let t := written st key p sp eid i
  match outer with
  | none => t
  | some q => saveType t key q (.def_ eid)

theorem emit_names (id h st w p sp outer eid i) :
    (emit (finish id h st w) (headerKey h) p sp outer eid i).names = st.names := by
  cases outer <;> cases syn : (finish id h st w).synthetic <;>
    simp only [emit,written,note,saveType,syn,Bool.false_eq_true,↓reduceIte] <;>
    exact write_names _ _ _ _ _

/-- Both entry points, with prefix writes, path resolution and optional
enclosing type write in evaluation order. The returned basis and unchanged
body permit reuse under the restored environment. -/
theorem Operand.runs {w n st id depth p}
    (tree : Operand s h ns owner selected depth e w n)
    (lim : depth ≤ 16) (loc : Syntax.Located p e)
    (b : Basis s st) (ctx : st.body.ctx = .fn)
    (live : Scope.Live h id ns [] st) (free : Agrees (Sequential.locals h ns) st)
    (scalar : CoveredBody.Scalar s id st)
    (self : h.2.selfParam.isSome = true → StateLeaf st id (headerKey h) .selfValue st)
    (fuel : 6 * n ≤ d)
    (fresh : ∀ q, Syntax.Inside p q → FreshType st (headerKey h) q)
    (empty : ∀ q, Syntax.Inside p q → st.monoRes.get? (headerKey h,0,q.lo,q.hi) = none) :
    ∃ path sp outer eid i, terminal e = some (path,sp,outer) ∧
      let after := emit (finish id h st w) (headerKey h) path.span sp outer eid i
      (exprAt (d+7) e (expect selected (.def_ eid))).run st = .ok ({ty := .def_ eid},after) ∧
      (exprInnerAt (d+6) e (expect selected (.def_ eid))).run st = .ok ({ty := .def_ eid},after) ∧
      st.names.get? owner = some (.def_ eid) ∧
      Reads after (headerKey h) owner path sp eid i ∧ Basis s after ∧ after.body = st.body := by
  cases tree with
  | direct leaf =>
    have slot := fresh _ loc.span
    obtain ⟨eid,i,entry,ok⟩ := leaf.runs b free ctx slot
    exact ⟨_,_,_,eid,i,rfl,(ok (d+2)).1,(ok (d+2)).2,
      entry.named,reads entry b.plain.cur slot (empty _ loc.pathSpan),preserved b _ _ _ eid i⟩
  | @enclosed depth path sp ss body outer w n tail =>
    obtain ⟨k,r,sub,lt,site⟩ := loc.suffix
    obtain ⟨fit,inside,name,_⟩ := tail.bounds site
    have encl := loc.span.trans sub
    have ready : Ready s h id st w.types :=
      ⟨scalar,self,fit.1.unique,fun z mem => fresh _ (encl.trans (fit.1.inside z mem))⟩
    obtain ⟨eid,i,run,named,hit,kept,same,_⟩ := tail.block (by omega) site b ctx live free ready
      (d := d) (by omega) (fresh _ (encl.trans inside)) (empty _ (encl.trans name)) body
    have fr := outer_fresh (eid := eid) (i := i) tail site lt (fresh _ loc.span) id
    have both := record (d := d+5) (e := .mk (.block (.mk ss (.mk (.path path) sp) body)) outer)
      (st := st) (selected := selected) fr (by simp [Expr.k]) (by
        rw [exprBodyAt] <;> try solve | cases selected <;> simp [expect]
        simp only [Expr.k]
        exact run)
    refine ⟨path,sp,_,eid,i,rfl,both.1,both.2,
      named,hit.enclose (Nat.lt_of_le_of_lt inside.2.2 lt),?_⟩
    simp only [emit]
    unfold saveType
    split <;> exact ⟨⟨kept.tables.transfer rfl rfl rfl,⟨kept.plain.cur,kept.plain.root,
      kept.plain.subs,kept.plain.structs,kept.plain.types⟩,kept.uses,kept.empty⟩,same⟩

end Pipeline.Surface.Tr.Fragment.Variant
