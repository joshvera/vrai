import Pipeline.Surface.Tr.FragmentScopedInit

/-! # Experimental F0019 / #248, optional scalar annotations in a guard prefix -/

namespace Pipeline.Surface.Tr.Fragment.Annotated
open _root_.Surface _root_.Surface.Check TypedTLA Mixed Sequential
open IntLet (inScope)
open DualTail (Kind checkTy)

variable {s : Schema} {k : Kind} {ss : List SStmt} {e : SExpr}
  {st : St} {p : Span} {cx : Cx} {d : Nat}
  {sc : List (String × Check.Ty × Check.Opaque)} {ann : Option _root_.Surface.TypeExpr}

def stmt (b : Sequential.Binding) (ann : Option _root_.Surface.TypeExpr) : SStmt :=
  .let_ (.mk (.path ⟨[b.binder],b.lhs⟩) b.pat) ann b.value b.span

def spelling : Kind → String
  | .flag => "Bool"
  | .num => "Int"

def agrees (k : Kind) : Option _root_.Surface.TypeExpr → Bool
  | none => true
  | some (.mk (.path ⟨[x],_⟩ []) _) => x.text == spelling k
  | _ => false

theorem shape (ok : agrees k ann) : ann = none ∨ ∃ x p t,
    ann = some (.mk (.path ⟨[⟨spelling k,x⟩],p⟩ []) t) := by
  unfold agrees at ok
  split at ok
  · exact .inl rfl
  · rename_i x p t
    cases x
    simp only [beq_iff_eq] at ok
    subst_vars
    exact .inr ⟨_,_,_,rfl⟩
  · contradiction

theorem scope_write (scope : PlainScope st) (id key ps xs) : PlainScope (write id key st ps xs) := by
  induction ps with
  | nil =>
    induction xs with
    | nil => exact scope
    | cons x xs ih =>
      change PlainScope (saveLocal (locals key st xs) key x.1 x.2)
      unfold saveLocal
      split <;> exact ⟨ih.cur,ih.root,ih.subs,ih.structs,ih.types⟩
  | cons p ps ih =>
    change PlainScope (saveType (write id key st ps xs) key p.1 (p.2.ty id))
    unfold saveType
    split <;> exact ⟨ih.cur,ih.root,ih.subs,ih.structs,ih.types⟩

theorem resolve (scope : PlainScope st) (k : Kind) (x p t : Span) (d : Nat) :
    (tyAt (d+1) (.mk (.path ⟨[⟨spelling k,x⟩],p⟩ []) t)).run st = .ok (checkTy k,st) := by
  rw [tyAt]
  dsimp only
  cases k <;> simp [spelling,scopedPath,scopedPath.go,List.head!,bvType?,StateT.run_bind,
    scope.cur,scope.root,scope.subs,scope.structs,scope.types] <;> rfl

/-- The actual checker checks the initializer with the selected expectation.
Resolving a scalar annotation emits no extra writes. -/
theorem visit_cons {ty out lit negLit want t} (b : Sequential.Binding)
    (scope : PlainScope st) (ok : agrees k ann)
    (init : (exprAt (d+3) b.value (ann.map fun _ => checkTy k)).run (inScope sc st) =
      .ok ({ty := checkTy k,lit,negLit},inScope sc t))
    (rest : (visitAt (d+3) want ss e).run (inScope ((b.binder.text,checkTy k,.none) :: sc) t) =
      .ok ({ty},out)) :
    (visitAt (d+3) want (stmt b ann :: ss) e).run (inScope sc st) = .ok ({ty},out) := by
  rcases shape ok with rfl | ⟨x,p,u,rfl⟩
  · exact TypedChain.visit_literal_cons b init rest
  have sub : PlainScope (inScope sc st) :=
    ⟨scope.cur,scope.root,scope.subs,scope.structs,scope.types⟩
  have ok_bind {α β : Type} {v : α} {f : α → Except Check.Diag β} :
      (Except.ok v >>= f) = f v := rfl
  have annRun : (Option.mapM (tyAt (d+3))
      (some (.mk (.path ⟨[⟨spelling k,x⟩],p⟩ []) u))).run (inScope sc st) =
      .ok (some (checkTy k),inScope sc st) := by
    change (tyAt (d+3) _ >>= fun v => pure (some v)).run _ = _
    rw [StateT.run_bind,resolve sub k x p u (d+2)]
    rfl
  simp only [Option.map_some] at init
  simp only [visitAt,stmt,List.forIn_cons,StateT.run_bind,annRun,
    StateT.run_pure,ok_bind,init]
  rw [letPatternAt]
  simp only [List.length_singleton,beq_self_eq_true,↓reduceIte,pathText,List.map_cons,
    List.map_nil,String.intercalate_singleton,Check.bind,StateT.run_modify,pure_bind]
  exact rest

/-- The translator resolves annotations again in the final unit. Both
scalar types take the ordinary value route with exactly one fuel step. -/
theorem let_value (scope : PlainScope cx.st) (unit : cx.unit = 0) (ok : agrees k ann)
    (d : Nat) (Γ : TyEnv) (v : SExpr) :
    trLetValue (d+1) .empty Γ cx ann v = tr d .empty Γ cx v := by
  rcases shape ok with rfl | ⟨x,p,u,rfl⟩
  · rw [trLetValue] <;> simp
  have sub : PlainScope {cx.st with cur := cx.unit} :=
    ⟨unit,scope.root,scope.subs,scope.structs,scope.types⟩
  rw [trLetValue]
  cases k <;> simp [Cx.letAnnotation,Cx.annTy,spelling,bool_type _ sub,int_type _ sub] <;> rfl

theorem location {b : Sequential.Binding} (ok : Syntax.SuffixAt d p (stmt b ann :: ss) e) :
    Syntax.Located p b.value ∧ ∃ r, Syntax.Inside p r ∧ b.value.sp.hi ≤ r.lo ∧ Syntax.SuffixAt d r ss e := by
  unfold stmt at ok
  cases q : b.value
  rw [q] at ok
  exact ok.letCons

theorem scan_step (b : Sequential.Binding) {m env want sizes t}
    (run : scanAt d s m env false want sizes (stmt b ann :: ss) e = some t) :
    ∃ expected i, expr s m d env false expected b.value = some i ∧
      scanAt d s m ((b.binder.text,i.ty) :: env) false want
        (node ([leaf,i.size] ++ ann.toList.map (fun _ => leaf)) :: sizes) ss e = some t := by
  simp only [scanAt,stmt,List.forIn_cons,pure,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨_,⟨_,⟨_,name,_,_,i,init,_,_,rfl⟩,after⟩,_,last,rfl⟩ := run
  simp only [one,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at name
  obtain ⟨_,_,rfl⟩ := name
  refine ⟨_,i,init,?_⟩
  simp only [scanAt,pure,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq]
  exact ⟨_,after,_,last,rfl⟩

end Pipeline.Surface.Tr.Fragment.Annotated
