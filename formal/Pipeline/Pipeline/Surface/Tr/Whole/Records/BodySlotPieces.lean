import Pipeline.Surface.Tr.Whole.Records.BodySlotValues

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence
open _root_.Surface.Check (St M)
variable {ρ : Bool}
variable {n : FocusAt ρ}

theorem sameState {s : St} (h : Good n s) : State n s := h
theorem goodState {s : St} (h : State n s) : Good n s := h

namespace Good

theorem fieldShort {i : Ident} (h : Good n (i,(Option.none : Option Expr))) :
    n.named i.span := h.1
theorem fieldRow {i : Ident} {v : Option Expr} (h : Good n (i,v)) : Good n v := h.2
theorem ofMk {kind sp} (h : Good n (Expr.mk kind sp)) :
    Good n kind := h.ofExpr
theorem takeExprKind_path {p} (h : Good n (ExprKind.path p)) : n.named p.span := h
theorem takeExprKind_genericPath {p ts mem} (h : Good n (ExprKind.genericPath p ts mem)) :
    n.named p.span ∧ Good n ts := h
theorem takeExprKind_tuple {es} (h : Good n (ExprKind.tuple es)) :
    Good n es := h
theorem takeExprKind_set {es} (h : Good n (ExprKind.set es)) :
    Good n es := h
theorem takeExprKind_setOf {x bs o} (h : Good n (ExprKind.setOf x bs o)) :
    Good n x ∧ Good n bs ∧ Good n o := h
theorem takeExprKind_map {es} (h : Good n (ExprKind.map es)) :
    Good n es := h
theorem takeExprKind_mapOf {x y bs} (h : Good n (ExprKind.mapOf x y bs)) :
    Good n x ∧ Good n y ∧ Good n bs := h
theorem takeExprKind_seq {es} (h : Good n (ExprKind.seq es)) :
    Good n es := h
theorem takeExprKind_seqOf {x bs o} (h : Good n (ExprKind.seqOf x bs o)) :
    Good n x ∧ Good n bs ∧ Good n o := h
theorem takeExprKind_struct {p ts fs b} (h : Good n (ExprKind.struct p ts fs b)) :
    n.named p.span ∧ Good n ts ∧ Good n fs ∧ Good n b := h
theorem takeExprKind_call {f args} (h : Good n (ExprKind.call f args)) :
    Good n f ∧ Good n args := h
theorem takeExprKind_method {r i as} (h : Good n (ExprKind.method r i as)) :
    Good n r ∧ n.named i.span ∧ Good n as := h
theorem takeExprKind_field {r i} (h : Good n (ExprKind.field r i)) :
    Good n r ∧ n.named i.span := h
theorem takeExprKind_component {e idx s} (h : Good n (ExprKind.component e idx s)) :
    Good n e := h
theorem takeExprKind_index {a b} (h : Good n (ExprKind.index a b)) :
    Good n a ∧ Good n b := h
theorem takeExprKind_unary {o e} (h : Good n (ExprKind.unary o e)) :
    Good n e := h
theorem takeExprKind_binary {o l r} (h : Good n (ExprKind.binary o l r)) :
    Good n l ∧ Good n r := h
theorem takeExprKind_range {a b i} (h : Good n (ExprKind.range a b i)) :
    Good n a ∧ Good n b := h
theorem takeExprKind_if_ {c t o} (h : Good n (ExprKind.if_ c t o)) :
    Good n c ∧ Good n t ∧ Good n o := h
theorem takeExprKind_guardedMatch {s as} (h : Good n (ExprKind.guardedMatch s as)) :
    Good n s ∧ Good n as := h
theorem takeExprKind_try_ {e} (h : Good n (ExprKind.try_ e)) : Good n e := h
theorem takeExprKind_match_ {s as} (h : Good n (ExprKind.match_ s as)) :
    Good n s ∧ Good n as := h
theorem takeExprKind_block {b} (h : Good n (ExprKind.block b)) :
    Good n b := h
theorem takeExprKind_within {x b} (h : Good n (ExprKind.within x b)) :
    Good n b := h
theorem takeExprKind_quant {q bs b} (h : Good n (ExprKind.quant q bs b)) :
    Good n bs ∧ Good n b := h
theorem takeExprKind_any {bs b} (h : Good n (ExprKind.any bs b)) :
    Good n bs ∧ Good n b := h
theorem takeExprKind_random {i e b} (h : Good n (ExprKind.random i e b)) :
    Good n e ∧ Good n b := h
theorem takeExprKind_closure {ps e} (h : Good n (ExprKind.closure ps e)) :
    Good n ps ∧ Good n e := h
theorem takeArg_mk {x e} (h : Good n (Arg.mk x e)) :
    Good n e := h
theorem takeParam_mk {x t s} (h : Good n (Param.mk x t s)) :
    Good n t := h
theorem takeBinder_mk {p d s} (h : Good n (Binder.mk p d s)) :
    Good n d := h
theorem takeArm_mk {p e s} (h : Good n (Arm.mk p e s)) :
    Good n e := h
theorem takeStmt_let_ {p t e s} (h : Good n (Stmt.let_ p t e s)) :
    Good n t ∧ Good n e := h
theorem takeStmt_require {e s} (h : Good n (Stmt.require e s)) :
    Good n e := h
theorem takeStmt_requireLet {p e s} (h : Good n (Stmt.requireLet p e s)) :
    Good n e := h
theorem takeDomain_in_ {e} (h : Good n (Domain.in_ e)) :
    Good n e := h
theorem takeDomain_type {t} (h : Good n (Domain.type t)) :
    Good n t := h
theorem takeAnyBody_arms {es} (h : Good n (AnyBody.arms es)) :
    Good n es := h
theorem takeAnyBody_block {b} (h : Good n (AnyBody.block b)) :
    Good n b := h
theorem takeTypeDef_alias {t} (h : Good n (TypeDef.alias t)) :
    Good n t := h
theorem takeTypeDef_variant {cs} (h : Good n (TypeDef.variant cs)) :
    Good n cs := h
theorem takePayload_named {fs} (h : Good n (Payload.named fs)) :
    Good n fs := h
theorem takePayload_positional {ts} (h : Good n (Payload.positional ts)) :
    Good n ts := h
theorem takeModelEntry_set {i e s} (h : Good n (ModelEntry.set i e s)) :
    Good n e := h
theorem alias {t u} (h : Good n (Check.TypeName.alias t u)) : Good (n.home u) t := h

theorem formula {n : Focus} {f b u} (h : Good n (Check.Callable.formula f b u)) :
    Good (n.home u) f.body := h

theorem constType {c : Check.ConstDef} (h : Good n c) :
    Good (n.home c.unit) c.item.ty := h
theorem forImpl {u i} (h : Good n ((u,i) : Nat × ImplItem)) : Good (n.home u) i := h
theorem forType {t u} (h : Good n ((t,u) : TypeItem × Nat)) : Good (n.home u) t := h
theorem forStruct {t u} (h : Good n ((t,u) : StructItem × Nat)) : Good (n.home u) t := h
theorem forSpec {t u} (h : Good n ((t,u) : SpecItem × Nat)) : Good (n.home u) t := h

theorem defType {t : TypeItem} (h : Good n t) : Good n t.def_ := h
theorem defFields {t : StructItem} (h : Good n t) : Good n t.fields := h.1
theorem payload {c : CtorDecl} (h : Good n c) : Good n c.payload := h
theorem fieldTy {d : FieldDecl} (h : Good n d) : Good n d.ty := h
theorem argsImpl {i : ImplItem} (h : Good n i) : Good n i.tyArgs := h.1
theorem methods {i : ImplItem} (h : Good n i) : Good n i.items := h.2
theorem fnParams {f : FnItem} (h : Good n f) : Good n f.params := h.1
theorem fnRet {f : FnItem} (h : Good n f) : Good n f.ret := h.2.1
theorem specEntries {s : SpecItem} (h : Good n s) : Good n s.entries := h
theorem settings {m : Check.ResolvedModel} (h : Good n m) : Good (n.home 0) m.entries := h

theorem argValue {a : Arg} (h : Good n a) : Good n a.value := by cases a; exact h
theorem blockTail {b : _root_.Surface.Block} (h : Good n b) : Good n (Check.blockTail b) := by
  cases b
  exact h.unwrapBlock.2
theorem listOf {e : Expr} (h : Good n e) : Good n (Check.listOf e) := by
  unfold Check.listOf
  split
  · rename_i eq
    exact takeExprKind_seq (eq ▸ h.ofExpr)
  · exact cons h nil
theorem makeFn {ps r} : Good n (Check.Callable.fn ps r) := trivial
theorem makeAction {ps r} : Good n (Check.Callable.action ps r) := trivial

theorem hole : Good n (default : Expr) := .inl rfl
theorem blockDefault : Good n (default : _root_.Surface.Block) := .inr rfl
theorem emptyTy : Good n (default : TypeExpr) :=
  .source (fun _ => ⟨0,[],[],rfl,rfl⟩)
theorem headTy {p ts s} (h : Good n ts) : Good n (TypeExpr.mk (.path p ts) s) := AllowedAt.head h
theorem emptyArm : Good n (default : Arm) := hole
theorem emptyBinder : Good n (default : Binder) := hole

private theorem chainRest {op : BinaryOp} {x : Expr} {xs : List (Expr × Span)}
    (h : Good n x) (hs : Good n xs) : Good n (Check.chain.go op x xs) := by
  induction x, xs using Check.chain.go.induct op with
  | case1 _ _ _ _ _ same ih =>
    rw [Check.chain.go,ite_eq_left same]
    have sub := takeExprKind_binary h.ofExpr
    exact ih sub.1 (cons ⟨sub.2,trivial⟩ hs)
  | case2 _ _ _ _ _ diff =>
    rw [Check.chain.go,ite_eq_right diff]
    exact ⟨h,hs⟩
  | case3 _ _ other => rw [Check.chain.go]; exact ⟨h,hs⟩; exact other

theorem chain {op l r s} (x : Good n l) (y : Good n r) :
    Good n (Check.chain op l r s) := chainRest x (cons ⟨y,trivial⟩ nil)

end Good

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
