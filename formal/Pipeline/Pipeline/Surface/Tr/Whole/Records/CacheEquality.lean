import Surface.Check.Model

/-! Positive equality certificates for the source trees stored in checker
indexes. The syntax is mutually nested. A successful comparison supplies
actual Lean equality, including every span. On depth exhaustion refuse
selection. This comparison never defines or interns a type identity. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.Cache
open _root_.Surface

abbrev Cert (p : Prop) := Option (PLift p)
class Same (α : Type) where eq : (x y : α) → Cert (x = y)

instance (priority := low) [DecidableEq α] : Same α where
  eq x y := if h : x = y then some ⟨h⟩ else none

private def ap {f g : α → β} {x y : α} [Same α] (h : Cert (f = g)) : Cert (f x = g y) :=
  match h, Same.eq x y with
  | some ⟨a⟩, some ⟨b⟩ => some ⟨congr a b⟩
  | _, _ => none
private def one (f : α → β) [Same α] {x y : α} : Cert (f x = f y) := ap (some ⟨rfl⟩)
private def two (f : α → β → γ) [Same α] [Same β] {x y : α} {a b : β} : Cert (f x a = f y b) := ap (one f)
private def three (f : α → β → γ → δ) [Same α] [Same β] [Same γ] {x y : α} {a b : β} {c d : γ} :
    Cert (f x a c = f y b d) := ap (two f)

instance [Same α] [Same β] : Same (α × β) := ⟨fun _ _ => two Prod.mk⟩
instance [Same α] : Same (Option α) where
  eq
    | some _, some _ => one some
    | none,none => some ⟨rfl⟩
    | _, _ => none
private def lists [Same α] : (x y : List α) → Cert (x = y)
  | [], [] => some ⟨rfl⟩
  | x::xs, y::ys =>
    match Same.eq x y, lists xs ys with
    | some ⟨h⟩, some ⟨t⟩ => some ⟨congr (congrArg List.cons h) t⟩
    | _, _ => none
  | _, _ => none
instance [Same α] : Same (List α) := ⟨lists⟩

instance : Same Span := ⟨fun _ _ => two Span.mk⟩
instance : Same Ident := ⟨fun _ _ => two Ident.mk⟩
instance : Same Path := ⟨fun _ _ => two Path.mk⟩

section
deriving instance DecidableEq for UnaryOp, BinaryOp, Quant, ClosureStyle, FnKind, SelfMode

private def patterns (fuel : Nat) (a b : Pattern) : Cert (a = b) :=
  match fuel with
  | 0 => none
  | n+1 =>
    letI : Same Pattern := ⟨patterns n⟩
    letI : Same PatternKind := ⟨fun
      | .wild, .wild => some ⟨rfl⟩
      | .path .., .path .. => one PatternKind.path
      | .int .., .int .. => one PatternKind.int
      | .bitVec .., .bitVec .. => one PatternKind.bitVec
      | .bool .., .bool .. => one PatternKind.bool
      | .positional .., .positional .. => two PatternKind.positional
      | .named .., .named .. => three PatternKind.named
      | .tuple .., .tuple .. => one PatternKind.tuple
      | .or .., .or .. => one PatternKind.or
      | _, _ => none⟩
    match a,b with
    | .mk .., .mk .. => two Pattern.mk

instance : Same Pattern := ⟨patterns checkDepth⟩

mutual
private def types (fuel : Nat) (a b : TypeExpr) : Cert (a = b) :=
  match fuel with
  | 0 => none
  | n+1 =>
    letI : Same TypeExpr := ⟨types n⟩
    letI : Same Expr := ⟨expressions n⟩
    letI : Same TypeExprKind := ⟨fun
      | .path .., .path .. => two TypeExprKind.path
      | .anyTrait .., .anyTrait .. => two TypeExprKind.anyTrait
      | .fnType .., .fnType .. => two TypeExprKind.fnType
      | .tuple .., .tuple .. => one TypeExprKind.tuple
      | .range .., .range .. => three TypeExprKind.range
      | _, _ => none⟩
    match a,b with
    | .mk .., .mk .. => two TypeExpr.mk

private def blocks (fuel : Nat) (a b : Block) : Cert (a = b) :=
  match fuel with
  | 0 => none
  | n+1 =>
    letI : Same Expr := ⟨expressions n⟩
    letI : Same TypeExpr := ⟨types n⟩
    letI : Same Stmt := ⟨fun
      | .let_ .., .let_ .. => ap (three Stmt.let_)
      | .require .., .require .. => two Stmt.require
      | .requireLet .., .requireLet .. => three Stmt.requireLet
      | _, _ => none⟩
    match a,b with
    | .mk .., .mk .. => three Block.mk

private def expressions (fuel : Nat) (a b : Expr) : Cert (a = b) :=
  match fuel with
  | 0 => none
  | n+1 =>
    letI : Same Expr := ⟨expressions n⟩
    letI : Same TypeExpr := ⟨types n⟩
    letI : Same Block := ⟨blocks n⟩
    letI : Same AnyBody := ⟨fun
      | .arms .., .arms .. => one AnyBody.arms
      | .block .., .block .. => one AnyBody.block
      | _, _ => none⟩
    letI : Same Domain := ⟨fun
      | .in_ .., .in_ .. => one Domain.in_
      | .type .., .type .. => one Domain.type
      | _, _ => none⟩
    letI : Same Arg := ⟨fun | .mk .., .mk .. => two Arg.mk⟩
    letI : Same Arm := ⟨fun | .mk .., .mk .. => three Arm.mk⟩
    letI : Same Binder := ⟨fun | .mk .., .mk .. => three Binder.mk⟩
    letI : Same Param := ⟨fun | .mk .., .mk .. => three Param.mk⟩
    letI : Same ClosureParam := ⟨fun | .mk .., .mk .. => three ClosureParam.mk⟩
    letI : Same ExprKind := ⟨fun
      | .bool .., .bool .. => one ExprKind.bool
      | .int .., .int .. => one ExprKind.int
      | .floatLit .., .floatLit .. => one ExprKind.floatLit
      | .charLit .., .charLit .. => one ExprKind.charLit
      | .strLit .., .strLit .. => one ExprKind.strLit
      | .bitVec .., .bitVec .. => one ExprKind.bitVec
      | .path .., .path .. => one ExprKind.path
      | .genericPath .., .genericPath .. => three ExprKind.genericPath
      | .selfValue, .selfValue => some ⟨rfl⟩
      | .hole, .hole => some ⟨rfl⟩
      | .tuple .., .tuple .. => one ExprKind.tuple
      | .set .., .set .. => one ExprKind.set
      | .setOf .., .setOf .. => three ExprKind.setOf
      | .map .., .map .. => one ExprKind.map
      | .mapOf .., .mapOf .. => three ExprKind.mapOf
      | .seq .., .seq .. => one ExprKind.seq
      | .seqOf .., .seqOf .. => three ExprKind.seqOf
      | .struct .., .struct .. => ap (three ExprKind.struct)
      | .call .., .call .. => two ExprKind.call
      | .method .., .method .. => three ExprKind.method
      | .field .., .field .. => two ExprKind.field
      | .component .., .component .. => three ExprKind.component
      | .index .., .index .. => two ExprKind.index
      | .unary .., .unary .. => two ExprKind.unary
      | .binary .., .binary .. => three ExprKind.binary
      | .range .., .range .. => three ExprKind.range
      | .if_ .., .if_ .. => three ExprKind.if_
      | .match_ .., .match_ .. => two ExprKind.match_
      | .guardedMatch .., .guardedMatch .. => two ExprKind.guardedMatch
      | .try_ .., .try_ .. => one ExprKind.try_
      | .block .., .block .. => one ExprKind.block
      | .within .., .within .. => two ExprKind.within
      | .quant .., .quant .. => three ExprKind.quant
      | .any .., .any .. => two ExprKind.any
      | .random .., .random .. => three ExprKind.random
      | .closure .., .closure .. => two ExprKind.closure
      | .lambda .., .lambda .. => ap (three ExprKind.lambda)
      | _, _ => none⟩
    match a,b with
    | .mk .., .mk .. => two Expr.mk
end

instance : Same Expr := ⟨expressions checkDepth⟩
instance : Same TypeExpr := ⟨types checkDepth⟩
instance : Same Block := ⟨blocks checkDepth⟩
instance : Same Param := ⟨fun | .mk .., .mk .. => three Param.mk⟩
instance : Same Check.Ty := ⟨fun x y =>
  if h : x == y then some ⟨(Check.Ty.beq_iff_eq _ _).mp h⟩ else none⟩

private def opaqueTypes (fuel : Nat) (a b : Check.Opaque) : Cert (a = b) :=
  match fuel with
  | 0 => none
  | n+1 =>
    letI : Same Check.Opaque := ⟨opaqueTypes n⟩
    match a,b with
    | .none, .none => some ⟨rfl⟩
    | .iface .., .iface .. => one Check.Opaque.iface
    | .tuple .., .tuple .. => one Check.Opaque.tuple
    | _, _ => none
instance : Same Check.Opaque := ⟨opaqueTypes checkDepth⟩

instance : Same FieldDecl := ⟨fun _ _ => three FieldDecl.mk⟩
instance : Same Payload where
  eq
    | .none, .none => some ⟨rfl⟩
    | .positional .., .positional .. => one Payload.positional
    | .named .., .named .. => one Payload.named
    | _, _ => none
instance : Same CtorDecl := ⟨fun _ _ => three CtorDecl.mk⟩
instance : Same TypeDef where
  eq
    | .atoms, .atoms => some ⟨rfl⟩
    | .variant .., .variant .. => one TypeDef.variant
    | .alias .., .alias .. => one TypeDef.alias
    | _, _ => none
instance : Same TypeItem := ⟨fun _ _ => ap (three TypeItem.mk)⟩
instance : Same SelfParam := ⟨fun _ _ => two SelfParam.mk⟩
instance : Same FnItem := ⟨fun _ _ => ap (ap (ap (ap (ap (ap (three FnItem.mk))))))⟩
instance : Same StructItem := ⟨fun _ _ => ap (ap (three StructItem.mk))⟩
instance : Same Bound := ⟨fun _ _ => two Bound.mk⟩
instance : Same ImplItem := ⟨fun _ _ => ap (ap (ap (ap (ap (three ImplItem.mk)))))⟩
instance : Same ConstItem := ⟨fun _ _ => ap (three ConstItem.mk)⟩
instance : Same Refinement := ⟨fun _ _ => three Refinement.mk⟩
instance : Same ModelEntry where
  eq
    | .atoms .., .atoms .. => three ModelEntry.atoms
    | .const .., .const .. => three ModelEntry.const
    | .set .., .set .. => three ModelEntry.set
    | .spec .., .spec .. => two ModelEntry.spec
    | .refines .., .refines .. => two ModelEntry.refines
    | .type .., .type .. => ap (three ModelEntry.type)
    | _, _ => none
instance : Same SpecItem := ⟨fun _ _ => three SpecItem.mk⟩
instance : Same Check.Field := ⟨fun _ _ => two Check.Field.mk⟩
instance : Same Check.Ctor := ⟨fun _ _ => two Check.Ctor.mk⟩
instance : Same Check.DefKind where
  eq
    | .atoms .., .atoms .. => one Check.DefKind.atoms
    | .abstract, .abstract => some ⟨rfl⟩
    | .struct .., .struct .. => one Check.DefKind.struct
    | .variant .., .variant .. => one Check.DefKind.variant
    | _, _ => none
instance : Same Check.TypeDef := ⟨fun _ _ => two Check.TypeDef.mk⟩
instance : Same Check.ConstDef := ⟨fun _ _ => ap (ap (three Check.ConstDef.mk))⟩
instance : Same Check.BoundInfo := ⟨fun _ _ => ap (three Check.BoundInfo.mk)⟩
instance : Same Check.TypeName where
  eq
    | .def_ .., .def_ .. => one Check.TypeName.def_
    | .alias .., .alias .. => two Check.TypeName.alias
    | _, _ => none
instance : Same Check.Callable where
  eq
    | .fn .., .fn .. => two Check.Callable.fn
    | .action .., .action .. => two Check.Callable.action
    | .formula .., .formula .. => three Check.Callable.formula
    | _, _ => none
end

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.Cache
