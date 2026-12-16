import Surface.Json
import Pipeline.Surface.Erase

/-! F0019. A successful graph decode must not turn unsupported syntax into a compact proof input. -/
namespace SurfaceJsonTest

open Surface

private def checks : Except String Unit := do
  let sp : Span := ⟨3, 7⟩
  let n : Ident := ⟨"x", sp⟩
  let one : Expr := .mk (.int 1) sp
  let two : Expr := .mk (.int 2) sp
  -- The parser sends Float as a string, even when the suffix determines its type.
  let literals : List ExprKind := [.floatLit "0.10f32", .charLit 'λ', .strLit "OK"]
  for k in literals do
    let raw := encExpr (.mk k sp)
    let value ← decodeExpr raw
    unless (encExpr value).compress == raw.compress do throw "scalar literal round trip"
    if (SurfaceErase.expr value).isOk then throw "unsupported scalar literal erased"
  let .floatLit "0.10f32" ← decodeExprKind "Float" (.str "0.10f32")
    | throw "float spelling lost"
  if (decodeExprKind "Float" (jint 1)).isOk then throw "numeric Float payload accepted"
  for bad in ["", "ab"] do
    if (decodeExprKind "Char" (.str bad)).isOk then throw "invalid Char length accepted"
  let arm : Arm := .mk (.mk .wild sp) one sp
  let fallback : Arm := .mk (.mk .wild sp) two sp
  let cond : Expr := .mk (.bool false) sp
  let guarded : Expr := .mk (.guardedMatch one [(arm, some cond), (fallback, none)]) sp
  let j := encExpr guarded
  let decoded ← decodeExpr j
  let .mk (.guardedMatch _ [(_, some (.mk (.bool false) _)), (_, none)]) _ := decoded
    | throw "lost false guard or changed arm order"
  unless (encExpr decoded).compress == j.compress do throw "guard round trip"
  let .error "Unsupported: guarded match" := SurfaceErase.expr decoded
    | throw "guarded match reached compact syntax"
  let plain ← decodeExpr (encExpr (.mk (.match_ one [arm, fallback]) sp))
  unless (SurfaceErase.expr plain).isOk do throw "unguarded match refused"
  let bad := (encArm (arm, none)).setObjVal! "guard" (.bool true)
  if (decodeArm bad).isOk then throw "malformed guard accepted"

  let ty : TypeExpr := .mk (.tuple []) sp
  let f ← decodeTypeExpr (encTypeExpr (.mk (.fnType [ty] ty) sp))
  let .mk (.fnType [_] _) _ := f | throw "lost function type"
  if (SurfaceErase.typeExpr f).isOk then throw "function type erased"
  let t ← decodeExpr (encExpr (.mk (.try_ one) sp))
  let .mk (.try_ _) _ := t | throw "lost try"
  if (SurfaceErase.expr t).isOk then throw "try erased"
  let values : List TestValue := [.str "ok" sp, .int (-1) sp, .bool false sp,
    .path ⟨[n], sp⟩, .call n ⟨[n], sp⟩ sp, .map [(n, .int 2 sp)] sp]
  let testJson := encItem (.test ⟨n, some n, [⟨n, .list values sp, sp⟩], sp⟩)
  let testItem ← decodeItem testJson
  unless (encItem testItem).compress == testJson.compress do throw "test declaration round trip"
  if (SurfaceErase.item testItem).isOk then throw "test declaration erased"

  let typed : ClosureParam := .mk (.mk (.path ⟨[n], sp⟩) sp) (some ty) sp
  let mixed := encExpr (.mk (.lambda .fn [typed, .mk (.mk .wild sp) none sp] none one) sp)
  let fromMixed ← decodeExpr mixed
  unless (encExpr fromMixed).compress == mixed.compress do throw "mixed closure parameters"
  if (SurfaceErase.expr fromMixed).isOk then throw "inferred parameter erased"
  let pipe ← decodeExpr (encExpr (.mk (.lambda .pipe [typed] none one) sp))
  unless (SurfaceErase.expr pipe).isOk do throw "compact named closure refused"
  let annotated ← decodeExpr (encExpr (.mk (.lambda .fn [typed] (some ty) one) sp))
  if (SurfaceErase.expr annotated).isOk then throw "return annotation erased"

#eval show IO Unit from IO.ofExcept checks

end SurfaceJsonTest
