import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyExprContext

/-! F0019, #440. Check lexical restoration independently of translation. -/
open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr

#eval show Lean.CoreM Unit from do
  let proofs := [``exprPreserves, ``innerPreserves, ``probePreserves, ``armPreserves,
    ``Lexical.step, ``entryContext, ``stepContext, ``letContext, ``patternContext, ``Preserves.ctx]
  for thm in proofs do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on {ax}"
  IO.println s!"Verified {proofs.length} expression frame axiom reports"

namespace ExprFrames
open Surface

private def start : Check.St := {
  units := #[default], model := default, record := true, within := some "caller"
  body := { ctx := .fn, scopes := [[("x",.int,.none)]] }
}

private def path (x : String) (s : Span) : Surface.Path := ⟨[⟨x,s⟩],s⟩

private def shadow : Expr :=
  let x := Pattern.mk (.path (path "x" ⟨5,6⟩)) ⟨5,6⟩
  let y := Pattern.mk (.path (path "y" ⟨7,8⟩)) ⟨7,8⟩
  let pair := Expr.mk (.tuple [.mk (.bool true) ⟨12,16⟩,.mk (.int 1) ⟨17,18⟩]) ⟨11,19⟩
  let bind := Stmt.let_ (.mk (.tuple [x,y]) ⟨4,9⟩) none pair ⟨0,20⟩
  let tail := Expr.mk (.path (path "x" ⟨21,22⟩)) ⟨21,22⟩
  .mk (.block (.mk [bind] tail ⟨0,23⟩)) ⟨0,23⟩

private def checkCaller (s : Check.St) : IO Unit := do
  unless s.within == some "caller" && s.cur == start.cur && s.record && !s.staticOnly do
    throw <| IO.userError "the caller's owner, unit or recording modes changed"
  let .ok (some (.int,_),_) := (Check.lookup "x").run s
    | throw <| IO.userError "the nested binder hid the outer Int after scope exit"
  for name in ["y","(tuple)"] do
    let .ok (none,_) := (Check.lookup name).run s
      | throw <| IO.userError s!"{name} escaped the nested scope"
  unless s.tyAt.get? (s.cur,21,22) == some .bool do
    throw <| IO.userError "lost the inner Bool recording when restoring the caller"

#eval show IO Unit from do
  for check in [Check.exprAt 32 shadow none, Check.exprInnerAt 32 shadow none] do
    let (v,s) ← IO.ofExcept ((check.run start).mapError (·.msg))
    unless v.ty == .bool do throw <| IO.userError "the inner x did not shadow the caller's x"
    checkCaller s
  let bind := Pattern.mk (.path (path "x" ⟨5,6⟩)) ⟨5,6⟩
  let source := Expr.mk (.bool true) ⟨1,4⟩
  let tail := Expr.mk (.path (path "x" ⟨21,22⟩)) ⟨21,22⟩
  let arms := Expr.mk (.match_ source [.mk bind tail ⟨5,22⟩]) ⟨0,23⟩
  let (_,afterArm) ← IO.ofExcept (((Check.exprAt 32 arms none).run start).mapError (·.msg))
  checkCaller afterArm
  -- The action probe actually checks the receiver before returning none.
  let probe := Expr.mk (.method shadow ⟨"absent",⟨24,30⟩⟩ []) ⟨0,32⟩
  let .ok (none,s) := (Check.actionCallAt 32 probe).run start
    | throw <| IO.userError "expected a negative action probe"
  checkCaller s
  IO.println "Checked shadowing and retained writes across tuple lets, match arms and an action probe"

-- An atom is visible in a model constant. Neither an ordinary let nor
-- an action let makes it visible by introducing an unrelated local.
#eval show IO Unit from do
  let blue := path "blue" ⟨31,35⟩
  let e := Expr.mk (.path blue) ⟨31,35⟩
  let atoms := { start with
    types := #[⟨"Color",.atoms ["blue"]⟩]
    atoms := start.atoms.insert "blue" [(0,0)] }
  let model := { atoms with body := { ctx := .const true } }
  let .ok (v,_) := (Check.exprAt 32 e none).run model
    | throw <| IO.userError "failed to resolve an atom in a model constant"
  unless v.ty == .def_ 0 do throw <| IO.userError "wrong atom type"
  let localName := Pattern.mk (.path (path "y" ⟨5,6⟩)) ⟨5,6⟩
  let rhs := Expr.mk (.bool true) ⟨12,16⟩
  let stmt := Stmt.let_ localName none rhs ⟨0,20⟩
  let fn := Expr.mk (.block (.mk [stmt] e ⟨0,36⟩)) ⟨0,36⟩
  let action := { atoms with body := { ctx := .action } }
  let (_,z) ← IO.ofExcept (((Check.stepStmtAt 32 stmt).run action).mapError (·.msg))
  for (x,s) in [(fn,atoms),(e,z)] do
    let .error diag := (Check.exprAt 32 x none).run s
      | throw <| IO.userError "accepted a model atom after a callable let"
    unless diag.msg.contains "is an atom" do throw <| IO.userError diag.msg
  IO.println "Checked model atom visibility after function and action lets"

end ExprFrames
