import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyGuardRecorded

/-! F0019, #440. Check the first failure in a selected root before
assuming that the remaining body translates. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout

section Bindings
open _root_.Surface
open BodyLimits.Failure

private def drawLet (dom : Expr) : Expr :=
  .mk (.call (.mk (.path ⟨[⟨"one_of",12,18⟩],⟨12,18⟩⟩) ⟨12,18⟩) [.mk none dom]) ⟨12,25⟩

private def drawName : Pattern := .mk (.path ⟨[⟨"x",5,6⟩],⟨5,6⟩⟩) ⟨5,6⟩

theorem drawBinder {c : BodyLimits.ScanCx} {ann : Option TypeExpr} {dom : Expr} :
    BindingIssue c true (.mk .wild ⟨5,6⟩) ann (drawLet dom) ⟨5,6⟩ .choiceName ∧
    BindingReady c true drawName none (drawLet dom) :=
  ⟨.name rfl rfl rfl,⟨fun _ _ => rfl,fun _ h => by contradiction⟩,none,.none⟩

theorem drawScope {c : BodyLimits.ScanCx} {te : TypeExpr} {dom : Expr}
    (missing : c.source.get = none) :
    BindingIssue c true drawName (some te) (drawLet dom) te.sp .annotationScope := by
  refine .annotation ⟨fun _ _ => rfl,fun _ h => by contradiction⟩ rfl (.scope ?_)
  rintro _ ⟨_,_,eq,_⟩
  rw [missing] at eq
  contradiction

theorem drawNat {c : BodyLimits.ScanCx} {te : TypeExpr} {dom : Expr}
    (fit : Fits c true te (drawLet dom) .nat) :
    BindingIssue c true drawName (some te) (drawLet dom) te.sp .natChoice :=
  .annotation ⟨fun _ _ => rfl,fun _ h => by contradiction⟩ rfl (.nat fit rfl)

theorem inheritedMethod {c : BodyLimits.ScanCx} {x : Expr} {q ann}
    (ty : BodyLimits.typed c x.sp = some (.set .bool))
    (recorded : BodyLimits.resolved c ⟨15,18⟩ = some (.fn "other")) :
    BindingIssue c true q ann (.mk (.method x ⟨"len",15,18⟩ []) ⟨10,20⟩) ⟨15,18⟩ .siteConflict := by
  refine .key rfl rfl ⟨rfl,.inr ⟨by rw [recorded]; rfl,?_⟩⟩
  simp only [inherited,Expr.k,ty]
  rfl

private def emptyContext : BodyLimits.ScanCx :=
  let st : Check.St := {units := #[default], model := default, record := true}
  { st, unit := 0, fn := "run", source := Thunk.mk fun _ => some st }

private def natName : TypeExpr := .mk (.path ⟨[⟨"Nat",7,10⟩],⟨7,10⟩⟩ []) ⟨7,10⟩

#eval show IO Unit from do
  let dom := Expr.mk (.set [.mk (.int 0) ⟨20,21⟩]) ⟨19,22⟩
  let tail := Expr.mk .selfValue ⟨27,31⟩
  let check := fun q t => suffix 1000 emptyContext 1000 true
    [.let_ q (some t) (drawLet dom) ⟨1,25⟩] tail
  let .error ⟨.limit .choiceName,0,_,⟨5,6⟩,_⟩ := check (.mk .wild ⟨5,6⟩) natName
    | throw <| IO.userError "a bad choice name should precede the Nat check"
  let .error ⟨.limit .natChoice,0,_,⟨7,10⟩,_⟩ := check drawName natName
    | throw <| IO.userError "a named draw should reach the Nat check"
  let .error ⟨.limit .annotationScope,0,_,⟨7,10⟩,_⟩ := check drawName
      (.mk (.path ⟨[⟨"Unknown",7,10⟩],⟨7,10⟩⟩ []) ⟨7,10⟩)
    | throw <| IO.userError "a missing annotation should stop at the type"
  let .ok () := check drawName (.mk (.path ⟨[⟨"Int",7,10⟩],⟨7,10⟩⟩ []) ⟨7,10⟩)
    | throw <| IO.userError "a named Int draw should reach the tail"
  IO.println "Checked choice name, scope and Nat refusal order"

end Bindings

#eval show Lean.CoreM Unit from do
  let names := [
    ``BodyLimits.Failure.BindingIssue.excludes, ``BodyLimits.Failure.bindingCases,
    ``BodyLimits.Failure.BindingIssue.rejects, ``drawBinder, ``drawScope, ``drawNat, ``inheritedMethod,
    ``guardFailure, ``RequestLimit.rejects, ``visitFailure, ``guardReads]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} body visit axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
