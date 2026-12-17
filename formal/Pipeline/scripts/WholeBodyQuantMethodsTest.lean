import Pipeline.Surface.Tr.Whole.Records.BodyQuantMethods

/-! F0019, #440. Method and maps scans use the name span, not the
enclosing expression span. Exercise their two independent charges. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant.MethodTest
open _root_.Surface BodyLimits

private def context : ScanCx :=
  let st : Check.St := {
    units := #[default], model := default
    resAt := Std.HashMap.ofList [((0,1,2),.local_ "m")],
    tyAt := Std.HashMap.ofList [((0,1,2),.map .bool .int)] }
  { st, unit := 0, fn := "f", key := "f", source := Thunk.mk fun _ => some st }

private def inheritAt (lo hi : Nat) : ScanCx :=
  { context with st.resAt := context.st.resAt.insert (0,lo,hi) (.fn "other") }

private def key : Expr := .mk (.bool true) ⟨17,21⟩
private def probe (name : String) (args : List Arg) : Expr :=
  let r := Expr.mk (.path ⟨[⟨"m",1,2⟩],1,2⟩) ⟨1,2⟩
  .mk (.method r ⟨name,3,15⟩ args) ⟨1,22⟩

private def maps (args : List Arg) : Expr :=
  .mk (.call (.mk (.path ⟨[⟨"maps",3,7⟩],3,7⟩) ⟨2,8⟩) args) ⟨1,22⟩

#eval show IO Unit from do
  let one := [Arg.mk none key]
  let call := probe "contains_key" one
  let .ok () := boundVisit (inheritAt 1 22) 4 call
    | throw (IO.userError "the enclosing resolution changed a valid map probe")
  let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := boundVisit context 3 call
    | throw (IO.userError "missing receiver charge")
  let .error ⟨.limit .bodyFuel,_,_,⟨17,21⟩,_⟩ := boundVisit context 4
      (probe "contains_key" [.mk none (.mk (.unary .not key) ⟨16,21⟩)])
    | throw (IO.userError "missing key charge")
  let .error ⟨.limit .siteConflict,_,_,⟨3,15⟩,_⟩ := boundVisit (inheritAt 3 15) 4 call
    | throw (IO.userError "the builtin inherited a declaration")
  let .error ⟨.missingRecord,_,_,⟨3,15⟩,_⟩ := boundVisit (inheritAt 3 15) 4 (probe "contains" one)
    | throw (IO.userError "declared contains did not enter invocation")
  for e in [probe "contains" one,probe "contains_key" [],probe "contains_key" (one ++ one)] do
    let .error ⟨.limit .unclassifiedIntrinsic,_,_,⟨3,15⟩,_⟩ := boundVisit context 8 e
      | throw (IO.userError "unexpected builtin method or arity")
  let keys := Expr.mk (.set [key]) ⟨16,22⟩
  let vals := Expr.mk (.set [.mk (.int 1) ⟨10,11⟩]) ⟨9,12⟩
  let pair := maps [.mk none keys,.mk none vals]
  let .ok () := boundVisit (inheritAt 2 8) 6 pair
    | throw (IO.userError "the callee span changed a valid maps call")
  let .error ⟨.limit .bodyFuel,_,_,_,_⟩ := boundVisit context 5 pair
    | throw (IO.userError "missing maps domain charge")
  let .error ⟨.limit .siteConflict,_,_,⟨3,7⟩,_⟩ := boundVisit (inheritAt 3 7) 6 pair
    | throw (IO.userError "maps inherited a declaration at its path")
  let .error ⟨.limit .unclassifiedIntrinsic,_,_,⟨3,7⟩,_⟩ := boundVisit context 6 (maps one)
    | throw (IO.userError "maps accepted one argument")
  IO.println "Verified method and maps dispatch"

#eval show IO Unit from do
  let table := Expr.mk (.map [(key,.mk (.int 1) ⟨23,24⟩)]) ⟨16,25⟩
  let method := fun name label =>
    Expr.mk (.method table ⟨name,26,38⟩ [.mk label (.mk (.bool false) ⟨39,44⟩)]) ⟨16,45⟩
  let check := fun e => (Check.exprAt 32 e none).run context.st
  let .ok ({ty := .bool, ..},_) := check (method "contains_key" none)
    | throw (IO.userError "a positional map key should check as a Boolean probe")
  let .error _ := check (method "contains" none)
    | throw (IO.userError "contains unexpectedly checked without a declaration")
  let .error _ := check (method "contains_key" (some ⟨"key",39,42⟩))
    | throw (IO.userError "a named builtin key checked as positional")
  let keys := Expr.mk (.set [.mk (.bool true) ⟨10,14⟩]) ⟨9,15⟩
  let vals := Expr.mk (.set [.mk (.int 1) ⟨17,18⟩]) ⟨16,19⟩
  let .ok ({ty := .set (.map .bool .int), ..},_) :=
      check (maps [.mk none keys,.mk none vals])
    | throw (IO.userError "maps lost its key and value order")
  let .error _ := check (maps [.mk none keys,.mk none key])
    | throw (IO.userError "maps accepted a scalar second domain")
  IO.println "Verified checked collection calls"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant.MethodTest
