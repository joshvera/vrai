import Lean
import Pipeline.Surface.Tr.Families.Flat
import Pipeline.Surface.Tr.Families.RecordMatchModel

namespace Pipeline.Surface.Tr.Fragment.Families.Controls
open _root_.Surface TypedTLA

private def context : Cx :=
  let types : Array Check.TypeDef := #[⟨"R",.struct [⟨"x",.int⟩,⟨"y",.int⟩]⟩]
  let atTy : Std.HashMap (Nat × Nat × Nat) Check.Ty := {}
  let atTy := (atTy.insert (0,1,2) (.def_ 0)).insert (0,3,4) .int
  let atTy := (atTy.insert (0,5,6) .int).insert (0,7,8) (.option .int)
  let names : Std.HashMap (Nat × Nat × Nat) Check.Res := {}
  let st : Check.St :=
    { units := #[], model := default, types, tyAt := atTy,
      resAt := names.insert (0,9,10) (.local_ "payload") }
  { st, unit := 0, fn := "next", self := some "self", locals := [("x","localX")] }

private def lit (n : Int) : SExpr := .mk (.int n) ⟨3,4⟩
private def ident (key : String) : Ident := ⟨key,⟨9,10⟩⟩
private def path (key : String) : _root_.Surface.Path := ⟨[ident key],⟨9,10⟩⟩
private def record (xs : Records.Entries) (base : Option SExpr := none) : SExpr :=
  .mk (.struct (path "R") [] xs base) ⟨1,2⟩
private def arm (pat : _root_.Surface.PatternKind) (e : SExpr) : _root_.Surface.Arm :=
  .mk (.mk pat ⟨3,4⟩) e ⟨3,6⟩
private def casesOf (s : SExpr) (arms : List _root_.Surface.Arm) : SExpr :=
  .mk (.match_ s arms) ⟨5,6⟩

private def observe (e : SExpr) (expected : Val) (self : Val := .inr (.int 41)) : IO Unit := do
  let Δ : TyEnv := fun x => if x == "self" then some (.sum .bool .int) else some .int
  let η : ValEnv := fun x => if x == "self" then some self else some (.int 12)
  match tr 1000 .empty Δ context e with
  | .error msg => throw <| IO.userError msg
  | .ok t =>
    unless evalM { ints := .checked64 } .empty η t.tm.e == .ok expected do
      throw <| IO.userError s!"record or match result differed from {repr expected}"

#eval show IO Unit from do
  let x := ident "x"
  let y := ident "y"
  let original := record [(y,some (lit 2)),(x,some (lit 1))]
  observe original (.pair (.int 1) (.int 2))
  observe (record [(x,some (lit 2)),(y,some (lit 1))]) (.pair (.int 2) (.int 1))
  observe (record [(x,none)] (some original)) (.pair (.int 12) (.int 2))
  let one := arm (.int 1) (lit 7)
  let fallback := arm .wild (lit 9)
  observe (casesOf (lit 1) [one,fallback]) (.int 7)
  observe (casesOf (lit 1) [fallback,one]) (.int 9)
  observe (casesOf (lit 2) [one,fallback]) (.int 9)
  let either := arm (.or [.mk (.int 1) default,.mk (.int 2) default]) (lit 8)
  observe (casesOf (lit 2) [either,fallback]) (.int 8)
  let arg := path "payload"
  let someArm := arm (.positional (path "Some") [.mk (.path arg) default])
    (.mk (.path arg) ⟨9,10⟩)
  let opt : SExpr := .mk .selfValue ⟨7,8⟩
  observe (casesOf opt [someArm,fallback]) (.int 41)
  observe (casesOf opt [someArm,fallback]) (.int 9) (.inl (.bool false))
  observe (casesOf opt [fallback,someArm]) (.int 9)
  let nested := arm (.positional (path "Some") [.mk (.int 41) default]) (lit 3)
  observe (casesOf opt [nested,fallback]) (.int 3)
  observe (casesOf opt [nested,fallback]) (.int 9) (.inr (.int 40))
  IO.println "Verified 12 record and match results"

#eval show Lean.CoreM Unit from do
  let names := [``Records.Row.types, ``Records.fields, ``Records.construct, ``Records.update,
    ``Records.computed, ``Matching.Bound.sound, ``Matching.Ordered.sound, ``Matching.sequential,
    ``Matching.wildcard, ``Matching.integer, ``Matching.flatArms, ``Matching.flat, ``Matching.retry,
    ``RecordMatch.Body.sound, ``RecordMatch.Arms.sound, ``RecordMatch.Next.sound, ``RecordMatch.sound,
    ``RecordMatch.complete, ``RecordMatch.excluded]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} record and match axiom reports"

end Pipeline.Surface.Tr.Fragment.Families.Controls
