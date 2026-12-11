import Surface.Json
import Pipeline.Surface.Cli
import Pipeline.Surface.Erase
import Pipeline.Surface.Front

/-!
# `pipeline frontdiff`: `check`'s state type, laid out, against `elab`'s (F0019 S4e)

For every model of the corpus that both accept, `Front.lay` of the state type `check` gives
must be the state type of `elab`'s model (`Model.typeOf`), or one that `typeOf`'s defaulting
makes of it: `typeOf` reads a part of a type that no term of the model fixes (a constructor's
payload that the model never builds, say) as `bool`. A difference elsewhere means `lay` and
`elab` disagree on the layout.
-/

namespace Pipeline.Surface.Front

open Lean

/-- `e` is `c` with some parts read as `bool`. -/
def defaults : TTy → TTy → Bool
  | c, .bool => true
  | .pair a b, .pair a' b' | .sum a b, .sum a' b' | .map a b, .map a' b' =>
    defaults a a' && defaults b b'
  | .set a, .set a' | .seq a, .seq a' => defaults a a'
  | c, e => c == e

def frontdiff (graphs : String) : IO UInt32 := do
  let mut exact : Nat := 0
  let mut defaulted : Nat := 0
  let mut refused : Nat := 0
  let mut differ : List String := []
  for line in (← IO.FS.readFile graphs).splitOn "\n" do
    if line.all Char.isWhitespace then continue
    if (Json.parse line >>= (·.getObjVal? "error")).toOption.isSome then continue
    let g ← match Json.parse line >>= _root_.Surface.decodeGraph with
      | .ok g => pure g
      | .error e => throw (IO.userError s!"{graphs}: {e}")
    let some entry := g.files.head? | continue
    let .ok f := SurfaceErase.file entry.ast | refused := refused + g.lowered.length
    let deps := g.files.tail.filterMap fun sf => match SurfaceErase.file sf.ast with
      | .ok a => some ((sf.module.getD "").replace "/" "::", a)
      | .error _ => none
    for (m, rust) in g.lowered do
      if rust.isSome then continue
      let .ok st := run g m | refused := refused + 1
      let .ok r := elabFull f m defaultFuel deps | refused := refused + 1
      let .ok S := r.model.typeOf | refused := refused + 1
      match st.stateTy.bind (lay st layDepth) with
      | some L =>
        if L == S then exact := exact + 1
        else if defaults L S then defaulted := defaulted + 1
        else differ := s!"{entry.path} {m}: check {repr L}, elab {repr S}" :: differ
      | none => differ := s!"{entry.path} {m}: no layout of check's state type" :: differ
  IO.println (Json.mkObj [("exact", toJson exact), ("defaulted", toJson defaulted),
    ("not_compared", toJson refused), ("differ", toJson differ.length)]).compress
  for d in differ.reverse do IO.println d
  return if differ.isEmpty && exact > 0 then 0 else 1

end Pipeline.Surface.Front
