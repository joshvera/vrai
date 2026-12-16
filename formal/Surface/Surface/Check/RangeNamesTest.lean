import Surface.Check.Expr

/-! D0.5 range names must survive leaving the unit that declared the type. -/
namespace Surface.Check.RangeNamesTest

private def initial : St :=
  -- The barrier unit imports a shareable module with `use leaf as b`.
  let names := ["N", "barrier::N", "leaf::N"]
  { model := default
    units := #[{ (default : SrcUnit) with uses := [("barrier", 1)] },
               { (default : SrcUnit) with pre := "barrier::", uses := [("b", 2)] },
               { (default : SrcUnit) with pre := "leaf::" }]
    consts := .ofList (names.map fun n => (n, default))
    constTys := .ofList (names.map fun n => (n, .int)) }

private def path (parts : List String) : Expr :=
  .mk (.path ⟨parts.map (⟨·, default⟩), default⟩) default

private def names : M (List String) := do
  let n := path ["N"]
  let one := Expr.mk (.int 1) default
  let range := fun hi => ty (.mk (.range one hi true) default)
  let root ← range n
  let barrier ← inUnit 1 (range n)
  let viaAlias ← inUnit 1 (range (path ["b", "N"]))
  let other ← inUnit 2 (range n)
  unless root == .range "1" "N" && barrier == .range "1" "barrier::N" &&
      other == .range "1" "leaf::N" && viaAlias == other do
    bad default "range keys changed"
  -- The block has the same key. It must not replace the first display name.
  let again ← inUnit 1 (range (.mk (.block (.mk [] n default)) default))
  unless again == barrier do bad default "lost the shared bound"
  let sum := Expr.mk (.binary .add n one) default
  let product := Expr.mk (.binary .mul sum (path ["b", "N"])) default
  let nested ← inUnit 1 (ty (.mk (.range (.mk (.unary .neg sum) default) product false) default))
  [root, barrier, other, viaAlias, again, nested].mapM showTy

#eval show IO Unit from do
  let (actual, _) ← IO.ofExcept ((names.run initial).mapError (·.msg))
  let expected := ["1..=N", "1..=barrier::N", "1..=leaf::N", "1..=leaf::N",
    "1..=barrier::N", "-(barrier::N + 1)..=((barrier::N + 1) * leaf::N) - 1"]
  unless actual == expected do throw (IO.userError s!"unexpected range names {actual}")

end Surface.Check.RangeNamesTest
