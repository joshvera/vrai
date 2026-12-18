import Surface.Check.Expr

/-! Check the differential's additional typing rules on both sides of the proof boundary. -/
namespace Surface.Check.StaticTest

private def accepts (e : Expr) (want result : Option Ty) (wide : Bool) : Bool :=
  match (expr e want).run { model := default, units := #[default], staticOnly := wide } with
  | .ok (v, _) => result == some v.ty
  | .error _ => result.isNone

private def method (e : Expr) (name : String) (args : List Expr := []) : Expr :=
  .mk (.method e ⟨name, default⟩ (args.map (.mk none ·))) default

#eval show IO Unit from do
  let n := Expr.mk (.int 1) default
  let b := Expr.mk (.bool true) default
  let decimal := fun raw => Expr.mk (.floatLit raw) default
  let edges := fun x => Expr.mk (.set [.mk (.tuple [n, x]) default]) default
  let rational := Expr.mk (.path ⟨[⟨"Rational", default⟩, ⟨"new", default⟩], default⟩) default
  let make := fun (args : List Expr) => Expr.mk (.call rational (args.map (.mk none ·))) default
  let add := fun x y => Expr.mk (.binary .add x y) default
  let sum := add (decimal "1.0f32") (decimal "2.0")
  let cases : List (Expr × Option Ty × Ty) := [
    (make [n, n], none, .rational),
    (add sum (decimal "3.0"), none, .float 32),
    (decimal "0.1", some .rational, .rational),
    (decimal "-1.5", some .rational, .rational),
    (decimal "-9223372036854775808.0", some .rational, .rational),
    (decimal "-1.0f32", none, .float 32),
    (decimal "2e+1", some (.float 32), .float 32),
    (decimal "1.0f16", none, .float 16),
    (.mk (.charLit 'O') default, none, .char),
    (method (.mk (.strLit "OK") default) "chars", none, .seq .char),
    (method n "to_rational", none, .rational),
    (method (edges n) "closure", none, .set (.tuple [.int, .int])),
    (method (edges n) "reachable" [n], none, .set .int)]
  for (e, want, t) in cases do
    unless accepts e want (some t) true && accepts e want none false do
      throw (IO.userError s!"static/proof boundary changed for {repr t}")
  let userType : St := { model := default, units := #[default], staticOnly := true,
                         names := .ofList [("Rational", .def_ 0)] }
  let named := TypeExpr.mk (.path ⟨[⟨"Rational", default⟩], default⟩ []) default
  let (found, _) ← IO.ofExcept (((ty named).run userType).mapError (·.msg))
  unless found == .def_ 0 do throw (IO.userError "scalar shadows a declared type")
  let invalid : List (Expr × Option Ty) := [
    (add sum (decimal "3.0f16"), none),
    (make [n], none), (make [n, b], none),
    (decimal "1.0f16", some .rational), (decimal "1.0f16", some (.float 32)),
    (decimal "9223372036854775808.0", some .rational),
    (decimal "-9223372036854775809.0", some .rational), (decimal "--1.5", none),
    (decimal "1e19", some .rational), (decimal "1e-19", some .rational),
    (decimal "1e39", some .rational), (decimal "1.2.3", none),
    (.mk (.binary .add (decimal "0.5f32") b) default, none),
    (method (edges b) "closure", none), (method (edges n) "closure" [n], none),
    (method (edges n) "reachable" [b], none)]
  for (e, want) in invalid do
    unless accepts e want none true do throw (IO.userError "ill-typed expression accepted")

-- The guard and body share this scope. An outer y must never satisfy
-- the requirement that every alternative introduces its own y.
#eval show IO Unit from do
  let y := Pattern.mk (.path ⟨[⟨"y", default⟩], default⟩) default
  let wild := Pattern.mk .wild default
  let pair := fun a b => Pattern.mk (.tuple [a, b]) default
  let either := fun a b => Pattern.mk (.or [a, b]) default
  let first := pair (.mk (.bool true) default) y
  let second := pair (.mk (.bool false) default)
  let check := fun (outer : Bool) alt => (do
    if outer then bind "y" .int
    let _ ← pattern (either first alt) (.tuple [.bool, .int]) none
    lookup "y" : M _).run { model := default, units := #[default] }
  for (outer, alt) in [(false, second wild), (true, second wild),
      (false, pair y wild), (false, second (either y wild))] do
    match check outer alt with
    | .error d => unless d.msg == "every alternative must bind y, with one type" do
        throw (IO.userError d.msg)
    | .ok _ => throw (IO.userError "accepted inconsistent or-pattern bindings")
  for alt in [second y, second (either y y)] do
    let .ok (some (.int, _), _) := check false alt |
      throw (IO.userError "lost a consistent or-pattern binding")

-- A { n: y } | B { n: y, n: _ } must not count a binding it discards.
#eval show IO Unit from do
  let n : Ident := ⟨"n", default⟩
  let y := Pattern.mk (.path ⟨[⟨"y", default⟩], default⟩) default
  let arm := fun tag fields => Pattern.mk (.named ⟨[⟨tag, default⟩], default⟩ fields false) default
  let ctor := fun tag => Ctor.mk tag [⟨"n", .int⟩]
  let st : St :=
    { model := default, units := #[default],
      types := #[⟨"V", .variant [ctor "A", ctor "B"]⟩] }
  let check := fun extra => (pattern (.mk (.or [arm "A" [(n, some y)],
    arm "B" ((n, some y) :: extra)]) default) (.def_ 0) none).run st
  let .ok _ := check [] | throw (IO.userError "rejected distinct field slots")
  for sub in [Pattern.mk .wild default, .mk (.bool false) default] do
    match check [(n, some sub)] with
    | .error d => unless d.msg == "field n is matched twice" do throw (IO.userError d.msg)
    | .ok _ => throw (IO.userError "accepted a repeated variant field")

end Surface.Check.StaticTest
