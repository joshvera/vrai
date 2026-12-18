import Pipeline.Surface.Tr.Expr

/-! F0019, #524. Exercise the translated terms before closed map keys are quoted.
The parser only emits signed 64-bit Int literals. Graph inputs can also supply
MAX+1 and MAX+2 directly, and a statement-free block can expose the same term. -/

namespace Pipeline.Surface.Tr.FoldOverflow
open TypedTLA

private def cx : Cx := { st := { units := #[], model := default }, unit := 0, fn := "init" }
private def top : Int := 9223372036854775808
private def lit (n : Int) : SExpr := .mk (.int n) default
private def neg (x : SExpr) : SExpr := .mk (.unary .neg x) default

private def keysFail (lo : Int) (hi : SExpr) (ctx := cx) : Bool := Id.run do
  let .ok t := trAt 32 .empty (fun _ => none) ctx (.set .int)
    (.mk (.range (lit lo) hi false) default) | return false
  return evalM elabCfg .empty (fun _ => none) t.e == .err

#guard keysFail (top - 1) (neg (lit (-top)))
#guard keysFail (top - 1) (.mk (.block (.mk [] (lit top) default)) default)
#guard keysFail (top - 1) (lit (top + 1))
#guard keysFail (-top) (neg (lit top))

private def withConstant : Cx :=
  let st := { cx.st with
    resAt := cx.st.resAt.insert (0, 0, 0) (.const "K")
    tyAt := cx.st.tyAt.insert (0, 0, 0) .int
    consts := cx.st.consts.insert "K" ⟨default, 0, some (lit top), 0, false⟩ }
  { cx with st }

#guard keysFail (top - 1) (.mk (.path ⟨[⟨"K", default⟩], default⟩) default) withConstant

-- A representable final key cannot excuse overflow in its computation.
#guard show Bool from
  let key := Tm.sub (Tm.add (Tm.intLit (top - 1)) (Tm.intLit 1)) (Tm.intLit 1)
  !(closedElems (Φ := .empty) (Γ := fun _ => none) "maps" .int
    (setLit (Φ := .empty) (Γ := fun _ => none) .int [key]).e).isOk

private def bounds (lo hi : Int) : EvalRes :=
  let (l, h) := exclBounds (Φ := .empty) (Γ := fun _ => none) (Tm.intLit lo) (Tm.intLit hi)
  evalM elabCfg .empty (fun _ => none) (Tm.rangeSet l h).e

#guard bounds (-top) (-top) == .ok (.set [])
#guard bounds (top - 2) (top - 1) == .ok (.set [.int (top - 2)])
#guard bounds (top - 1) top == .err
#guard bounds top (-top) == .err

-- The checker interns both bounds before tyDom reads them. If MAX+1 is
-- keyed as MAX, the lower bound wins and the domain becomes a singleton.
private def recordedDomain (lo : Int) (hi : SExpr) : Option EvalRes := do
  let (ty, st) ← (_root_.Surface.Check.ty
    (.mk (.range (lit lo) hi false) default)).run cx.st |>.toOption
  let d ← (tyDom 32 .empty (fun _ => none) { cx with st } ty).toOption
  return evalM elabCfg .empty (fun _ => none) d.tm.e

#guard recordedDomain (top - 1) (lit top) == some .err
#guard recordedDomain (top - 1) (.mk (.block (.mk [] (lit top) default)) default) == some .err
#guard recordedDomain (top - 2) (lit (top - 1)) == some (.ok (.set [.int (top - 2)]))
#guard recordedDomain (-top) (lit (-top)) == some (.ok (.set []))

private def fixed (e : SExpr) (signed : Bool := true) (width : Nat := 8) :=
  let st := { cx.st with tyAt := cx.st.tyAt.insert (0, 0, 0) (.bv signed width) }
  tr 32 .empty (fun _ => none) { cx with st } e

private def bv (raw : String) : SExpr := .mk (.bitVec raw) default

#guard (fixed (bv "-128i8")).isOk
#guard (fixed (bv "1u8") false).isOk
-- A supplied graph can disagree with the suffix even when the digits fit.
#guard !(fixed (bv "1u8") false 16).isOk
#guard !(fixed (bv "1u8")).isOk
#guard !(fixed (bv "1i8junk")).isOk
#guard !(fixed (bv "256u8") false).isOk
#guard (fixed (bv "1_2u8") false).isOk
#guard !(fixed (bv "1__2u8") false).isOk
#guard !(fixed (bv "_12u8") false).isOk
#guard !(fixed (bv "12_u8") false).isOk
#guard show Bool from Id.run do
  let .ok t := fixed (neg (bv "-128i8")) | return false
  return evalM elabCfg .empty (fun _ => none) t.tm.e == .err
#guard (fixed (bv "18446744073709551615u64") false 64).isOk
#guard !(fixed (bv "18446744073709551616u64") false 64).isOk
#guard !(fixed (neg (bv "128i8"))).isOk
#guard (fixed (neg (lit 128))).isOk
#guard !(fixed (neg (lit 129))).isOk
#guard !(trAt 32 .empty (fun _ => none) cx (.bv .signed .w8) (lit 128)).isOk
#guard !(trAt 32 .empty (fun _ => none) cx (.bv .signed .w8) (neg (lit 129))).isOk

end Pipeline.Surface.Tr.FoldOverflow
