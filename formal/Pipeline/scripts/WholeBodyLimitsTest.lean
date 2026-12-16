import Pipeline.Surface.Tr.Model

/-! Graph-level controls for #440. Demand a successful recording check even
for the negative cases. The messages pin current behavior, not the definition
of a source limit. -/
namespace WholeBodyLimits
open Surface

private def ident (x : String) (lo : Nat) : Ident := ⟨x, lo, lo + x.utf8ByteSize⟩
private def path (x : String) (lo : Nat) : Path := ⟨[ident x lo], (ident x lo).span⟩
private def ty (x : String) (lo : Nat) : TypeExpr :=
  .mk (.path (path x lo) []) (ident x lo).span
private def ref (x : String) (lo : Nat) : Expr :=
  .mk (.path (path x lo)) (ident x lo).span

private def entry (x : String) (o : Nat) : ModelEntry :=
  let sp : Span := ⟨o + 8, o + 15 + x.length⟩
  .set (ident x o) (.mk (.path ⟨[ident "State" (o + 8), ident x (o + 15)], sp⟩) sp) ⟨o, sp.hi + 1⟩

-- State { x: value } or State { x }, followed by the identity action.
private def graph (field : TypeExpr) (value : Option Expr) (decls : List Item := []) : Graph :=
  let init : FnItem := ⟨false, .action, ident "init" 80, none, [], ty "State" 90,
    .mk [] (.mk (.struct (path "State" 101) [] [(ident "x" 110, value)] none)
      ⟨101, 171⟩) ⟨99, 174⟩, ⟨75, 174⟩, []⟩
  let next : FnItem := ⟨false, .action, ident "next" 185, some ⟨.move, 190, 194⟩, [],
    ty "State" 199, .mk [] (.mk .selfValue ⟨210, 214⟩) ⟨208, 216⟩, ⟨178, 216⟩, []⟩
  let items : List Item := decls ++ [
    .struct ⟨ident "State" 33, [], [⟨ident "x" 41, field, ⟨41, 60⟩⟩], [], ⟨26, 62⟩⟩,
    .impl { ty := ident "State" 68, typeParams := [], traitPath := none, traitArgs := [],
            tyArgs := [], span := ⟨63, 218⟩, items := [init, next] },
    .model ⟨ident "demo" 225, none, [entry "init" 232, entry "next" 260], ⟨219, 290⟩⟩]
  ⟨"limits.spock", ".", ["demo"], [("demo", none)], [⟨"limits.spock", some "limits", ⟨items⟩⟩]⟩

private def binder (seq : Bool) : Binder :=
  let xs : List Expr := [.mk (.int 1) ⟨132, 133⟩]
  let dom := Expr.mk (if seq then .seq xs else .set xs) ⟨130, 140⟩
  .mk (.mk (.path (path "i" 125)) ⟨125, 126⟩) (.in_ dom) ⟨125, 143⟩

private def sum (seq : Bool) : Expr :=
  .mk (.quant .sum [binder seq] (.mk [] (ref "i" 150) ⟨148, 153⟩)) ⟨115, 160⟩

private def setOf (bs : List Binder) : Expr :=
  .mk (.setOf (.mk (.int 1) ⟨117, 118⟩) bs none) ⟨115, 160⟩

private def typeAt (lo hi : Nat) (t : Check.Ty) (st : Check.St) : Bool :=
  st.tyAt.get? (0, lo, hi) == some t

private def constantAt (lo : Nat) (st : Check.St) : Bool :=
  match st.resAt.get? (0, lo, lo + 1) with
  | some (.const _) => true
  | _ => false

private def observe (label : String) (g : Graph) (recorded : Check.St → Bool)
    (expected : Option String := none) : IO Unit := do
  match Check.checkModel g "demo" true with
  | .error d => throw <| IO.userError s!"{label} checker rejected {d.msg}"
  | .ok st =>
    unless recorded st do throw <| IO.userError s!"{label} missing checker evidence"
    match Pipeline.Surface.Tr.trModel st, expected with
    | .ok _, none => pure ()
    | .ok _, some wanted => throw <| IO.userError s!"{label} translated, expected {wanted}"
    | .error reason, wanted =>
      unless some reason == wanted do
        throw <| IO.userError s!"{label} got {reason}, expected {wanted}"

#eval show IO Unit from do
  let int := ty "Int" 45
  let seq := TypeExpr.mk (.path (path "Seq" 45) [ty "Int" 49]) ⟨45, 53⟩
  let set := TypeExpr.mk (.path (path "Set" 45) [ty "Int" 49]) ⟨45, 53⟩
  let map := TypeExpr.mk (.path (path "Map" 45) [ty "Int" 49, ty "Int" 54]) ⟨45, 58⟩
  observe "set sum" (graph int (some (sum false))) (typeAt 130 140 (.set .int))
  observe "sequence sum" (graph int (some (sum true))) (typeAt 130 140 (.seq .int))
    (some "translator: a sum's domain is not a set")
  let decls := [Item.const ⟨ident "x" 6, ty "Int" 9, some (.mk (.int 7) ⟨15, 16⟩), ⟨0, 17⟩⟩]
  observe "explicit constant" (graph int (some (ref "x" 115)) decls) (constantAt 115)
  observe "implicit constant" (graph int none decls) (constantAt 110)
    (some "translator: no local x for the field")
  let emptySeq := Expr.mk (.seq []) ⟨115, 117⟩
  let emptySet := Expr.mk (.set []) ⟨115, 117⟩
  observe "empty sequence" (graph seq (some emptySeq)) (typeAt 115 117 (.seq .int))
  observe "empty sequence at Int" (graph int (some emptySeq)) (typeAt 115 117 .int)
    (some "translator: a sequence literal not of a sequence type")
  observe "empty set" (graph set (some emptySet)) (typeAt 115 117 (.set .int))
  observe "empty map" (graph map (some emptySet)) (typeAt 115 117 (.map .int .int))
  observe "empty set at Int" (graph int (some emptySet)) (typeAt 115 117 .int)
    (some "translator: a set literal not of a set type")
  observe "one binder" (graph set (some (setOf [binder false]))) (typeAt 115 160 (.set .int))
  observe "zero binders" (graph set (some (setOf []))) (typeAt 115 160 (.set .int))
    (some "translator: a set comprehension without a binder")
  IO.println "Checked four whole-body translation limits"

end WholeBodyLimits
