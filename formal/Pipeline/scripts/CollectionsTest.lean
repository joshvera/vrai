import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Collections.Set
import Pipeline.Surface.Tr.Collections.Map
import Pipeline.Surface.Tr.Collections.Sequence

/-! F0019 / #249. Check translator success and typed results, including errors,
in a scope with an outer x = 12 shadowed by the comprehension. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Collections.Controls
open _root_.Surface TypedTLA Domains
open Witness (ident path ref)

private def table : Check.St :=
  { units := #[], model := ⟨Witness.model.name, Witness.model.span, Witness.model.entries⟩
    types := #[⟨"S", Capture.state⟩]
    patTy := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty).insert (0,4,5) .int
    resAt := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Res).insert (0,40,41) (.local_ "x")
    tyAt := (((∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty).insert (0,0,90) (.set .int)).insert
      (0,0,91) (.map .int .int)).insert (0,0,92) (.seq .int) }

private def schema : Schema := ⟨"S", [], [("n", .int)]⟩
private def ctx := (Capture.stepCx table).bind "x"
private def outer := Γ.extend "step.x" .int
private def inner := outer.extend "step.x" .int
private def ρ : Locals := ("x", .scalar (.int 12)) :: receiver "n" 0
private def η := (targetEnv 0).extend "step.x" (.int 12)
private def top : Int := 9223372036854775807
private def lit (i : Int) : SExpr := .mk (.int i) ⟨44,63⟩
private def x := ref "x" 40
private def v : Tm .empty inner .int := varTerm (x := "step.x") (by rfl)
private def keys3 : Interval :=
  ⟨ident "x" 4, ⟨4,5⟩, ⟨4,5⟩, .minus 1 ⟨10,11⟩ ⟨9,11⟩, .lit 1 ⟨28,29⟩,
    true, ⟨9,29⟩, ⟨4,29⟩⟩
private def expr (op : _root_.Surface.BinaryOp) (a b : SExpr) : SExpr := .mk (.binary op a b) ⟨40,63⟩
private def add := expr .add x (lit top)
private def keep := expr .lt x (lit 1)
private def addTerm := Tm.add v (Tm.intLit top)

local macro "sites" : tactic => `(tactic|
  simp [Std.HashMap.getElem_insert, Std.HashMap.getElem?_insert, bvAt, Cx.tyAtRec, Cx.patTyRec, Cx.resAtRec, ctx, Capture.stepCx, Cx.bind,
    Cx.bindVar, table, add, expr, x, lit, ref, path, ident, _root_.Surface.Expr.sp, keys3,
    Interval.pat, Endpoint.expr, show "x".utf8ByteSize = 1 from rfl])

private theorem layout : Layout schema 0 ctx "n" := ⟨rfl, ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩
private theorem env : RelatedEnv "n" ctx ρ η :=
  (RelatedEnv.start "n" 0 table).extend (x := "x") (by decide) (by decide) 12
private theorem domain : Derivation schema 0 "n" ctx outer 5 keys3 :=
  derive layout ⟨by decide, by decide, by sites, by sites, by sites, rfl, rfl⟩
private theorem setSite : ctx.tyAt ⟨0,90⟩ = .ok (.set .int) := by
  have ty : ctx.tyAtRec ctx.unit ⟨0,90⟩ = some (.set .int) := by sites
  simp only [Cx.tyAt, Cx.checkTy, ty]
  rfl
private theorem mapSite : ctx.tyAt ⟨0,91⟩ = .ok (.map .int .int) := by
  have ty : ctx.tyAtRec ctx.unit ⟨0,91⟩ = some (.map .int .int) := by sites
  simp only [Cx.tyAt, Cx.checkTy, ty]
  rfl
private theorem seqSite : ctx.tyAt ⟨0,92⟩ = .ok (.seq .int) := by
  have ty : ctx.tyAtRec ctx.unit ⟨0,92⟩ = some (.seq .int) := by sites
  simp only [Cx.tyAt, Cx.checkTy, ty]
  rfl

private theorem readX {d k : Nat} :
    Number 0 (ctx.bind "x") "n" inner (d+1) (k+2) x v :=
  .read (ident "x" 40) (by sites) rfl rfl

private theorem sum {k : Nat} :
    Number 0 (ctx.bind "x") "n" inner 3 (k+5) add addTerm :=
  .op _ true readX (.lit top (by sites)) (by sites) (by sites)

private theorem limited :
    Image schema 0 "n" ctx outer 3 5 keys3 (some keep) add (Tm.lt v (Tm.intLit 1)) addTerm :=
  project domain (.test (.lt _ readX (.lit 1 (by sites)) (by sites) (by sites))) (sum (k := 3))

private theorem constant :
    Image schema 0 "n" ctx outer 3 5 keys3 none (lit 7) (Tm.boolLit true) (Tm.intLit 7) :=
  project domain .all (.lit 7 (by sites))

def Produces {ty : Ty} (fuel : Nat) (e : SExpr) (out : EvalRes) : Prop :=
  ∃ t : Tm .empty outer ty, tr fuel .empty outer ctx e = .ok ⟨ty,t⟩ ∧ evalM elabCfg .empty η t.e = out

private theorem observe {α : Type} {ty : Ty} {n : Nat} {e : SExpr} {t : Tm .empty outer ty}
    {source : Locals → Option α} {encode : α → Val} {out : EvalRes}
    (h : Built "n" ctx outer n e t source encode) (eq : result encode (source ρ) = out) :
    Produces (ty := ty) n e out := by
  refine ⟨t, ?_, (h.evaluate env).trans eq⟩
  have spec := h.translate
  apply okOfWp
  mvcgen [spec] <;> trivial

def At (ty : Ty) (fuel : Nat) (e : SExpr) (out : EvalRes) : Prop :=
  ∃ t : Tm .empty outer ty, trAt fuel .empty outer ctx ty e = .ok t ∧ evalM elabCfg .empty η t.e = out

private def set (e : SExpr) (f : Option SExpr) : SExpr := .mk (.setOf e [keys3.binder] f) ⟨0,90⟩
private def dict (e : SExpr) := mapExpr keys3 e (ident "x" 2) ⟨2,3⟩ ⟨2,3⟩ ⟨0,91⟩
private def has (q : Int) (e : SExpr) : SExpr := .mk (.binary .in_ (lit q) e) ⟨0,99⟩
private def idx (e q : SExpr) : SExpr := .mk (.index e q) ⟨0,99⟩

theorem sameImage :
    Produces (ty := .set .int) 11 (set (lit 7) none) (.ok (.set [.int 7])) ∧
    Produces (ty := .map .int .int) 10 (dict (lit 7))
      (.ok (.map [(.int (-1), .int 7), (.int 0, .int 7), (.int 1, .int 7)])) :=
  ⟨observe (Collections.setOf constant setSite) rfl,
   observe (mapOf constant (x := ident "x" 2) rfl mapSite ⟨2,3⟩ ⟨2,3⟩) rfl⟩

theorem filtered :
    Produces (ty := .set .int) 11 (set add (some keep))
      (.ok (.set [.int 9223372036854775806, .int 9223372036854775807])) ∧
    Produces (ty := .set .int) 11 (set add none) .err ∧
    Produces (ty := .map .int .int) 10 (dict add) .err := by
  have all := project domain .all (sum (k := 3))
  exact ⟨observe (Collections.setOf limited setSite) rfl,
    observe (Collections.setOf all setSite) rfl,
    observe (mapOf all (x := ident "x" 2) rfl mapSite ⟨2,3⟩ ⟨2,3⟩) rfl⟩

theorem failedFilter :
    Produces (ty := .set .int) 11 (set (lit 7) (some (expr .lt add (lit top)))) .err := by
  have body : Number 0 (ctx.bind "x") "n" inner 3 8 (lit 7) (Tm.intLit 7) := .lit 7 (by sites)
  have test : Guard 0 (ctx.bind "x") "n" inner 3 8 (expr .lt add (lit top))
      (Tm.lt addTerm (Tm.intLit top)) :=
    .lt _ (.op _ true readX (.lit top (by sites)) (by sites) (by sites))
      (.lit top (by sites)) (by sites) (by sites)
  exact observe (Collections.setOf (project domain (.test test) body) setSite) rfl

private theorem member (i : Int) :
    At .bool 14 (has i (set add (some keep)))
      (result Val.bool (contains (image schema 3 keys3 (some keep) add ρ keys3.values)
        (number schema 3 (lit i) ρ))) := by
  have arg : Number 0 ctx "n" outer 3 10 (lit i) (Tm.intLit i) := .lit i (by sites)
  obtain ⟨u, tr, ev⟩ := membership (outer := ⟨0,99⟩) layout limited setSite
    (q := lit i) (by sites) (by sites; rfl) arg
  exact ⟨u,tr,ev env⟩

theorem membershipCases :
    At .bool 14 (has top (set add (some keep))) (.ok (.bool true)) ∧
    At .bool 14 (has 0 (set add (some keep))) (.ok (.bool false)) :=
  ⟨member top, member 0⟩

private theorem keyAt (i : Int) :
    At .int 12 (idx (dict (lit 7)) (lit i))
      (result Val.int (lookup (entries schema 3 keys3 (lit 7) ρ) (number schema 3 (lit i) ρ))) := by
  have arg : Number 0 ctx "n" outer 3 9 (lit i) (Tm.intLit i) := .lit i (by sites)
  obtain ⟨u, tr, ev⟩ := mapLookupAt layout constant (x := ident "x" 2) rfl mapSite
    ⟨2,3⟩ ⟨2,3⟩ ⟨0,99⟩ arg
  exact ⟨u,tr,ev env⟩

theorem lookupCases :
    At .int 12 (idx (dict (lit 7)) (lit 1)) (.ok (.int 7)) ∧
    At .int 12 (idx (dict (lit 7)) (lit 2)) .err := ⟨keyAt 1,keyAt 2⟩

private def ns := [lit 9, lit 4, lit 9]
private def seq (es : List SExpr) : SExpr := .mk (.seq es) ⟨0,92⟩
private def minusOne : SExpr := .mk (.unary .neg (lit 1)) ⟨43,63⟩

private theorem atPos {q : SExpr} {t : Tm .empty outer .int}
    (arg : Number 0 ctx "n" outer 3 7 q t) :
    At .int 10 (idx (seq ns) q)
      (result Val.int (position (some [9,4,9]) (number schema 3 q ρ))) := by
  have items : Items 0 ctx "n" outer 3 7 ns [Tm.intLit 9, Tm.intLit 4, Tm.intLit 9] :=
    .cons (.lit 9 (by sites)) (.cons (.lit 4 (by sites)) (.cons (.lit 9 (by sites)) .nil))
  obtain ⟨u,tr,ev⟩ := sequenceIndex layout items seqSite ⟨0,99⟩ arg
  exact ⟨u,tr,ev env⟩

theorem positions :
    At .int 10 (idx (seq ns) (lit 0)) (.ok (.int 9)) ∧
    At .int 10 (idx (seq ns) (lit 1)) (.ok (.int 4)) ∧
    At .int 10 (idx (seq ns) (lit 2)) (.ok (.int 9)) ∧
    At .int 10 (idx (seq ns) minusOne) .err ∧
    At .int 10 (idx (seq ns) (lit 3)) .err :=
  ⟨atPos (q := lit 0) (.lit 0 (by sites)), atPos (q := lit 1) (.lit 1 (by sites)),
   atPos (q := lit 2) (.lit 2 (by sites)), atPos (q := minusOne) (.negative 1 rfl (by sites)),
   atPos (q := lit 3) (.lit 3 (by sites))⟩

theorem strictSequence :
    At .int 10 (idx (seq [lit 9, expr .add (lit top) (lit 1)]) (lit 0)) .err := by
  have items : Items 0 ctx "n" outer 3 7 [lit 9, expr .add (lit top) (lit 1)]
      [Tm.intLit 9, Tm.add (Tm.intLit top) (Tm.intLit 1)] :=
    .cons (.lit 9 (by sites)) (.cons
      (.op _ true (.lit top (by sites)) (.lit 1 (by sites)) (by sites) (by sites)) .nil)
  have arg : Number 0 ctx "n" outer 3 7 (lit 0) (Tm.intLit 0) := .lit 0 (by sites)
  obtain ⟨u,tr,ev⟩ := sequenceIndex layout items seqSite ⟨0,99⟩ arg
  exact ⟨u,tr,ev env⟩

private def reverseX := expr .sub (lit 0) x

/-- Sorting the decreasing image is correct for sets. Map keys must stay
paired with the values calculated for them, including at negative keys. -/
theorem decreasing :
    Produces (ty := .set .int) 11 (set reverseX none)
      (.ok (.set [.int (-1), .int 0, .int 1])) ∧
    Produces (ty := .map .int .int) 10 (dict reverseX)
      (.ok (.map [(.int (-1), .int 1), (.int 0, .int 0), (.int 1, .int (-1))])) ∧
    At .int 12 (idx (dict reverseX) minusOne) (.ok (.int 1)) := by
  have body : Number 0 (ctx.bind "x") "n" inner 3 8 reverseX (Tm.sub (Tm.intLit 0) v) :=
    .op _ false (.lit 0 (by sites)) readX (by sites) (by sites)
  have h := project domain .all body
  have arg : Number 0 ctx "n" outer 3 9 minusOne (Tm.intLit (-1)) := .negative 1 rfl (by sites)
  obtain ⟨u,tr,ev⟩ := mapLookupAt layout h (x := ident "x" 2) rfl mapSite
    ⟨2,3⟩ ⟨2,3⟩ ⟨0,99⟩ arg
  exact ⟨observe (Collections.setOf h setSite) rfl,
    observe (mapOf h (x := ident "x" 2) rfl mapSite ⟨2,3⟩ ⟨2,3⟩) rfl, ⟨u,tr,ev env⟩⟩

private def empty := { keys3 with lo := .lit 1 ⟨9,10⟩, inclusive := false }

/-- No body is evaluated over the empty exclusive interval. -/
theorem vacant :
    Produces (ty := .set .int) 11 (.mk (.setOf add [empty.binder] none) ⟨0,90⟩) (.ok (.set [])) ∧
    Produces (ty := .map .int .int) 10 (mapExpr empty add (ident "x" 2) ⟨2,3⟩ ⟨2,3⟩ ⟨0,91⟩)
      (.ok (.map [])) := by
  have r : Reads ctx empty := by
    unfold empty
    exact ⟨by decide, by decide, by sites, by sites, by sites, rfl, rfl⟩
  have h := project (derive (k := 5) (Δ := outer) layout r) .all (sum (k := 3))
  exact ⟨observe (Collections.setOf h setSite) rfl,
    observe (mapOf h (x := ident "x" 2) rfl mapSite ⟨2,3⟩ ⟨2,3⟩) rfl⟩

/-- One literal needs a list step, a typed step, and a scalar step. -/
theorem fuel :
    trListAt 2 .empty outer ctx .int [lit 9] = fuelErr ∧
    trListAt 3 .empty outer ctx .int [lit 9] = .ok [Tm.intLit 9] := by
  constructor
  · rw [trListAt, trAt.eq_def]
    simp only [tr]
    rfl
  · rw [trListAt, trAt.eq_def, trListAt]
    have scalar : Number 0 ctx "n" outer 3 1 (lit 9) (Tm.intLit 9) := .lit 9 (by sites)
    simp only [scalar.term layout]
    rfl

private def audited : List Lean.Name := [
  ``readNumber, ``numberWP, ``project, ``Collections.setOf, ``membership, ``Built.index,
  ``keys, ``entryKeys, ``mapOf, ``mapLookupAt, ``sequence, ``sequenceIndex,
  ``sameImage, ``filtered, ``failedFilter, ``membershipCases, ``lookupCases, ``positions,
  ``strictSequence, ``decreasing, ``vacant, ``fuel]

#eval show Lean.CoreM Unit from do
  for name in audited do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    IO.println s!"{name}: {axioms.toList}"
  IO.println s!"Verified {audited.length} collection axiom reports"

end Pipeline.Surface.Tr.Fragment.Preservation.Collections.Controls
