import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Domains.Choice
import Pipeline.Surface.Tr.Domains.Universal

/-! F0019 / #249. Both consumers use the same checked sites and outer x = 12.
The expression x + MAX overflows exactly on positive visits. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Domains.Controls
open _root_.Surface TypedTLA
open Witness (ident path ref)

private def table : Check.St :=
  { units := #[], model := ⟨Witness.model.name, Witness.model.span, Witness.model.entries⟩
    types := #[⟨"S", Capture.state⟩]
    patTy := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty).insert (0,4,5) .int
    resAt := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Res).insert (0,40,41) (.local_ "x")
    tyAt := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty).insert (0,32,70) (.def_ 0) }

private def schema : Schema := ⟨"S", [], [("n", .int)]⟩
private def ctx := (Capture.stepCx table).bind "x"
private def outer := Γ.extend "step.x" .int
private def qcx := ctx.quantVar "x"

-- A second shadow must also avoid the first fresh binder.
#guard qcx.name "x" != ctx.name "x"
#guard ((qcx.bind "x").quantVar "x").name "x" != qcx.name "x"

private def ρ : Locals := ("x", .scalar (.int 12)) :: receiver "n" 0
private def η := (targetEnv 0).extend "step.x" (.int 12)
private def top : Int := 9223372036854775807

def interval (l u : Endpoint) (incl : Bool) : Interval :=
  ⟨ident "x" 4, ⟨4,5⟩, ⟨4,5⟩, l, u, incl, ⟨9,29⟩, ⟨4,29⟩⟩

private def add : SExpr := .mk (.binary .add (ref "x" 40) (.mk (.int top) ⟨44,63⟩)) ⟨40,63⟩
private def result : SExpr :=
  .mk (.struct (path "S" 32) [] [(ident "n" 36, some add)] none) ⟨32,70⟩
private def test : SExpr := .mk (.binary .lt add (.mk (.int top) ⟨66,85⟩)) ⟨40,85⟩

private def inner (cx : Cx) := outer.extend (cx.name "x") .int

private def sumTerm (cx : Cx) : Tm .empty (inner cx) .int :=
  Tm.add (varTerm (x := cx.name "x") (by simp [inner, TyEnv.extend])) (Tm.intLit top)

local macro "sites" : tactic => `(tactic|
  simp [bvAt, Cx.tyAtRec, Cx.patTyRec, Cx.resAtRec, qcx, Cx.quantVar, ctx, Capture.stepCx, Cx.bind,
    Cx.bindVar, table, add, ref, path, ident, _root_.Surface.Expr.sp, interval,
    Interval.pat, Endpoint.expr, show "x".utf8ByteSize = 1 from rfl])

private theorem expression {k : Nat} (fn : String) (parent : Option String) :
    let cx := { ctx with fn }
    ScopedScalar (intTarget parent) 0 "n" (cx.bind "x") (inner cx) [] .int 2 (k+5) add (sumTerm cx) := by
  intro cx
  have eq := intTarget_bind parent cx "x"
  have typed : inner cx (intTarget parent (cx.bind "x") "x") = some .int := by
    rw [eq]
    simp [inner,TyEnv.extend]
  have h : ScopedScalar (intTarget parent) 0 "n" (cx.bind "x") (inner cx) [] .int 1 (k+2)
      (ref "x" 40) (varTerm typed) :=
    .read (cx := cx.bind "x") (target := intTarget parent)
      (ident "x" 40) (by unfold cx; sites) (congrArg some eq.symm) typed
  simp only [eq] at h
  exact .op _ true h (.lit top (by unfold cx; sites)) (by unfold cx; sites) (by unfold cx; sites)

def Outcomes (b : Interval) (vs : List Val) (error : Bool) (truth : EvalRes) : Prop :=
  (∃ a, stepTr outer ctx 14 (.mk (.any [b.binder] (.block (.mk [] result ⟨30,72⟩))) ⟨0,72⟩) =
      .ok a ∧ evalActionM elabCfg η a.a = (vs, error)) ∧
  (∃ u, trAt 15 .empty outer ctx .bool (.mk (.quant .all [b.binder] (.mk [] test ⟨30,87⟩)) ⟨0,87⟩) =
      .ok u ∧ evalM elabCfg .empty η u.e = truth)

private theorem both (l u : Endpoint) (incl : Bool) (r : Reads ctx (interval l u incl))
    (vs : List Int) (err : Bool) (truth : EvalRes)
    (steps : choose (interval l u incl) schema 3 ρ [] result = (vs.map (row "n"), err))
    (answer : BooleanResult (every (interval l u incl) schema 3 ρ test) truth) :
    Outcomes (interval l u incl) (vs.map Val.int) err truth := by
  have layout : Layout schema 0 ctx "n" := ⟨rfl, ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩
  have h := derive (k := 8) (Δ := outer) layout r
  have env : RelatedEnv "n" ctx ρ η :=
    (RelatedEnv.start "n" 0 table).extend (x := "x") (by decide) (by decide) 12
  have act : Body 0 "n" (ctx.bind "x") (inner ctx) 3 11 [] result :=
    .ret (path "S" 32) (ident "n" 36) rfl (by sites) (expression (k := 0) ctx.fn none)
  have guard : QuantGuard 0 ctx "x" "n" outer 3 9 test (Tm.lt (sumTerm qcx) (Tm.intLit top)) :=
    .lt _ (expression (k := 1) qcx.fn (some ctx.fn)) (.lit top (by sites)) (by sites) (by sites)
  obtain ⟨a,atStep,sa⟩ := choice h act ⟨30,72⟩ ⟨0,72⟩
  obtain ⟨t,atTest,st⟩ := universal h guard ⟨30,87⟩ ⟨0,87⟩
  refine ⟨⟨a,atStep,?_⟩,⟨t,atTest,?_⟩⟩
  · obtain ⟨ns,source,target,bit⟩ := sa env
    rw [steps] at source bit
    let read : Record → Int := fun fields => match fields with
      | [(_, .int n)] => n
      | _ => 0
    have eq : vs = ns := by
      simpa [read, row, List.map_map, Function.comp_def] using congrArg (List.map read) source
    subst ns
    exact Prod.ext target bit.symm
  · have agree := st env
    generalize evalM elabCfg .empty η t.e = out at agree ⊢
    cases answer.casesOf with
    | inl no =>
      rw [no.1] at agree
      cases agree
      exact no.2.symm
    | inr yes =>
      obtain ⟨v,hit,eq⟩ := yes
      rw [hit] at agree
      cases agree
      exact eq.symm

def low := Endpoint.minus 1 ⟨10,11⟩ ⟨9,11⟩
def high := Endpoint.lit 1 ⟨28,29⟩

/-- The third visit overflows. Choice keeps two ordered rows and an error,
while the false test at zero stops the universal before that visit. -/
theorem shadowed :
    Outcomes (interval low high true)
      [.int 9223372036854775806, .int 9223372036854775807] true (.ok (.bool false)) := by
  apply both low high true _ [9223372036854775806, 9223372036854775807] true _ rfl (.ok false)
  unfold low high
  exact ⟨by decide, by decide, by sites, by sites, by sites, rfl, rfl⟩

/-- Without a false predecessor the universal reports the overflow. -/
theorem observed :
    Outcomes (interval (.lit 1 ⟨9,10⟩) high true) [] true .err := by
  apply both (.lit 1 ⟨9,10⟩) high true _ [] true _ rfl .error
  unfold high
  exact ⟨by decide, by decide, by sites, by sites, by sites, rfl, rfl⟩

/-- The same failing body has no effect when the upper bound is excluded. -/
theorem empty :
    Outcomes (interval (.lit 1 ⟨9,10⟩) high false) [] false (.ok (.bool true)) := by
  apply both (.lit 1 ⟨9,10⟩) high false _ [] false _ rfl (.ok true)
  unfold high
  exact ⟨by decide, by decide, by sites, by sites, by sites, rfl, rfl⟩

/-- At the least i64 endpoint the translator uses set difference, since
the exclusive upper endpoint has no checked predecessor. -/
theorem least :
    Outcomes (interval (.lit (-9223372036854775808) ⟨9,10⟩)
      (.lit (-9223372036854775808) ⟨11,29⟩) false) [] false (.ok (.bool true)) := by
  have no : (interval (.lit (-9223372036854775808) ⟨9,10⟩)
      (.lit (-9223372036854775808) ⟨11,29⟩) false).values = [] := by
    simp [Interval.values, Interval.last, interval, Endpoint.num]
  refine both _ _ _ ?_ [] false _ ?_ ?_
  · exact ⟨by decide, by decide, by sites, by sites, by sites, by decide, by decide⟩
  · rw [choose, no]; rfl
  · rw [every, no]; exact .ok true

/-- Three units cannot translate the range. Four suffice for both endpoints. -/
theorem budget :
    let b := interval low high true
    binderDom 3 .empty outer ctx b.pat.sp b.domain = fuelErr ∧
    binderDom 4 .empty outer ctx b.pat.sp b.domain = .ok (⟨.set .int, b.term outer⟩, .int, false) := by
  let b := interval low high true
  have r : Reads ctx b := by
    unfold b low high
    exact ⟨by decide, by decide, by sites, by sites, by sites, rfl, rfl⟩
  have layout : Layout schema 0 ctx "n" := ⟨rfl, ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩
  constructor
  · rw [binderDom.eq_def]
    have pat : ctx.patTyRec ctx.unit (interval low high true).pat.sp = some .int := r.pattern
    simp only [pat, Interval.domain, tr, layout.target.plain.want, trAt.eq_def]
    rfl
  · have dom := (derive (k := 0) (Δ := outer) layout r).domain
    apply okOfWp
    mvcgen [dom] <;> trivial

/-- Keep the public statements and their concrete applications on the
same kernel-only axiom policy as the preservation gate. -/
private def audited : List Lean.Name := [
  ``Domains.okOfWp, ``Domains.ordered, ``Domains.derive, ``Domains.choice, ``Domains.universal,
  ``shadowed, ``observed, ``empty, ``least, ``budget]

#eval show Lean.CoreM Unit from do
  for name in audited do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    IO.println s!"{name}: {axioms.toList}"

end Pipeline.Surface.Tr.Fragment.Preservation.Domains.Controls
