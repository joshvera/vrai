import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Binders.Consumers
import Pipeline.Surface.Tr.Binders.Images
import Pipeline.Surface.Tr.Binders.Sequence

/-! Experimental F0019 / #249. Shadow x = 12. Each test requires the
actual translations and all three evaluation results, in order. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Binders.Controls
open _root_.Surface TypedTLA Collections
open Witness (ident path ref)

private def table : Check.St :=
  { units := #[], model := ⟨Witness.model.name, Witness.model.span, Witness.model.entries⟩
    types := #[⟨"S", Capture.state⟩]
    patTy := ((∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty).insert (0,4,5) .int).insert (0,104,105) .int
    resAt := ((∅ : Std.HashMap (Nat × Nat × Nat) Check.Res).insert (0,40,41) (.local_ "x")).insert
      (0,50,51) (.local_ "y")
    tyAt := ((((∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty).insert (0,0,90) (.set .int)).insert
      (0,0,91) (.map .int .int)).insert (0,0,92) (.seq .int)).insert (0,110,150) (.def_ 0) }

private def schema : Schema := ⟨"S", [], [("n", .int)]⟩
private def ctx := (Capture.stepCx table).bind "x"
private def outer := Γ.extend "step.x" .int
private def inner := outer.extend "step.x" .int
private def qcx := ctx.quantVar "x"
private def qinner := outer.extend (qcx.name "x") .int
#guard qcx.name "x" != ctx.name "x"
private def ρ : Locals := ("x", .scalar (.int 12)) :: receiver "n" 0
private def η := (targetEnv 0).extend "step.x" (.int 12)
private def top : Int := 9223372036854775807
private def lit (i : Int) : SExpr := .mk (.int i) ⟨44,63⟩
private def x := ref "x" 40
private def v : Tm .empty inner .int := varTerm (x := "step.x") (by rfl)
private def keys3 : Domains.Interval :=
  ⟨ident "x" 4, ⟨4,5⟩, ⟨4,5⟩, .minus 1 ⟨10,11⟩ ⟨9,11⟩, .lit 1 ⟨28,29⟩,
    true, ⟨9,29⟩, ⟨4,29⟩⟩
private def expr (op : _root_.Surface.BinaryOp) (a b : SExpr) : SExpr := .mk (.binary op a b) ⟨40,63⟩
private def add := expr .add x (lit top)
private def addTerm := Tm.add v (Tm.intLit top)

private def site : Site := ⟨ident "x" 104, ⟨104,105⟩, ⟨104,105⟩, ⟨0,105⟩⟩
private def ret : SExpr := .mk (.struct (path "S" 110) [] [(ident "n" 113, some x)] none) ⟨110,150⟩
private def test := expr .lt add (lit top)

local macro "sites" : tactic => `(tactic|
  simp [Std.HashMap.getElem_insert, Std.HashMap.getElem?_insert, bvAt, Cx.tyAtRec, Cx.patTyRec, Cx.resAtRec,
    qcx, Cx.quantVar, ctx, Capture.stepCx, Cx.bind, Cx.bindVar, table, add, expr, x, lit, ref, path, ident, _root_.Surface.Expr.sp, keys3,
    Domains.Endpoint.expr, site, show "x".utf8ByteSize = 1 from rfl, show "y".utf8ByteSize = 1 from rfl])

private theorem layout : Layout schema 0 ctx "n" := ⟨rfl, ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩
private theorem env : RelatedEnv "n" ctx ρ η :=
  (RelatedEnv.start "n" 0 table).extend (x := "x") (by decide) (by decide) 12
private theorem domain {k : Nat} : Domains.Derivation schema 0 "n" ctx outer k keys3 :=
  Domains.derive layout ⟨by decide, by decide, by sites, by sites, by sites, rfl, rfl⟩
private theorem reads : Reads ctx site := ⟨by decide, by decide, by sites⟩
private theorem readX {d k : Nat} :
    Number 0 (ctx.bind "x") "n" inner (d+1) (k+2) x v :=
  .read (ident "x" 40) (by sites) rfl rfl

private def qv : Tm .empty qinner .int := varTerm (x := qcx.name "x") (by rfl)
private theorem guard : Domains.QuantGuard 0 ctx "x" "n" outer 3 9 test
    (Tm.lt (Tm.add qv (Tm.intLit top)) (Tm.intLit top)) :=
  .lt _ (.op _ true (.read (ident "x" 40) (by sites) rfl rfl) (.lit top (by sites)) (by sites) (by sites))
    (.lit top (by sites)) (by sites) (by sites)

def Answer (b : SBinder) (all : Bool) (out : EvalRes) : Prop :=
  ∃ t, trAt 15 .empty outer ctx .bool
    (.mk (.quant (if all then .all else .exists_) [b] (.mk [] test ⟨110,190⟩)) ⟨0,190⟩) = .ok t ∧
    evalM elabCfg .empty η t.e = out

def Outcomes (b : SBinder) (ns : List Int) (error : Bool) (every someOne : EvalRes) : Prop :=
  (∃ a, stepTr outer ctx 14 (.mk (.any [b] (.block (.mk [] ret ⟨106,160⟩))) ⟨0,160⟩) =
    .ok a ∧ evalActionM elabCfg η a.a = (ns.map Val.int, error)) ∧
  Answer b true every ∧ Answer b false someOne

private theorem observe {dom u src} (h : Ready schema 0 "n" ctx outer 8 site dom u src)
    (ns : List Int) (error : Bool) (every someOne : EvalRes)
    (step : choose .int (src ρ) (fun w => execute schema 3 (site.push ρ w) [] ret) =
      (ns.map (row "n"), error))
    (yes : BooleanResult (quantify true .int (src ρ)
      (fun w => value schema true 3 (site.push ρ w) (some .bool) test)) every)
    (no : BooleanResult (quantify false .int (src ρ)
      (fun w => value schema true 3 (site.push ρ w) (some .bool) test)) someOne) :
    Outcomes (site.binder dom) ns error every someOne := by
  have act : Body 0 "n" (ctx.bind "x") inner 3 11 [] ret :=
    .ret (path "S" 110) (ident "n" 113) rfl (by sites) readX
  obtain ⟨a,built,agree⟩ := choice h act ⟨106,160⟩ ⟨0,160⟩
  have answer (all : Bool) (out : EvalRes)
      (proof : BooleanResult (quantify all .int (src ρ)
        (fun w => value schema true 3 (site.push ρ w) (some .bool) test)) out) :
      Answer (site.binder dom) all out := by
    obtain ⟨t,tr,ev⟩ := quantifier all h guard ⟨110,190⟩ ⟨0,190⟩
    refine ⟨t,tr,?_⟩
    have unique {w a b} (p : BooleanResult w a) (q : BooleanResult w b) : a = b := by
      cases p <;> cases q <;> rfl
    exact unique (ev env) proof
  refine ⟨⟨a,built,?_⟩,answer true _ yes,answer false _ no⟩
  obtain ⟨vs,source,target,bit⟩ := agree env
  rw [step] at source bit
  let read : Record → Int := fun fields => match fields with
    | [(_, .int n)] => n
    | _ => 0
  have eq : ns = vs := by
    simpa [read, row, List.map_map, Function.comp_def] using congrArg (List.map read) source
  subst vs
  exact Prod.ext target bit.symm

private def standard (dom : _root_.Surface.Domain) :=
  Outcomes (site.binder dom) [-1,0,1] false (.ok (.bool false)) (.ok (.bool true))

private def set (e : SExpr) := _root_.Surface.Domain.in_ (.mk (.setOf e [keys3.binder] none) ⟨0,90⟩)
private theorem setSite : ctx.tyAt ⟨0,90⟩ = .ok (.set .int) := by
  have ty : ctx.tyAtRec ctx.unit ⟨0,90⟩ = some (.set .int) := by sites
  rw [Cx.tyAt, Cx.checkTy, ty]
  rfl

/-- The image is decreasing. The last visit overflows in the guard,
but all stops at zero and exists already stopped at minus one. -/
theorem decreasing : standard (set (expr .sub (lit 0) x)) := by
  have body : Number 0 (ctx.bind "x") "n" inner 3 8 (expr .sub (lit 0) x) (Tm.sub (Tm.intLit 0) v) :=
    .op _ false (.lit 0 (by sites)) readX (by sites) (by sites)
  have h := comprehension layout reads (project (domain (k := 5)) .all body) setSite
  exact observe h [-1,0,1] false _ _ rfl (.ok false) (.ok true)

private def keys (e : SExpr) := _root_.Surface.Domain.in_ (.mk (.method
  (mapExpr keys3 e (ident "x" 2) ⟨2,3⟩ ⟨2,3⟩ ⟨0,91⟩) (ident "keys" 93) []) ⟨0,99⟩)
private theorem mapSite : ctx.checkTy ⟨0,91⟩ = .ok (.map .int .int) := by
  rw [Cx.checkTy, show ctx.tyAtRec ctx.unit ⟨0,91⟩ = some (.map .int .int) by sites]
  rfl

theorem keysNotValues : standard (keys (lit 7)) := by
  have body : Number 0 (ctx.bind "x") "n" inner 3 7 (lit 7) (Tm.intLit 7) := .lit 7 (by sites)
  have h := mapKeys layout reads (project (domain (k := 4)) .all body) (y := ident "x" 2) rfl
    ⟨2,3⟩ ⟨2,3⟩ (ident "keys" 93).span ⟨0,99⟩ mapSite (by sites)
  exact observe h [-1,0,1] false _ _ rfl (.ok false) (.ok true)

private def seq (es : List SExpr) := _root_.Surface.Domain.in_ (.mk (.method
  (.mk (.seq es) ⟨0,92⟩) (ident "elements" 93) []) ⟨0,101⟩)
private theorem seqSite : ctx.checkTy ⟨0,92⟩ = .ok (.seq .int) := by
  rw [Cx.checkTy, show ctx.tyAtRec ctx.unit ⟨0,92⟩ = some (.seq .int) by sites]
  rfl
private def neg : SExpr := .mk (.unary .neg (lit 1)) ⟨43,63⟩

theorem reordered : standard (seq [lit 1, lit 0, neg, lit 1]) := by
  have items : Items 0 ctx "n" outer 3 8 [lit 1, lit 0, neg, lit 1]
      [Tm.intLit 1, Tm.intLit 0, Tm.intLit (-1), Tm.intLit 1] :=
    .cons (.lit 1 (by sites)) (.cons (.lit 0 (by sites))
      (.cons (.negative 1 rfl (by sites)) (.cons (.lit 1 (by sites)) .nil)))
  obtain ⟨_, h⟩ := sequenceElements layout reads items (by decide) (ident "elements" 93).span
    ⟨0,101⟩ seqSite (by sites)
  exact observe h [-1,0,1] false _ _ rfl (.ok false) (.ok true)

theorem empty :
    Outcomes (site.binder (seq [])) [] false (.ok (.bool true)) (.ok (.bool false)) := by
  have items : Items 0 ctx "n" outer 3 8 [] [] := .nil
  obtain ⟨_, h⟩ := sequenceElements layout reads items (by decide) (ident "elements" 93).span
    ⟨0,101⟩ seqSite (by sites)
  exact observe h [] false _ _ rfl (.ok true) (.ok false)

/-- The only predicate evaluation overflows. The action itself succeeds once. -/
theorem predicateFault :
    Outcomes (site.binder (set (lit 1))) [1] false .err .err := by
  have body : Number 0 (ctx.bind "x") "n" inner 3 8 (lit 1) (Tm.intLit 1) := .lit 1 (by sites)
  have h := comprehension layout reads (project (domain (k := 5)) .all body) setSite
  exact observe h [1] false _ _ rfl .error .error

/-- Even unobserved map values can fail and prevent every visit. -/
theorem domainFault : Outcomes (site.binder (keys add)) [] true .err .err := by
  have body : Number 0 (ctx.bind "x") "n" inner 3 7 add addTerm :=
    .op _ true readX (.lit top (by sites)) (by sites) (by sites)
  have h := mapKeys layout reads (project (domain (k := 4)) .all body) (y := ident "x" 2) rfl
    ⟨2,3⟩ ⟨2,3⟩ (ident "keys" 93).span ⟨0,99⟩ mapSite (by sites)
  exact observe h [] true _ _ rfl .error .error

theorem original : standard keys3.domain := by
  let b : Domains.Interval :=
    { keys3 with
      name := site.name
      pathSpan := site.pathSpan
      patSpan := site.patSpan
      binderSpan := site.span }
  have h : Domains.Reads ctx b := by
    unfold b
    exact ⟨reads.name, reads.target, reads.pattern, by sites, by sites, rfl, rfl⟩
  exact observe (interval (Domains.derive layout h)) [-1,0,1] false _ _ rfl (.ok false) (.ok true)

/-- A reversed list has exactly the same members. Dropping zero still
leaves the endpoints. Neither can be the actual translator's result. -/
theorem rejectMutations :
    let b := site.binder (seq [lit 1, lit 0, neg, lit 1])
    (¬ Outcomes b [1,0,-1] false (.ok (.bool false)) (.ok (.bool true))) ∧
    (¬ Outcomes b [-1,1] false (.ok (.bool false)) (.ok (.bool true))) := by
  dsimp only
  obtain ⟨⟨a,ta,ea⟩,_⟩ := reordered
  constructor <;> rintro ⟨⟨b,tb,eb⟩,_⟩ <;> rw [ta] at tb <;> cases tb <;>
    rw [ea] at eb <;> contradiction

/-- The same translated `all x in 0..=1 { x < y }` shadows x = 12 and
reads step.y. The last visit returns true at y = 2 and false at y = 1. -/
theorem shadowAndOuter :
    let b := { keys3 with lo := .lit 0 ⟨9,11⟩ }
    ∃ t, trAt 15 .empty (outer.extend "step.y" .int) (ctx.bind "y") .bool
      (.mk (.quant .all [b.binder] (.mk [] (expr .lt x (ref "y" 50)) ⟨40,63⟩)) ⟨0,64⟩) = .ok t ∧
      evalM elabCfg .empty (η.extend "step.y" (.int 2)) t.e = .ok (.bool true) ∧
      evalM elabCfg .empty (η.extend "step.y" (.int 1)) t.e = .ok (.bool false) := by
  intro b
  let c := ctx.bind "y"
  let Δ := outer.extend "step.y" .int
  let q := c.quantVar "x"
  have dom : Domains.Derivation schema 0 "n" c Δ 8 b :=
    Domains.derive ⟨rfl, ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩
      ⟨by decide, by decide, by unfold b c; sites, by unfold b c; sites, by unfold b c; sites, rfl, rfl⟩
  obtain ⟨y,readY,_⟩ := Domains.outerRead (cx := c) (Δ := Δ) (id := 0) (key := "n")
    (x := "x") (d := 1) (k := 4) (p := ⟨50,51⟩) (sp := ⟨50,51⟩)
    (ident "y" 50) (by decide) (by unfold c; sites) rfl rfl
  have body : Domains.QuantGuard 0 c "x" "n" Δ 3 9 (expr .lt x (ref "y" 50))
      (Tm.lt (varTerm (x := q.name "x") (by rfl)) y) :=
    .lt _ (.read (ident "x" 40) (by unfold c; sites) rfl rfl)
      readY
      (by unfold c; sites) (by unfold c; sites)
  obtain ⟨t,tr,ev⟩ := quantifier true (interval dom) body ⟨40,63⟩ ⟨0,64⟩
  have result {r b} (h : BooleanResult (some (.scalar (.bool b))) r) : r = .ok (.bool b) := by
    cases h; rfl
  refine ⟨t,tr,?_,?_⟩
  · have v : BooleanResult (some (.scalar (.bool true))) _ :=
      ev (env.extend (x := "y") (by decide) (by decide) 2)
    exact result v
  · have v : BooleanResult (some (.scalar (.bool false))) _ :=
      ev (env.extend (x := "y") (by decide) (by decide) 1)
    exact result v

private def audited : List Lean.Name := [
  ``Visits.choice, ``Visits.quantifier, ``ordered, ``interval, ``fromSet,
  ``Binders.choice, ``quantifier, ``comprehension, ``mapKeys, ``elementSet, ``sequenceElements,
  ``decreasing, ``keysNotValues, ``reordered, ``empty, ``predicateFault, ``domainFault, ``original,
  ``rejectMutations, ``Domains.outerRead, ``Domains.quantExtend, ``shadowAndOuter]

#eval show Lean.CoreM Unit from do
  unless audited.length == 22 && audited.eraseDups.length == 22 do
    throwError "expected 22 distinct binder declarations"
  for name in audited do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    IO.println s!"{name}: {axioms.toList}"
  IO.println s!"Verified {audited.length} binder axiom reports"

end Pipeline.Surface.Tr.Fragment.Preservation.Binders.Controls
