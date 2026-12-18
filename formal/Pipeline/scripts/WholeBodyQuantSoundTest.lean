import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyQuantSound
import Pipeline.Surface.Tr.Whole.Records.BodyQuantListed
import Pipeline.Surface.Tr.Whole.Records.BodyQuantBinderPath
import Pipeline.Surface.Tr.Whole.Records.BodyQuantDomainWant

/-! F0019, #440. These results depend on the whole-model imports.
Keep them in the same gate as the independent collection cases. -/
namespace QuantProjectionControl
open Surface
open Pipeline.Surface.Tr
open Pipeline.Surface.Tr.Fragment.Whole.Records

private def ident (x : String) (lo : Nat) : Ident := ⟨x, lo, lo + x.utf8ByteSize⟩
private def path (x : String) (lo : Nat) : Path := ⟨[ident x lo], (ident x lo).span⟩
private def ty (x : String) (lo : Nat) : TypeExpr :=
  .mk (.path (path x lo) []) (ident x lo).span

private def entry (x : String) (o : Nat) : ModelEntry :=
  let sp : Span := ⟨o + 8, o + 15 + x.length⟩
  .set (ident x o) (.mk (.path ⟨[ident "State" (o + 8), ident x (o + 15)], sp⟩) sp) ⟨o, sp.hi + 1⟩

-- State::test projects x in the first unannotated let. When a second
-- binder shadows x, its name and domain have distinct source spans.
private def sample (bs : List Binder) (nominals : List Item) (settings : List ModelEntry) : Graph :=
  let rhs := Expr.mk (.setOf (.mk (.path (path "x" 389)) ⟨389,390⟩) bs none) ⟨388,442⟩
  let pred : FnItem := ⟨false,.fn,ident "test" 350,some ⟨.move,355,359⟩,[],ty "Bool" 373,
    .mk [.let_ (.mk (.path (path "s" 383)) ⟨383,384⟩) none rhs ⟨379,443⟩]
      (.mk (.bool true) ⟨445,449⟩) ⟨377,450⟩,⟨345,450⟩,[]⟩
  let init : FnItem := ⟨false,.action,ident "init" 80,none,[],ty "State" 90,
    .mk [] (.mk (.struct (path "State" 101) [] [(ident "x" 110,some (.mk (.int 1) ⟨115,116⟩))]
      none) ⟨101,117⟩) ⟨99,120⟩,⟨75,120⟩,[]⟩
  let next : FnItem := ⟨false,.action,ident "next" 185,some ⟨.move,190,194⟩,[],
    ty "State" 199,.mk [] (.mk .selfValue ⟨210,214⟩) ⟨208,216⟩,⟨178,216⟩,[]⟩
  let p : Path := ⟨[ident "State" 565,ident "test" 572],⟨565,576⟩⟩
  let test := ModelEntry.set (ident "invariants" 550)
    (.mk (.seq [.mk (.path p) p.span]) ⟨564,577⟩) ⟨550,578⟩
  let items : List Item := [
    .struct ⟨ident "State" 33,[],[⟨ident "x" 41,ty "Int" 45,⟨41,60⟩⟩],[],⟨26,62⟩⟩,
    .impl { ty := ident "State" 68, typeParams := [], traitPath := none, traitArgs := [],
            tyArgs := [], span := ⟨63,451⟩, items := [init,next,pred] },
    .model ⟨ident "demo" 475,none,[entry "init" 482,entry "next" 510] ++ settings ++ [test],⟨469,580⟩⟩]
  ⟨"sets.spock",".",["demo"],[("demo",none)],[⟨"sets.spock",some "sets",⟨items ++ nominals⟩⟩]⟩

#eval show IO Unit from do
  let binder (i : Nat) : Binder :=
    .mk (.mk (.path (path "x" i)) ⟨i,i+1⟩)
      (.in_ (.mk (.set [.mk (.bool true) ⟨i+5,i+9⟩]) ⟨i+4,i+10⟩)) ⟨i,i+10⟩
  let sets := TypeExpr.mk (.path (path "Set" 410) [ty "Bool" 414]) ⟨410,419⟩
  let maps := TypeExpr.mk (.path (path "Map" 400) [ty "Bool" 404,sets]) ⟨400,420⟩
  let setsOfSets := TypeExpr.mk (.path (path "Set" 407) [sets]) ⟨407,420⟩
  let optSets := TypeExpr.mk (.path (path "Option" 400) [setsOfSets]) ⟨400,421⟩
  let valueSets := TypeExpr.mk (.path (path "Set" 415) [ty "Bool" 419]) ⟨415,424⟩
  let nestedMap := TypeExpr.mk (.path (path "Map" 407) [ty "Bool" 411,valueSets]) ⟨407,425⟩
  let optMap := TypeExpr.mk (.path (path "Option" 400) [nestedMap]) ⟨400,426⟩
  let opt := TypeExpr.mk (.path (path "Option" 400) [ty "Bool" 407]) ⟨400,412⟩
  let optional (i : Nat) (child : TypeExpr) :=
    TypeExpr.mk (.path (path "Option" i) [child]) ⟨i,child.sp.hi+1⟩
  let atomSet := TypeExpr.mk (.path (path "Set" 407)
    [optional 411 (ty "Hue" 418)]) ⟨407,423⟩
  let optionKeys := TypeExpr.mk (.path (path "Map" 406)
    [optional 409 (ty "Bool" 415),ty "Bool" 420]) ⟨406,425⟩
  let typed (te : TypeExpr) : Binder :=
    .mk (.mk (.path (path "x" 396)) ⟨396,397⟩) (.type te) ⟨396,te.sp.hi⟩
  let inner := TypeExpr.mk (.tuple [ty "Bool" 408,ty "Bool" 413]) ⟨407,418⟩
  let somePair := TypeExpr.mk (.path (path "Option" 400) [inner]) ⟨400,419⟩
  let tuple := TypeExpr.mk (.tuple [ty "Bool" 401,inner]) ⟨400,419⟩
  let mul := Expr.mk (.binary .mul (.mk (.int 2) ⟨408,409⟩) (.mk (.int 3) ⟨412,413⟩)) ⟨408,413⟩
  let hi := Expr.mk (.binary .add (.mk (.int 1) ⟨404,405⟩) mul) ⟨404,413⟩
  let interval := TypeExpr.mk (.range (.mk (.int 1) ⟨400,401⟩) hi true) ⟨400,413⟩
  let literalRange := TypeExpr.mk
    (.range (.mk (.int 1) ⟨407,408⟩) (.mk (.int 8) ⟨411,412⟩) false) ⟨407,412⟩
  let valueRange := TypeExpr.mk
    (.range (.mk (.int 1) ⟨416,417⟩) (.mk (.int 8) ⟨420,421⟩) false) ⟨416,421⟩
  let rangeMap := TypeExpr.mk (.path (path "Map" 407) [ty "Bool" 411,valueRange]) ⟨407,422⟩
  let optRangeMap := TypeExpr.mk (.path (path "Option" 400) [rangeMap]) ⟨400,423⟩
  let optRange := TypeExpr.mk (.path (path "Option" 400) [literalRange]) ⟨400,413⟩
  let maybe := TypeExpr.mk (.path (path "Option" 630) [ty "Bool" 637]) ⟨630,642⟩
  let row := Item.struct ⟨ident "Row" 605,[],
    [⟨ident "a" 611,ty "Bool" 614,⟨611,618⟩⟩,⟨ident "b" 627,maybe,⟨627,642⟩⟩],[],⟨598,644⟩⟩
  let tag := Item.type ⟨ident "Tag" 655,[],.variant [
    ⟨ident "Empty" 665,.none,⟨665,670⟩⟩,
    ⟨ident "Full" 675,.positional [ty "Row" 680],⟨675,684⟩⟩],⟨650,685⟩⟩
  -- Recover generated range keys from the pattern, including inside an option.
  let cases : List (String × List Binder × Option Check.Ty) := [
    ("single",[binder 396],some .bool), ("shadow",[binder 396,binder 426],some .bool),
    ("typed Bool",[typed (ty "Bool" 400),binder 426],some .bool),
    ("typed map",[typed maps,binder 426],some (.map .bool (.set .bool))),
    ("optional sets of sets",[typed optSets,binder 426],some (.option (.set (.set .bool)))),
    ("optional map of sets",[typed optMap,binder 426],some (.option (.map .bool (.set .bool)))),
    ("listed option",[typed opt,binder 426],some (.option .bool)),
    ("optional keys",[typed (optional 400 optionKeys),binder 426],
      some (.option (.map (.option .bool) .bool))),
    ("option pair",[typed somePair,binder 426],some (.option (.tuple [.bool,.bool]))),
    ("nested tuple",[typed tuple,binder 426],some (.tuple [.bool,.tuple [.bool,.bool]])),
    ("nominal row",[typed (ty "Row" 400),binder 426],some (.def_ 1)),
    ("nominal variant",[typed (ty "Tag" 400),binder 426],some (.def_ 2)),
    ("optional range map",[typed optRangeMap,binder 426],none),
    ("optional range",[typed optRange,binder 426],none),
    ("computed range",[typed interval,binder 426],none)]
  let check (label : String) (bs : List Binder) (expected : Option Check.Ty)
      (atoms : Option (List Ident)) : IO Unit := do
    let (more,settings) := match atoms,expected with
      | some labels,_ => ([Item.type ⟨ident "Hue" 605,[],.atoms,⟨598,610⟩⟩],
          [ModelEntry.atoms (ident "Hue" 535) labels ⟨530,549⟩])
      | none,some (.def_ _) => ([row,tag],[])
      | _,_ => ([],[])
    let st ← IO.ofExcept ((Check.checkModel (sample bs more settings) "demo" true).mapError (·.msg))
    let .ok rs := BodyLimits.roots st | throw <| IO.userError "missing request roots"
    let [test] := rs.tests | throw <| IO.userError "expected one requested predicate"
    let r := test.val
    unless r.key == "State::test" && st.effects.isEmpty && (BodyLimits.scan st).isOk do
      throw <| IO.userError s!"predicate failed selection or scan ({label})"
    let .mk [.let_ _ none rhs _] _ _ := r.fn.body | throw <| IO.userError "wrong predicate body"
    let .ok start := BodyEntry.entryAt st r.key | throw <| IO.userError "missing predicate entry"
    let .ok (_,b) := Check.enter.run start | throw <| IO.userError "no predicate scope"
    let run := fun w => (Check.exprAt (checkDepth-1) rhs w).run b
    let .ok (v,_) := run none | throw <| IO.userError "unhinted initializer failed"
    unless v.ty == .set .bool && !(run (some .bool)).isOk && !(run (some rs.state)).isOk do
      throw <| IO.userError s!"wrong first-let expectation ({label})"
    let (_,layout) ← IO.ofExcept (stateOf st)
    let c := (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn
    let some actual := c.patTyRec c.unit ⟨396,397⟩
      | throw <| IO.userError s!"missing outer binder type ({label})"
    if let some t := expected then
      unless actual == t do throw <| IO.userError s!"wrong outer binder type ({label})"
    else
      let interval ← match actual with
        | .option (.map .bool t) => do
          unless label == "optional range map" do throw <| IO.userError "unexpected nested map"
          pure t
        | .option t => do
          unless label == "optional range" do throw <| IO.userError "unexpected optional range"
          pure t
        | t => do
          unless label == "computed range" do throw <| IO.userError "expected optional range"
          pure t
      let .range low high := interval | throw <| IO.userError "expected range keys"
      unless BodyLimits.boundValue c low == some 1 && BodyLimits.boundValue c high == some 7 do
        throw <| IO.userError s!"expected inclusive bounds 1 and 7 ({label})"
      if label == "optional range map" then
        for (key,i) in [(low,(1 : Int)),(high,7)] do
          let some (.mk (.int raw) span,u,false) := st.boundExprs.get? key
            | throw <| IO.userError "expected two recorded literal bounds after folding"
          let owner := BodyQuant.endpointCx c key u
          unless raw == i && (owner.wantAtRec u span).isNone && (bvAt owner span).isNone do
            throw <| IO.userError "expected plain integer bounds at the saved owners"
        unless c.patTyRec c.unit ⟨426,427⟩ == some .bool do
          throw <| IO.userError "missing shadowing Boolean binder"
    if let some labels := atoms then
      let some (Check.TypeDef.mk _ (.atoms names)) := st.types[1]?
        | throw <| IO.userError "missing atom declaration"
      unless names == labels.map (·.text) && c.patTyRec c.unit ⟨426,427⟩ == some .bool do
        throw <| IO.userError s!"wrong atom labels or inner binder ({label})"
    else if let .def_ _ := actual then
      let some ⟨_,.struct [⟨"a",.bool⟩,⟨"b",.option .bool⟩]⟩ := st.types[1]?
        | throw <| IO.userError "wrong row fields"
      let some ⟨_,.variant [⟨"Empty",[]⟩,⟨"Full",[⟨"0",.def_ 1⟩]⟩]⟩ := st.types[2]?
        | throw <| IO.userError "wrong variant fields"
    if let .mk _ (.type _) _ :: _ :: _ := bs then
      let Γ := Pipeline.Model.selfTy layout
      let σ ← IO.ofExcept (c.lay actual)
      let Δ := Γ.extend (c.temp "mapDomain") (.set σ)
      match actual, BodyQuant.outerElems 995 .empty Γ c actual σ Δ with
      | .range .., .ok xs =>
        unless xs.length == 7 do throw <| IO.userError s!"expected 7 integers, got {xs.length}"
      | .bool, .ok [_,_] => pure ()
      | .def_ 1, .ok xs =>
        let some labels := atoms | throw <| IO.userError "unexpected direct row enumeration"
        unless xs.length == labels.length do
          throw <| IO.userError s!"expected {labels.length} atoms, got {xs.length}"
      | .map .., .ok xs =>
        -- For each Boolean key, omit it or choose one of four sets.
        unless xs.length == 25 do throw <| IO.userError s!"expected 25 maps, got {xs.length}"
      | .def_ _, .error msg | .tuple .., .error msg | .option .., .error msg =>
        if atoms.isSome && actual == .def_ 1 then throw <| IO.userError "atom probe refused"
        if msg == exhausted then throw <| IO.userError s!"listed probe exhausted ({label})"
        let xs ← IO.ofExcept (tyVals 994 .empty Γ c actual σ)
        let count := match actual with
          | .option (.set (.tuple [.bool,.def_ 1])) => 1 + 2 ^ (2 * (atoms.getD []).length)
          | .option (.set (.option (.def_ 1))) => 1 + 2 ^ ((atoms.getD []).length + 1)
          | .option (.map (.option .bool) .bool) => 28
          | .option (.tuple [.bool,.def_ 1]) => 1 + 2 * (atoms.getD []).length
          | .option (.tuple _) => 5
          | .option (.set (.set .bool)) => 17
          | .option (.map (.def_ 1) (.def_ 1)) =>
            let n := (atoms.getD []).length
            1 + (n+1) ^ n
          | .option (.map .bool (.set .bool)) => 26
          | .option (.map .bool (.range ..)) => 65
          | .option (.range ..) => 8
          | .option _ => 3
          | .def_ 1 => 6
          | .def_ 2 => 7
          | _ => 8
        unless xs.length == count do
          throw <| IO.userError s!"expected {count} listed values, got {xs.length} ({label})"
      | _, _ => throw <| IO.userError s!"unexpected probe branch ({label})"
    let .ok ⟨.set .bool,_⟩ := tr 997 .empty (Pipeline.Model.selfTy layout) c rhs
      | throw <| IO.userError s!"initializer did not translate ({label})"
    let _ ← IO.ofExcept (trModel st)
  for (label,bs,expected) in cases do check label bs expected none
  let pair := TypeExpr.mk (.tuple [ty "Bool" 408,ty "Hue" 413]) ⟨407,417⟩
  let nested := TypeExpr.mk (.path (path "Option" 400) [pair]) ⟨400,418⟩
  let entry := TypeExpr.mk (.tuple [ty "Bool" 412,ty "Hue" 417]) ⟨411,421⟩
  let entries := TypeExpr.mk (.path (path "Set" 407) [entry]) ⟨407,422⟩
  let atomMap := TypeExpr.mk (.path (path "Map" 407) [ty "Hue" 411,ty "Hue" 415]) ⟨407,419⟩
  let atomOption := TypeExpr.mk (.path (path "Option" 400) [atomMap]) ⟨400,420⟩
  for labels in [[],[ident "A" 541,ident "B" 543,ident "C" 545]] do
    check "direct atoms" [typed (ty "Hue" 400),binder 426] (some (.def_ 1)) (some labels)
    check "set of tuple rows" [typed (optional 400 entries),binder 426]
      (some (.option (.set (.tuple [.bool,.def_ 1])))) (some labels)
    check "set of optional atoms" [typed (optional 400 atomSet),binder 426]
      (some (.option (.set (.option (.def_ 1))))) (some labels)
    check "optional atom map" [typed atomOption,binder 426]
      (some (.option (.map (.def_ 1) (.def_ 1)))) (some labels)
    check "nested atoms" [typed nested,binder 426]
      (some (.option (.tuple [.bool,.def_ 1]))) (some labels)
  IO.println "Verified direct and nested atom binders with empty and populated domains"
  IO.println "Verified selected singleton and shadowing set initializers"
  IO.println "Verified mixed typed and literal union binders"

end QuantProjectionControl

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant

open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyLimits (RequestRoots)

/-- Predicate-depth control. The combined proof must accept the
body induction's finishing rule and arbitrary residual fuel. -/
private theorem predicateBudget {p : Input} {rs : RequestRoots p.st} {n : Nat} {c : Cx}
    {b mid out : St} {raw v : Check.V} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    {l : SExpr} {xs : List SExpr} {sp setPos : Span}
    (selected : BodySound.Selected p rs)
    (here : BodyExpr.BodyUse rs (checkDepth-3) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    BodyExpr.Ready n Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) τ := by
  exact selectedMembership selected here (by unfold PendingWrite; decide) lhs rhs

open BodyHistory BodyLayout BodyLayout.NamedDispatch in
/-- A membership test inside a literal set can itself probe a call.
Recover its type and exclude pattern shadows even without inference.
When the call inferred Some, lift its vacant path through both tests
and the set traversal. -/
private theorem nestedProbe {st : St} {rs : RequestRoots st} {d n : Nat}
    {c : BodyLimits.ScanCx} {b mid z : St} {w raw result Φ Γ τ}
    {l r : SExpr} {xs : List SExpr} {outer inner setPos loc sp : Span}
    {p : _root_.Surface.Path} {args : List _root_.Surface.Arg}
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.binary .in_ l (.mk (.set xs) setPos)) outer) w raw mid result z n Φ Γ c τ)
    (valid : Index.State (Index.extent b) b)
    (item : _root_.Surface.Expr.mk
      (.binary .in_ (.mk (.call (.mk (.path p) loc) args) sp) r) inner ∈ xs) :
    ∃ i a t u, ValueRun i a (.mk (.call (.mk (.path p) loc) args) sp) t u ∧
      (∃ ty, BodyLimits.typed c sp = some ty) ∧ PatternFree c u ∧
      (Inferred p loc args sp a u →
        NamedDispatch.Vacant (.mk (.binary .in_ l (.mk (.set xs) setPos)) outer) p.span b z) := by
  have path : ChildVisit (.mk (.binary .in_ l (.mk (.set xs) setPos)) outer)
      (.mk (.call (.mk (.path p) loc) args) sp) :=
    ChildVisit.trans ChildVisit.membership.2
      (ChildVisit.trans (ChildVisit.item .set item) ChildVisit.membership.1)
  obtain ⟨_,_,_,_,run,_,slice,keep⟩ := membershipProbeRecording here valid path
  exact ⟨_,_,_,_,run,(run.checkedValue (keep c.source)).recorded,
    (keep c.source).patterns,fun inferred => slice.names inferred.vacant⟩

open BodyLayout.NamedDispatch

/-- Two syntactically identical domains. Select the second using its
actual post-prefix state, even if checking the first changed it. -/
private theorem secondDomain {d : Nat} {seq : Bool} {pat : _root_.Surface.Pattern}
    {e root : SExpr} {loc : Span} {b z start a u : St} {xs acc t}
    (path : BinderPath.Path d seq [.mk pat (.in_ e) loc,.mk pat (.in_ e) loc] b z root start xs)
    (first : (bindersFrom d seq ([],[]) [.mk pat (.in_ e) loc]).run start = .ok (acc,a))
    (second : (Check.valueDomainAt d e none seq).run a = .ok (t,u)) :
    NameSlice b z root a u e :=
  BinderPath.namesAt (path.along (pat := pat) (loc := loc) (rest := []) rfl first second)

open BodyHistory BodyLayout in
/-- A call in the second domain of a filtered sequence comprehension
keeps its exact path through the filter, projection and scope exit. -/
private theorem filteredCall {d : Nat} {b start a u z : St} {v w acc t}
    {prior : SBinder} {pat : _root_.Surface.Pattern} {loc s pos sp : Span}
    {val guard : SExpr} {p : _root_.Surface.Path} {args : List _root_.Surface.Arg}
    (valid : Index.State (Index.extent b) b) (dest : Index.Good (Index.extent b) w)
    (enter : Check.enter.run b = .ok ((),start))
    (run : (Check.exprBodyAt (d+2) (.mk (.seqOf val
      [prior,.mk pat (.in_ (.mk (.call (.mk (.path p) pos) args) sp)) loc] (some guard)) s)
      w).run b = .ok (v,z))
    (pre : (bindersFrom d true ([],[]) [prior]).run start = .ok (acc,a))
    (hit : (Check.valueDomainAt d (.mk (.call (.mk (.path p) pos) args) sp) none true).run a =
      .ok (t,u))
    (inferred : Inferred p pos args sp a u) :
    NamedDispatch.Vacant (.mk (.seqOf val
      [prior,.mk pat (.in_ (.mk (.call (.mk (.path p) pos) args) sp)) loc] (some guard)) s)
      p.span b z := by
  have path := BinderPath.collection (seq := true) (e := val) (g := some guard)
    (bs := [prior,.mk pat (.in_ (.mk (.call (.mk (.path p) pos) args) sp)) loc])
    (s := s) valid dest enter run
  exact (BinderPath.namesAt (path.along (pat := pat) (loc := loc) (rest := []) rfl pre hit)).names
    inferred.vacant

open BodyHistory in
/-- Sum accepts sequence domains, so its binder visit uses true. -/
private theorem sumPath {d : Nat} {b start z : St} {v w} {bs : List SBinder} {s : Span}
    {body : SBlock}
    (valid : Index.State (Index.extent b) b) (enter : Check.enter.run b = .ok ((),start))
    (run : (Check.exprBodyAt (d+2) (.mk (.quant .sum bs body) s) w).run b = .ok (v,z)) :
    BinderPath.Path d true bs b z (.mk (.quant .sum bs body) s) start [.block body] :=
  BinderPath.quantified valid enter run

open BodyHistory in
/-- The scanner can now exclude a sequence using just the surviving
domain write, even if the enclosing sum was coerced. -/
private theorem sumKeep {st : St} {rs : RequestRoots st} {d n : Nat} {c : Cx}
    {b mid z : St} {w raw result Φ Γ τ} {body : SBlock} {sp loc : Span}
    {pat : _root_.Surface.Pattern} {dom : _root_.Surface.Domain}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.quant .sum [.mk pat dom loc] body) sp)
      w raw mid result z n Φ Γ c τ)
    (valid : Index.State (Index.extent b) b) :
    ∀ s e i a u, Check.enter.run b = .ok ((),s) → dom = .in_ e → d = i+1 →
      (Check.exprAt i e none).run s = .ok (a,u) → BodyStmt.TypeWrite.Survives c u e.sp := by
  intro s e i a u enter kind depth checked
  exact (singleDomainWrites here valid enter kind depth checked).2 (.here checked)

open BodyHistory in
/-- Start with the sum itself. No child BodyUse, surviving writes
or equality between the parent's two exits is supplied. -/
private theorem sumFromParent {st b start mid z u : St} {rs : RequestRoots st}
    {d j n k : Nat} {xs : List SExpr} {sp pos loc name path : Span} {x : _root_.Surface.Ident}
    {w raw result Φ Γ τ} {c : Cx} {σ : Ty} {t : Check.Ty} {body : SBlock}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.quant .sum
      [.mk (.mk (.path ⟨[x],path⟩) name) (.in_ (.mk (.set xs) pos)) loc] body) sp)
      w raw mid result z n Φ Γ c τ)
    (valid : Index.State (Index.extent b) b)
    (enter : Check.enter.run b = .ok ((),start))
    (domain : (checkDomain d (.in_ (.mk (.set xs) pos))).run start = .ok (t,u))
    (layout : Front.lay c.st Front.layDepth t = some σ)
    (scan : BodyLimits.Scanned j c k (.value (.mk (.set xs) pos)))
    (tree : LiteralTree (fun p => c.wantAtRec c.unit p = none) (.mk (.set xs) pos)) :
    (∃ a, tr k Φ Γ c (.mk (.set xs) pos) = .ok ⟨.set σ,a⟩) ∧
    (∃ a, tr k (Φ.extend (c.temp "sum") (.pair .int (.set σ)) .int) Γ c.deeper
      (.mk (.set xs) pos) = .ok ⟨.set σ,a⟩) := by
  obtain ⟨i,v,depth,checked,kind⟩ := domainValue domain
  have both (Ω : FnTyEnv) (target : Cx) (same : BodyStmt.caller target = BodyStmt.caller c) :
      DomainIH j d k Ω Γ c target start u (.in_ (.mk (.set xs) pos)) t :=
    singleLiteralDomain here valid enter domain tree same
  exact ⟨both Φ c rfl σ layout i v depth checked kind scan,
    both _ c.deeper rfl σ layout i v depth checked kind scan⟩

/-- A live outer name forces quantVar to pick a new prefix. The full
caller changes, but nested sets and maps keep all three reads. -/
private theorem shadowDomain {c : Cx} {x : String} {a u : St}
    {l d k : Nat} {Φ : FnTyEnv} {Γ : TyEnv} {items : List SExpr} {pos : Span} {t : Check.Ty}
    (shadow : c.name x ∈ c.live)
    (tree : LiteralTree (fun p => c.wantAtRec c.unit p = none) (.mk (.set items) pos))
    (active : a.record = true) (keep : WritesInside c a u (.mk (.set items) pos)) :
    let next := (c.quantVar x).bind x
    BodyStmt.caller next ≠ BodyStmt.caller c ∧
      DomainIH l d k Φ Γ c next a u (.in_ (.mk (.set items) pos)) t := by
  refine ⟨?_,DomainIH.literalSet tree rfl active keep⟩
  intro same
  have fn := congrArg Cx.fn same
  change (c.quantVar x).fn = c.fn at fn
  apply c.quantVar_avoids x
  unfold Cx.name
  rw [fn]
  exact shadow

private theorem changedKey {c : Cx} {key : String} (other : key ≠ c.key) :
    literalSource { c with key := key } ≠ literalSource c := by
  exact fun same => other (congrArg (fun r => r.2.2) same)

/-- A quantified predicate can follow preceding bindings. Its
statement path supplies the entry index for a later literal domain. -/
private theorem predicateDomain {st : St} {rs : RequestRoots st}
    {b start mid z a u : St} {n budget l k : Nat} {c target : Cx} {Δ : TyEnv}
    {w raw result Φ Γ τ acc t} {sp pos loc : Span} {body : SBlock}
    {pat : _root_.Surface.Pattern} {bs rest : List SBinder} {xs : List SExpr}
    (here : BodyExpr.ExprReached rs (checkDepth-5+2) b (.mk (.quant .all bs body) sp)
      w raw mid result z n Φ Γ c τ)
    (enter : Check.enter.run b = .ok ((),start))
    (suffix : LocalBinders rs (checkDepth-5) start bs budget Δ c a acc
      (.mk pat (.in_ (.mk (.set xs) pos)) loc :: rest) (k+1) Φ Δ target)
    (translation : QuantPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ (.mk (.set xs) pos)) loc :: rest))
    (domain : (checkDomain (checkDepth-5) (.in_ (.mk (.set xs) pos))).run a = .ok (t,u))
    (tree : LiteralTree (fun p => c.wantAtRec c.unit p = none) (.mk (.set xs) pos)) :
    DomainIH l (checkDepth-5) k Φ Δ c target a u (.in_ (.mk (.set xs) pos)) t :=
  literalBooleanDomain true here (by intro low; unfold PendingWrite at low; omega)
    enter suffix translation domain tree

/-- Recover both indices at action depth without assuming that the
model state differs from Bool or first classifying the action form. -/
private theorem actionDomainIndices {st : St} {rs : RequestRoots st}
    {b mid z : St} {n : Nat} {c : Cx} {raw result Φ Γ τ}
    {bs : List SBinder} {body : SBlock} {sp : Span}
    (here : BodyExpr.ExprReached rs (checkDepth-4) b (.mk (.quant .exists_ bs body) sp)
      (some .bool) raw mid result z n Φ Γ c τ) :
    BodyStmt.RhsIndices b (some .bool) :=
  statementIndices here (by unfold PendingWrite; decide)

private def mapDomain (outer inner key value : Span) : SExpr :=
  .mk (.set [.mk (.map [(.mk (.int 7) key, .mk (.bool true) value)]) inner]) outer

private theorem mapDomainTree (outer inner key value : Span) :
    LiteralTree (fun _ => True) (mapDomain outer inner key value) := by
  refine .set trivial ?_
  simp only [List.mem_singleton, forall_eq]
  refine .map trivial ?_ ?_
  · simp only [List.mem_singleton, forall_eq]
    exact .atom .integer trivial
  · simp only [List.mem_singleton, forall_eq]
    exact .atom .boolean trivial

open BodyHistory BodyHistory.RecordingFrame in
/-- Protect the value of a map inside the selected binder. Later
binders still have the same recording mode and declaration sources. -/
private theorem nestedDestination {mode : Slots.Mode} {d : Nat} {s t : St}
    {outer inner key value : Span} {v : Check.V} {w : Option Check.Ty}
    (active : Active (Slots.focus mode value) s)
    (run : (Check.exprAt d (mapDomain outer inner key value) w).run s = .ok (v,t)) :
    Active (Slots.focus mode value) t ∧
      wantSlot (Slots.focus mode value).key t = wantSlot (Slots.focus mode value).key s := by
  have tree := mapDomainTree outer inner key value
  obtain ⟨later,interval⟩ := tree.walks run active
  exact ⟨later,wantFrame interval⟩

open BodyHistory BodyLayout in
/-- When the parent and the selected occurrence share a span, the
source budget cannot authorize a separated parent write. -/
private theorem duplicateDestination {d m : Nat} {b mid start a u post : St}
    {e root x : SExpr} {seq : Bool} {loc : Span} {pat : _root_.Surface.Pattern}
    {bs prior rest : List SBinder} {xs : List BodyLimits.Occurrence.Node}
    (path : BinderPath.Path d seq bs b mid root start xs)
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (child : InsideValue a u e x post) (same : root.sp = x.sp) :
    ¬ Slots.Room x.sp (BodyLimits.Occurrence.visit m (.expr root)) 1 := by
  intro room
  have away := (domainApart (Slots.Mode.ofState a) path split child room).1
  exact away ⟨rfl,rfl⟩ same

/-- The predicate occurrence pays for the Boolean inside the map,
the map itself and its enclosing set. No destination lookup is given. -/
private theorem existsMapDomain {st : St} {rs : RequestRoots st}
    {b start mid z a u : St} {n budget l k : Nat} {c target : Cx} {Δ : TyEnv}
    {raw result Φ Γ τ acc t} {sp pos loc : Span} {body : SBlock}
    {pat : _root_.Surface.Pattern} {bs rest : List SBinder} {inner key value : Span}
    (here : BodyExpr.ExprReached rs (checkDepth-5+2) b (.mk (.quant .exists_ bs body) sp)
      (some .bool) raw mid result z n Φ Γ c τ)
    (enter : Check.enter.run b = .ok ((),start))
    (suffix : LocalBinders rs (checkDepth-5) start bs budget Δ c a acc
      (.mk pat (.in_ (mapDomain pos inner key value)) loc :: rest) (k+1) Φ Δ target)
    (translation : QuantPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ (mapDomain pos inner key value)) loc :: rest))
    (domain : (checkDomain (checkDepth-5) (.in_ (mapDomain pos inner key value))).run a = .ok (t,u)) :
    DomainIH l (checkDepth-5) k Φ Δ c target a u (.in_ (mapDomain pos inner key value)) t := by
  apply predicateLiteralDomain false here (by decide) enter suffix translation domain
  exact mapDomainTree _ _ _ _

/-- The action also returns Bool. The reached value alone identifies
the guard, without a separate statement witness. -/
private theorem booleanGuardDomain {st : St} {rs : RequestRoots st}
    {b start mid z a u : St} {n budget l k : Nat} {c target : Cx} {Δ : TyEnv}
    {raw result Φ Γ τ acc t} {sp pos loc : Span} {body : SBlock}
    {pat : _root_.Surface.Pattern} {bs rest : List SBinder} {inner key value : Span}
    (state : rs.state = .bool)
    (here : BodyExpr.ExprReached rs (checkDepth-6+2) b (.mk (.quant .exists_ bs body) sp)
      (some rs.state) raw mid result z n Φ Γ c τ)
    (enter : Check.enter.run b = .ok ((),start))
    (suffix : LocalBinders rs (checkDepth-6) start bs budget Δ c a acc
      (.mk pat (.in_ (mapDomain pos inner key value)) loc :: rest) (k+1) Φ Δ target)
    (translation : QuantPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ (mapDomain pos inner key value)) loc :: rest))
    (domain : (checkDomain (checkDepth-6) (.in_ (mapDomain pos inner key value))).run a = .ok (t,u)) :
    DomainIH l (checkDepth-6) k Φ Δ c target a u (.in_ (mapDomain pos inner key value)) t := by
  rw [state] at here
  apply statementLiteralDomain false here (by unfold PendingWrite; decide) enter suffix translation domain
  exact mapDomainTree _ _ _ _

/-- A state-valued choice can be an ordinary action return. Recover
its recording interval without a caller-supplied probe or prefix. -/
private theorem choiceReturnReads {st : St} {rs : RequestRoots st}
    {b mid z : St} {n : Nat} {c : Cx} {raw result Φ Γ τ}
    {sp : Span} {bs : List SBinder} {body : SBlock}
    (here : BodyExpr.ExprReached rs (checkDepth-4) b (.mk (.quant .choose bs body) sp)
      (some rs.state) raw mid result z n Φ Γ c τ) :
    DestinationReads c b z (.mk (.quant .choose bs body) sp) := by
  apply statementReads here (by unfold PendingWrite; decide) (by simp)
  intro _ a miss
  cases miss
  rfl

/-- A choice in a guard uses a literal set of Booleans. There is
no independent index, recording or destination premise. -/
private theorem guardedChoiceDomain {st : St} {rs : RequestRoots st}
    {b start mid z last : St} {n l k : Nat} {c : Cx} {raw result Φ Γ τ t}
    {sp loc path name item pos : Span} {x : _root_.Surface.Ident} {body : SBlock}
    (here : BodyExpr.ExprReached rs (checkDepth-6+2) b (.mk (.quant .choose
      [.mk (.mk (.path ⟨[x],path⟩) name) (.in_ (.mk (.set [.mk (.bool true) item]) pos)) loc]
      body) sp) (some .bool) raw mid result z n Φ Γ c τ)
    (enter : Check.enter.run b = .ok ((),start)) :
    NamedDomain l (checkDepth-6) k Φ Γ c start last x name
      (.in_ (.mk (.set [.mk (.bool true) item]) pos)) t := by
  apply expectedNamedDomain here (by unfold PendingWrite; decide) (by simp) enter
  refine .set trivial ?_
  simp only [List.mem_singleton, forall_eq]
  exact .atom .boolean trivial

/-- A listed binder after a checked prefix can read its recorded
pattern under the translator's renamed scope. No equality of local
environments, or pattern history supplied by the caller, is needed. -/
private theorem listedAtPrefix {st : St} {rs : RequestRoots st}
    {b start mid z a u post : St} {n budget k : Nat} {c target : Cx} {Δ : TyEnv}
    {raw result Φ Γ τ acc t} {sp loc : Span} {body : SBlock}
    {pat : _root_.Surface.Pattern} {bs rest : List SBinder} {ty : _root_.Surface.TypeExpr}
    (here : BodyExpr.ExprReached rs (checkDepth-5+2) b (.mk (.quant .all bs body) sp)
      (some .bool) raw mid result z n Φ Γ c τ)
    (enter : Check.enter.run b = .ok ((),start))
    (suffix : LocalBinders rs (checkDepth-5) start bs budget Δ c a acc
      (.mk pat (.type ty) loc :: rest) (k+1) Φ Δ target)
    (translation : QuantPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.type ty) loc :: rest))
    (domain : (checkDomain (checkDepth-5) (.type ty)).run a = .ok (t,u))
    (note : (Check.notePat pat.sp t).run u = .ok ((),post)) :
    PatternHistory post target pat.sp := by
  have valid := (statementIndices here (by unfold PendingWrite; decide)).1
  exact historyAtPrefix here (BinderPath.quantified valid enter here.body)
    suffix domain note translation.unit

private def boolBinder (x : _root_.Surface.Ident) (path name item pos loc : Span) : SBinder :=
  .mk (.mk (.path ⟨[x],path⟩) name) (.in_ (.mk (.set [.mk (.bool true) item]) pos)) loc

/-- The second domain starts in the scope produced by the first
binder. The caller supplies the scan, with no per-binder premises. -/
private theorem twoNamedChildren {st : St} {rs : RequestRoots st}
    {b start mid z : St} {n l budget : Nat} {c : Cx} {raw result Φ Γ τ}
    {sp s₁ s₂ p₁ p₂ a₁ a₂ e₁ e₂ b₁ b₂ : Span}
    {x y : _root_.Surface.Ident} {body : SBlock}
    (here : BodyExpr.ExprReached rs (checkDepth-5+2) b (.mk (.quant .all
      [boolBinder x p₁ a₁ e₁ s₁ b₁,boolBinder y p₂ a₂ e₂ s₂ b₂] body) sp)
      (some .bool) raw mid result z n Φ Γ c τ)
    (enter : Check.enter.run b = .ok ((),start))
    (scan : BooleanScan c (budget+2) l
      [boolBinder x p₁ a₁ e₁ s₁ b₁,boolBinder y p₂ a₂ e₂ s₂ b₂] body) :
    BinderChildren rs (checkDepth-5) start
      [boolBinder x p₁ a₁ e₁ s₁ b₁,boolBinder y p₂ a₂ e₂ s₂ b₂] budget Γ c Φ := by
  apply scannedChildren here.finalState scan
  apply namedLiteralChildren true here (by unfold PendingWrite; decide) enter
  intro p dom loc mem
  simp only [List.mem_cons,List.not_mem_nil,or_false,boolBinder] at mem
  rcases mem with eq | eq <;> cases eq
  all_goals
    refine ⟨_,_,_,_,_,rfl,rfl,.set trivial ?_⟩
    simp only [List.mem_singleton,forall_eq]
    exact .atom .boolean trivial

/-- The filter and the projection can write unrelated destinations.
Observe even the map value inside a later set domain. -/
private theorem filteredDomain {st : St} {rs : RequestRoots st}
    {b start mid z : St} {n : Nat} {c : Cx} {raw result Φ Γ τ}
    {sp loc pos inner key value : Span} {f e : SExpr}
    {pat : _root_.Surface.Pattern} {bs prior rest : List SBinder}
    (here : BodyExpr.ExprReached rs (checkDepth-5+2) b (.mk (.setOf e bs (some f)) sp)
      none raw mid result z n Φ Γ c τ)
    (enter : Check.enter.run b = .ok ((),start))
    (split : bs = prior ++ .mk pat (.in_ (mapDomain pos inner key value)) loc :: rest) :
    LiteralTree (fun p => c.wantAtRec c.unit p = none) (mapDomain pos inner key value) := by
  have shallow : ¬ PendingWrite (checkDepth-5+4) := by unfold PendingWrite; decide
  have idx := statementIndices here shallow
  have path := BinderPath.collection (seq := false) (bs := bs) (g := some f) (e := e) (s := sp)
    idx.1 idx.2 enter here.body
  exact firstLetDomainPlain here rfl path split (mapDomainTree _ _ _ _)

/-- No filter, after an arbitrary translated prefix. The caller
does not need to prove temporary freshness for this name. -/
private theorem projectedBinder {st : St} {rs : RequestRoots st}
    {b start mid z a last : St} {n l k budget : Nat} {c target : Cx} {Δ : TyEnv}
    {raw result Φ Γ τ acc} {sp loc path name item pos : Span}
    {x : _root_.Surface.Ident} {e : SExpr} {bs rest : List SBinder}
    (here : BodyExpr.ExprReached rs (checkDepth-5+2) b (.mk (.setOf e bs none) sp)
      none raw mid result z n Φ Γ c τ)
    (enter : Check.enter.run b = .ok ((),start))
    (suffix : LocalBinders rs (checkDepth-5) start bs budget Δ c a acc
      (boolBinder x path name item pos loc :: rest) (k+1) Φ Δ target)
    (translation : UnionPrefix Φ Γ c bs budget (k+1) Δ target
      (boolBinder x path name item pos loc :: rest)) :
    BinderInputs l (checkDepth-5) k Φ Δ c target target a last
      (.mk (.path ⟨[x],path⟩) name) (.in_ (.mk (.set [.mk (.bool true) item]) pos)) := by
  apply projectionBinderInputs here rfl enter suffix translation
  · refine .set trivial ?_
    simp only [List.mem_singleton,forall_eq]
    exact .atom .boolean trivial
  · intro _ _ eq; cases eq

private def CheckedUnion (p : Input) (rs : RequestRoots p.st) (r : Whole2.Ref)
    (bs : List SBinder) : Prop :=
  let c := (Cx.forCall p.st r.unit r.key r.decl.name.text).bindState r.decl
  let Γ := Model.selfTy p.S
  ∃ graph model b start, Check.checkModel graph model true = .ok p.st ∧
    BodyEntry.Entry rs false (BodySound.rootOf r) b c (.graph graph model) ∧
    Check.enter.run b = .ok ((),start) ∧
    UnionInputs rs 999 (checkDepth-5) start bs 995 .empty Γ c ∧
    UnionChildren rs (checkDepth-5) start bs 995 .empty Γ c ∧
    ∃ acc m j Δ target, (Check.bindersAt (checkDepth-5+1) bs false).run start = .ok (acc,m) ∧
      LocalBinders rs (checkDepth-5) start bs 995 Δ c m acc [] j .empty Δ target ∧
      UnionPrefix .empty Γ c bs 995 j Δ target []

/-- Use the same predicate occurrence and receiver layout as BodySound.test.
Neither the checked visit nor a scan of the initializer is a premise. -/
private theorem selectedProjection {p : Input} {rs : RequestRoots p.st} {r : Whole2.Ref}
    {pat : _root_.Surface.Pattern} {bs : List SBinder} {ss : List SStmt}
    {value tail : SExpr} {g : Option SExpr} {sp loc pos : Span}
    (selected : BodySound.Selected p rs) (mem : r ∈ p.predicates)
    (lay : Front.lay p.st Front.layDepth rs.state = some p.S)
    (body : r.decl.body = .mk (.let_ pat none (.mk (.setOf value bs g) sp) loc :: ss) tail pos)
    (each : ∀ ⦃q dom site⦄, _root_.Surface.Binder.mk q dom site ∈ bs →
      ∃ x path name, q = .mk (.path ⟨[x],path⟩) name ∧ ProjectionDomain
          ((Cx.forCall p.st r.unit r.key r.decl.name.text).bindState r.decl) q dom) :
    CheckedUnion p rs r bs := by
  obtain ⟨graph,model,hc⟩ := selected.checked
  obtain ⟨i,pos⟩ := List.getElem?_of_mem mem
  have req : BodyEntry.Requested rs false (BodySound.rootOf r)
      ((Cx.forCall p.st r.unit r.key r.decl.name.text).bindState r.decl) :=
    ⟨⟨i,selected.input.occurrence pos⟩,rfl⟩
  obtain ⟨b,start,entry,enter,inputs,children,final⟩ :=
    checkedProjectionInputs (Γ := Model.selfTy p.S) hc selected.selected selected.scan req
      (fun _ => ⟨_,lay,rfl⟩) body each
  exact ⟨graph,model,b,start,hc,entry,enter,inputs,children,final⟩

/-- A singleton Boolean domain has no nonfinal probe. -/
private theorem singleUnionChildren {p : Input} {rs : RequestRoots p.st} {r : Whole2.Ref}
    {pat : _root_.Surface.Pattern} {ss : List SStmt} {tail : SExpr}
    {sp loc pos value p₁ e₁ s₁ b₁ : Span}
    (selected : BodySound.Selected p rs) (mem : r ∈ p.predicates)
    (lay : Front.lay p.st Front.layDepth rs.state = some p.S)
    (body : r.decl.body = .mk (.let_ pat none (.mk (.setOf (.mk (.path ⟨[⟨"x",value⟩],value⟩) value)
      [boolBinder ⟨"x",p₁⟩ p₁ p₁ e₁ s₁ b₁] none) sp) loc :: ss) tail pos) :
    let bs := [boolBinder ⟨"x",p₁⟩ p₁ p₁ e₁ s₁ b₁]
    CheckedUnion p rs r bs := by
  apply selectedProjection selected mem lay body
  intro q dom site member
  simp only [List.mem_cons,List.not_mem_nil,or_false,boolBinder] at member
  cases member
  refine ⟨_,_,_,rfl,_,_,rfl,.set trivial ?_⟩
  simp only [List.mem_singleton,forall_eq]
  exact .atom .boolean trivial

/-- A translated expression binder before another binder receives
a second allowance for enumeration, in the actual translated scope. -/
private theorem paidUnionStep {st : St} {rs : RequestRoots st}
    {start a : St} {d budget l k : Nat} {c target : Cx} {Γ Δ : TyEnv}
    {Φ : FnTyEnv} {pat : _root_.Surface.Pattern} {acc t} {loc : Span}
    {bs rest : List SBinder} {next : SBinder} {e value : SExpr}
    {σ : Ty} {term : Tm Φ Δ (.set σ)}
    (scan : UnionScan c (budget+1) l bs value)
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat (.in_ e) loc :: next :: rest) (k+1) Φ Δ target)
    (translation : UnionPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ e) loc :: next :: rest))
    (read : binderDom (k+1) Φ Δ target pat.sp (.in_ e) = .ok (⟨.set σ,term⟩,t,false))
    (closed : target.closedValues t = true) :
    tyDom (k+1) Φ Δ target t ≠ .error exhausted := by
  have paid := scan.expressionProbe suffix translation read (by simp)
  exact (closedBudget closed).2 (paid closed)

/-- The union environment is allowed to shadow an earlier mapDomain
temporary. It must preserve every source variable still in scope. -/
private theorem middleUnionSpace {Φ : FnTyEnv} {Γ Δ : TyEnv}
    {c target : Cx} {x : _root_.Surface.Ident} {budget k : Nat}
    {path name item pos loc : Span} {t : Check.Ty} {σ : Ty}
    (step : UnionPrefix Φ Γ c (List.replicate 3 (boolBinder x path name item pos loc))
      budget (k+1) Δ target [boolBinder x path name item pos loc,boolBinder x path name item pos loc])
    (free : c.temp "mapDomain" ∉ c.live) :
    BodyStmt.Preserves target Δ (unionBase (k+1) Φ Δ target t σ false
      [boolBinder x path name item pos loc]) := by
  apply unionPreserves
  intro _ _ _ _
  apply step.namedSpace _ _ free
  intro p dom site mem
  have eq := (List.mem_replicate.mp mem).2
  cases eq
  exact ⟨_,_,_,rfl⟩

/-- Both occurrences spell x. The first pays for enumeration before
the second installs its own x at a different source position. -/
private theorem shadowingUnionChildren {p : Input} {rs : RequestRoots p.st} {r : Whole2.Ref}
    {pat : _root_.Surface.Pattern} {ss : List SStmt} {tail : SExpr}
    {sp loc pos value p₁ e₁ s₁ b₁ p₂ e₂ s₂ b₂ : Span}
    (selected : BodySound.Selected p rs) (mem : r ∈ p.predicates)
    (lay : Front.lay p.st Front.layDepth rs.state = some p.S)
    (body : r.decl.body = .mk (.let_ pat none (.mk (.setOf (.mk (.path ⟨[⟨"x",value⟩],value⟩) value)
      [boolBinder ⟨"x",p₁⟩ p₁ p₁ e₁ s₁ b₁,boolBinder ⟨"x",p₂⟩ p₂ p₂ e₂ s₂ b₂] none) sp) loc :: ss) tail pos) :
    let bs := [boolBinder ⟨"x",p₁⟩ p₁ p₁ e₁ s₁ b₁,boolBinder ⟨"x",p₂⟩ p₂ p₂ e₂ s₂ b₂]
    CheckedUnion p rs r bs := by
  apply selectedProjection selected mem lay body
  intro q dom site member
  simp only [List.mem_cons,List.not_mem_nil,or_false,boolBinder] at member
  rcases member with eq | eq <;> cases eq
  all_goals
    refine ⟨_,_,_,rfl,_,_,rfl,.set trivial ?_⟩
    simp only [List.mem_singleton,forall_eq]
    exact .atom .boolean trivial

/-- A nonfinal typed map domain is followed by a Boolean binder of
the same name. Only the type actually recorded at the first binder
is needed, with no probe, layout or translation premise for the map. -/
private theorem mixedUnionChildren {p : Input} {rs : RequestRoots p.st} {r : Whole2.Ref}
    {pat : _root_.Surface.Pattern} {ss : List SStmt} {tail : SExpr} {te : _root_.Surface.TypeExpr}
    {sp loc pos value p₁ b₁ p₂ e₂ s₂ b₂ : Span}
    (selected : BodySound.Selected p rs) (mem : r ∈ p.predicates)
    (lay : Front.lay p.st Front.layDepth rs.state = some p.S)
    (recorded : let c := (Cx.forCall p.st r.unit r.key r.decl.name.text).bindState r.decl
      c.patTyRec c.unit p₁ = some (.map .bool (.set .bool)))
    (body : r.decl.body = .mk (.let_ pat none (.mk (.setOf (.mk (.path ⟨[⟨"x",value⟩],value⟩) value)
      [.mk (.mk (.path ⟨[⟨"x",p₁⟩],p₁⟩) p₁) (.type te) b₁,
       boolBinder ⟨"x",p₂⟩ p₂ p₂ e₂ s₂ b₂] none) sp) loc :: ss) tail pos) :
    CheckedUnion p rs r [.mk (.mk (.path ⟨[⟨"x",p₁⟩],p₁⟩) p₁) (.type te) b₁,
      boolBinder ⟨"x",p₂⟩ p₂ p₂ e₂ s₂ b₂] := by
  apply selectedProjection selected mem lay body
  intro q dom site member
  simp only [List.mem_cons,List.not_mem_nil,or_false,boolBinder] at member
  rcases member with eq | eq <;> cases eq
  · refine ⟨_,_,_,rfl,?_⟩
    intro t read
    rw [Option.some.inj (read.symm.trans recorded)]
    exact .map (.field .bool) (.set (.field .bool))
  · refine ⟨_,_,_,rfl,_,_,rfl,.set trivial ?_⟩
    simp only [List.mem_singleton,forall_eq]
    exact .atom .boolean trivial

/-- At a failed enumeration no slot is installed. Even with no
freshness evidence, the committed probe cannot have exhausted fuel. -/
private theorem refusedUnionProbe {st : St} {rs : RequestRoots st}
    {start a : St} {d budget l k : Nat} {c target : Cx} {Γ Δ : TyEnv}
    {Φ : FnTyEnv} {pat : _root_.Surface.Pattern} {acc t} {loc : Span}
    {bs rest : List SBinder} {next : SBinder} {e value : SExpr}
    {σ : Ty} {term : Tm Φ Δ (.set σ)} {msg : String}
    (scan : UnionScan c (budget+1) l bs value)
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat (.in_ e) loc :: next :: rest) (k+1) Φ Δ target)
    (translation : UnionPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ e) loc :: next :: rest))
    (read : binderDom (k+1) Φ Δ target pat.sp (.in_ e) = .ok (⟨.set σ,term⟩,t,false))
    (closed : target.closedValues t = true)
    (refused : outerElems (k+1) Φ Δ target t σ
      (Δ.extend (target.temp "mapDomain") (.set σ)) = .error msg) :
    msg ≠ exhausted ∧ BodyStmt.Preserves target Δ
      (unionBase (k+1) Φ Δ target t σ false (next :: rest)) := by
  obtain ⟨paid,keep⟩ := scan.probeAt suffix translation read (by
    rintro _ _ _ _ _ ⟨xs,ok⟩
    rw [refused] at ok
    contradiction)
  refine ⟨?_,keep⟩
  rintro rfl
  exact outerProbe _ _ ((closedBudget closed).2 (paid (by simp) closed)) refused

/-- Both record layers and all three columns are paid for by the
one outer scan, including the intermediate product checks. -/
private theorem listedTupleDomain {a : BodyLimits.ScanCx} {Φ : FnTyEnv} {Γ : TyEnv}
    {d n count : Nat} {s : Span}
    (size : BodyLimits.sizeOfDomain (domainWalk d) a s n .typeDom
      (.tuple [.bool,.tuple [.bool,.bool]]) = .ok count) :
    ∃ u, typeDom n Φ Γ a (.tuple [.bool,.tuple [.bool,.bool]]) =
      .ok ⟨.set (.pair .bool (.pair .bool .bool)),u⟩ := by
  apply scannedTypeDomain size rfl rfl rfl
  apply listedInputs (.inl ⟨_,rfl⟩) rfl
  intro b _
  apply ListedValues.tuple
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl)
  · exact ListedValues.bool
  apply ListedValues.tuple
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self,forall_eq]
  exact ListedValues.bool

/-- Use the first recorded type and the selected initializer to
recover the checked union through a shadowing Boolean binder. -/
private theorem typedShadowChildren {p : Input} {rs : RequestRoots p.st} {r : Whole2.Ref}
    {pat : _root_.Surface.Pattern} {ss : List SStmt} {tail : SExpr} {te : _root_.Surface.TypeExpr}
    {sp loc pos value p₁ b₁ p₂ e₂ s₂ b₂ : Span}
    {t : Check.Ty} (shape : ProjectionType p.st t)
    (selected : BodySound.Selected p rs) (mem : r ∈ p.predicates)
    (lay : Front.lay p.st Front.layDepth rs.state = some p.S)
    (recorded : let c := (Cx.forCall p.st r.unit r.key r.decl.name.text).bindState r.decl
      c.patTyRec c.unit p₁ = some t)
    (body : r.decl.body = .mk (.let_ pat none (.mk (.setOf (.mk (.path ⟨[⟨"x",value⟩],value⟩) value)
      [.mk (.mk (.path ⟨[⟨"x",p₁⟩],p₁⟩) p₁) (.type te) b₁,
       boolBinder ⟨"x",p₂⟩ p₂ p₂ e₂ s₂ b₂] none) sp) loc :: ss) tail pos) :
    CheckedUnion p rs r [.mk (.mk (.path ⟨[⟨"x",p₁⟩],p₁⟩) p₁) (.type te) b₁,
      boolBinder ⟨"x",p₂⟩ p₂ p₂ e₂ s₂ b₂] := by
  apply selectedProjection selected mem lay body
  intro q dom site member
  simp only [List.mem_cons,List.not_mem_nil,or_false,boolBinder] at member
  rcases member with eq | eq <;> cases eq
  · refine ⟨_,_,_,rfl,?_⟩
    intro t read
    rw [Option.some.inj (read.symm.trans recorded)]
    unfold Cx.bindState
    split <;> exact shape
  · refine ⟨_,_,_,rfl,_,_,rfl,.set trivial ?_⟩
    simp only [List.mem_singleton,forall_eq]
    exact .atom .boolean trivial

/-- The optional pair uses listed enumeration after the direct
probe refuses it. -/
private theorem listedUnionChildren {p : Input} {rs : RequestRoots p.st} {r : Whole2.Ref}
    {pat : _root_.Surface.Pattern} {ss : List SStmt} {tail : SExpr} {te : _root_.Surface.TypeExpr}
    {sp loc pos value p₁ b₁ p₂ e₂ s₂ b₂ : Span}
    (selected : BodySound.Selected p rs) (mem : r ∈ p.predicates)
    (lay : Front.lay p.st Front.layDepth rs.state = some p.S)
    (recorded : let c := (Cx.forCall p.st r.unit r.key r.decl.name.text).bindState r.decl
      c.patTyRec c.unit p₁ = some (.option (.tuple [.bool,.bool])))
    (body : r.decl.body = .mk (.let_ pat none (.mk (.setOf (.mk (.path ⟨[⟨"x",value⟩],value⟩) value)
      [.mk (.mk (.path ⟨[⟨"x",p₁⟩],p₁⟩) p₁) (.type te) b₁,
       boolBinder ⟨"x",p₂⟩ p₂ p₂ e₂ s₂ b₂] none) sp) loc :: ss) tail pos) :
    CheckedUnion p rs r [.mk (.mk (.path ⟨[⟨"x",p₁⟩],p₁⟩) p₁) (.type te) b₁,
      boolBinder ⟨"x",p₂⟩ p₂ p₂ e₂ s₂ b₂] := by
  refine typedShadowChildren (.field (.option (.tuple ?_))) selected mem lay recorded body
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self,forall_eq]
  exact .bool

/-- At the selected unannotated initializer the recorded literal
bounds suffice even under the map temporary and the shadowing binder. -/
private theorem rangeMapUnionChildren {p : Input} {rs : RequestRoots p.st} {r : Whole2.Ref}
    {pat : _root_.Surface.Pattern} {ss : List SStmt} {tail : SExpr} {te : _root_.Surface.TypeExpr}
    {sp loc pos value p₁ b₁ p₂ e₂ s₂ b₂ : Span}
    {low high : String} {i j : Int} {lo hi : Span} {u w : Nat} {c : Cx}
    (state : c.st = p.st)
    (first : c.st.boundExprs.get? low = some (.mk (.int i) lo,u,false))
    (last : c.st.boundExprs.get? high = some (.mk (.int j) hi,w,false))
    (left : PlainEndpoint (endpointCx c low u) (.mk (.int i) lo))
    (right : PlainEndpoint (endpointCx c high w) (.mk (.int j) hi))
    (selected : BodySound.Selected p rs) (mem : r ∈ p.predicates)
    (lay : Front.lay p.st Front.layDepth rs.state = some p.S)
    (recorded : let c := (Cx.forCall p.st r.unit r.key r.decl.name.text).bindState r.decl
      c.patTyRec c.unit p₁ = some (.option (.map .bool (.range low high))))
    (body : r.decl.body = .mk (.let_ pat none (.mk (.setOf (.mk (.path ⟨[⟨"x",value⟩],value⟩) value)
      [.mk (.mk (.path ⟨[⟨"x",p₁⟩],p₁⟩) p₁) (.type te) b₁,
       boolBinder ⟨"x",p₂⟩ p₂ p₂ e₂ s₂ b₂] none) sp) loc :: ss) tail pos) :
    CheckedUnion p rs r [.mk (.mk (.path ⟨[⟨"x",p₁⟩],p₁⟩) p₁) (.type te) b₁,
      boolBinder ⟨"x",p₂⟩ p₂ p₂ e₂ s₂ b₂] := by
  refine typedShadowChildren ?_ selected mem lay recorded body
  exact .field (.option (.quotable (.map .bool (.range
    (.saved state first (by simp) left) (.saved state last (by simp) right)))))

/-- The same nominal declaration is read through distinct scanner
and translator contexts. The model run discharges opacity. -/
private theorem listedRecordValues {a : BodyLimits.ScanCx} {c : Cx}
    {Φ : FnTyEnv} {Γ : TyEnv} {g : Graph} {model name : String} {d id : Nat}
    (hc : Check.checkModel g model true = .ok c.st) (same : c.st = a.st)
    (decl : c.st.types[id]? = some ⟨name,.struct [⟨"a",.bool⟩,⟨"b",.option .bool⟩]⟩) :
    ListedValues d a Φ Γ c (.def_ id) := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  apply ListedValues.record same (BodyHistory.Pass.noOpaque history) decl
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl)
  · exact ListedValues.bool
  exact ListedValues.option ListedValues.bool

/-- A preceding Boolean constructor used one tag but two values.
The suffix starts at index one, emits a nullary alternative and four
pairs, and takes the cumulative count from two to seven. -/
private theorem variantSuffix {a : BodyLimits.ScanCx} {c : Cx}
    {Φ : FnTyEnv} {Γ : TyEnv} {n : Nat} :
    let pts : List Ty := [.bool,.bool,.pair .bool .bool]
    ∃ per, [(([] : List Check.Ty),1),([.bool,.bool],2)].mapM
      (Listed.branch (n+2) Φ Γ c pts (Front.sumTy pts)) = .ok per ∧
      per.flatten.length = 5 := by
  intro pts
  let ks : List Check.Ctor := [⟨"Empty",[]⟩,⟨"Both",[⟨"x",.bool⟩,⟨"y",.bool⟩]⟩]
  have slots : ∀ (i : Nat) (k : Check.Ctor), ks[i]? = some k → ∃ ts,
      (k.fields.map (·.ty)).mapM c.lay = .ok ts ∧
      pts[1+i]? = some (Front.payloadTy ts) := by
    intro i k hit
    match i with
    | 0 => cases hit; exact ⟨[],rfl,rfl⟩
    | 1 => cases hit; exact ⟨[.bool,.bool],rfl,rfl⟩
    | _+2 => contradiction
  have fields : ∀ k ∈ ks, ∀ t ∈ k.fields.map (·.ty), ListedValues 0 a Φ Γ c t := by
    simp only [ks,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl) t mem
    · contradiction
    · simp at mem
      cases mem
      exact ListedValues.bool
  obtain ⟨per,run,count⟩ := Listed.branches (n := n+2) (acc := 2) (m := 7)
    slots fields ⟨rfl,by simp [ks,BodyLayout.Sizing.fold,BodyLayout.Sizing.product,
      BodyLayout.Sizing.next,BodyLayout.Sizing.ofType,BodyLayout.Sizing.count,
      BodyLimits.cap,maxTyVals]⟩
  refine ⟨per,run,?_⟩
  unfold BodyLimits.cap maxTyVals at count
  omega

/-- A named variant with a nullary tag and a tag containing a
nominal record. No constructor path or payload slot is supplied. -/
private theorem listedVariantValues {a : BodyLimits.ScanCx} {c : Cx}
    {Φ : FnTyEnv} {Γ : TyEnv} {g : Graph} {model record variant : String}
    {d rid vid : Nat}
    (hc : Check.checkModel g model true = .ok c.st) (same : c.st = a.st)
    (row : c.st.types[rid]? = some ⟨record,.struct [⟨"a",.bool⟩,⟨"b",.option .bool⟩]⟩)
    (tags : c.st.types[vid]? = some ⟨variant,
      .variant [⟨"Empty",[]⟩,⟨"Full",[⟨"0",.def_ rid⟩]⟩]⟩) :
    ListedValues d a Φ Γ c (.def_ vid) := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  apply ListedValues.variant same (BodyHistory.Pass.noOpaque history) tags
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl) t mem
  · contradiction
  · simp at mem
    cases mem
    exact listedRecordValues hc same row

/-- A type-domain visit in the scan context suffices at a binder
whose local translation context has a different environment. -/
private theorem scannedNominalVariant {a : BodyLimits.ScanCx} {c : Cx}
    {Φ : FnTyEnv} {Γ : TyEnv} {g : Graph} {model record variant : String}
    {d rid vid n count : Nat} {s : Span} {τ : Ty}
    (hc : Check.checkModel g model true = .ok c.st) (same : c.st = a.st)
    (row : c.st.types[rid]? = some ⟨record,.struct [⟨"a",.bool⟩,⟨"b",.option .bool⟩]⟩)
    (tags : c.st.types[vid]? = some ⟨variant,
      .variant [⟨"Empty",[]⟩,⟨"Full",[⟨"0",.def_ rid⟩]⟩]⟩)
    (lay : Front.lay c.st Front.layDepth (.def_ vid) = some τ)
    (size : BodyLimits.sizeOfDomain (domainWalk d) a s n .typeDom (.def_ vid) = .ok count) :
    ∃ u, typeDom n Φ Γ c (.def_ vid) = .ok ⟨.set τ,u⟩ :=
  scannedTypeDomain size rfl same lay (nominalInputs same (.inr ⟨_,_,tags⟩) lay
    fun _ state => listedVariantValues hc state row tags)

/-- The declarations and first pattern recording in the nominal
variant fixture supply the type-domain premise of selectedProjection. -/
private theorem nominalProjectionDomain {c : Cx}
    {p : _root_.Surface.Pattern} {te : _root_.Surface.TypeExpr}
    {record variant : String} {rid vid : Nat}
    (row : c.st.types[rid]? = some ⟨record,.struct [⟨"a",.bool⟩,⟨"b",.option .bool⟩]⟩)
    (tags : c.st.types[vid]? = some ⟨variant,
      .variant [⟨"Empty",[]⟩,⟨"Full",[⟨"0",.def_ rid⟩]⟩]⟩)
    (recorded : c.patTyRec c.unit p.sp = some (.def_ vid)) :
    ProjectionDomain c p (.type te) := by
  intro t read
  rw [Option.some.inj (read.symm.trans recorded)]
  refine .field (.variant tags ?_)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl) t mem
  · contradiction
  · simp at mem
    cases mem
    apply ListedField.record row
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl)
    · exact .bool
    exact .option .bool

/-- An atom domain can serve as both map key and map value.
The latter is also translated underneath the key-set temporary. -/
private theorem scannedAtomMap {a : BodyLimits.ScanCx} {c : Cx}
    {Φ : FnTyEnv} {Γ : TyEnv} {g : Graph} {model name : String} {labels}
    {d id n count : Nat} {s : Span} {τ : Ty}
    (hc : Check.checkModel g model true = .ok c.st) (same : c.st = a.st)
    (decl : c.st.types[id]? = some ⟨name,.atoms labels⟩)
    (lay : Front.lay c.st Front.layDepth (.map (.def_ id) (.def_ id)) = some τ)
    (size : BodyLimits.sizeOfDomain (domainWalk d) a s n .typeDom
      (.map (.def_ id) (.def_ id)) = .ok count) :
    ∃ u, typeDom n Φ Γ c (.map (.def_ id) (.def_ id)) = .ok ⟨.set τ,u⟩ := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  have clear := BodyHistory.Pass.noOpaque history
  apply scannedTypeDomain size rfl same lay
  rw [same] at clear decl
  exact ProjectionType.inputs (.map (.field (.atoms decl)) (.field (.atoms decl))) same clear lay

/-- Exercise both dispatches at the minimum fuel. The result uses
the declaration's base and preserves the order of its two labels. -/
private theorem twoAtomValues {c : Cx} {id : Nat} {name x y : String} {Φ : FnTyEnv} {Γ : TyEnv}
    (decl : c.st.types[id]? = some ⟨name,.atoms [x,y]⟩) :
    tyVals 2 Φ Γ c (.def_ id) .atom =
      .ok [Tm.atomLit (c.atomBase id),Tm.atomLit (c.atomBase id + 1)] := by
  rw [tyVals.eq_def]
  simp only [decl]
  rw [tyDom.eq_def]
  simp only [decl,Bind.bind,Except.bind,pure,Except.pure,Cx.atomBase]
  exact Listed.closedAtoms _ _ 2

private theorem listedAtomPair {a : BodyLimits.ScanCx} {c : Cx}
    {Φ : FnTyEnv} {Γ : TyEnv} {g : Graph} {model name : String} {labels} {d id : Nat}
    (hc : Check.checkModel g model true = .ok c.st) (same : c.st = a.st)
    (decl : c.st.types[id]? = some ⟨name,.atoms labels⟩) :
    ListedValues d a Φ Γ c (.option (.tuple [.bool,.def_ id])) := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  refine ListedValues.option (ListedValues.tuple ?_)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl)
  · exact ListedValues.bool
  exact ListedValues.atoms same (BodyHistory.Pass.noOpaque history) decl

/-- One dispatch can reach the atom declaration but cannot enumerate
it, even if the list of labels is empty. -/
private theorem atomValuesShort {a : BodyLimits.ScanCx} {id : Nat} {name labels}
    {Φ : FnTyEnv} {Γ : TyEnv} (decl : a.st.types[id]? = some ⟨name,.atoms labels⟩) :
    (BodyLayout.Sizing.ofType a 1 .tyVals (.def_ id)).result = .error (.limit .bodyFuel) ∧
    tyVals 1 Φ Γ a.toCx (.def_ id) .atom = .error exhausted := by
  constructor
  · simp only [BodyLayout.Sizing.ofType,decl]; rfl
  · rw [tyVals.eq_def]
    simp only [decl]
    rw [tyDom.eq_def]
    rfl

/-- The very same atom declaration can occur under a listed option
and a tuple. Only the checked pattern type determines this shape. -/
private theorem atomProjectionDomain {c : Cx}
    {p : _root_.Surface.Pattern} {te : _root_.Surface.TypeExpr}
    {id : Nat} {name labels}
    (decl : c.st.types[id]? = some ⟨name,.atoms labels⟩)
    (recorded : c.patTyRec c.unit p.sp = some (.option (.tuple [.bool,.def_ id]))) :
    ProjectionDomain c p (.type te) := by
  intro t read
  rw [Option.some.inj (read.symm.trans recorded)]
  refine .field (.option (.tuple ?_))
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl)
  · exact .bool
  exact .atoms decl

/-- An empty atom domain succeeds under the actual probe temporary
with the last available tyDom dispatch. -/
private theorem emptyAtomProbe {c : Cx} {id : Nat} {name : String}
    {Φ : FnTyEnv} {Γ : TyEnv} (decl : c.st.types[id]? = some ⟨name,.atoms []⟩) :
    outerElems 1 Φ Γ c (.def_ id) .atom
      (Γ.extend (c.temp "mapDomain") (.set .atom)) = .ok [] := by
  obtain ⟨xs,read,len⟩ := atomOuterCount (n := 0) (Φ := Φ) (Γ := Γ)
    (Γ.extend (c.temp "mapDomain") (.set .atom)) decl
  rw [List.eq_nil_of_length_eq_zero len] at read
  exact read

/-- The literal branch of tyDom emits one set for each sublist.
A child can supply only its saturated size. -/
private theorem subsetCount {α : Type} (xs : List α) {m : Nat}
    (child : BodyLimits.cap xs.length = BodyLimits.cap m) :
    BodyLimits.cap (Pipeline.Surface.subsets xs).length =
      BodyLimits.cap (BodyLimits.boundedPow 2 m) := by
  have count : (Pipeline.Surface.subsets xs).length = 2 ^ xs.length := by
    clear child
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [Pipeline.Surface.subsets,List.length_append,List.length_map,ih,List.length_cons,
        Nat.pow_succ,Nat.mul_two]
  rw [count]
  exact Listed.capPower rfl child

/-- Omitting each key is a choice even when the value domain is
empty. Both child sizes may already have saturated. -/
private theorem partialMapCount {k k' v v' : Nat}
    (keys : BodyLimits.cap k = BodyLimits.cap k')
    (values : BodyLimits.cap v = BodyLimits.cap v') :
    BodyLimits.cap ((v+1) ^ k) = BodyLimits.cap (BodyLimits.boundedPow (v'+1) k') := by
  apply Listed.capPower _ keys
  unfold BodyLimits.cap at values ⊢
  omega

/-- A quoted Boolean collection can be evaluated again after
the outer binder installs an unrelated variable. -/
private theorem quotedBooleanSet {Φ : FnTyEnv} {Γ : TyEnv} {x : Var} (ρ : ValEnv) :
    ∃ term : Tm Φ (Γ.extend x .int) (.set .bool),
      quoteAt (.set .bool) (.set [.bool false,.bool true]) = some term ∧
      evalM elabCfg .empty ρ term.e = .ok (.set [.bool false,.bool true]) := by
  have lit : Listed.Literal (.set .bool) (.set [.bool false,.bool true]) := by
    apply Listed.Literal.set
    · simp [IR.Inc]; rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl) Φ Γ <;> exact ⟨Tm.boolLit _,by rw [quoteAt],fun _ => rfl⟩
  obtain ⟨t,hit,run⟩ := lit (Φ := Φ) (Γ := Γ.extend x .int)
  exact ⟨t,hit,run ρ⟩

/-- Crossing from emitted subsets to a symbolic powerset under
a second set constructor still counts every set of sets. -/
private theorem twiceListed {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty} {xs : List Val}
    {dom : Tm Φ Γ (.set τ)} (h : Listed.Enumerates dom xs) :
    ∃ ts : List (Tm Φ Γ τ), ∃ ys : List (Tm Φ Γ (.set (.set τ))),
      closedElems "a binder over sets" τ dom.e = .ok ts ∧
      closedElems "a binder over a type" (.set (.set τ))
        (Tm.powerset (setLit (.set τ) ((Pipeline.Surface.subsets ts).map (setLit τ)))).e = .ok ys ∧
      ys.length = 2 ^ (2 ^ xs.length) := by
  obtain ⟨ts,read,_,run⟩ := h.closed "a binder over sets"
  have inner := h.literalPower run
  obtain ⟨ys,hit,len,_⟩ := inner.symbolicPower.closed "a binder over a type"
  exact ⟨ts,ys,read,hit,by rw [len,Listed.powerCount inner.ordered,Listed.powerCount h.ordered]⟩

/-- A listed option requests the set through tyVals, so this uses
the closed-elements branch as well as the set-domain recursion. -/
private theorem nestedBooleanSets {a : BodyLimits.ScanCx} {Φ : FnTyEnv} {Γ : TyEnv}
    {c : Cx} {d : Nat} : ListedValues d a Φ Γ c (.option (.set (.set .bool))) :=
  ListedValues.option (Listed.Domain.listed (Listed.Domain.set (Listed.Domain.set Listed.Domain.bool)) .set)

/-- With no possible values the empty map is the only row, even
with a nonempty key domain. -/
private theorem noMapValues {ks : List Val} (ordered : IR.Inc ks) :
    Listed.partialMaps ks [] = [.map []] := by
  have len := Listed.partialMapsCount ordered (vs := []) (by simp [IR.Inc])
  have empty : Val.map [] ∈ Listed.partialMaps ks [] :=
    Listed.mem_partialMaps.mpr ⟨[],rfl,List.nil_sublist _,by simp⟩
  simp only [List.length_nil,Nat.zero_add,Nat.one_pow] at len
  obtain ⟨row,h⟩ := List.length_eq_one_iff.mp len
  rw [h,List.mem_singleton] at empty
  rw [h,empty]

private theorem reversedKeys {v : Val} (vs : List Val) :
    Val.map [(.bool true,v),(.bool false,v)] ∉ Listed.partialMaps [.bool false,.bool true] vs := by
  intro h
  obtain ⟨_,eq,sub,_⟩ := Listed.mem_partialMaps.mp h
  cases eq
  have bad := sub.eq_of_length (by rfl)
  contradiction

/-- Both Boolean keys may carry the same set. Re-evaluating the
quoted map must preserve both entries, including under the new
variable introduced by map-domain translation. -/
private theorem repeatedSetValue {Φ : FnTyEnv} {Γ : TyEnv} {x : Var} {ys : List Val}
    (value : Listed.Literal (.set .bool) (.set ys)) :
    ∃ t : Tm Φ (Γ.extend x (.set .bool)) (.map .bool (.set .bool)),
      quoteAt (.map .bool (.set .bool)) (.map [(.bool false,.set ys),(.bool true,.set ys)]) =
        some t ∧ ∀ ρ, evalM elabCfg .empty ρ t.e =
          .ok (.map [(.bool false,.set ys),(.bool true,.set ys)]) := by
  have keys : IR.Inc [.bool false,.bool true] := by simp [IR.Inc]; rfl
  have bools : ∀ b ∈ [Val.bool false,.bool true], Listed.Literal .bool b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl) Φ Γ <;> exact ⟨Tm.boolLit _,by rw [quoteAt],fun _ => rfl⟩
  have sets : ∀ v ∈ [Val.set ys], Listed.Literal (.set .bool) v := by
    intro v h
    cases List.mem_singleton.mp h
    exact @value
  have member : Val.map [(.bool false,.set ys),(.bool true,.set ys)] ∈
      Listed.partialMaps [.bool false,.bool true] [.set ys] := by
    apply Listed.mem_partialMaps.mpr
    exact ⟨_,rfl,List.Sublist.refl _,by simp⟩
  exact Listed.quotePartialMap keys bools sets _ member

/-- Count the evaluated comprehension with a symbolic set value
domain. Two keys and two base values give 25 maps. -/
private theorem listedSetMaps {Φ : FnTyEnv} {Γ : TyEnv} {x : Var} {kt vt : Ty}
    {ks vs : List Val} {keys : Tm Φ Γ (.set kt)}
    {read : Tm Φ (Γ.extend x (.set kt)) (.set kt)}
    {base : Tm Φ (Γ.extend x (.set kt)) (.set vt)}
    (key : Listed.Enumerates keys ks) (val : Listed.Enumerates base vs)
    (var : read.e = .var x) :
    ∃ ts : List (Tm Φ Γ (.map kt (.set vt))),
      closedElems "a binder over a type" (.map kt (.set vt))
        (Tm.bigUnion (Tm.comp x (Tm.powerset keys) (Tm.boolLit true)
          (Tm.setMaps read (Tm.powerset base)))).e = .ok ts ∧
      ts.length = (2 ^ vs.length + 1) ^ ks.length := by
  obtain ⟨ts,hit,len,_⟩ := (key.maps val.symbolicPower var).closed "a binder over a type"
  exact ⟨ts,hit,by rw [len,Listed.partialMapsCount key.ordered val.symbolicPower.ordered,
    Listed.powerCount val.ordered]⟩

/-- The outer option enumerates the absent value and every
partial map, with no remaining child translation premises. -/
private theorem nestedBooleanMap {a : BodyLimits.ScanCx} {Φ : FnTyEnv} {Γ : TyEnv}
    {c : Cx} {d : Nat} : ListedValues d a Φ Γ c (.option (.map .bool (.set .bool))) := by
  exact ListedValues.option (Listed.Domain.listed
    (Listed.Domain.map Listed.Domain.bool (Listed.Domain.set Listed.Domain.bool)
      (fun _ => Listed.Domain.set Listed.Domain.bool)) .map)

/-- MIN is a legal raw endpoint. Evaluating its predecessor
would overflow, so the generated empty interval must still quote. -/
private theorem belowMinimum {Φ : FnTyEnv} {Γ : TyEnv} {l : Int} {lo : Tm Φ Γ .int}
    (lower : Listed.Integer lo l) :
    let bounds := exclBounds lo (Tm.intLit (-9223372036854775808))
    closedElems (Φ := Φ) (Γ := Γ) "a binder over a type" .int
      (Tm.rangeSet bounds.1 bounds.2).e = .ok [] := by
  have high := Listed.Integer.lit (Φ := Φ) (Γ := Γ) (l := -9223372036854775808) (by decide)
  obtain ⟨ts,read,len,_⟩ := (lower.exclusive high).closed "a binder over a type"
  have fit := lower.fits
  simp only [inI64b,Bool.and_eq_true,decide_eq_true_eq] at fit
  rw [Listed.intervalSize] at len
  rw [List.eq_nil_of_length_eq_zero (show ts.length = 0 by omega)] at read
  exact read

/-- The scanner supplies both endpoint visits and all integer
bounds, including for a folded exclusive literal. -/
private theorem nestedLiteralRange {a : BodyLimits.ScanCx} {Φ : FnTyEnv} {Γ : TyEnv}
    {c : Cx} {d u w : Nat} {low high : String} {i j : Int} {s t : Span} {dec : Bool}
    (state : c.st = a.st)
    (lo : c.st.boundExprs.get? low = some (.mk (.int i) s,u,false))
    (hi : c.st.boundExprs.get? high = some (.mk (.int j) t,w,dec))
    (first : PlainEndpoint (endpointCx c low u) (.mk (.int i) s))
    (last : PlainEndpoint (endpointCx c high w) (.mk (.int j) t)) :
    ListedValues d a Φ Γ c (.option (.range low high)) :=
  ListedValues.option (Listed.Domain.listed
    (Listed.Domain.range (Listed.Endpoint.literal state lo (by simp) first)
      (Listed.Endpoint.literal state hi (fun _ => rfl) last)) .range)

/-- The same declaration supplies the keys and both visits to
the value type, even when its atom list is empty. -/
private theorem nestedAtomMap {a : BodyLimits.ScanCx} {Φ : FnTyEnv} {Γ : TyEnv}
    {c : Cx} {d id : Nat} {name labels}
    (state : c.st = a.st) (clear : c.st.opaqueTys = [])
    (decl : c.st.types[id]? = some ⟨name,.atoms labels⟩) :
    ListedValues d a Φ Γ c (.option (.map (.def_ id) (.def_ id))) :=
  ListedValues.option (Listed.Domain.listed
    (Listed.Domain.map (Listed.Domain.atoms state clear decl)
      (Listed.Domain.atoms state clear decl)
      (fun _ => Listed.Domain.atoms (c := c.deeper) state clear decl)) .map)

/-- Under a map's key variable the caller may have a different
owner, locals, and receiver. Both paths use the saved bound owner. -/
private theorem nestedBoundInputs {a : BodyLimits.ScanCx} {base c : Cx} {x : Var}
    {Γ : TyEnv} {Φ : FnTyEnv} {σ : Ty} {d k : Nat} {key : String}
    (saved : Listed.LiteralBound base.st key true)
    (state : c.st = base.st) (same : c.st = a.st) :
    Listed.Endpoint d a Φ (Γ.extend x (.set σ)) c.deeper key true ∧
    EndpointInput d k Φ (Γ.extend x (.set σ)) base c.deeper key :=
  ⟨saved.endpoint (c := c.deeper) state same, saved.input (c := c.deeper) state⟩

/-- One structural witness supplies both the listed-field and
direct-binder uses of this type. Its range is evaluated inside
the generated key variable as well as at the original scope. -/
private theorem rangeMapInputs {a : BodyLimits.ScanCx} {base c : Cx}
    {Γ : TyEnv} {Φ : FnTyEnv} {τ : Ty} {d k : Nat} {low high : String}
    (left : Listed.LiteralBound base.st low false)
    (right : Listed.LiteralBound base.st high true)
    (state : c.st = base.st) (same : c.st = a.st) (clear : base.st.opaqueTys = [])
    (lay : Front.lay c.st Front.layDepth (.map (.set .bool) (.range low high)) = some τ) :
    ListedValues d a Φ Γ c (.map (.set .bool) (.range low high)) ∧
      TypedInputs d k Φ Γ base c (.map (.set .bool) (.range low high)) τ := by
  have shape : Listed.Quotable base.st (.map (.set .bool) (.range low high)) :=
    .map (.set .bool) (.range left right)
  refine ⟨?_,shape.inputs state clear lay⟩
  rw [← state] at shape clear
  exact shape.values same clear

/-- A projection over a product of closed collections is paid for by
one successful type scan. The child translations are conclusions of
the structural proof, including both visits to the map value type. -/
private theorem scannedCollectionProduct {a : BodyLimits.ScanCx} {c : Cx}
    {Φ : FnTyEnv} {Γ : TyEnv} {g : Graph} {model : String}
    {d n count : Nat} {s : Span} {τ : Ty}
    (hc : Check.checkModel g model true = .ok c.st) (same : c.st = a.st)
    (lay : Front.lay c.st Front.layDepth
      (.tuple [.option (.map .bool (.set .bool)),.set (.set .bool)]) = some τ)
    (size : BodyLimits.sizeOfDomain (domainWalk d) a s n .typeDom
      (.tuple [.option (.map .bool (.set .bool)),.set (.set .bool)]) = .ok count) :
    ∃ u, typeDom n Φ Γ c (.tuple [.option (.map .bool (.set .bool)),.set (.set .bool)]) =
      .ok ⟨.set τ,u⟩ := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  have clear := BodyHistory.Pass.noOpaque history
  rw [same] at clear
  apply scannedTypeDomain size rfl same lay
  refine ProjectionType.inputs (.field (.tuple ?_)) same clear lay
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl)
  · exact .option (.quotable (.map .bool (.set .bool)))
  · exact .quotable (.set (.set .bool))

/-- A stored atom table identifies both sides of a map inside the
variant payload. No translation is requested from the caller. -/
private theorem nestedVariantProjection {c : Cx} {tag name : String}
    {id atom : Nat} {labels} {p : _root_.Surface.Pattern} {te : _root_.Surface.TypeExpr}
    (atoms : c.st.types[atom]? = some ⟨name,.atoms labels⟩)
    (variant : c.st.types[id]? = some ⟨tag,
      .variant [⟨"Table",[⟨"0",.map (.def_ atom) (.def_ atom)⟩]⟩]⟩)
    (recorded : c.patTyRec c.unit p.sp = some (.def_ id)) :
    ProjectionDomain c p (.type te) := by
  intro t read
  rw [Option.some.inj (read.symm.trans recorded)]
  refine .field (.variant variant ?_)
  simp only [List.mem_singleton,List.map_cons,List.map_nil,forall_eq]
  exact .quotable (.map (.atoms atoms) (.atoms atoms))

/-- An optional field in the element position contributes an extra
choice before taking subsets, even with no inhabited payloads. -/
private theorem optionalSubsets {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    {xs : List Val} {dom : Tm Φ Γ (.set τ)} (h : Listed.Enumerates dom xs) :
    ∃ terms : List (Tm Φ Γ τ), ∃ results : List (Tm Φ Γ (.set (.sum .bool τ))),
      closedElems "a binder over a type" τ dom.e = .ok terms ∧
      closedElems "a binder over sets" (.set (.sum .bool τ))
        (Tm.powerset (setLit (.sum .bool τ)
          (Tm.inl τ (Tm.boolLit false) :: terms.map (Tm.inr .bool)))).e = .ok results ∧
      results.length = 2 ^ (xs.length + 1) := by
  obtain ⟨ts,read,col⟩ := h.column "a binder over a type"
  obtain ⟨values,len⟩ := col.option.domain
  obtain ⟨ys,hit,size,_⟩ := values.symbolicPower.closed "a binder over sets"
  exact ⟨ts,ys,read,hit,by rw [size,Listed.powerCount values.ordered,len,
    List.length_cons,List.length_map]⟩

/-- An empty nominal type produces an empty column. Its option will
still have the absent branch. -/
private theorem emptyAtomColumn {a : BodyLimits.ScanCx} {c : Cx}
    {Φ : FnTyEnv} {Γ : TyEnv} {id n : Nat} {name}
    (same : c.st = a.st) (clear : c.st.opaqueTys = [])
    (decl : c.st.types[id]? = some ⟨name,.atoms []⟩) :
    tyVals (n+2) Φ Γ c (.def_ id) .atom = .ok [] := by
  have vals : Listed.Values 0 a Φ Γ c (.def_ id) :=
    Listed.Domain.values (Listed.Domain.atoms same clear decl) (.atoms same decl)
  have lay : Front.lay c.st Front.layDepth (.def_ id) = some .atom := by
    rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay.eq_def]
    simp [clear,decl]
  have scan : BodyLayout.Sizing.ofType a (n+2) .tyVals (.def_ id) = BodyLayout.Sizing.count 0 := by
    simp only [BodyLayout.Sizing.ofType,← same,decl]; rfl
  obtain ⟨ts,xs,read,col,size⟩ := vals (n := n+2) (m := 0) lay
    (by rw [scan]; exact ⟨rfl,by simp [BodyLayout.Sizing.count]⟩)
  have empty : ts.length = 0 := by
    rw [col.length]
    unfold BodyLimits.cap at size
    omega
  rwa [List.length_eq_zero_iff.mp empty] at read

private theorem emptyOptionalColumn {a : BodyLimits.ScanCx} {c : Cx}
    {Φ : FnTyEnv} {Γ : TyEnv} {id n : Nat} {name}
    (same : c.st = a.st) (clear : c.st.opaqueTys = [])
    (decl : c.st.types[id]? = some ⟨name,.atoms []⟩) :
    tyVals (n+4) Φ Γ c (.option (.def_ id)) (.sum .bool .atom) =
      .ok [Tm.inl .atom (Tm.boolLit false)] := by
  have lay : c.lay (.def_ id) = .ok .atom := by
    rw [Cx.lay,show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay.eq_def]
    simp [clear,decl]; rfl
  exact Listed.optionTerms lay (emptyAtomColumn same clear decl) (by change ¬ 0 > maxTyVals; decide)

private theorem booleanOptionalColumn {c : Cx} {Φ : FnTyEnv} {Γ : TyEnv} :
    tyVals 4 Φ Γ c (.option .bool) (.sum .bool .bool) =
      .ok [Tm.inl .bool (Tm.boolLit false),Tm.inr .bool (Tm.boolLit false),
        Tm.inr .bool (Tm.boolLit true)] := by
  have child : tyVals 2 Φ Γ c .bool .bool = .ok [Tm.boolLit false,Tm.boolLit true] := by
    rw [tyVals.eq_def]
    have dom : tyDom 1 Φ Γ c .bool =
        .ok ⟨.set .bool,setLit .bool [Tm.boolLit false,Tm.boolLit true]⟩ := by
      rw [tyDom.eq_def]; rfl
    simp only [dom]; rfl
  exact Listed.optionTerms rfl child (by change ¬ 2 > maxTyVals; decide)

/-- A saturated child cannot pass the one-field product guard. -/
private theorem saturatedOptionRejected {a : BodyLimits.ScanCx} {c : Cx}
    {d n m : Nat} {t : Check.Ty} {τ : Ty}
    (layout : Front.lay c.st Front.layDepth (.option t) = some τ)
    (large : (BodyLayout.Sizing.ofType a n .tyVals t).result = .ok (maxTyVals + 1)) :
    ¬ Counted d a (BodyLayout.Sizing.ofType a (n+2) .tyVals (.option t)) m := by
  intro paid
  obtain ⟨k,σ,j,eq,_,_,child,small,_⟩ := Listed.optionScan layout paid
  have same : n = k := by omega
  subst k
  have size := child.size
  rw [large] at size
  cases size
  unfold BodyLimits.cap at small
  omega

/-- Both layers contribute a distinct absent tag, even after
the terms pass through set canonicalization. -/
private theorem nestedOptionCount {a : BodyLimits.ScanCx}
    {Φ : FnTyEnv} {Γ : TyEnv} :
    ∃ ts xs, tyVals 6 Φ Γ a.toCx (.option (.option .bool)) (.sum .bool (.sum .bool .bool)) = .ok ts ∧
      Listed.Enumerates (setLit _ ts) xs ∧ xs.length = 4 := by
  have boolean : Listed.Values 0 a Φ Γ a.toCx .bool := Listed.Domain.values Listed.Domain.bool .bool
  have opts : Listed.Values 0 a Φ Γ a.toCx (.option (.option .bool)) :=
    Listed.Values.option (Listed.Values.option boolean)
  have paid : Counted 0 a (BodyLayout.Sizing.ofType a 6 .tyVals (.option (.option .bool))) 4 :=
    ⟨rfl,by change ∀ {key fuel}, (key,fuel) ∈ ([] : List (String × Nat)) → _; simp⟩
  obtain ⟨ts,xs,run,col,count⟩ := opts (τ := .sum .bool (.sum .bool .bool)) rfl paid
  obtain ⟨dom,len⟩ := col.domain
  refine ⟨_,_,run,dom,?_⟩
  rw [len]
  unfold BodyLimits.cap maxTyVals at count
  omega

/-- The inner option supplies the key domain. The enclosing option
forces the map through the listed column before the shadowing binder. -/
private theorem optionalKeyChildren {p : Input} {rs : RequestRoots p.st} {r : Whole2.Ref}
    {pat : _root_.Surface.Pattern} {ss : List SStmt} {tail : SExpr} {te : _root_.Surface.TypeExpr}
    {sp loc pos value p₁ b₁ p₂ e₂ s₂ b₂ : Span}
    (selected : BodySound.Selected p rs) (mem : r ∈ p.predicates)
    (lay : Front.lay p.st Front.layDepth rs.state = some p.S)
    (recorded : let c := (Cx.forCall p.st r.unit r.key r.decl.name.text).bindState r.decl
      c.patTyRec c.unit p₁ = some (.option (.map (.option .bool) .bool)))
    (body : r.decl.body = .mk (.let_ pat none (.mk (.setOf (.mk (.path ⟨[⟨"x",value⟩],value⟩) value)
      [.mk (.mk (.path ⟨[⟨"x",p₁⟩],p₁⟩) p₁) (.type te) b₁,
       boolBinder ⟨"x",p₂⟩ p₂ p₂ e₂ s₂ b₂] none) sp) loc :: ss) tail pos) :
    CheckedUnion p rs r [.mk (.mk (.path ⟨[⟨"x",p₁⟩],p₁⟩) p₁) (.type te) b₁,
      boolBinder ⟨"x",p₂⟩ p₂ p₂ e₂ s₂ b₂] := by
  exact typedShadowChildren (.field (.quotable (.option (.map (.option .bool) .bool))))
    selected mem lay recorded body

/-- The two actual columns for Bool and Option<Bool> give six
different pairs and therefore 64 subsets. -/
private theorem optionalPairPower {a : BodyLimits.ScanCx} {Φ : FnTyEnv} {Γ : TyEnv} :
    ∃ ts us xs, tyVals 2 Φ Γ a.toCx .bool .bool = .ok ts ∧
      tyVals 4 Φ Γ a.toCx (.option .bool) (.sum .bool .bool) = .ok us ∧
      Listed.Enumerates (Tm.powerset (setLit _ (ts.flatMap fun t => us.map (Tm.pair t)))) xs ∧
      xs.length = 64 := by
  have boolean : Listed.Values 0 a Φ Γ a.toCx .bool :=
    Listed.Domain.values Listed.Domain.bool .bool
  have paid : Counted 0 a (BodyLayout.Sizing.ofType a 2 .tyVals .bool) 2 :=
    ⟨rfl,by change ∀ {key fuel}, (key,fuel) ∈ ([] : List (String × Nat)) → _; simp⟩
  obtain ⟨ts,xs,run,col,count⟩ := boolean (τ := .bool) rfl paid
  have two : xs.length = 2 := by unfold BodyLimits.cap maxTyVals at count; omega
  have fits : ¬ ts.length > maxTyVals := by rw [col.length,two]; decide
  obtain ⟨pairs,len⟩ := (col.pair col.option).domain
  refine ⟨_,_,_,run,Listed.optionTerms rfl run fits,pairs.symbolicPower,?_⟩
  rw [Listed.powerCount pairs.ordered,len]
  match xs with
  | [_,_] => rfl
  | [] | [_] | _ :: _ :: _ :: _ => simp at two

/-- Distinct field layouts expose both association and visitation
order. In particular the atom column changes faster than the Boolean. -/
private theorem threeFieldOrder {Φ : FnTyEnv} {Γ : TyEnv}
    (a b : Tm Φ Γ .bool) (i : Tm Φ Γ .int) (x y : Tm Φ Γ .atom) :
    (product [[⟨.bool,a⟩,⟨.bool,b⟩],[⟨.int,i⟩],[⟨.atom,x⟩,⟨.atom,y⟩]]).mapM
      (Listed.recordRow [.bool,.int,.atom] (.pair .bool (.pair .int .atom))) =
      .ok [Tm.pair a (Tm.pair i x),Tm.pair a (Tm.pair i y),
           Tm.pair b (Tm.pair i x),Tm.pair b (Tm.pair i y)] := by
  exact Listed.prependRows [a,b] (Listed.prependRows [i] (Listed.singleRows [x,y]))

/-- The unit tuple contributes one value. A field with an empty
domain instead empties the product, even after a long first column. -/
private theorem emptyProducts {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    {terms : List (Tm Φ Γ τ)} {xs : List Val} (head : Listed.Column terms xs) :
    (∃ ts ys, (product ([] : List (List (STm Φ Γ)))).mapM
      (Listed.recordRow [] .bool) = .ok ts ∧ Listed.Column ts ys ∧ ys.length = 1) ∧
    (∃ ts ys, (product [terms.map fun t => (⟨τ,t⟩ : STm Φ Γ), []]).mapM
      (Listed.recordRow [τ,.atom] (.pair τ .atom)) = .ok ts ∧ Listed.Column ts ys ∧ ys = []) := by
  have empty : Listed.Column ([] : List (Tm Φ Γ .atom)) [] :=
    ⟨fun _ => rfl,by simp,by simp⟩
  have fields : Listed.ProductColumns [τ,.atom] [terms.map fun t => ⟨τ,t⟩, []] :=
    .cons head (.cons empty .nil)
  constructor
  · obtain ⟨ts,ys,run,col⟩ := Listed.ProductColumns.pack
      (Listed.ProductColumns.nil (Φ := Φ) (Γ := Γ))
    have unit : (product ([] : List (List (STm Φ Γ)))).mapM (Listed.recordRow [] .bool) =
        .ok [Tm.boolLit true] := rfl
    change (product _).mapM (Listed.recordRow [] .bool) = _ at run
    rw [unit] at run
    cases run
    exact ⟨_,_,unit,col,col.length.symm⟩
  · obtain ⟨ts,ys,run,col⟩ := fields.pack
    have none : product [terms.map fun t => (⟨τ,t⟩ : STm Φ Γ), []] = [] := by
      simp [product]
    rw [none] at run
    cases run
    exact ⟨[],ys,by rw [none]; rfl,col,List.length_eq_zero_iff.mp col.length.symm⟩

/-- The tuple adds one dispatch above the option, whose payload
uses the last two steps. Its six values remain distinct as a set. -/
private theorem tupleColumnCount {a : BodyLimits.ScanCx} {Φ : FnTyEnv} {Γ : TyEnv} :
    ∃ ts xs, tyVals 5 Φ Γ a.toCx (.tuple [.bool,.option .bool])
        (.pair .bool (.sum .bool .bool)) = .ok ts ∧
      Listed.Enumerates (setLit _ ts) xs ∧ xs.length = 6 ∧
      (BodyLayout.Sizing.ofType a 4 .tyVals (.tuple [.bool,.option .bool])).result =
        .error (.limit .bodyFuel) := by
  have boolean : Listed.Values 0 a Φ Γ a.toCx .bool :=
    Listed.Domain.values Listed.Domain.bool .bool
  have pair : Listed.Values 0 a Φ Γ a.toCx (.tuple [.bool,.option .bool]) := by
    apply Listed.Values.tuple
    intro t mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact boolean
    · exact Listed.Values.option boolean
  have paid : Counted 0 a (BodyLayout.Sizing.ofType a 5 .tyVals (.tuple [.bool,.option .bool])) 6 :=
    ⟨rfl,by change ∀ {key fuel}, (key,fuel) ∈ ([] : List (String × Nat)) → _; simp⟩
  obtain ⟨ts,xs,run,col,count⟩ := pair (τ := .pair .bool (.sum .bool .bool)) rfl paid
  obtain ⟨dom,len⟩ := col.domain
  refine ⟨_,_,run,dom,?_,rfl⟩
  rw [len]
  unfold BodyLimits.cap maxTyVals at count
  omega

private theorem unitTupleTerms {c : Cx} {Φ : FnTyEnv} {Γ : TyEnv} :
    tyVals 1 Φ Γ c (.tuple []) .bool = .ok [Tm.boolLit true] := by
  exact Listed.tupleTerms (ts := []) (cols := []) (n := 0) rfl rfl
    (by change ¬ 1 > maxTyVals; decide) rfl

private theorem singleFieldTerms {c : Cx} {Φ : FnTyEnv} {Γ : TyEnv} {n : Nat}
    {t : Check.Ty} {τ : Ty} {terms : List (Tm Φ Γ τ)}
    (field : c.lay t = .ok τ) (run : tyVals n Φ Γ c t τ = .ok terms)
    (small : ¬ terms.length > maxTyVals) :
    tyVals (n+1) Φ Γ c (.tuple [t]) τ = .ok terms := by
  have cols : [t].mapM c.lay = .ok [τ] := by rw [List.mapM_cons,field]; rfl
  refine Listed.tupleTerms cols ?_ ?_ (Listed.singleRows terms)
  · simp only [List.zip_cons_cons,List.zip_nil_left,List.mapM_cons,Listed.column,run]; rfl
  · simpa using small

/-- Both empty and populated atom tables give a selected predicate
whose outer option lists sets of actual heterogeneous tuple rows. -/
private theorem tupleSetChildren {p : Input} {rs : RequestRoots p.st} {r : Whole2.Ref}
    {pat : _root_.Surface.Pattern} {ss : List SStmt} {tail : SExpr} {te : _root_.Surface.TypeExpr}
    {sp loc pos value p₁ b₁ p₂ e₂ s₂ b₂ : Span}
    {i : Nat} {name labels} (decl : p.st.types[i]? = some ⟨name,.atoms labels⟩)
    (selected : BodySound.Selected p rs) (mem : r ∈ p.predicates)
    (lay : Front.lay p.st Front.layDepth rs.state = some p.S)
    (recorded : let c := (Cx.forCall p.st r.unit r.key r.decl.name.text).bindState r.decl
      c.patTyRec c.unit p₁ = some (.option (.set (.tuple [.bool,.def_ i]))))
    (body : r.decl.body = .mk (.let_ pat none (.mk (.setOf (.mk (.path ⟨[⟨"x",value⟩],value⟩) value)
      [.mk (.mk (.path ⟨[⟨"x",p₁⟩],p₁⟩) p₁) (.type te) b₁,
       boolBinder ⟨"x",p₂⟩ p₂ p₂ e₂ s₂ b₂] none) sp) loc :: ss) tail pos) :
    CheckedUnion p rs r [.mk (.mk (.path ⟨[⟨"x",p₁⟩],p₁⟩) p₁) (.type te) b₁,
      boolBinder ⟨"x",p₂⟩ p₂ p₂ e₂ s₂ b₂] := by
  refine typedShadowChildren (.field (.quotable (.option (.set (.tuple ?_)))))
    selected mem lay recorded body
  intro u hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · exact .bool
  · exact .atoms decl

/-- Record arity zero uses the unit tuple. The optional Boolean row
keeps both its declared field order and the six tuple alternatives. -/
private theorem nominalColumns {a : BodyLimits.ScanCx} {Φ : FnTyEnv} {Γ : TyEnv}
    {i j : Nat} {unit row : String} (clear : a.st.opaqueTys = [])
    (empty : a.st.types[i]? = some ⟨unit,.struct []⟩)
    (decl : a.st.types[j]? = some ⟨row,.struct [⟨"a",.bool⟩,⟨"b",.option .bool⟩]⟩) :
    tyVals 1 Φ Γ a.toCx (.def_ i) .bool = .ok [Tm.boolLit true] ∧
    ∃ ts xs, tyVals 5 Φ Γ a.toCx (.def_ j) (.pair .bool (.sum .bool .bool)) = .ok ts ∧
      Listed.Enumerates (setLit _ ts) xs ∧ xs.length = 6 := by
  constructor
  · rw [(Listed.recordAsTuple (c := a.toCx) (a := a) rfl clear empty).2.2]
    exact unitTupleTerms
  have entries : Listed.Values 0 a Φ Γ a.toCx (.def_ j) := by
    refine Listed.Values.record rfl clear decl ?_
    have boolean : Listed.Values 0 a Φ Γ a.toCx .bool :=
      Listed.Domain.values Listed.Domain.bool .bool
    intro u mem
    change u ∈ [Check.Ty.bool,.option .bool] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact boolean
    · exact Listed.Values.option boolean
  obtain ⟨lay,cost,_⟩ := Listed.recordAsTuple (Φ := Φ) (Γ := Γ) (τ := .pair .bool (.sum .bool .bool))
    (n := 5) (c := a.toCx) (a := a) rfl clear decl
  have paid : Counted 0 a (BodyLayout.Sizing.ofType a 5 .tyVals (.def_ j)) 6 := by
    rw [cost]
    exact ⟨rfl,by change ∀ {key fuel}, (key,fuel) ∈ ([] : List (String × Nat)) → _; simp⟩
  obtain ⟨ts,xs,run,col,count⟩ := entries (τ := .pair .bool (.sum .bool .bool)) (by rw [lay]; rfl) paid
  obtain ⟨dom,len⟩ := col.domain
  refine ⟨_,_,run,dom,?_⟩
  rw [len]
  unfold BodyLimits.cap maxTyVals at count
  omega

/-- The record dispatch costs a step even if there are no fields.
The one value of the unit record survives canonicalization. -/
private theorem unitRecordDomain {a : BodyLimits.ScanCx} {c : Cx} {Φ : FnTyEnv} {Γ : TyEnv}
    {id : Nat} {name} (same : c.st = a.st) (clear : c.st.opaqueTys = [])
    (decl : c.st.types[id]? = some ⟨name,.struct []⟩) :
    typeDom 1 Φ Γ c (.def_ id) = .error exhausted ∧
    ∃ dom xs, typeDom 2 Φ Γ c (.def_ id) = .ok ⟨.set .bool,dom⟩ ∧
      Listed.Enumerates dom xs ∧ xs.length = 1 := by
  have lay : Front.lay c.st Front.layDepth (.def_ id) = some .bool := by
    rw [(Listed.recordAsTuple (Φ := Φ) (Γ := Γ) (τ := .bool) (n := 1) same clear decl).1]
    rfl
  constructor
  · have layout : c.lay (.def_ id) = .ok .bool := by rw [Cx.lay,lay]; rfl
    rw [typeDom.eq_def]
    simp only [decl,↓reduceIte,layout,Bind.bind,Except.bind]
    rw [tyVals.eq_def]; rfl
  have record : Listed.Domain 0 a Φ Γ c (.def_ id) :=
    Listed.Values.domain (.record same decl) (Listed.Values.record same clear decl (by simp))
  have size : BodyLayout.Sizing.ofType a 2 .typeDom (.def_ id) = BodyLayout.Sizing.count 1 := by
    simp only [BodyLayout.Sizing.ofType,← same,decl,↓reduceIte]; rfl
  obtain ⟨dom,xs,run,values,count⟩ := record (n := 2) (m := 1) lay
    (by rw [size]; exact ⟨rfl,by simp [BodyLayout.Sizing.count]⟩)
  refine ⟨dom,xs,run,values,?_⟩
  unfold BodyLimits.cap maxTyVals at count
  omega

#eval show Lean.CoreM Unit from do
  let names := [``savedAtExit, ``booleanExpected, ``membershipSavedAtVisit,
    ``membershipProbeRecording, ``nestedProbe, ``domainInconclusive, ``actionChildren,
    ``selectedMembership, ``selectedGuard, ``predicateBudget,
    ``bindersAppend, ``BinderPath.Path.atDomain, ``BinderPath.Path.along,
    ``BinderPath.namesAt, ``secondDomain,
    ``BinderPath.quantified, ``BinderPath.collection, ``filteredCall, ``sumPath,
    ``nestedMode, ``nestedTables,
    ``actionValuePath, ``nonReturnReads, ``statementLiteralDomain,
    ``savedInRuns, ``sliceWrites, ``domainWrites, ``quantifiedWrites, ``collectionWrites,
    ``BinderPath.Path.atValue, ``singleDomainWrites, ``sumKeep,
    ``singleLiteralDomain, ``literalNamedDomain, ``literalAtPrefix, ``literalProjectionDomain,
    ``sumFromParent,
    ``literalReads, ``literalSourceOfCaller, ``LiteralOperand.atSource, ``literalBooleanDomain,
    ``shadowDomain, ``changedKey,
    ``statementBoundary, ``statementIndices, ``predicateDomain, ``actionDomainIndices,
    ``BodyHistory.RecordingFrame.Walks.exprAtBy, ``BodyHistory.RecordingFrame.Walks.exprAtClear,
    ``LiteralTree.walks, ``nestedDestination,
    ``BodyHistory.RecordingFrame.Walks.bindersAtBy, ``domainApart, ``literalBinders,
    ``quantifiedWant, ``duplicateDestination,
    ``predicateDestinationAt, ``predicatePlainAt, ``predicateDomainPlain,
    ``predicateLiteralDomain, ``existsMapDomain,
    ``statementDepth, ``guardWindow, ``guardPlainAt, ``quantifiedDomainPlain,
    ``guardDomainPlain, ``framedLiteralDomain, ``guardLiteralDomain, ``booleanGuardDomain,
    ``returnOccurrence, ``returnDestinationAt, ``returnPlainAt, ``statementReads, ``choiceReturnReads,
    ``expectedSingleDomain, ``expectedNamedDomain, ``guardedChoiceDomain,
    ``binderRecording, ``historyAtPrefix, ``listedAtPrefix,
    ``literalBinderInputs, ``namedLiteralChildren, ``twoNamedChildren,
    ``firstLetOccurrence, ``ResumingReads, ``firstLetReads,
    ``firstLetSetPlain, ``firstLetDomainPlain,
    ``firstLetUnionChildren, ``checkedProjectionInputs, ``selectedProjection,
    ``binderDomainPlain, ``collectionWant, ``collectionDomainPlain, ``filteredDomain,
    ``projectionBinderInputs, ``projectedBinder,
    ``singleProjectionInputs, ``singleUnionChildren,
    ``UnionScan.expressionProbe, ``paidUnionStep,
    ``UnionPrefix.namedSpace, ``middleUnionSpace,
    ``namedProjectionInputs, ``shadowingUnionChildren,
    ``UnionScan.probeAt, ``refusedUnionProbe,
    ``BinderScan.recorded, ``ProjectionType.inputs, ``mixedUnionChildren,
    ``Counted.next, ``ListedValues.bool, ``Listed.capProduct, ``Listed.rows,
    ``Listed.records, ``ListedValues.tuple, ``listedInputs, ``listedTupleDomain,
    ``Listed.branchValues, ``ListedValues.option, ``ListedField.values, ``listedUnionChildren,
    ``ListedValues.record, ``listedRecordValues,
    ``Listed.branches, ``variantSuffix,
    ``ListedValues.variant, ``listedVariantValues,
    ``nominalInputs, ``scannedNominalVariant,
    ``ListedField.inputs, ``nominalProjectionDomain,
    ``atomInputs, ``scannedAtomMap,
    ``Listed.closedAtoms, ``twoAtomValues,
    ``ListedValues.atoms, ``listedAtomPair, ``atomValuesShort,
    ``atomProjectionDomain,
    ``atomOuterCount, ``emptyAtomProbe,
    ``Listed.capPower, ``subsetCount, ``partialMapCount,
    ``Listed.Enumerates.closed, ``Listed.Domain.listed, ``Listed.Domain.bool, ``quotedBooleanSet,
    ``Listed.powerCount, ``Listed.Enumerates.literalPower, ``Listed.Enumerates.symbolicPower, ``twiceListed,
    ``Listed.Domain.set, ``nestedBooleanSets,
    ``Listed.mem_partialMaps, ``Listed.partialMapsCount, ``noMapValues, ``reversedKeys,
    ``Listed.quotePartialMap, ``repeatedSetValue,
    ``Listed.Enumerates.maps, ``listedSetMaps,
    ``Listed.Domain.map, ``nestedBooleanMap,
    ``Listed.Integer.lit, ``Listed.intervalSize, ``Listed.Integer.range, ``Listed.Integer.exclusive, ``belowMinimum,
    ``Listed.Domain.range, ``Listed.Endpoint.literal, ``nestedLiteralRange,
    ``Listed.Domain.atoms, ``nestedAtomMap,
    ``Listed.LiteralBound.read, ``Listed.LiteralBound.endpoint, ``Listed.LiteralBound.input, ``nestedBoundInputs,
    ``Listed.Quotable.domain, ``Listed.Quotable.values, ``Listed.Quotable.inputs, ``rangeMapInputs,
    ``scannedCollectionProduct, ``nestedVariantProjection,
    ``typedShadowChildren, ``rangeMapUnionChildren,
    ``Listed.Column.domain, ``Listed.Enumerates.column, ``Listed.Column.option, ``optionalSubsets,
    ``Listed.Column.length, ``Listed.Values.listed, ``Listed.Domain.values, ``emptyAtomColumn,
    ``Listed.optionTerms, ``emptyOptionalColumn, ``booleanOptionalColumn,
    ``Listed.optionScan, ``Listed.Values.option, ``saturatedOptionRejected, ``nestedOptionCount,
    ``Listed.Values.optionDomain, ``Listed.Quotable.enumeration, ``optionalKeyChildren,
    ``Listed.Literal.pair, ``Listed.Column.pair, ``optionalPairPower,
    ``Listed.singleRows, ``Listed.prependRows, ``threeFieldOrder,
    ``Listed.ProductColumns.pack, ``emptyProducts,
    ``Listed.tupleTerms, ``Listed.ProductColumns.ofScan, ``Listed.Values.tuple, ``tupleColumnCount,
    ``unitTupleTerms, ``singleFieldTerms,
    ``Listed.Values.structuralDomain, ``tupleSetChildren,
    ``Listed.recordAsTuple, ``Listed.Values.record, ``nominalColumns,
    ``Listed.Values.domain, ``unitRecordDomain,
    ``expressionChildren, ``soundOfChildren]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} quantifier integration axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
