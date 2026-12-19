import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.CheckerIndexHeaders
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutSound
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutRetention

/-! F0019, #440. Exercise the layout construction with no expression
translation hypothesis for literal bounds. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout

/-- Exercise a recursively computed bound in the generated predicate.
No premise describes a coercion table, target term or bitvector layout. -/
inductive SignedBound : SExpr → Prop where
  | literal : SignedBound (.mk (.int i) sp)
  | minus : SignedBound x → SignedBound (.mk (.unary .neg x) sp)
  | binary (kind : IntegerOp op) (direct : BodyExpr.sameLeft op l = false) :
      SignedBound l → SignedBound r → SignedBound (.mk (.binary op l r) sp)

open _root_.Surface BodyLimits.Failure in
theorem SignedBound.term {c : BodyLimits.ScanCx} {g m cut e d n}
    (form : SignedBound e) (hc : Check.checkModel g m true = .ok c.st)
    (h : IntegerVisit c cut e) (ok : visit d c n (.value e) = .ok ()) :
    IntegerTerm c n e := by
  induction form generalizing d n with
  | literal => exact h.literal hc ok
  | minus _ ih =>
    cases d with
    | zero => contradiction
    | succ d => exact h.minus hc ok fun _ child seen => ih child seen
  | binary kind plain _ _ lhs rhs =>
    cases d with
    | zero => contradiction
    | succ d =>
      exact h.binary kind plain hc ok (fun _ child seen => lhs child seen)
        (fun _ child seen => rhs child seen)

theorem signedResult {p : Input} {rs : BodyLimits.RequestRoots p.st}
    (request : BodySound.Selected p rs)
    (shape : Front.lay p.st Front.layDepth rs.state = some p.S)
    (ends : ForEndpoints (BodyLimits.stateScope p.st rs.initial.unit) 400 rs.state
      (fun _ e => SignedBound e)) :
    ∃ gen, LayoutResult p gen := by
  obtain ⟨g,m,hc⟩ := request.checked
  apply result request shape
  apply remainingOfComputed hc request.selected
  intro i lo hi key e u adj d b z v path side hit _ _ checked seen
  exact (ends path side hit seen).term hc checked seen

open _root_.Surface in
#eval show IO Unit from do
  -- The right subtree fixes the type of the literal on the left.
  -- Two binary nodes on the longest path spend six units, then
  -- the literal spends one. trBound and trAt each spend one more.
  let rhs := _root_.Surface.Expr.mk
    (.binary .sub (.mk (.int 3) ⟨15,16⟩) (.mk (.int 1) ⟨19,20⟩)) ⟨15,20⟩
  for owner in ([none,some "G<Int>::make"] : List (Option String)) do
    for op in [_root_.Surface.BinaryOp.add,.sub,.mul,.div,.rem] do
      let bound := _root_.Surface.Expr.mk (.binary op (.mk (.int 9) ⟨10,11⟩) rhs) ⟨10,21⟩
      let st : Check.St := { units := #[default], model := default, record := true,
                             inMono := owner.isSome, within := owner }
      let (key,z) ← IO.ofExcept (((Check.boundConstAt checkDepth bound false).run st).mapError (·.msg))
      let c := BodyLimits.stateScope z 0
      let scan := fun n => BodyLimits.boundVisit (endpoint c key 0) n bound
      let translate := fun n => trBound n .empty (fun _ => none) c key
      let .ok () := scan 7 | throw <| IO.userError s!"{repr op} rejected at seven: {repr (scan 7)}"
      let .error ⟨.limit .bodyFuel,0,_,_,_⟩ := scan 6
        | throw <| IO.userError s!"{repr op} missed the short budget: {repr (scan 6)}"
      let .ok (_,false) := translate 9 | throw <| IO.userError s!"{repr op} failed at nine"
      let .error why := translate 8 | throw <| IO.userError s!"{repr op} accepted at eight"
      unless why == exhausted do throw <| IO.userError s!"{repr op} failed for {why}"
  IO.println "Checked five arithmetic endpoint budgets in both recording tables"

/- Exercise two successive skipped prefixes with independent operands. -/
open _root_.Surface BodyLimits.Failure in
theorem fourOperands {c : BodyLimits.ScanCx} {g m cut d n}
    {op : _root_.Surface.BinaryOp} {y z w : SExpr} {i p a b s}
    (kind : IntegerOp op) (hc : Check.checkModel g m true = .ok c.st)
    (hy : SignedBound y) (hz : SignedBound z) (hw : SignedBound w)
    (clear : ∀ sp ∈ [a,b], c.st.tyAt.get? (c.unit,sp.lo,sp.hi) = none ∧
      (c.key ≠ "" → c.st.monoTy.get? (c.key,c.unit,sp.lo,sp.hi) = none))
    (seen : IntegerVisit c cut (.mk (.binary op
      (.mk (.binary op (.mk (.binary op (.mk (.int i) p) y) a) z) b) w) s))
    (ok : visit d c n (.value (.mk (.binary op
      (.mk (.binary op (.mk (.binary op (.mk (.int i) p) y) a) z) b) w) s)) = .ok ()) :
    IntegerTerm c n (.mk (.binary op
      (.mk (.binary op (.mk (.binary op (.mk (.int i) p) y) a) z) b) w) s) := by
  refine seen.chain kind hc ?_ ok ?_
  · intro sp prior
    suffices mem : sp ∈ [a,b] from
      IntegerOp.Root.unwritten hc (clear sp mem).1 (clear sp mem).2
    cases prior with
    | here => simp
    | earlier prev =>
      cases prev with
      | here => simp
      | earlier rest => cases rest
  · intro e j k pos _ child visitOk
    have form : SignedBound e := by
      cases pos with
      | first bad => exact False.elim (bad trivial _ _ _ rfl)
      | last => exact hw
      | prior _ prev =>
        cases prev with
        | first bad => exact False.elim (bad trivial _ _ _ rfl)
        | last => exact hz
        | prior _ leaf =>
          cases leaf with
          | first => exact .literal
          | last => exact hy
    exact form.term hc child visitOk

/- Either side of a nested range in a later let can contain the skipped node.
The body, selection and check supply its entire setup history. -/
open _root_.Surface BodyHistory BodyHistory.Slots in
theorem beforeAnnotation {g m st} {hist : History g m st} {rs : BodyLimits.RequestRoots st}
    {u f xs tail loc pat value sp lo hi inc ann op l r s t d b z te ty}
    (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (mem : f ∈ sourceFns st u) (regular : Pass.formulaClass f = none)
    (body : f.body = .mk xs tail loc)
    (stmt : _root_.Surface.Stmt.let_ pat (some te) value sp ∈ xs)
    (prior : Accumulator op l t) (kind : IntegerOp op)
    (side : _root_.Surface.Expr.mk (.binary op l r) s ∈ [lo,hi])
    (path : NamedDispatch.HeaderName.Nested (.mk (.range lo hi inc) ann) te)
    (valid : Index.State (Index.extent b) b)
    (run : (Check.tyAt d te).run b = .ok (ty,z)) :
    PrefixEmpty p.declared u t :=
  (PrefixEmpty.body p selected mem regular
    ((Early.skippedNested prior kind side path valid run).letCost body stmt)).2

/- The two skipped nodes of the preceding example need no table
hypotheses when the chain is the checked assignment of a constant. -/
open _root_.Surface BodyLimits.Failure in
theorem assignedFour {c : BodyLimits.ScanCx} {g m cut d n k row}
    {rs : BodyLimits.RequestRoots c.st}
    {op : _root_.Surface.BinaryOp} {y z w : SExpr} {i p a b s}
    (kind : IntegerOp op) (hc : Check.checkModel g m true = .ok c.st)
    (selected : BodyLimits.roots c.st = .ok rs)
    (found : c.st.consts.get? k = some row) (unit : c.unit = row.valueUnit)
    (assigned : row.value = some (.mk (.binary op
      (.mk (.binary op (.mk (.binary op (.mk (.int i) p) y) a) z) b) w) s))
    (hy : SignedBound y) (hz : SignedBound z) (hw : SignedBound w)
    (seen : IntegerVisit c cut (.mk (.binary op
      (.mk (.binary op (.mk (.binary op (.mk (.int i) p) y) a) z) b) w) s))
    (ok : visit d c n (.value (.mk (.binary op
      (.mk (.binary op (.mk (.binary op (.mk (.int i) p) y) a) z) b) w) s)) = .ok ()) :
    IntegerTerm c n (.mk (.binary op
      (.mk (.binary op (.mk (.binary op (.mk (.int i) p) y) a) z) b) w) s) := by
  refine fourOperands kind hc hy hz hw ?_ seen ok
  intro sp mem
  have prior : Accumulator op (.mk (.binary op (.mk (.binary op (.mk (.int i) p) y) a) z) b) sp := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact .earlier .here
    · exact .here
  rw [unit]
  obtain ⟨plain,special⟩ := prior.constant kind hc selected found assigned
  exact ⟨plain,fun _ => special _⟩

open _root_.Surface in
#eval show IO Unit from do
  for owner in ([none,some "G<Int>::make"] : List (Option String)) do
    for op in [_root_.Surface.BinaryOp.add,.sub,.mul,.div,.rem] do
      let x := _root_.Surface.Expr.mk (.int 24) ⟨10,12⟩
      let y := _root_.Surface.Expr.mk (.int 3) ⟨15,16⟩
      let z := _root_.Surface.Expr.mk (.int 2) ⟨19,20⟩
      let w := _root_.Surface.Expr.mk (.int 1) ⟨23,24⟩
      let first := _root_.Surface.Expr.mk (.binary op x y) ⟨10,16⟩
      let second := _root_.Surface.Expr.mk (.binary op first z) ⟨10,20⟩
      let bound := _root_.Surface.Expr.mk (.binary op second w) ⟨10,24⟩
      let st : Check.St := { units := #[default], model := default, record := true,
                             inMono := owner.isSome, within := owner }
      let (key,out) ← IO.ofExcept (((Check.boundConstAt checkDepth bound false).run st).mapError (·.msg))
      let c := BodyLimits.stateScope out 0
      let scope := endpoint c key 0
      for mid in [first,second] do
        unless (BodyLimits.typed scope mid.sp).isNone && (scope.wantAtRec scope.unit mid.sp).isNone do
          throw <| IO.userError s!"{repr op} recorded a skipped prefix at {repr mid.sp}"
      for e in [x,y,z,w,bound] do
        unless (BodyLimits.typed scope e.sp).isSome do
          throw <| IO.userError s!"{repr op} missing visit at {repr e.sp}"
      -- Subtraction saves one unit on each descent to a left prefix.
      let cost : Nat := if op == .sub then 8 else 10
      let scan := fun n => BodyLimits.boundVisit scope n bound
      let translate := fun n => trBound n .empty (fun _ => none) c key
      let .ok () := scan cost | throw <| IO.userError s!"{repr op} failed scan: {repr (scan cost)}"
      let .error ⟨.limit .bodyFuel,0,_,_,_⟩ := scan (cost-1)
        | throw <| IO.userError s!"{repr op} missed short fold budget: {repr (scan (cost-1))}"
      let .ok (_,false) := translate (cost+2) | throw <| IO.userError s!"{repr op} failed fold"
      let .error why := translate (cost+1) | throw <| IO.userError s!"{repr op} accepted short fold"
      unless why == exhausted do throw <| IO.userError s!"{repr op} failed for {why}"
      -- Repeat the type visit under the other owner. An old entry at
      -- the first prefix survives, and the second prefix stays empty.
      for lower in [true,false] do
        let alt := _root_.Surface.Expr.mk (.int (if lower then 100 else 0))
          (if lower then ⟨28,31⟩ else ⟨0,1⟩)
        let range := _root_.Surface.TypeExpr.mk
          (.range (if lower then bound else alt) (if lower then alt else bound) lower) ⟨0,31⟩
        let spec := "G<Int>::make"
        let seeded := { st with
          tyAt := st.tyAt.insert (0,10,16) .bool
          monoTy := st.monoTy.insert (spec,0,10,16) .nat }
        let (ty,one) ← IO.ofExcept (((Check.tyAt checkDepth range).run seeded).mapError (·.msg))
        let other := { one with inMono := owner.isNone, within := if owner.isNone then some spec else none }
        let (again,two) ← IO.ofExcept (((Check.tyAt checkDepth range).run other).mapError (·.msg))
        unless ty == again do throw <| IO.userError s!"{repr op} changed the shared range"
        for state in [one,two] do
          unless state.tyAt.get? (0,10,16) == some .bool &&
              state.monoTy.get? (spec,0,10,16) == some .nat &&
              !state.monoClash.contains (spec,0,10,16) do
            throw <| IO.userError s!"{repr op} rewrote an inherited prefix"
          unless (state.tyAt.get? (0,10,20)).isNone && (state.monoTy.get? (spec,0,10,20)).isNone &&
              (state.wantAt.get? (0,10,20)).isNone && (state.monoWant.get? (spec,0,10,20)).isNone do
            throw <| IO.userError s!"{repr op} wrote a skipped prefix on range replay"
  IO.println "Checked skipped prefix slots across repeated lower and upper bounds"
  IO.println "Checked flattened endpoint visits and fuel in both recording tables"

theorem nestedRange {c : BodyLimits.ScanCx} {lo hi : String} :
    Path c 4 (.map .bool (.map .int (.option (.range lo hi)))) 1 (.range lo hi) :=
  .child (.child (.child .here rfl .value) rfl .value) rfl .option

theorem literalResult {p : Input} {rs : BodyLimits.RequestRoots p.st}
    (request : BodySound.Selected p rs)
    (shape : Front.lay p.st Front.layDepth rs.state = some p.S)
    (endpoints : ForEndpoints (BodyLimits.stateScope p.st rs.initial.unit) 400 rs.state IntLiteral) :
    ∃ gen, LayoutResult p gen :=
  result request shape (literals endpoints)

/-- One unit reaches the range. A missing lower endpoint must stop
before visiting the upper endpoint or consuming another depth unit. -/
theorem missingLower {c : BodyLimits.ScanCx} {s : _root_.Surface.Span} {lo hi : String}
    (visit : BodyLimits.ValueVisit) (missing : c.st.boundExprs.get? lo = none) :
    ∃ p, BodyLimits.bounds visit c s 1 (.range lo hi) = .error p ∧
      p.kind = .missingRecord ∧ BoundFailure visit c s 1 (.range lo hi) p := by
  let p : BodyLimits.Problem := ⟨.missingRecord,c.unit,c.key,s,s!"range bound {lo}"⟩
  have failed : BodyLimits.bounds visit c s 1 (.range lo hi) = .error p := by
    rw [BodyLimits.bounds]
    let probe (k : String) : Except BodyLimits.Problem (ForInStep PUnit) := do
      let some (e,u,_) := c.st.boundExprs.get? k | BodyLimits.missing c s s!"range bound {k}"
      visit (endpoint c k u) (1000-2) e
      pure (.yield PUnit.unit)
    change (forIn [lo,hi] PUnit.unit (fun k _ => probe k) >>= fun _ => pure ()) = .error p
    rw [List.forIn_cons]
    have absent : probe lo = .error p := by unfold probe; rw [missing]; rfl
    rw [absent]
    rfl
  exact ⟨p,failed,rfl,Path.failure .here failed⟩

/-- In the second field the type visit runs at zero. One more unit
suffices for both the visit and the empty tail. -/
theorem tupleBoundary (st : _root_.Surface.Check.St) :
    Front.lay st 3 (.tuple [.int,.bool]) = none ∧
    (∃ S, Front.lay st 4 (.tuple [.int,.bool]) = some S) := by
  have short : Exhausted st 3 (.type (.tuple [.int,.bool])) :=
    .tuple (.nextField (.field .zero))
  exact ⟨short.missing,_,rfl⟩

/-- A fieldless row still spends a step. The payload of the next row
must count that step as well as its own field list. -/
theorem rowBoundary (st : _root_.Surface.Check.St) :
    let cs : List _root_.Surface.Check.Ctor := [⟨"A",[]⟩,⟨"B",[⟨"x",.int⟩]⟩]
    Front.layCtors st 3 cs = none ∧
      (∃ ts, Front.layCtors st 4 cs = some ts) := by
  intro cs
  have short : Exhausted st 3 (.rows cs) := .nextRow (.payload (.field .zero))
  exact ⟨short.missing,_,rfl⟩

theorem widthPolicy (st : _root_.Surface.Check.St) :
    Diagnosis st (.bv true 64) (.limit .bitWidth) { widths := [8,16,32] } :=
  .inl (.width (by decide))

-- Direct source layouts exercise impossible recordings too. Keep the
-- site, unit and specialization on every rejection, including defects.
#eval show IO Unit from do
  let st : _root_.Surface.Check.St :=
   { units := #[default,default], model := default,
     types := #[⟨"Node",.struct [⟨"next",.option (.def_ 0)⟩]⟩,
      ⟨"Handle",.abstract⟩,⟨"Cell",.struct [⟨"id",.int⟩]⟩,
      ⟨"Leaf",.variant [⟨"A",[]⟩,⟨"B",[⟨"x",.bv false 7⟩]⟩]⟩] }
  let c : Cx := { st, unit := 1, fn := "test", key := "test<Int>" }
  let check (t : Front.CTy) (expected : Option BodyLimits.Kind) : IO Unit := do
    let actual ← match BodyLimits.layout c ⟨10,20⟩ t with
      | .ok () => pure none
      | .error ⟨kind,1,"test<Int>",⟨10,20⟩,_⟩ => pure (some kind)
      | .error p => throw <| IO.userError s!"wrong layout location {repr p}"
    unless actual == expected do
      throw <| IO.userError s!"expected {repr expected}, got {repr actual}"
  check (.def_ 0) (some (.limit .recursiveLayout))
  check (.def_ 1) (some (.limit .opaqueLayout))
  check (.tuple [.def_ 2,.def_ 2]) none
  check (.def_ 3) (some (.limit .bitWidth))
  check (.def_ 4) (some .missingRecord)
  check (.map .int (.seq .char)) (some (.limit .staticScalar))
  for w in [8,16,32,64] do check (.bv false w) none
  check (.tuple (List.replicate 998 .bool)) none
  check (.tuple (List.replicate 999 .bool)) (some (.limit .layoutDepth))
  IO.println "Checked layout depths, cycles, siblings, abstract types, widths and missing declarations"

/-- A hole in a variant payload reached through the second tuple
field would contradict the checked action signature. -/
theorem danglingPayload {st : _root_.Surface.Check.St} {g m key i j}
    (initial : st.callables.get? key = some (.action [] (.tuple [.int,.def_ i])))
    (visible : st.opaqueTys.contains i = false)
    (row : st.types[i]? = some ⟨"V",.variant [⟨"A",[]⟩,⟨"B",[⟨"x",.option (.def_ j)⟩]⟩]⟩)
    (outside : st.opaqueTys.contains j = false) (distinct : j ≠ i)
    (missing : st.types[j]? = none) :
    _root_.Surface.Check.checkModel g m true ≠ .ok st := by
  have why : Diagnosis st (.tuple [.int,.def_ i]) .missingRecord { depth := 4 } := by
    exact .inl (.tuple (.tail _ (.head _))
      (.payload visible (by simp) row (.tail _ (.head _)) (.head _)
        (.option (.absent outside (by simpa using distinct) missing))))
  intro hc
  exact why.checked hc initial rfl

open _root_.Surface in
#eval show IO Unit from do
  let st : Check.St := { units := #[default], model := default, record := true }
  let interval (hi : Int) (inclusive : Bool) : _root_.Surface.TypeExpr :=
    .mk (.range (.mk (.int 1) ⟨10,11⟩) (.mk (.int hi) ⟨15,16⟩) inclusive) ⟨10,16⟩
  for (hi,inclusive,expected) in [(1,true,"1"),(2,false,"1"),(2,true,"2")] do
    let (.range l h,t) ← IO.ofExcept (((Check.tyAt checkDepth (interval hi inclusive)).run st).mapError (·.msg))
      | throw <| IO.userError "interval lost its checked range type"
    unless l == "1" && h == expected do
      throw <| IO.userError s!"wrong endpoint keys {l}, {h}"
    let some (.mk (.int 1) ⟨10,11⟩,0,false) := t.boundExprs.get? l
      | throw <| IO.userError "lower endpoint lost its original occurrence"
    if expected == "2" then
      let some (.mk (.int 2) ⟨15,16⟩,0,false) := t.boundExprs.get? h
        | throw <| IO.userError "missing distinct upper endpoint"
    else
      unless t.boundExprs.size == 1 do
        throw <| IO.userError "an equal upper endpoint failed to share the key"
  let (.range _ "3",folded) ← IO.ofExcept (((Check.tyAt checkDepth (interval 4 false)).run st).mapError (·.msg))
    | throw <| IO.userError "exclusive upper did not fold to 3"
  let some (.mk (.int 3) ⟨15,16⟩,0,false) := folded.boundExprs.get? "3"
    | throw <| IO.userError "folded upper lost its span or decremented twice"
  IO.println "Checked distinct, shared and exclusive endpoint recordings"

open _root_.Surface in
#eval show IO Unit from do
  let st : Check.St :=
   { units := #[default,default], model := default, record := true,
     inMono := true, within := some "G<Int>::make", tySubst := [("T",.int)], selfTy? := some .int }
  let inner : _root_.Surface.TypeExpr :=
    .mk (.range (.mk (.int 1) ⟨24,25⟩) (.mk (.int 4) ⟨28,29⟩) true) ⟨24,29⟩
  let bind := _root_.Surface.Stmt.let_ (.mk (.path ⟨[⟨"y",21,22⟩],⟨21,22⟩⟩) ⟨21,22⟩)
    (some inner) (.mk (.int 3) ⟨32,33⟩) ⟨17,34⟩
  let hi := _root_.Surface.Expr.mk (.block (.mk [bind] (.mk (.int 5) ⟨35,36⟩) ⟨15,38⟩)) ⟨15,38⟩
  let outer : _root_.Surface.TypeExpr := .mk (.range (.mk (.int 1) ⟨10,11⟩) hi true) ⟨10,38⟩
  let (.range l h,t) ← IO.ofExcept (((Check.tyAt checkDepth outer).run st).mapError (·.msg))
    | throw <| IO.userError "nested check lost the outer range"
  let later := { t with
    cur := 1, within := some "G<Bool>::make",
    tySubst := [("T",.bool)], selfTy? := some .bool }
  let (.range l' h',z) ← IO.ofExcept (((Check.tyAt checkDepth inner).run later).mapError (·.msg))
    | throw <| IO.userError "second specialization lost the inner range"
  unless l == l' && h' == "4" && h != h' && t.boundExprs.size == 3 do
    throw <| IO.userError "expected a shared lower key and two distinct upper keys"
  let some (.mk (.int 1) ⟨10,11⟩,0,false) := z.boundExprs.get? l
    | throw <| IO.userError "inner bounds replaced the outer occurrence"
  let some (.mk (.int 4) ⟨28,29⟩,0,false) := z.boundExprs.get? h'
    | throw <| IO.userError "later unit replaced the inner occurrence"
  let some (.mk (.block _) ⟨15,38⟩,0,false) := z.boundExprs.get? h
    | throw <| IO.userError "lost the computed upper endpoint"
  for k in [l,h,h'] do
    let some ⟨_,"G<Int>::make",[("T",.int)],some .int⟩ := z.boundNames.get? k
      | throw <| IO.userError s!"lost the original endpoint scope at {k}"
  IO.println "Checked nested endpoint writes and retained specialization scopes"

open _root_.Surface in
private def checkOperandNames (pathAt : String → Nat → _root_.Surface.Expr)
    (scenario : _root_.Surface.Item → Graph) : IO Unit := do
  for first in [true,false] do
    let someAt := if first then 230 else 245
    let shiftAt := if first then 245 else 230
    let call (name : String) (i : Nat) : _root_.Surface.Expr :=
      .mk (.call (pathAt name i) [.mk none (.mk (.int 2) ⟨i+7,i+8⟩)]) ⟨i,i+9⟩
    let inferred := call "Some" someAt
    let written := call "shift" shiftAt
    let pair := _root_.Surface.Expr.mk (.tuple
      (if first then [inferred,written] else [written,inferred])) ⟨229,255⟩
    let lo := _root_.Surface.Expr.mk (.component pair (if first then 1 else 0) ⟨256,257⟩) ⟨229,257⟩
    let ty := _root_.Surface.TypeExpr.mk (.range lo (.mk (.int 4) ⟨259,260⟩) true) ⟨229,260⟩
    let graph := scenario (.const ⟨⟨"N",224,225⟩,ty,some (.mk (.int 3) ⟨263,264⟩),⟨222,265⟩⟩)
    let final ← IO.ofExcept ((Check.checkModel graph "demo" true) |>.mapError (·.msg))
    let .ok _ := BodyLimits.roots final | throw <| IO.userError "operand graph failed selection"
    let some (.range key _) := final.constTys.get? "N" | throw <| IO.userError "lost range"
    let some (bound,0,false) := final.boundExprs.get? key | throw <| IO.userError "lost projection"
    let site := (0,someAt,someAt+4)
    let some (.fn "shift") := final.resAt.get? (0,shiftAt,shiftAt+5)
      | throw <| IO.userError "sibling resolution is absent"
    unless (final.resAt.get? site).isNone do throw <| IO.userError "inferred Some wrote a name"
    let scan (st : Check.St) := BodyLimits.boundVisit (endpoint (BodyLimits.stateScope st 0) key 0) 100 bound
    let .ok () := scan final | throw <| IO.userError s!"projected bound failed: {repr (scan final)}"
    let stale := {final with resAt := final.resAt.insert site (.fn "absent")}
    let .error ⟨.missingRecord,0,"",loc,"absent"⟩ := scan stale
      | throw <| IO.userError s!"missed inherited resolution: {repr (scan stale)}"
    unless loc == (⟨someAt,someAt+4⟩ : Span) do throw <| IO.userError "expected Some path span"
  IO.println "Checked inferred Some before and after a resolved sibling in a projected bound"

open _root_.Surface in
private def checkNestedNames (scenario : _root_.Surface.Item → Graph)
    (lo : _root_.Surface.Expr) (written vacant : List Nat) : IO Check.St := do
  let ty := _root_.Surface.TypeExpr.mk (.range lo (.mk (.int 4) ⟨390,391⟩) true) ⟨235,391⟩
  let graph := scenario (.const ⟨⟨"N",224,225⟩,ty,some (.mk (.int 3) ⟨394,395⟩),⟨222,396⟩⟩)
  let final ← IO.ofExcept ((Check.checkModel graph "demo" true) |>.mapError (·.msg))
  let .ok _ := BodyLimits.roots final | throw <| IO.userError "endpoint graph failed selection"
  let some (.range key _) := final.constTys.get? "N" | throw <| IO.userError "lost endpoint range"
  let some (bound,0,false) := final.boundExprs.get? key | throw <| IO.userError "lost endpoint"
  let scan (st : Check.St) := BodyLimits.boundVisit (endpoint (BodyLimits.stateScope st 0) key 0) 100 bound
  let .ok () := scan final | throw <| IO.userError s!"endpoint bound failed: {repr (scan final)}"
  for i in written do
    let some (.fn "shift") := final.resAt.get? (0,i,i+5)
      | throw <| IO.userError s!"lost sibling resolution at {i}"
  let inject (st : Check.St) (i : Nat) := {st with resAt := st.resAt.insert (0,i,i+4) (.fn "absent")}
  let expectFirst (stale : Check.St) (i : Nat) : IO Unit := do
    let .error ⟨.missingRecord,0,"",loc,"absent"⟩ := scan stale
      | throw <| IO.userError s!"missed stale endpoint name at {i}: {repr (scan stale)}"
    unless loc == (⟨i,i+4⟩ : Span) do throw <| IO.userError s!"wrong callee span at {i}"
  for i in vacant do
    unless (final.resAt.get? (0,i,i+4)).isNone do throw <| IO.userError s!"unexpected name at {i}"
    expectFirst (inject final i) i
  if let first :: _ :: _ := vacant then
    expectFirst (vacant.foldl inject final) first
  return final

open _root_.Surface in
private def checkBranchNames (pathAt : String → Nat → _root_.Surface.Expr)
    (scenario : _root_.Surface.Item → Graph) : IO Unit := do
  let call (name : String) (i : Nat) : _root_.Surface.Expr :=
    .mk (.call (pathAt name i) [.mk none (.mk (.int 2) ⟨i+7,i+8⟩)]) ⟨i,i+9⟩
  let project (i : Nat) (e : _root_.Surface.Expr) : _root_.Surface.Expr :=
    let pair := _root_.Surface.Expr.mk (.tuple [call "Some" i,e]) ⟨i-1,i+22⟩
    .mk (.component pair 1 ⟨i+23,i+24⟩) ⟨i-1,i+24⟩
  let guard := project 240 (.mk (.bool true) ⟨252,256⟩)
  let bind := _root_.Surface.Stmt.let_ (.mk (.path ⟨[⟨"v",270,271⟩],⟨270,271⟩⟩) ⟨270,271⟩)
    none (call "Some" 274) ⟨266,284⟩
  let first := _root_.Surface.Block.mk [bind] (call "shift" 286) ⟨265,296⟩
  let localLet := _root_.Surface.Stmt.let_ (.mk .wild ⟨320,321⟩) none
    (call "Some" 324) ⟨316,334⟩
  let valueBlock := _root_.Surface.Expr.mk (.block (.mk [localLet] (call "shift" 336) ⟨315,346⟩)) ⟨315,346⟩
  let last := _root_.Surface.Expr.mk (.block (.mk [] (project 360 (call "shift" 372)) ⟨358,385⟩))
    ⟨358,385⟩
  let nested := _root_.Surface.Expr.mk (.if_ (.mk (.bool false) ⟨306,311⟩)
    (.mk [] valueBlock ⟨313,347⟩) (some last)) ⟨303,385⟩
  let lo := _root_.Surface.Expr.mk (.if_ guard first (some nested)) ⟨235,385⟩
  let _ ← checkNestedNames scenario lo [286,336,372] [240,274,324,360]
  IO.println "Checked unwritten names in a guard, branch let, scoped block and final alternative"

open _root_.Surface in
private def checkMatchNames (pathAt : String → Nat → _root_.Surface.Expr)
    (scenario : _root_.Surface.Item → Graph) : IO Unit := do
  let call (name : String) (i : Nat) (arg : _root_.Surface.Expr) : _root_.Surface.Expr :=
    .mk (.call (pathAt name i) [.mk none arg]) ⟨i,i+9⟩
  let two (i : Nat) : _root_.Surface.Expr := .mk (.int 2) ⟨i,i+1⟩
  let pair := _root_.Surface.Expr.mk (.tuple [call "Some" 244 (two 251),call "shift" 256 (two 263)]) ⟨243,266⟩
  let src := _root_.Surface.Expr.mk (.component pair 1 ⟨267,268⟩) ⟨243,268⟩
  let body (i : Nat) (arg : Nat → _root_.Surface.Expr) : _root_.Surface.Expr :=
    let bind := _root_.Surface.Stmt.let_ (.mk .wild ⟨i-4,i-3⟩) none
      (call "Some" i (arg (i+7))) ⟨i-8,i+10⟩
    let tail := _root_.Surface.Expr.mk (.seq [call "shift" (i+12) (arg (i+19))]) ⟨i+11,i+22⟩
    .mk (.block (.mk [bind] tail ⟨i-9,i+23⟩)) ⟨i-9,i+23⟩
  for deferred in [false,true] do
    let first := if deferred then _root_.Surface.Expr.mk (.seq []) ⟨281,283⟩ else body 290 two
    let arms : List _root_.Surface.Arm := [
      .mk (.mk (.or [.mk (.int 0) ⟨271,272⟩,.mk (.int 1) ⟨275,276⟩]) ⟨271,276⟩) first ⟨271,313⟩,
      .mk (.mk (.path ⟨[⟨"y",315,316⟩],⟨315,316⟩⟩) ⟨315,316⟩) (body 330 (pathAt "y")) ⟨315,353⟩]
    let xs := _root_.Surface.Expr.mk (.match_ src arms) ⟨236,355⟩
    let lo := _root_.Surface.Expr.mk (.index xs (.mk (.int 0) ⟨356,357⟩)) ⟨235,358⟩
    let final ← checkNestedNames scenario lo (if deferred then [256,342] else [256,302,342])
      (if deferred then [244,330] else [244,290,330])
    let .ok (some seed,_) := ((List.range 2).findM? (ValueArms.infer (ValueArms.plain arms))).run final
      | throw <| IO.userError "missing match inference seed"
    unless seed == (if deferred then 1 else 0) do throw <| IO.userError "wrong match inference order"
  IO.println "Checked unwritten match names in scrutinees and arms across inference order"

open _root_.Surface in
private def checkBinderNames (pathAt : String → Nat → _root_.Surface.Expr)
    (named : String → Nat → _root_.Surface.TypeExpr) (project : Nat → _root_.Surface.Expr)
    (scenario : _root_.Surface.Item → Graph) : IO Unit := do
  let pat := _root_.Surface.Pattern.mk (.path ⟨[⟨"i",243,244⟩],⟨243,244⟩⟩) ⟨243,244⟩
  let bind (d : _root_.Surface.Domain) := [_root_.Surface.Binder.mk pat d ⟨243,278⟩]
  let dom := bind (.in_ (.mk (.set [project 250]) ⟨248,276⟩))
  let seq := bind (.in_ (.mk (.seq [project 250]) ⟨248,276⟩))
  let x := project 290
  let filter := _root_.Surface.Expr.mk (.binary .eq (project 320) (pathAt "i" 348)) ⟨319,349⟩
  let len (k : ExprKind) := _root_.Surface.Expr.mk
    (.method (.mk k ⟨237,350⟩) ⟨"len",351,354⟩ []) ⟨235,356⟩
  for k in [ExprKind.setOf x dom (some filter),.seqOf x seq (some filter)] do
    let _ ← checkNestedNames scenario (len k) [262,302,332] [250,290,320]
  let _ ← checkNestedNames scenario (len (.mapOf (pathAt "i" 281) x dom)) [262,302] [250,290]
  let init := _root_.Surface.Stmt.let_ (.mk .wild ⟨283,284⟩) none x ⟨279,315⟩
  let sum := _root_.Surface.Expr.mk (.quant .sum dom (.mk [init] (project 320) ⟨278,345⟩)) ⟨235,346⟩
  let _ ← checkNestedNames scenario sum [262,302,332] [250,290,320]
  let lower := _root_.Surface.Expr.mk (.call (pathAt "shift" 250)
    [.mk none (.mk (.int 1) ⟨257,258⟩)]) ⟨250,259⟩
  let interval := _root_.Surface.TypeExpr.mk (.range lower (.mk (.int 3) ⟨263,264⟩) true) ⟨250,264⟩
  let nested := _root_.Surface.Expr.mk (.quant .sum (bind (.type interval))
    (.mk [] x ⟨280,316⟩)) ⟨235,317⟩
  let ready ← checkNestedNames scenario nested [250,302] [290]
  let some (.range key _) := ready.constTys.get? "N" | throw <| IO.userError "missing outer range"
  let some (outer,0,false) := ready.boundExprs.get? key | throw <| IO.userError "missing outer bound"
  let some (.range inner _) := ready.patTy.get? (0,243,244) | throw <| IO.userError "missing binder interval"
  let some (stored,0,false) := ready.boundExprs.get? inner | throw <| IO.userError "missing binder bound"
  unless stored.sp == lower.sp && inner != key do throw <| IO.userError "binder reused outer bound"
  let stale := {ready with resAt := ready.resAt.insert (0,250,255) (.fn "absent")}
  let scan := BodyLimits.boundVisit (endpoint (BodyLimits.stateScope stale 0) key 0) 100 outer
  let .error ⟨.missingRecord,0,"",⟨250,255⟩,"absent"⟩ := scan
    | throw <| IO.userError s!"failed to follow binder writer: {repr scan}"
  let tag := _root_.Surface.Item.type ⟨⟨"Tag",119,122⟩,[⟨"T",123,124⟩],
    .variant [⟨⟨"Empty",128,133⟩,.none,⟨128,133⟩⟩,
      ⟨⟨"Full",135,139⟩,.positional [named "T" 140],⟨135,142⟩⟩],⟨114,143⟩⟩
  let item := _root_.Surface.Item.const ⟨⟨"K",151,152⟩,named "Int" 154,some (project 162),⟨145,188⟩⟩
  let withPaths (decl : _root_.Surface.Item) : Graph :=
    let graph := scenario decl
    {graph with files := graph.files.map fun file =>
      if file.module.isNone then {file with ast := ⟨tag :: item :: file.ast.items⟩} else file}
  let generic := _root_.Surface.Expr.mk (.genericPath ⟨[⟨"Tag",240,243⟩],⟨240,243⟩⟩
    [named "Int" 246] (some ⟨"Empty",252,257⟩)) ⟨240,257⟩
  let pair := _root_.Surface.Expr.mk (.tuple [generic,pathAt "K" 261]) ⟨239,263⟩
  let bound := _root_.Surface.Expr.mk (.component pair 1 ⟨264,265⟩) ⟨235,265⟩
  let st ← checkNestedNames withPaths bound [174] [162]
  let some (.ctor _ 0) := st.resAt.get? (0,240,243) | throw <| IO.userError "lost generic constructor"
  let some (.const "K") := st.resAt.get? (0,261,262) | throw <| IO.userError "lost constant initializer"
  IO.println "Checked unwritten names across all endpoint binder forms and both path forms"
  -- Checking Full's argument allocates Tag<Bool> after locating the row in Tag<Int>.
  let full := _root_.Surface.Expr.mk (.genericPath ⟨[⟨"Tag",400,403⟩],⟨400,403⟩⟩
    [named "Int" 406] (some ⟨"Full",412,416⟩)) ⟨400,416⟩
  let later := _root_.Surface.Expr.mk (.genericPath ⟨[⟨"Tag",420,423⟩],⟨420,423⟩⟩
    [named "Bool" 426] (some ⟨"Empty",433,438⟩)) ⟨420,438⟩
  let args := _root_.Surface.Expr.mk (.tuple [later,.mk (.int 7) ⟨441,442⟩]) ⟨419,443⟩
  let arg := _root_.Surface.Expr.mk (.component args 1 ⟨444,445⟩) ⟨419,445⟩
  let call := _root_.Surface.Expr.mk (.call full [.mk none arg]) ⟨400,446⟩
  let key := "G<Int>::make"
  let (_,out) ← IO.ofExcept (((Check.exprAt checkDepth call none).run
    {st with inMono := true, within := some key, cur := 0}).mapError (·.msg))
  let some (.ctor (.def_ intId) 1) := out.monoRes.get? (key,0,400,403)
    | throw <| IO.userError "lost Full while checking its argument"
  let some (.ctor (.def_ boolId) 0) := out.monoRes.get? (key,0,420,423)
    | throw <| IO.userError "missing Tag<Bool> argument constructor"
  let scope (state : Check.St) : BodyLimits.ScanCx := {BodyLimits.stateScope state 0 with key := key}
  let some (.ctor (.def_ prior) 0) := BodyLimits.resolved (scope out) ⟨240,243⟩
    | throw <| IO.userError "lost ordinary Empty fallback"
  unless prior == intId && boolId != intId && out.types.size == st.types.size + 1 do
    throw <| IO.userError "expected exactly one new variant after Full lookup"
  let scan := BodyLimits.boundVisit (scope out) 100 call
  let .ok () := scan | throw <| IO.userError s!"constructor argument failed: {repr scan}"
  let bad := {out with types := out.types.modify intId fun d => {d with kind := .variant []}}
  let stale := BodyLimits.boundVisit (scope bad) 100 call
  let .error ⟨.missingRecord,0,"G<Int>::make",⟨400,446⟩,"constructor"⟩ := stale
    | throw <| IO.userError s!"lost stale row diagnostic: {repr stale}"
  IO.println "Checked inherited constructor rows through specialized argument allocation and ordinary fallback"

open _root_.Surface in
private def checkWriterNames (named : String → Nat → _root_.Surface.TypeExpr)
    (project : Nat → _root_.Surface.Expr) (scenario : _root_.Surface.Item → Graph) : IO Unit := do
  let low := project 250
  let high := project 290
  let range := _root_.Surface.TypeExpr.mk (.range low high true) ⟨249,314⟩
  let ty := _root_.Surface.TypeExpr.mk (.tuple [named "Int" 242,range]) ⟨241,315⟩
  let rhs := _root_.Surface.Expr.mk (.tuple [.mk (.int 1) ⟨320,321⟩,.mk (.int 2) ⟨323,324⟩]) ⟨319,325⟩
  let stmt := _root_.Surface.Stmt.let_ (.mk .wild ⟨238,239⟩) (some ty) rhs ⟨234,326⟩
  let code := _root_.Surface.Block.mk [stmt] (.mk (.int 2) ⟨328,329⟩) ⟨232,330⟩
  let item := _root_.Surface.Item.const ⟨⟨"K",219,220⟩,named "Int" 222,
    some (.mk (.block code) ⟨232,330⟩),⟨213,331⟩⟩
  let helper := _root_.Surface.Item.fn ⟨false,.fn,⟨"bound",217,222⟩,none,[],named "Int" 226,
    code,⟨214,330⟩,[]⟩
  for decl in [item,helper] do
    let st ← IO.ofExcept ((Check.checkModel (scenario decl) "demo" true) |>.mapError (·.msg))
    let .ok _ := BodyLimits.roots st | throw <| IO.userError "annotation failed root selection"
    let key := (Check.boundId st (low,0,false)).key
    let some (writer,0,false) := st.boundExprs.get? key | throw <| IO.userError "no stored annotation"
    unless key == (Check.boundId st (high,0,false)).key && writer.sp == low.sp do
      throw <| IO.userError "equal annotation bounds did not keep the lower occurrence"
    let scan (state : Check.St) := BodyLimits.boundVisit
      (endpoint {BodyLimits.stateScope state 1 with key := "reader"} key 0) 100 writer
    for atPos in [250,290] do
      unless (st.resAt.get? (0,atPos,atPos+4)).isNone do throw <| IO.userError "inferred Some wrote a name"
      let some (.fn "shift") := st.resAt.get? (0,atPos+12,atPos+17)
        | throw <| IO.userError "missing sibling signature"
    let .ok () := scan st | throw <| IO.userError s!"annotation failed: {repr (scan st)}"
    let stale := {st with resAt := st.resAt.insert (0,290,294) (.fn "absent")}
    let .ok () := scan stale | throw <| IO.userError "reader inherited the second occurrence"
    let both := {stale with resAt := stale.resAt.insert (0,250,254) (.fn "absent")}
    let .error ⟨.missingRecord,0,"",⟨250,254⟩,"absent"⟩ := scan both
      | throw <| IO.userError s!"missed stale first-writer name: {repr (scan both)}"
  IO.println "Checked shared endpoint names in nested callable and constant annotations"

open _root_.Surface in
#eval show IO Unit from do
  let rangeAt (i : Nat) (left : Bool) : _root_.Surface.TypeExpr × _root_.Surface.Expr × _root_.Surface.Expr :=
    let x := _root_.Surface.Expr.mk (.int 1) ⟨i,i+1⟩
    let y := _root_.Surface.Expr.mk (.int 2) ⟨i+4,i+5⟩
    let z := _root_.Surface.Expr.mk (.int 3) ⟨i+8,i+9⟩
    let child := if left then _root_.Surface.Expr.mk (.binary .add x y) ⟨i,i+5⟩
      else _root_.Surface.Expr.mk (.binary .add y z) ⟨i+4,i+9⟩
    let sum := _root_.Surface.Expr.mk
      (if left then .binary .add child z else .binary .add x child) ⟨i,i+9⟩
    let other := _root_.Surface.Expr.mk (.int 10) ⟨i+12,i+14⟩
    (.mk (.range sum other true) ⟨i,i+14⟩, child, sum)
  for first in [true,false] do
    let (l,lc,ls) := rangeAt 20 first
    let (r,rc,rs) := rangeAt 50 (!first)
    let inner := _root_.Surface.TypeExpr.mk (.path ⟨[⟨"Result",10,16⟩],⟨10,16⟩⟩ [l,r]) ⟨10,65⟩
    let outer := _root_.Surface.TypeExpr.mk (.tuple [inner]) ⟨9,66⟩
    let s : Check.St := { units := #[default], model := default, record := true }
    let (_,out) ← IO.ofExcept (((Check.tyAt checkDepth outer).run s).mapError (·.msg))
    unless out.types.size == s.types.size+1 do throw <| IO.userError "Result was not allocated"
    let (_,warm) ← IO.ofExcept (((Check.tyAt checkDepth outer).run out).mapError (·.msg))
    unless warm.types.size == out.types.size do throw <| IO.userError "Result was allocated twice"
    for st in [out,warm] do
      let c := BodyLimits.stateScope st 0
      for (child,sum,skipped) in [(lc,ls,first),(rc,rs,!first)] do
        unless (BodyLimits.typed c sum.sp).isSome && (BodyLimits.typed c child.sp).isNone == skipped &&
            (c.wantAtRec 0 child.sp).isNone do
          throw <| IO.userError s!"unexpected nested arithmetic recording at {repr child.sp}"
  IO.println "Checked skipped prefixes across nested Result arguments and cached allocation"

open _root_.Surface BodyHistory NamedDispatch in
theorem definitionEndpoint {st z u} {t : Span} (h : Early.Passes st z)
    (used : h.defined.tyAt.get? (u,t.lo,t.hi) ≠ none) :
    ∃ n a x v b, n < checkDepth ∧ Early.Valid (boundStart a) ∧
      (Check.exprAt n x (some .int)).run (boundStart a) = .ok (v,b) ∧
      Early.Written u t (boundStart a) b := by
  obtain ⟨n,a,_,x,_,lt,_,v,b,_,ok,visit,hit,_⟩ := (h.definitionWriter (t := t) used).endpoint
  exact ⟨n,a,x,v,b,lt,ok,visit,hit⟩

open _root_.Surface in
private def checkInstanceSlots (ty : _root_.Surface.TypeExpr) (child sum : Span)
    (skipped : Bool) : IO Unit := do
  let ref (name : String) (i : Nat) (args : List _root_.Surface.TypeExpr := []) :
      _root_.Surface.TypeExpr :=
    let stop := match args.getLast? with
      | some (.mk _ sp) => sp.hi+1
      | none => i+name.length
    .mk (.path ⟨[⟨name,i,i+name.length⟩],⟨i,i+name.length⟩⟩ args) ⟨i,stop⟩
  let name : Ident := ⟨"Cell",190,194⟩
  let ps : List Ident := [⟨"T",195,196⟩]
  let decl (body : _root_.Surface.TypeDef) := _root_.Surface.Item.type ⟨name,ps,body,⟨185,269⟩⟩
  -- The first field allocates another row before the range is checked.
  let pair := ref "Result" 220 [ref "T" 227,ref "T" 230]
  let fs : List _root_.Surface.FieldDecl :=
    [⟨⟨"p",217,218⟩,pair,⟨217,232⟩⟩,⟨⟨"x",246,247⟩,ty,⟨246,264⟩⟩]
  let variant (p : _root_.Surface.Payload) := decl (.variant [
    ⟨⟨"A",202,203⟩,.none,⟨202,203⟩⟩,⟨⟨"B",208,209⟩,p,⟨208,268⟩⟩])
  let via := _root_.Surface.Item.type ⟨⟨"Via",276,279⟩,[⟨"V",280,281⟩],
    .alias (ref "Cell" 285 [ref "V" 290]),⟨271,293⟩⟩
  let useDecl := _root_.Surface.Item.type ⟨⟨"Use",300,303⟩,[],
    .alias (ref "Via" 306 [ref "Int" 310]),⟨295,315⟩⟩
  for (label,item) in [("struct",_root_.Surface.Item.struct ⟨name,ps,fs,[],⟨185,269⟩⟩),
      ("named",variant (.named fs)),("positional",variant (.positional [pair,ty])),
      ("alias",decl (.alias (.mk (.tuple [pair,ty]) ⟨217,267⟩)))] do
    let src : Check.St := { units := #[{ (default : Check.SrcUnit) with file := ⟨[item,via,useDecl]⟩ }],
                            model := default, record := true }
    let (_,defs) ← IO.ofExcept (BodyHistory.Index.beforeHeaders.run src |>.mapError (·.msg))
    let some expected := defs.monoTypes.lookup ("Cell",[.int])
      | throw <| IO.userError s!"{label} did not instantiate Cell<Int>"
    unless (defs.monoTypes.lookup ("$Result",[.int,.int])).isSome do
      throw <| IO.userError s!"{label} missed the earlier allocation"
    let c := BodyLimits.stateScope defs 0
    unless (BodyLimits.typed c sum).isSome && (BodyLimits.typed c child).isNone == skipped &&
        (c.wantAtRec 0 child).isNone do
      throw <| IO.userError s!"{label} generic declaration recorded the wrong child at {repr child}"
    let key := (0,sum.lo,sum.hi)
    let childKey := (0,child.lo,child.hi)
    let coldSlot := {defs with tyAt := (defs.tyAt.erase key).erase childKey}
    let (again,cached) ← IO.ofExcept ((Check.ty (ref "Cell" 320 [ref "Int" 325])).run coldSlot
      |>.mapError (·.msg))
    unless again == expected && (cached.tyAt.get? key).isNone && (cached.tyAt.get? childKey).isNone do
      throw <| IO.userError s!"{label} cache hit rechecked its declaration"
    let (_,fresh) ← IO.ofExcept ((Check.ty (ref "Via" 330 [ref "Bool" 334])).run cached
      |>.mapError (·.msg))
    unless (fresh.monoTypes.lookup ("Cell",[.bool])).isSome &&
        (fresh.tyAt.get? key).isSome && (fresh.tyAt.get? childKey).isNone == skipped do
      throw <| IO.userError s!"{label} fresh substitution did not revisit the range"

open _root_.Surface in
private def checkRegistrationSlots (ty : _root_.Surface.TypeExpr) (child sum : Span)
    (skipped : Bool) : IO Unit := do
  let named (n : String) (i : Nat) : _root_.Surface.TypeExpr :=
    .mk (.path ⟨[⟨n,i,i+n.length⟩],⟨i,i+n.length⟩⟩ []) ⟨i,i+n.length⟩
  let state := _root_.Surface.Item.struct ⟨⟨"Cell",162,166⟩,[],[],[],⟨155,169⟩⟩
  let formula : _root_.Surface.FnItem := ⟨false,.fn,⟨"fair",120,124⟩,none,[],
    named "Fairness" 128,.mk [] (.mk (.seq []) ⟨140,142⟩) ⟨139,143⟩,⟨116,143⟩,[]⟩
  for parameter in [true,false] do
    let first := _root_.Surface.Param.mk ⟨"other",210,215⟩ (named "Self" 217) ⟨210,221⟩
    let args := if parameter then [first,.mk ⟨"count",242,247⟩ ty ⟨242,264⟩] else [first]
    let result := if parameter then named "Self" 268 else
      _root_.Surface.TypeExpr.mk (.tuple [named "Self" 240,ty]) ⟨239,265⟩
    let step : _root_.Surface.FnItem := ⟨false,.action,⟨"step",198,202⟩,some ⟨.move,203,207⟩,
      args,result,.mk [] (.mk .selfValue ⟨276,280⟩) ⟨274,282⟩,⟨191,282⟩,[]⟩
    let methods := _root_.Surface.Item.impl ⟨[],[],none,[],⟨"Cell",179,183⟩,[],[step],⟨174,284⟩⟩
    let later := _root_.Surface.Item.fn {formula with
      name := ⟨"later",300,305⟩,
      ret := named "Int" 307,body := .mk [] (.mk (.int 1) ⟨313,314⟩) ⟨312,315⟩,span := ⟨296,315⟩}
    let src : Check.St := { units := #[{ (default : Check.SrcUnit) with
      file := ⟨[.fn formula,state,methods,later]⟩ }], model := default, record := true }
    let (_,before) ← IO.ofExcept (BodyHistory.Index.beforeHeaders.run src |>.mapError (·.msg))
    unless before.tyAt.isEmpty do throw <| IO.userError "expected a fresh registration slot"
    let (_,after) ← IO.ofExcept (Check.declareCallables.run before |>.mapError (·.msg))
    let some (.action (recv :: other :: rest) ret) := after.callables.get? "Cell::step"
      | throw <| IO.userError "missing registered action"
    let shape := if parameter then
        match rest with
        | [.range ..] => ret == recv
        | _ => false
      else match ret with
        | .tuple [stateTy,.range ..] => stateTy == recv && rest.isEmpty
        | _ => false
    unless shape && recv == other && after.callables.contains "later" && after.callables.contains "fair" do
      throw <| IO.userError "lost the ordered action signature or a neighbouring header"
    let c := BodyLimits.stateScope after 0
    unless (BodyLimits.typed c sum).isSome && (BodyLimits.typed c child).isNone == skipped &&
        (c.wantAtRec 0 child).isNone do
      throw <| IO.userError s!"unexpected action header recording at {repr child}"

open _root_.Surface in
private def checkConstantSlots (scenario : _root_.Surface.Item → Graph)
    (ty : _root_.Surface.TypeExpr) (child sum : Span) (skipped : Bool) : IO Unit := do
  let n := _root_.Surface.Item.const ⟨⟨"N",242,243⟩,ty,some (.mk (.int 7) ⟨267,268⟩),⟨236,269⟩⟩
  let ref := _root_.Surface.Expr.mk (.path ⟨[⟨"N",292,293⟩],⟨292,293⟩⟩) ⟨292,293⟩
  let band := _root_.Surface.TypeExpr.mk (.range ref (.mk (.int 10) ⟨296,298⟩) true) ⟨292,298⟩
  let k := _root_.Surface.Item.const ⟨⟨"K",289,290⟩,band,some (.mk (.int 8) ⟨301,302⟩),⟨283,303⟩⟩
  -- K forces N's type before its scheduled turn in the forward order.
  for (first,last,x,y) in [(k,n,"K","N"),(n,k,"N","K")] do
    let base := scenario last
    let graph := {base with files := base.files.map fun f =>
      if f.module.isNone then {f with ast := ⟨first :: f.ast.items⟩} else f}
    let st ← IO.ofExcept ((Check.checkModel graph "demo" true).mapError (·.msg))
    let (_,start) ← IO.ofExcept ((ConstantRows.headers.run
      (BodyEntry.recordingStart st)).mapError (·.msg))
    unless start.constOrder == [x,y] && start.constTys.isEmpty &&
        (start.tyAt.get? (0,sum.lo,sum.hi)).isNone do
      throw <| IO.userError s!"expected cold constant types in order {x}, {y}"
    let (_,mid) ← IO.ofExcept ((ConstantRows.checkType start x).run start |>.mapError (·.msg))
    let (_,done) ← IO.ofExcept ((ConstantRows.checkType mid y).run mid |>.mapError (·.msg))
    unless mid.constTys.contains "N" && mid.constTys.contains "K" == (x == "K") &&
        done.constTys.contains "K" && (done.tyAt.get? (0,267,268)).isNone &&
        (st.tyAt.get? (0,267,268)).isSome do
      throw <| IO.userError s!"unexpected lazy constant or assignment order at {x}"
    for phase in [mid,done,st] do
      let c := BodyLimits.stateScope phase 0
      unless (BodyLimits.typed c sum).isSome && (BodyLimits.typed c child).isNone == skipped &&
          (c.wantAtRec 0 child).isNone do
        throw <| IO.userError s!"unexpected constant type recording at {repr child}"

open _root_.Surface in
private def checkAssignmentSlots (scenario : _root_.Surface.Item → Graph)
    (ty : _root_.Surface.TypeExpr) (sum : _root_.Surface.Expr) (child : Span)
    (skipped : Bool) : IO Unit := do
  let named (n : String) (i : Nat) : _root_.Surface.TypeExpr :=
    .mk (.path ⟨[⟨n,i,i+n.length⟩],⟨i,i+n.length⟩⟩ []) ⟨i,i+n.length⟩
  let name : Ident := ⟨"K",230,231⟩
  let decl : ConstItem := ⟨name,named "Int" 233,none,⟨224,237⟩⟩
  let plain := scenario (.const decl)
  let tail := _root_.Surface.Expr.mk (.block (.mk [] sum ⟨248,261⟩)) ⟨248,261⟩
  let bind := _root_.Surface.Stmt.let_ (.mk (.path ⟨[⟨"v",246,247⟩],⟨246,247⟩⟩) ⟨246,247⟩)
    (some ty) (.mk (.int 7) ⟨267,268⟩) ⟨242,269⟩
  let localTy := _root_.Surface.Expr.mk (.block (.mk [bind] (.mk (.int 7) ⟨270,271⟩)
    ⟨240,272⟩)) ⟨240,272⟩
  -- A different constant records the same child span in the declaring
  -- file. The given must still read only the supplying file's slot.
  let marker := _root_.Surface.Item.const ⟨⟨"Mark",240,244⟩,named "Bool" 245,
    some (.mk (.bool true) child),⟨234,260⟩⟩
  for rhs in [tail,localTy] do
    let inlineGraph := scenario (.const {decl with value := some rhs, span := ⟨224,273⟩})
    let modelGraph := {plain with files := plain.files.map fun f =>
      {f with ast := ⟨f.ast.items.map fun
        | .model a => .model {a with entries := .const name rhs ⟨239,274⟩ :: a.entries}
        | i => i⟩}}
    let importedGraph (first : Bool) := {plain with files := plain.files.map fun f =>
      if f.module.isSome then
        let items := if first then [.const decl,marker] else [marker,.const decl]
        {f with ast := ⟨items ++ f.ast.items⟩}
      else {f with ast := ⟨f.ast.items.filterMap fun
        | .const _ => none
        | .use a => some (.use {a with givens := [.const name rhs ⟨239,274⟩]})
        | i => some i⟩}}
    for (graph,key,home,first) in [(inlineGraph,"K",0,true),(modelGraph,"K",0,true),
        (importedGraph true,"leaf::K",1,true),(importedGraph false,"leaf::K",1,false)] do
      let st ← IO.ofExcept (Check.checkModel graph "demo" true |>.mapError (·.msg))
      let .ok _ := BodyLimits.roots st | throw <| IO.userError s!"lost selection for {key}"
      let some row := st.consts.get? key | throw <| IO.userError s!"missing assignment for {key}"
      unless row.unit == home && row.valueUnit == 0 do
        throw <| IO.userError s!"wrong declaration or value unit for {key}"
      let (_,headers) ← IO.ofExcept (ConstantRows.headers.run (BodyEntry.recordingStart st)
        |>.mapError (·.msg))
      let types ← headers.constOrder.foldlM (fun a k =>
        Prod.snd <$> IO.ofExcept ((ConstantRows.checkType a k).run a |>.mapError (·.msg))) headers
      let expected := if home == 0 then [key] else
        if first then [key,"leaf::Mark"] else ["leaf::Mark",key]
      unless headers.constOrder == expected do
        throw <| IO.userError s!"unexpected assignment schedule {headers.constOrder}"
      let before ← if first then pure types else
        Prod.snd <$> IO.ofExcept ((ConstantRows.checkValue types "leaf::Mark").run types
          |>.mapError (·.msg))
      unless (BodyLimits.typed (BodyLimits.stateScope before 0) sum.sp).isNone &&
          (before.tyAt.get? (0,child.lo,child.hi)).isNone &&
          (before.tyAt.get? (1,child.lo,child.hi)).isSome == !first do
        throw <| IO.userError s!"unexpected recording before the assignment of {key}"
      let (_,done) ← IO.ofExcept ((ConstantRows.checkValue before key).run before |>.mapError (·.msg))
      for phase in [done,st] do
        let c := BodyLimits.stateScope phase 0
        unless (BodyLimits.typed c sum.sp).isSome && (BodyLimits.typed c child).isNone == skipped &&
            (c.wantAtRec 0 child).isNone do
          throw <| IO.userError s!"wrong assignment recording for {key} at {repr child}"
      if home == 1 then
        unless st.tyAt.get? (1,child.lo,child.hi) == some .bool do
          throw <| IO.userError "lost the distinct marker in the declaring file"

open _root_.Surface in
private def checkDefinitionSlots (scenario : _root_.Surface.Item → Graph) : IO Unit := do
  let x := _root_.Surface.Expr.mk (.int 1) ⟨250,251⟩
  let y := _root_.Surface.Expr.mk (.int 2) ⟨254,255⟩
  let z := _root_.Surface.Expr.mk (.int 3) ⟨258,259⟩
  -- Only the left spine is flattened. A right child still records its own type.
  for left in [true,false] do
    let child := if left then _root_.Surface.Expr.mk (.binary .add x y) ⟨250,255⟩
      else _root_.Surface.Expr.mk (.binary .add y z) ⟨254,259⟩
    let sum := _root_.Surface.Expr.mk
      (if left then .binary .add child z else .binary .add x child) ⟨250,259⟩
    let ty := _root_.Surface.TypeExpr.mk (.range sum (.mk (.int 9) ⟨263,264⟩) true) ⟨250,264⟩
    checkInstanceSlots ty child.sp sum.sp left
    checkRegistrationSlots ty child.sp sum.sp left
    checkConstantSlots scenario ty child.sp sum.sp left
    checkAssignmentSlots scenario ty sum child.sp left
    let field : _root_.Surface.FieldDecl := ⟨⟨"x",246,247⟩,ty,⟨246,264⟩⟩
    let name : _root_.Surface.Ident := ⟨"Cell",222,226⟩
    let decl (body : _root_.Surface.TypeDef) := _root_.Surface.Item.type ⟨name,[],body,⟨217,269⟩⟩
    let variant (payload : _root_.Surface.Payload) := decl (.variant [
      ⟨⟨"A",235,236⟩,.none,⟨235,236⟩⟩,⟨⟨"B",239,240⟩,payload,⟨239,268⟩⟩])
    for (label,item) in [("struct",_root_.Surface.Item.struct ⟨name,[],[field],[],⟨217,269⟩⟩),
        ("named",variant (.named [field])),("positional",variant (.positional [ty])),
        ("alias",decl (.alias ty))] do
      let st ← IO.ofExcept ((Check.checkModel (scenario item) "demo" true).mapError (·.msg))
      let .ok _ := BodyLimits.roots st | throw <| IO.userError s!"{label} lost root selection"
      let (_,defs) ← IO.ofExcept ((BodyHistory.Index.beforeHeaders.run
        (BodyEntry.recordingStart st)).mapError (·.msg))
      for phase in [defs,st] do
        let c := BodyLimits.stateScope phase 0
        for e in [x,y,z,sum] do
          unless (BodyLimits.typed c e.sp).isSome do
            throw <| IO.userError s!"{label} failed to record operand or root at {repr e.sp}"
        unless (BodyLimits.typed c child.sp).isNone == left &&
            (c.wantAtRec 0 child.sp).isNone do
          throw <| IO.userError s!"{label} recorded the wrong child at {repr child.sp}"
  IO.println "Checked skipped and visited arithmetic children across four declaration forms"
  IO.println "Checked skipped prefixes in fresh and cached generic declarations"
  IO.println "Checked skipped prefixes in action parameter and result types under Self"
  IO.println "Checked skipped prefixes in direct and lazy constant types before assignments"
  IO.println "Checked skipped prefixes in inline, model and imported constant assignments"

open _root_.Surface in
private def checkDeclarationNames (pathAt : String → Nat → _root_.Surface.Expr)
    (scenario : _root_.Surface.Item → Graph) : IO Unit := do
  let inferred := _root_.Surface.Expr.mk (.call (pathAt "Some" 250)
    [.mk none (.mk (.int 2) ⟨255,256⟩)]) ⟨250,257⟩
  let pair := _root_.Surface.Expr.mk (.tuple [inferred,.mk (.int 1) ⟨259,260⟩]) ⟨249,261⟩
  let lo := _root_.Surface.Expr.mk (.component pair 1 ⟨262,263⟩) ⟨249,263⟩
  let ty := _root_.Surface.TypeExpr.mk (.range lo (.mk (.int 5) ⟨266,267⟩) true) ⟨249,267⟩
  let fld : _root_.Surface.FieldDecl := ⟨⟨"x",246,247⟩,ty,⟨246,267⟩⟩
  let variant (payload : _root_.Surface.Payload) : _root_.Surface.TypeDef :=
    .variant [⟨⟨"A",235,236⟩,.none,⟨235,236⟩⟩,⟨⟨"B",239,240⟩,payload,⟨239,268⟩⟩]
  for defn in [.alias ty,variant (.positional [ty]),variant (.named [fld])] do
    let graph := scenario (.type ⟨⟨"Cell",222,226⟩,[],defn,⟨217,269⟩⟩)
    let st ← IO.ofExcept ((Check.checkModel graph "demo" true) |>.mapError (·.msg))
    let .ok _ := BodyLimits.roots st | throw <| IO.userError "declaration failed root selection"
    let key := (Check.boundId st (lo,0,false)).key
    let some (writer,0,false) := st.boundExprs.get? key | throw <| IO.userError "missing declaration bound"
    let site := (0,250,254)
    unless writer.sp == lo.sp && (st.resAt.get? site).isNone do
      throw <| IO.userError "expected original writer with inferred Some"
    let scan (state : Check.St) := BodyLimits.boundVisit (endpoint (BodyLimits.stateScope state 1) key 0) 100 writer
    let .ok () := scan st | throw <| IO.userError s!"declaration bound failed: {repr (scan st)}"
    let stale := {st with resAt := st.resAt.insert site (.ctor (.option .int) 2)}
    let .error ⟨.missingRecord,0,"",⟨250,257⟩,"constructor"⟩ := scan stale
      | throw <| IO.userError s!"missed dangling constructor at inferred Some: {repr (scan stale)}"
  IO.println "Checked nested alias and variant bounds and detected an injected dangling constructor"

open _root_.Surface in
private def checkRecordNames (pathAt : String → Nat → _root_.Surface.Expr)
    (named : String → Nat → _root_.Surface.TypeExpr)
    (scenario : _root_.Surface.Item → Graph) : IO Unit := do
  let call (name : String) (i : Nat) : _root_.Surface.Expr :=
    .mk (.call (pathAt name i) [.mk none (.mk (.int 2) ⟨i+7,i+8⟩)]) ⟨i,i+9⟩
  let project (i : Nat) : _root_.Surface.Expr :=
    let pair := _root_.Surface.Expr.mk (.tuple [call "Some" i,call "shift" (i+12)]) ⟨i-1,i+22⟩
    .mk (.component pair 1 ⟨i+23,i+24⟩) ⟨i-1,i+24⟩
  checkBinderNames pathAt named project scenario
  checkWriterNames named project scenario
  checkDefinitionSlots scenario
  checkDeclarationNames pathAt scenario
  let getter : _root_.Surface.FnItem := ⟨false,.fn,⟨"extra",148,153⟩,
    some ⟨.move,154,158⟩,[],named "Int" 159,.mk [] (project 165) ⟨163,190⟩,⟨147,190⟩,[]⟩
  let cell := _root_.Surface.Item.struct ⟨⟨"Cell",116,120⟩,[],
    [⟨⟨"x",123,124⟩,named "Int" 126,⟨123,129⟩⟩,
     ⟨⟨"y",131,132⟩,named "Int" 134,⟨131,137⟩⟩,
     ⟨⟨"z",139,140⟩,named "Int" 142,⟨139,145⟩⟩],[getter],⟨112,191⟩⟩
  let graphWithCell (decl : _root_.Surface.Item) : Graph :=
    let graph := scenario decl
    {graph with files := graph.files.map fun file =>
      if file.module.isNone then {file with ast := ⟨cell :: file.ast.items⟩} else file}
  -- Both explicit x and the spread's z contain an inferred Some.
  let base := _root_.Surface.Expr.mk (.struct ⟨[⟨"Cell",300,304⟩],⟨300,304⟩⟩ []
    [(⟨"x",306,307⟩,some (call "shift" 309)),(⟨"y",320,321⟩,none),
     (⟨"z",323,324⟩,some (project 328))] none) ⟨300,354⟩
  let row := _root_.Surface.Expr.mk (.struct ⟨[⟨"Cell",252,256⟩],⟨252,256⟩⟩ []
    [(⟨"x",258,259⟩,some (project 262)),(⟨"y",289,290⟩,none)] (some base)) ⟨252,356⟩
  let bind := _root_.Surface.Stmt.let_ (.mk (.path ⟨[⟨"y",240,241⟩],⟨240,241⟩⟩) ⟨240,241⟩)
    none (.mk (.int 2) ⟨243,244⟩) ⟨236,245⟩
  let read := _root_.Surface.Expr.mk (.field row ⟨"z",357,358⟩) ⟨252,358⟩
  let lo := _root_.Surface.Expr.mk (.block (.mk [bind] read ⟨235,360⟩)) ⟨235,360⟩
  let final ← checkNestedNames graphWithCell lo [274,309,340] [262,328]
  for i in [289,320] do
    let some (.local_ "y") := final.resAt.get? (0,i,i+1)
      | throw <| IO.userError s!"lost local shorthand at {i}"
  IO.println "Checked unwritten record field and spread names across shorthand writes"

  -- Read the spread's field as an element of the method receiver.
  let length (recv : _root_.Surface.Expr) (i : Nat) : _root_.Surface.Expr :=
    .mk (.method recv ⟨"len",i,i+3⟩ []) ⟨recv.sp.lo,i+5⟩
  let nested := length (.mk (.seq [read]) ⟨251,359⟩) 360
  let bound := _root_.Surface.Expr.mk (.block (.mk [bind] nested ⟨235,367⟩)) ⟨235,367⟩
  let checked ← checkNestedNames graphWithCell bound [274,309,340] [262,328]
  for site in [(0,357,358),(0,360,363)] do
    unless (checked.resAt.get? site).isNone do
      throw <| IO.userError "ordinary field or builtin length unexpectedly resolved to a callable"
  -- The same child spans occur in separate graphs. Both ordinary
  -- method dispatch and the range length shortcut must visit them.
  let seq := _root_.Surface.Expr.mk (.seq [project 244]) ⟨242,269⟩
  let push := _root_.Surface.Expr.mk (.method seq ⟨"push",270,274⟩
    [.mk none (project 288)]) ⟨242,313⟩
  let range := _root_.Surface.Expr.mk (.range (project 244) (project 288) true) ⟨242,313⟩
  for recv in [push,range] do
    let _ ← checkNestedNames scenario (length recv 314) [256,300] [244,288]
  -- A malformed resolution in the body belongs to Cell::extra,
  -- even when the same declaration was reached by field syntax.
  for method in [false,true] do
    let name : Ident := ⟨"extra",357,362⟩
    let value := if method then _root_.Surface.Expr.mk (.method row name []) ⟨252,364⟩
      else _root_.Surface.Expr.mk (.field row name) ⟨252,362⟩
    let lo := _root_.Surface.Expr.mk (.block (.mk [bind] value ⟨235,365⟩)) ⟨235,365⟩
    let st ← checkNestedNames graphWithCell lo [274,309,340,177] [262,328]
    let some (.fn "Cell::extra") := st.resAt.get? (0,357,362)
      | throw <| IO.userError "lost member resolution"
    let some (.range key _) := st.constTys.get? "N" | throw <| IO.userError "missing member bound"
    let some (e,0,false) := st.boundExprs.get? key | throw <| IO.userError "missing member writer"
    let stale := {st with resAt := st.resAt.insert (0,165,169) (.fn "absent")}
    let scan := BodyLimits.boundVisit (endpoint (BodyLimits.stateScope stale 0) key 0) 100 e
    let .error ⟨.missingRecord,0,"Cell::extra",⟨165,169⟩,"absent"⟩ := scan
      | throw <| IO.userError s!"member body lost its recording owner: {repr scan}"
  IO.println "Checked endpoint names in field and method receivers, arguments and range bounds"

  let makeCell (i : Nat) (z : _root_.Surface.Expr) : _root_.Surface.Expr :=
    .mk (.struct ⟨[⟨"Cell",i,i+4⟩],⟨i,i+4⟩⟩ []
      [(⟨"x",i+5,i+6⟩,some (.mk (.int 1) ⟨i+7,i+8⟩)),
       (⟨"y",i+9,i+10⟩,some (.mk (.int 2) ⟨i+11,i+12⟩)),
       (⟨"z",i+13,i+14⟩,some z)] none) ⟨i,z.sp.hi+1⟩
  let move : _root_.Surface.FnItem := ⟨false,.action,⟨"move",407,411⟩,none,
    [.mk ⟨"n",412,413⟩ (named "Int" 415) ⟨412,418⟩],named "Cell" 421,
    .mk [] (makeCell 427 (pathAt "n" 443)) ⟨426,446⟩,⟨400,446⟩,[]⟩
  let withAction (decl : _root_.Surface.Item) : Graph :=
    let graph := graphWithCell decl
    {graph with files := graph.files.map fun file =>
      if file.module.isNone then {file with ast := ⟨.fn move :: file.ast.items⟩} else file}
  let nestedArg := _root_.Surface.Expr.mk (.call (pathAt "shift" 257)
    [.mk none (project 265)]) ⟨257,290⟩
  let moveCall := _root_.Surface.Expr.mk (.call (pathAt "move" 251) [.mk none nestedArg]) ⟨251,291⟩
  for name in ["enabled","steps_to"] do
    let steps := name == "steps_to"
    let more := if steps then [_root_.Surface.Arg.mk none (makeCell 294 (project 311))] else []
    let test := _root_.Surface.Expr.mk (.call (pathAt name 240) (.mk none moveCall :: more)) ⟨240,337⟩
    let yes := _root_.Surface.Block.mk [] (.mk (.int 1) ⟨340,341⟩) ⟨339,343⟩
    let bound := _root_.Surface.Expr.mk (.if_ test yes (some (.mk (.int 2) ⟨348,349⟩))) ⟨235,349⟩
    let st ← checkNestedNames withAction bound (if steps then [257,277,323] else [257,277])
      (if steps then [265,311] else [265])
    let some (.fn "move") := st.resAt.get? (0,251,255)
      | throw <| IO.userError s!"{name} lost the action resolution after checking its arguments"
  IO.println "Checked nested endpoint call arguments and both action probes across target writes"

open _root_.Surface in
private def checkGenericHomes (intrinsic : Nat → _root_.Surface.TypeExpr)
    (int : _root_.Surface.TypeExpr) : IO Unit := do
  let leaf : Ident := ⟨"leaf",4,8⟩
  let imp : UseItem := ⟨⟨[],leaf,leaf.span⟩,none,.path,[],⟨0,9⟩⟩
  let rows (offset : Nat) : List _root_.Surface.Item :=
    let param : _root_.Surface.TypeExpr := .mk (.path ⟨[⟨"T",84,85⟩],⟨84,85⟩⟩ []) ⟨84,85⟩
    let field : _root_.Surface.TypeExpr := .mk (.path ⟨[⟨"Wrap",79,83⟩],⟨79,83⟩⟩ [param]) ⟨79,86⟩
    [.type ⟨⟨"Wrap",14,18⟩,[⟨"T",19,20⟩],.alias (intrinsic offset),⟨10,60⟩⟩,
     .struct ⟨⟨"Box",68,71⟩,[⟨"T",72,73⟩],[⟨⟨"v",76,77⟩,field,⟨76,86⟩⟩],[],⟨61,88⟩⟩]
  let entry := _root_.Surface.Item.use imp :: rows 24 ++
    [.model ⟨⟨"demo",120,124⟩,none,[],⟨114,128⟩⟩]
  let graph : Graph := ⟨"main.spock","",["demo"],[],[⟨"main.spock",none,⟨entry⟩⟩,
    ⟨"leaf.spock",some "leaf",⟨rows 42⟩⟩]⟩
  let src ← IO.ofExcept ((BodyHistory.resolve graph "demo").mapError (·.msg))
  let (_,st) ← IO.ofExcept (BodyHistory.declarations.run src |>.mapError (·.msg))
  for (pre,home,offset) in [("",0,24),("leaf::",1,42)] do
    let some (_,a) := st.genericTypes.get? (pre ++ "Wrap")
      | throw <| IO.userError "missing generic alias declaration"
    let some (_,b) := st.genericStructs.get? (pre ++ "Box")
      | throw <| IO.userError "missing generic struct declaration"
    let useTy := Check.instGenericAt checkDepth (pre ++ "Box") [int] ⟨90,104⟩
    let (.def_ id,out) ← IO.ofExcept (useTy.run st |>.mapError (·.msg))
      | throw <| IO.userError "generic struct did not allocate"
    let some ⟨_,.struct [⟨"v",.range k _⟩]⟩ := out.types[id]?
      | throw <| IO.userError "generic field did not follow its alias"
    let some (.mk (.method _ m _) _,u,false) := out.boundExprs.get? k
      | throw <| IO.userError "missing endpoint under generic alias"
    unless a == home && b == home && u == home && m.span == Span.mk (offset+7) (offset+10) do
      throw <| IO.userError s!"wrong declaration for {pre}Box<Int>"
  IO.println "Checked same-named generic structs and aliases in two declaring files"

open _root_.Surface in
private def checkCachedWriter (inst : Check.St) (useTy : _root_.Surface.TypeExpr)
    (expected : Check.Ty) (key : String) : IO Unit := do
  -- Drop only the bound. A second instantiation must use the cached
  -- type, without revisiting even the first field that wrote the key.
  let erased := {inst with boundExprs := inst.boundExprs.erase key}
  let (again,out) ← IO.ofExcept ((Check.ty useTy).run erased |>.mapError (·.msg))
  unless again == expected && (out.boundExprs.get? key).isNone do
    throw <| IO.userError "cached generic type revisited the declaration"

open _root_.Surface in
private def checkGenericRows (seed : Check.St) (intrinsic : Nat → _root_.Surface.TypeExpr)
    (useTy : _root_.Surface.TypeExpr) (wrap : _root_.Surface.TypeItem) : IO Unit := do
  let param : _root_.Surface.TypeExpr := .mk (.path ⟨[⟨"T",242,243⟩],⟨242,243⟩⟩ []) ⟨242,243⟩
  let fields : List _root_.Surface.FieldDecl :=
    [⟨⟨"v",239,240⟩,param,⟨239,243⟩⟩,⟨⟨"x",247,248⟩,intrinsic 250,⟨247,266⟩⟩]
  let record := _root_.Surface.Item.struct ⟨wrap.name,wrap.typeParams,fields,[],⟨185,270⟩⟩
  let variant (p : _root_.Surface.Payload) := _root_.Surface.Item.type
    {wrap with def_ := .variant [⟨⟨"Empty",205,210⟩,.none,⟨205,210⟩⟩,
      ⟨⟨"Full",220,224⟩,p,⟨220,268⟩⟩], span := ⟨185,270⟩}
  for (item,label) in [(record,"x"),(variant (.named fields),"x"),
      (variant (.positional [param,intrinsic 250]),"1")] do
    let src := {seed with units := #[{ (default : Check.SrcUnit) with file := ⟨[item]⟩ }]}
    let (_,decl) ← IO.ofExcept (Check.declareTypes.run src |>.mapError (·.msg))
    let (.def_ id,inst) ← IO.ofExcept ((Check.ty useTy).run decl |>.mapError (·.msg))
      | throw <| IO.userError "expected a nominal instance"
    let some row := inst.types[id]? | throw <| IO.userError "missing generic row"
    let fs ← match row.kind with
      | .struct fs => pure fs
      | .variant [⟨"Empty",[]⟩,⟨"Full",fs⟩] => pure fs
      | _ => throw <| IO.userError "unexpected generic row"
    let [⟨_,.int⟩,⟨field,.range key _⟩] := fs
      | throw <| IO.userError "missing substituted parameter or generic range"
    let some (.mk (.method _ m _) _,0,false) := inst.boundExprs.get? key
      | throw <| IO.userError "generic row lost the endpoint"
    unless field == label && m.span == Span.mk 257 260 && (decl.boundExprs.get? key).isNone do
      throw <| IO.userError "wrong generic endpoint source"
    checkCachedWriter inst useTy (.def_ id) key
  IO.println "Checked generic field and payload endpoint writes and cached instance reuse"

open _root_.Surface in
private def checkRecursiveWriters (seed : Check.St) (inner : _root_.Surface.TypeExpr)
    (wrap : _root_.Surface.TypeItem) (int : _root_.Surface.TypeExpr) : IO Unit := do
  let ref (n : String) (i : Nat) (args : List _root_.Surface.TypeExpr := []) :
      _root_.Surface.TypeExpr :=
    .mk (.path ⟨[⟨n,i,i+n.length⟩],⟨i,i+n.length⟩⟩ args) ⟨i,i+n.length⟩
  let rows : List _root_.Surface.Item :=
    [.type ⟨⟨"Band",280,284⟩,[],.alias inner,⟨275,318⟩⟩,
     .type {wrap with def_ := .alias (ref "Band" 204), span := ⟨185,209⟩},
     .type ⟨⟨"Via",222,225⟩,[],.alias (ref "Wrap" 228 [int]),⟨217,240⟩⟩]
  let src := {seed with units := #[{ (default : Check.SrcUnit) with file := ⟨rows⟩ }]}
  let (_,decl) ← IO.ofExcept (Check.declareTypes.run src |>.mapError (·.msg))
  let localRange := _root_.Surface.Stmt.let_ (.mk .wild ⟨341,342⟩) (some (ref "Via" 344))
    (.mk (.int 2) ⟨348,349⟩) ⟨337,350⟩
  let block := _root_.Surface.Expr.mk (.block (.mk [localRange] (.mk (.int 6) ⟨351,352⟩)
    ⟨335,353⟩)) ⟨335,353⟩
  for lower in [true,false] do
    let outer : _root_.Surface.TypeExpr := if lower then
        .mk (.range block (.mk (.int 9) ⟨356,357⟩) true) ⟨335,357⟩
      else .mk (.range (.mk (.int 0) ⟨331,332⟩) block true) ⟨331,353⟩
    let (.range lo hi,out) ← IO.ofExcept ((Check.ty outer).run decl |>.mapError (·.msg))
      | throw <| IO.userError "missing outer range"
    let some (.range k _) := out.aliasTys.get? "Via"
      | throw <| IO.userError "nested generic alias was not checked"
    let some (.mk (.method _ m _) _,0,false) := out.boundExprs.get? k
      | throw <| IO.userError "missing nested alias endpoint"
    let some (.mk (.block _) ⟨335,353⟩,0,false) := out.boundExprs.get? (if lower then lo else hi)
      | throw <| IO.userError "outer endpoint lost its block"
    unless m.span == Span.mk 307 310 && (decl.boundExprs.get? k).isNone do
      throw <| IO.userError "nested writer was not the range in Band"
  IO.println "Checked a nested alias and generic range write inside either outer endpoint"

open _root_.Surface in
private def checkNestedWriters (seed : Check.St) (intrinsic : Nat → _root_.Surface.TypeExpr)
    (app : String → List _root_.Surface.TypeExpr → _root_.Surface.TypeExpr)
    (wrap : _root_.Surface.TypeItem) (int : _root_.Surface.TypeExpr) : IO Unit := do
  -- Result allocates after checking the pair. The second argument
  -- reuses the lower key, including when the first is nested in Option.
  for reverseOrder in [false,true] do
    let first := if reverseOrder then 160 else 120
    let other := if reverseOrder then 120 else 160
    let pair := app "Result" [app "Option" [intrinsic first],intrinsic other]
    let (ty,out) ← IO.ofExcept ((Check.ty pair).run seed |>.mapError (·.msg))
    let .def_ id := ty | throw <| IO.userError "missing Result allocation"
    let some ("$Result",[.option (.range k _),.range j _]) := out.monoOrigin.get? id
      | throw <| IO.userError "missing Result argument types"
    let some (.mk (.method _ m _) _,0,false) := out.boundExprs.get? k
      | throw <| IO.userError "missing nested lower endpoint"
    unless k == j && m.span == Span.mk (first+7) (first+10) do
      throw <| IO.userError "later Result argument displaced the first endpoint"
  let fixed := {wrap with def_ := .alias (intrinsic 260)}
  let src := {seed with units := #[{ (default : Check.SrcUnit) with file := ⟨[.type fixed]⟩ }]}
  let (_,decl) ← IO.ofExcept (Check.declareTypes.run src |>.mapError (·.msg))
  let (.range key hi,inst) ← IO.ofExcept ((Check.ty (app "Wrap" [int])).run decl |>.mapError (·.msg))
    | throw <| IO.userError "generic alias failed to resolve the declared range"
  let some (.mk (.method _ m _) _,0,false) := inst.boundExprs.get? key
    | throw <| IO.userError "missing endpoint written after the argument"
  unless m.span == Span.mk 267 270 && (decl.boundExprs.get? key).isNone do
    throw <| IO.userError "expected a fresh endpoint in the generic target"
  checkCachedWriter inst (app "Wrap" [int]) (.range key hi) key
  checkRecursiveWriters seed (intrinsic 300) wrap int
  checkGenericHomes intrinsic int
  checkGenericRows seed intrinsic (app "Wrap" [int]) wrap
  IO.println "Checked first nested Result argument in both orders and a later generic target write"

open _root_.Surface in
private def checkAliasTargets (bounds : _root_.Surface.TypeExpr) : IO Unit := do
  let leaf : Ident := ⟨"leaf",4,8⟩
  let band : Ident := ⟨"Band",284,288⟩
  let other : Ident := ⟨"Other",20,25⟩
  let ref : Ident := ⟨"Band",360,364⟩
  let graph (direct missing : Bool) : Graph :=
    let args : List _root_.Surface.Given := [.type other (.mk (.path ⟨[⟨"Bool",31,35⟩],⟨31,35⟩⟩ []) ⟨31,35⟩)
      ⟨20,36⟩] ++ if direct || missing then [] else [.type ⟨"Band",40,44⟩ bounds ⟨40,317⟩]
    let imp : UseItem := ⟨⟨[],leaf,leaf.span⟩,none,.path,args,⟨0,320⟩⟩
    let entry : List _root_.Surface.Item := [.use imp,.model ⟨⟨"demo",330,334⟩,none,[],⟨324,338⟩⟩]
    let imported : List _root_.Surface.Item := [.type ⟨other,[],.atoms,⟨19,26⟩⟩,
      .type ⟨band,[],if direct then .alias bounds else .atoms,⟨279,317⟩⟩,
      .type ⟨⟨"Relay",352,357⟩,[],.alias (.mk (.path ⟨[ref],ref.span⟩ []) ref.span),⟨347,365⟩⟩]
    ⟨"main.spock","",["demo"],[],[⟨"main.spock",none,⟨entry⟩⟩,⟨"leaf.spock",some "leaf",⟨imported⟩⟩]⟩
  for direct in [true,false] do
    let src ← IO.ofExcept ((BodyHistory.resolve (graph direct false) "demo").mapError (·.msg))
    let (_,st) ← IO.ofExcept (BodyHistory.declarations.run src |>.mapError (·.msg))
    let some (.alias _ home) := st.names.get? "leaf::Band"
      | throw <| IO.userError "missing qualified alias"
    let some (.range key _) := st.aliasTys.get? "leaf::Relay"
      | throw <| IO.userError "did not follow the imported alias to the range"
    let some (.mk (.method _ m _) _,unit,false) := st.boundExprs.get? key
      | throw <| IO.userError "lost the terminal alias endpoint"
    unless home == (if direct then 1 else 0) && unit == home && m.span == Span.mk 307 310 do
      throw <| IO.userError "alias endpoint assigned to the wrong file"
  let src ← IO.ofExcept ((BodyHistory.resolve (graph false true) "demo").mapError (·.msg))
  let .error d := Check.declareTypes.run src
    | throw <| IO.userError "unrelated given supplied a missing alias"
  unless d.file == some "main.spock" && d.span == Span.mk 0 320 && d.msg.contains "type Band" do
    throw <| IO.userError s!"wrong missing-given diagnostic: {d.msg}"
  IO.println "Checked alias endpoint units for direct and supplied types and rejected an unrelated given"

open _root_.Surface in
private def checkNamedBounds (lo : _root_.Surface.FnItem)
    (pathAt : String → Nat → _root_.Surface.Expr) (named : String → Nat → _root_.Surface.TypeExpr)
    (empty : Check.St) (scenario : _root_.Surface.Item → _root_.Surface.FnItem → Graph) :
    IO Unit := do
  let applyOne (name : String) : _root_.Surface.Expr :=
    .mk (.call (pathAt name 230) [.mk none (.mk (.int 2) ⟨254,255⟩)]) ⟨230,256⟩
  let shift := {lo with
    name := ⟨"shift",4,9⟩, params := [.mk ⟨"n",10,11⟩ (named "Int" 12) ⟨10,15⟩], ret := named "Int" 16,
    body := .mk [] (pathAt "n" 20) ⟨19,22⟩, span := ⟨1,22⟩}
  let interval := _root_.Surface.TypeExpr.mk (.range (applyOne "shift") (.mk (.int 4) ⟨259,260⟩)
    true) ⟨230,260⟩
  let declaration := _root_.Surface.Item.const ⟨⟨"N",224,225⟩,interval,
    some (.mk (.int 3) ⟨263,264⟩),⟨222,265⟩⟩
  checkOperandNames pathAt (fun decl => scenario decl shift)
  checkBranchNames pathAt (fun decl => scenario decl shift)
  checkMatchNames pathAt (fun decl => scenario decl shift)
  checkRecordNames pathAt named (fun decl => scenario decl shift)
  let graph := scenario declaration shift
  let final ← IO.ofExcept ((Check.checkModel graph "demo" true) |>.mapError (·.msg))
  let .ok _ := BodyLimits.roots final
    | throw <| IO.userError "named endpoint lost root selection"
  let some (.range lower _) := final.constTys.get? "N"
    | throw <| IO.userError "missing named lower bound"
  let some (call,0,false) := final.boundExprs.get? lower
    | throw <| IO.userError "lost the original named call"
  let scan (st : Check.St) := BodyLimits.boundVisit (endpoint (BodyLimits.stateScope st 0) lower 0) 100 call
  let .ok () := scan final | throw <| IO.userError s!"named call failed: {repr (scan final)}"
  let body := {final with monoClash := final.monoClash.insert ("shift",0,20,21)}
  let .error ⟨.limit .siteConflict,0,"shift",⟨20,21⟩,_⟩ := scan body
    | throw <| IO.userError s!"missed the callee occurrence: {repr (scan body)}"
  let both := {body with monoClash := body.monoClash.insert (final.boundOwner lower,0,254,255)}
  let .error ⟨.limit .siteConflict,0,"",⟨254,255⟩,_⟩ := scan both
    | throw <| IO.userError s!"did not scan the argument first: {repr (scan both)}"
  for (name,expected) in [("Some","Option<Int>"),("Option::Some","Option<Int>"),
      ("Rational::from_int","Rational")] do
    let call := applyOne name
    let source := {empty with staticOnly := true}
    let .error error := (Check.boundConstAt checkDepth call false).run source
      | throw <| IO.userError s!"accepted {name} as an Int bound"
    unless error.span == call.sp && error.msg == s!"expected `Int`, found `{expected}`" do
      throw <| IO.userError s!"{name} did not reach the Int expectation: {error.msg}"
  IO.println "Checked named endpoint arguments before callee bodies and excluded implicit results at Int"

open _root_.Surface in
private def checkRefinementWriters (scenario : List _root_.Surface.ModelEntry → Graph) : IO Unit := do
  let leaf (x : String) (i : Nat) : _root_.Surface.Path :=
    ⟨[⟨"leaf",i,i+4⟩,⟨x,i+6,i+6+x.length⟩],⟨i,i+6+x.length⟩⟩
  let localAt (x : String) (i : Nat) : _root_.Surface.Path :=
    ⟨[⟨x,i,i+x.length⟩],⟨i,i+x.length⟩⟩
  let state (i : Nat) := _root_.Surface.TypeExpr.mk (.path (localAt "State" i) []) ⟨i,i+5⟩
  let idMap : _root_.Surface.FnItem := ⟨false,.fn,⟨"copy",286,290⟩,none,
    [.mk ⟨"x",291,292⟩ (state 294) ⟨291,299⟩],state 304,
    .mk [] (.mk (.path (localAt "x" 312)) ⟨312,313⟩) ⟨310,315⟩,⟨283,315⟩,[]⟩
  let setting (key target : String) (i j : Nat) : _root_.Surface.ModelEntry :=
    let p := localAt target j
    .set ⟨key,i,i+key.length⟩ (.mk (.path p) p.span) ⟨i,p.span.hi+1⟩
  let high : _root_.Surface.SpecItem := ⟨⟨"T",321,322⟩,
    [setting "init" "boot" 325 332,setting "next" "go" 338 345,setting "fairness" "wf" 349 360],
    ⟨316,365⟩⟩
  let first : _root_.Surface.Refinement := ⟨leaf "S" 90,leaf "copy" 102,⟨90,112⟩⟩
  let last (target : String) : _root_.Surface.Refinement := ⟨leaf target 114,leaf "copy" 126,⟨114,136⟩⟩
  let exampleGraph (rs : List _root_.Surface.Refinement) : IO Graph := do
    let graph := scenario [.refines rs ⟨85,137⟩]
    let [root,unit] := graph.files | throw <| IO.userError "missing refinement file"
    let more := unit.ast.items ++ [.fn idMap,.spec high]
    return {graph with files := [root,{unit with ast := ⟨more⟩}]}
  for second in [false,true] do
    let graph ← exampleGraph (if second then [first,last "T"] else [first])
    let (_,final) ← IO.ofExcept (Check.checkModelInfo graph "demo" true false |>.mapError (·.msg))
    let .ok _ := BodyLimits.roots final | throw <| IO.userError "refinement lost root selection"
    unless final.refined.size == (if second then 2 else 1) &&
        final.refined.all (fun r => r.unit == 1 && r.map == "leaf::copy" &&
          r.init == "leaf::boot" && r.next == "leaf::go") do
      throw <| IO.userError "refinement lost its spec unit or map"
    if second then
      let some (.range _ hi) := final.patTy.get? (1,244,245)
        | throw <| IO.userError "second refinement missed the fairness binder"
      let some (writer,1,false) := final.boundExprs.get? hi
        | throw <| IO.userError "second refinement missed its imported bound"
      unless writer.sp == ⟨253,259⟩ do throw <| IO.userError "wrong refinement writer"
    else
      unless (final.patTy.get? (1,244,245)).isNone do
        throw <| IO.userError "first refinement visited the second spec's fairness"
  let broken ← exampleGraph [first,last "Z"]
  let .error err := Check.checkModel broken "demo" true
    | throw <| IO.userError "second refinement reused the first spec"
  unless err.span == ⟨114,121⟩ && err.msg == "there's no spec leaf::Z" do
    throw <| IO.userError s!"failed before the second spec lookup: {err.msg}"
  IO.println "Checked the endpoint from the second imported refinement and rejected a missing spec"

open _root_.Surface in
private def checkFairnessWriters
    (scenario : List _root_.Surface.ModelEntry → Bool → Graph) : IO Unit := do
  let wfPath := _root_.Surface.Expr.mk
    (.path ⟨[⟨"leaf",99,103⟩,⟨"wf",105,107⟩],⟨99,107⟩⟩) ⟨99,107⟩
  let wfList := _root_.Surface.ModelEntry.set ⟨"properties",86,96⟩
    (.mk (.seq [wfPath]) ⟨98,108⟩) ⟨86,109⟩
  for (fromSpec,fromProperty) in [(false,false),(true,false),(false,true)] do
    let graph := scenario (if fromProperty then [wfList] else []) fromSpec
    let (info,final) ← IO.ofExcept (Check.checkModelInfo graph "demo" true false |>.mapError (·.msg))
    unless info.properties == (if fromProperty then ["leaf::wf"] else []) do
      throw <| IO.userError "model property and spec fairness settings were conflated"
    let .ok _ := BodyLimits.roots final | throw <| IO.userError "fairness endpoint lost selection"
    let some (.formula _ true 1) := final.callables.get? "leaf::wf"
      | throw <| IO.userError "fairness function was not registered in the imported unit"
    if fromSpec || fromProperty then
      let some (.range _ hi) := final.patTy.get? (1,244,245)
        | throw <| IO.userError "lowering skipped the imported fairness binder"
      let some (writer,1,false) := final.boundExprs.get? hi
        | throw <| IO.userError "fairness endpoint lost its declaring unit"
      unless writer.sp == ⟨253,259⟩ do throw <| IO.userError "unexpected fairness endpoint writer"
    else
      unless (final.patTy.get? (1,244,245)).isNone && (final.boundExprs.get? "17").isNone do
        throw <| IO.userError "unreferenced fairness body ran at declaration time"
  IO.println "Checked the imported fairness binder writes its endpoint only when lowering visits the body"

open _root_.Surface in
#eval show IO Unit from do
  let int : _root_.Surface.TypeExpr := .mk (.path ⟨[⟨"Int",10,13⟩],⟨10,13⟩⟩ []) ⟨10,13⟩
  let lo : _root_.Surface.FnItem := ⟨false,.fn,⟨"lo",4,6⟩,none,[],int,
    .mk [] (.mk (.int 1) ⟨16,17⟩) ⟨14,19⟩,⟨1,19⟩,[]⟩
  let ref := _root_.Surface.Expr.mk (.path ⟨[⟨"lo",32,34⟩],⟨32,34⟩⟩) ⟨32,34⟩
  let bounds : _root_.Surface.TypeExpr := .mk (.range (.mk (.call ref []) ⟨32,36⟩)
    (.mk (.int 4) ⟨39,40⟩) true) ⟨32,40⟩
  let row : _root_.Surface.FnItem := ⟨false,.fn,⟨"row",23,26⟩,none,[],bounds,
    .mk [] (.mk (.int 2) ⟨43,44⟩) ⟨41,46⟩,⟨20,46⟩,[]⟩
  let headers (items : List _root_.Surface.Item) : Check.St :=
    { units := #[{ (default : Check.SrcUnit) with file := ⟨items⟩ }], model := default, record := true }
  let (_,last) ← IO.ofExcept ((Check.declareCallables.run (headers [.fn lo,.fn row])).mapError (·.msg))
  let some (.fn "lo") := last.resAt.get? (0,32,34)
    | throw <| IO.userError "range did not resolve the earlier header"
  let some (.fn [] .int) := last.callables.get? "lo"
    | throw <| IO.userError "later header changed the endpoint signature"
  let some (.fn [] (.range k "4")) := last.callables.get? "row"
    | throw <| IO.userError "missing dependent range signature"
  let some (.mk (.call ..) ⟨32,36⟩,0,false) := last.boundExprs.get? k
    | throw <| IO.userError "lost the range call occurrence"
  let .error err := Check.declareCallables.run (headers [.fn row,.fn lo])
    | throw <| IO.userError "range resolved an undeclared header"
  unless err.span.lo == 32 && err.span.hi == 34 && err.msg == "there's no function lo" do
    throw <| IO.userError s!"expected an unresolved lower bound, got {err.msg}"
  let again := _root_.Surface.Expr.mk (.path ⟨[⟨"lo",62,64⟩],⟨62,64⟩⟩) ⟨62,64⟩
  let second : _root_.Surface.TypeExpr := .mk (.range (.mk (.call again []) ⟨62,66⟩)
    (.mk (.int 5) ⟨69,70⟩) true) ⟨62,70⟩
  let late := {last with
    inMono := true, within := some "G<Bool>::make",
    tySubst := [("T",.bool)], selfTy? := some .bool}
  let (.range reused "5",final) ← IO.ofExcept ((Check.tyAt checkDepth second).run late |>.mapError (·.msg))
    | throw <| IO.userError "specialization lost the second interval"
  unless reused == k do throw <| IO.userError "identical calls should share the bound key"
  let some (.fn "lo") := final.monoRes.get? ("G<Bool>::make",0,62,64)
    | throw <| IO.userError "second endpoint did not record a specialized resolution"
  let some (.mk (.call ..) ⟨32,36⟩,0,false) := final.boundExprs.get? reused
    | throw <| IO.userError "later call replaced the first writer"
  let some ⟨_,"",[],none⟩ := final.boundNames.get? reused
    | throw <| IO.userError "later call replaced the first recording scope"
  let some (.fn "lo") := final.resAt.get? (0,32,34)
    | throw <| IO.userError "later call lost the first resolution"
  let some (.fn [] .int) := final.callables.get? "lo"
    | throw <| IO.userError "later call lost the first signature"
  let (_,base) ← IO.ofExcept ((Check.declareCallables.run (headers [.fn lo])).mapError (·.msg))
  let fresh := {base with
    inMono := true, within := some "G<Bool>::make",
    tySubst := [("T",.bool)], selfTy? := some .bool}
  let (_,created) ← IO.ofExcept (((Check.declareMonoAt checkDepth "G<Bool>::row" .bool
    {row with ret := second}).run fresh).mapError (·.msg))
  let some (.fn [] (.range first "5")) := created.callables.get? "G<Bool>::row"
    | throw <| IO.userError "generic header failed to install its own return interval"
  let some ⟨_,"G<Bool>::make",[("T",.bool)],some .bool⟩ := created.boundNames.get? first
    | throw <| IO.userError "new endpoint lost its specialization at registration"
  let some (.mk (.call ..) ⟨62,66⟩,0,false) := created.boundExprs.get? first
    | throw <| IO.userError "new endpoint lost its occurrence at registration"
  let some (.fn "lo") := created.monoRes.get? ("G<Bool>::make",0,62,64)
    | throw <| IO.userError "new endpoint lost its resolution at registration"
  let (_,registered) ← IO.ofExcept (((Check.declareMonoAt checkDepth "G<Bool>::row" .bool
    {row with ret := second}).run late).mapError (·.msg))
  let some (.fn [] (.range shared "5")) := registered.callables.get? "G<Bool>::row"
    | throw <| IO.userError "generic header lost the dependent return type"
  unless shared == k && registered.callableOrder == ["G<Bool>::row"] do
    throw <| IO.userError "generic registration changed the key or registration order"
  let some (.mk (.call ..) ⟨32,36⟩,0,false) := registered.boundExprs.get? shared
    | throw <| IO.userError "generic registration replaced the first call"
  let some ⟨_,"",[],none⟩ := registered.boundNames.get? shared
    | throw <| IO.userError "generic registration changed the first recording owner"
  let some (.fn [] .int) := registered.callables.get? "lo"
    | throw <| IO.userError "generic registration overwrote the first signature"
  IO.println "Checked first callable bound writer across specialization reuse"
  IO.println "Checked endpoint calls through ordered header registration"
  let named (name : String) (pos : Nat) : _root_.Surface.TypeExpr :=
    let hi := pos + name.length
    .mk (.path ⟨[⟨name,pos,hi⟩],⟨pos,hi⟩⟩ []) ⟨pos,hi⟩
  let move : _root_.Surface.FnItem := ⟨false,.action,⟨"move",52,56⟩,none,
    [.mk ⟨"n",58,59⟩ second ⟨58,70⟩],named "State" 74,
    .mk [] (.mk (.struct ⟨[⟨"State",82,87⟩],⟨82,87⟩⟩ [] [] none) ⟨82,90⟩) ⟨80,92⟩,⟨49,92⟩,[]⟩
  let law := {lo with name := ⟨"law",96,99⟩, ret := named "Temporal" 101}
  -- Type definitions run before any ordinary callable is registered.
  let early : _root_.Surface.StructItem :=
    ⟨⟨"Cell",20,24⟩,[],[⟨⟨"x",29,30⟩,bounds,⟨29,40⟩⟩],[],⟨20,42⟩⟩
  let (_,declared) ← IO.ofExcept (Check.declareTypes.run (headers [.fn lo,.struct early])
    |>.mapError (·.msg))
  let .error earlyErr := Check.defineTypes.run declared
    | throw <| IO.userError "a field bound inherited a future callable"
  unless earlyErr.span == ref.sp && earlyErr.msg == "there's no function lo" do
    throw <| IO.userError s!"field bound failed before the early lookup: {earlyErr.msg}"
  let collision := _root_.Surface.Item.fn { law with name := lo.name }
  let .error duplicate := Check.declareCallables.run (headers [.fn lo,.fn row,collision])
    | throw <| IO.userError "a formula replaced the function used in the range"
  unless duplicate.span == lo.name.span && duplicate.msg == "lo is defined twice" do
    throw <| IO.userError s!"missed the formula registration conflict: {duplicate.msg}"
  let constant : _root_.Surface.ConstItem := ⟨⟨"N",51,52⟩,named "Int" 54,
    some (.mk (.call again []) ⟨62,66⟩),⟨49,67⟩⟩
  for items in [[.fn lo,.fn row,.fn law,.const constant],[.const constant,.fn law,.fn lo,.fn row]] do
    let ([],out) ← IO.ofExcept (BodyHistory.declarations.run (headers items) |>.mapError (·.msg))
      | throw <| IO.userError "constant check failed after ordinary header registration"
    for path in [ref.sp,again.sp] do
      let some (.fn "lo") := out.resAt.get? (0,path.lo,path.hi)
        | throw <| IO.userError "missing ordinary name after checking constants"
    let some (.fn [] .int) := out.callables.get? "lo"
      | throw <| IO.userError "registered function signature disappeared"
    let some (.formula _ false 0) := out.callables.get? "law"
      | throw <| IO.userError "fresh formula was not retained"
  IO.println "Checked endpoint signatures across type definitions, registration, formulas and constant values"
  let caller := {lo with
    name := ⟨"read",50,54⟩, ret := named "Int" 56,
    body := .mk [] (.mk (.call again []) ⟨62,66⟩) ⟨60,68⟩, span := ⟨47,68⟩}
  let ([],start) ← IO.ofExcept (BodyHistory.declarations.run (headers [.fn lo,.fn row,.fn caller,.fn law])
    |>.mapError (·.msg)) | throw <| IO.userError "unexpected errors during registration"
  let (_,direct) ← IO.ofExcept ((BodyHistory.ordinary [0]).run start |>.mapError (·.msg))
  let some (.fn "lo") := direct.resAt.get? (0,62,64)
    | throw <| IO.userError "ordinary body did not resolve the function"
  let inner := _root_.Surface.Expr.mk (.path ⟨[⟨"lo",135,137⟩],⟨135,137⟩⟩) ⟨135,137⟩
  let method := {lo with
    name := ⟨"read",120,124⟩, ret := named "Int" 126
    body := .mk [] (.mk (.call inner []) ⟨135,139⟩) ⟨133,141⟩, span := ⟨117,141⟩}
  let mut current := direct
  for (owner,label) in [(Check.Ty.bool,"Bool"),(.int,"Int")] do
    let key := label ++ "::read"
    let impl : _root_.Surface.ImplItem :=
      ⟨[],[],none,[],⟨label,110,110+label.length⟩,[],[method],⟨109,145⟩⟩
    let (_,queued) ← IO.ofExcept ((Check.stampImplAt checkDepth 0 impl owner []).run current
      |>.mapError (·.msg))
    let .error failure := (BodyHistory.queue checkDepth).run
        {queued with callables := queued.callables.erase "lo"}
      | throw <| IO.userError s!"{key} inherited a removed signature"
    unless failure.span == inner.sp && failure.msg == "there's no function lo" do
      throw <| IO.userError s!"{key} failed before checking its body: {failure.msg}"
    let ([_],out) ← IO.ofExcept ((BodyHistory.queue checkDepth).run queued |>.mapError (·.msg))
      | throw <| IO.userError s!"expected exactly one queued visit for {key}"
    let some (.fn "lo") := out.monoRes.get? (key,0,135,137)
      | throw <| IO.userError s!"{key} lost its specialized resolution"
    let some (.fn "lo") := out.resAt.get? (0,32,34)
      | throw <| IO.userError s!"{key} lost the ordinary endpoint resolution"
    let some (.fn [] .int) := out.callables.get? "lo"
      | throw <| IO.userError s!"{key} lost the endpoint signature"
    if key == "Bool::read" then
      unless (out.resAt.get? (0,150,153)).isNone do
        throw <| IO.userError "formula resolved before model lookup"
      let lawRef := _root_.Surface.Expr.mk (.path ⟨[⟨"law",150,153⟩],⟨150,153⟩⟩) ⟨150,153⟩
      let (("law",.formula ..),model) ← IO.ofExcept ((Check.callable lawRef "property").run out
        |>.mapError (·.msg)) | throw <| IO.userError "model lookup missed the formula"
      let some (.fn "law") := model.resAt.get? (0,150,153)
        | throw <| IO.userError "model lookup left the formula slot empty"
      current := model
    else
      let some (.fn "law") := out.resAt.get? (0,150,153)
        | throw <| IO.userError "late queue lost the inherited formula name"
      unless (BodyHistory.signature (out.callables.get? "law")).isNone do
        throw <| IO.userError "formula acquired an executable signature"
  IO.println "Checked endpoint signatures through ordinary visits and both queue drains around a formula lookup"

  let fair := {lo with
    name := ⟨"wf",54,56⟩, ret := named "Fairness" 60,
    body := .mk [] (.mk (.seq []) ⟨71,73⟩) ⟨70,74⟩, span := ⟨51,74⟩}
  let fairRef := _root_.Surface.Expr.mk (.path ⟨[⟨"wf",32,34⟩],ref.sp⟩) ⟨31,35⟩
  let spec : _root_.Surface.SpecItem := ⟨⟨"S",6,7⟩,
    [.set ⟨"fairness",18,26⟩ fairRef ⟨18,36⟩],⟨1,38⟩⟩
  let leaf : Check.SrcUnit := ⟨⟨[.fn fair,.spec spec]⟩,"leaf.spock","leaf::",none,[]⟩
  let root := headers [.fn lo,.fn row]
  let imported := {root with units := root.units.push leaf}
  let .ok () := BodyLimits.checkSpans imported
    | throw <| IO.userError "equal offsets from different units collided"
  let ([],registered) ← IO.ofExcept (BodyHistory.declarations.run imported |>.mapError (·.msg))
    | throw <| IO.userError "imported declarations failed"
  let some (item,unit) := registered.specs.get? "leaf::S"
    | throw <| IO.userError "missing imported spec"
  let ([("fairness",term)],ready) ← IO.ofExcept ((Check.specSettings item unit).run registered
    |>.mapError (·.msg)) | throw <| IO.userError "missing fairness setting"
  let (_,done) ← IO.ofExcept ((Check.inUnit unit (Check.fairnessIn term .int 0)).run ready
    |>.mapError (·.msg))
  let some (.fn "leaf::wf") := done.resAt.get? (1,32,34)
    | throw <| IO.userError "formula did not resolve at the spec's unit"
  let some (.fn "lo") := done.resAt.get? (0,32,34)
    | throw <| IO.userError "imported formula displaced the ordinary header"
  let shared := headers [.fn lo,.fn row,.fn fair,.spec spec]
  let ([],same) ← IO.ofExcept (BodyHistory.declarations.run shared |>.mapError (·.msg))
    | throw <| IO.userError "same-unit control failed during declarations"
  let (_,clash) ← IO.ofExcept ((Check.fairnessIn term .int 0).run same |>.mapError (·.msg))
  unless clash.resClash.contains (none,0,32,34) do
    throw <| IO.userError "same-unit fairness reference missed the endpoint slot"
  let .error (.alias 0 (.resolution,32,34)) := BodyLimits.checkSpans shared
    | throw <| IO.userError "accepted a spec path at a header name in the same file"
  IO.println "Checked imported fairness and endpoint names at equal offsets and rejected a same-unit alias"

  let pathAt (name : String) (atPos : Nat) : _root_.Surface.Expr :=
    let span : Span := ⟨atPos,atPos+name.length⟩
    .mk (.path ⟨[⟨name,span.lo,span.hi⟩],span⟩) span
  let stateRow : _root_.Surface.StructItem := ⟨⟨"State",218,223⟩,[],[],[],⟨211,226⟩⟩
  let initAct := {lo with
    name := ⟨"boot",62,66⟩, kind := .action, ret := named "State" 69,
    body := .mk [] (.mk (.struct ⟨[⟨"State",76,81⟩],⟨76,81⟩⟩ [] [] none) ⟨76,83⟩)
      ⟨75,84⟩, span := ⟨55,84⟩}
  let nextAct := {initAct with
    name := ⟨"go",90,92⟩, params := [.mk ⟨"s",93,94⟩ (named "State" 96) ⟨93,101⟩],
    ret := named "State" 104, body := .mk [] (pathAt "s" 110) ⟨108,113⟩, span := ⟨85,113⟩}
  let temporal (target : String) := {law with
    name := ⟨"law",122,125⟩, ret := named "Temporal" 129,
    body := .mk [] (.mk (.call (pathAt "always" 140)
      [.mk none (.mk (.call (pathAt target 147) []) ⟨147,151⟩)]) ⟨140,152⟩) ⟨138,154⟩,
    span := ⟨119,154⟩}
  let rules : _root_.Surface.SpecItem := ⟨⟨"S",160,161⟩,
    [.set ⟨"init",164,168⟩ (pathAt "boot" 171) ⟨164,176⟩,
     .set ⟨"next",178,182⟩ (pathAt "go" 185) ⟨178,188⟩,
     .set ⟨"fairness",190,198⟩ (pathAt "wf" 201) ⟨190,204⟩],⟨155,206⟩⟩
  let moduleName : _root_.Surface.Ident := ⟨"leaf",52,56⟩
  let useLeaf := _root_.Surface.Item.use ⟨⟨[],moduleName,moduleName.span⟩,none,.path,[],⟨48,57⟩⟩
  let scenario (op action : String) (property : Bool) (target := "wf")
      (decl : _root_.Surface.Item := .fn row) (given : List _root_.Surface.ModelEntry := [])
      (helper : _root_.Surface.FnItem := lo) (bounded := false) (referenced := true) : Graph :=
    let actionCall := _root_.Surface.Expr.mk (.call (pathAt op 18) [.mk none (pathAt action 32)]) ⟨18,35⟩
    let wf := {fair with
      name := ⟨"wf",3,5⟩, ret := named "Fairness" 8,
      body := .mk [] actionCall
        ⟨17,36⟩, span := ⟨0,36⟩}
    let wf := if bounded then
        let pat := _root_.Surface.Pattern.mk (.path ⟨[⟨"i",244,245⟩],⟨244,245⟩⟩) ⟨244,245⟩
        let hi := _root_.Surface.Expr.mk (.binary .add (.mk (.int 17) ⟨253,255⟩)
          (.mk (.int 1) ⟨258,259⟩)) ⟨253,259⟩
        let interval := _root_.Surface.TypeExpr.mk (.range (.mk (.int 17) ⟨248,250⟩) hi true) ⟨248,259⟩
        let call := _root_.Surface.Expr.mk (.call (pathAt op 262) [.mk none (pathAt action 275)]) ⟨262,278⟩
        let tail := _root_.Surface.Expr.mk (.quant .all [.mk pat (.type interval) ⟨244,259⟩]
          (.mk [] call ⟨261,280⟩)) ⟨240,280⟩
        {wf with
          name := ⟨"wf",230,232⟩, ret := named "Fairness" 232,
          body := .mk [] tail ⟨240,281⟩, span := ⟨227,282⟩}
      else wf
    let rules := if referenced then rules else {rules with entries := rules.entries.take 2}
    let entries : List _root_.Surface.ModelEntry :=
      given ++ [.spec ⟨[⟨"leaf",76,80⟩,⟨"S",82,83⟩],⟨76,83⟩⟩ ⟨71,84⟩] ++
      if property then [.set ⟨"properties",86,96⟩
        (.mk (.path ⟨[⟨"leaf",99,103⟩,⟨"law",105,108⟩],⟨99,108⟩⟩) ⟨99,108⟩) ⟨86,109⟩] else []
    ⟨"main.spock","",["demo"],[],
      [⟨"main.spock",none,⟨[.fn helper,decl,useLeaf,.model ⟨⟨"demo",64,68⟩,none,entries,⟨58,111⟩⟩]⟩⟩,
       ⟨"leaf.spock",some "leaf",⟨[.fn wf,.fn initAct,.fn nextAct,.fn (temporal target),.spec rules,.struct stateRow]⟩⟩]⟩
  for (op,property) in [("weakly_fair",true),("strongly_fair",false)] do
    let (info,final) ← IO.ofExcept ((Check.checkModelInfo (scenario op "go" property) "demo" true false)
      |>.mapError (·.msg))
    let .ok roots := BodyLimits.roots final
      | throw <| IO.userError s!"{op} failed selection after lowering"
    unless roots.initial.key == "leaf::boot" && roots.next.key == "leaf::go" &&
        info.properties == (if property then ["leaf::law"] else []) do
      throw <| IO.userError s!"{op} did not use the imported spec and expected properties"
    let some (.fn "leaf::go") := final.resAt.get? (1,32,34)
      | throw <| IO.userError s!"{op} missed the nested action"
    let some (.fn "leaf::wf") := final.resAt.get? (1,201,203)
      | throw <| IO.userError s!"{op} missed the spec fairness path"
    let some (.fn "lo") := final.resAt.get? (0,32,34)
      | throw <| IO.userError s!"{op} displaced the header name in the entry unit"
    let some (.fn [] .int) := final.callables.get? "lo"
      | throw <| IO.userError s!"{op} lost the header's signature"
    let .error bad := Check.checkModel (scenario op "no" property) "demo" true
      | throw <| IO.userError s!"{op} accepted an absent action"
    unless bad.file == some "leaf.spock" && bad.span == ref.sp &&
        bad.msg == "no isn't an action of `self` alone" do
      throw <| IO.userError s!"{op} failed before the action lookup: {bad.msg}"
  let .error nested := Check.checkModel (scenario "weakly_fair" "go" true "xx") "demo" true
    | throw <| IO.userError "accepted a missing formula under always"
  unless nested.file == some "leaf.spock" && nested.span == ⟨147,151⟩ &&
      nested.msg == "xx isn't a temporal formula" do
    throw <| IO.userError s!"failed before entering the temporal body: {nested.msg}"
  IO.println "Checked nested temporal and fairness paths through model lowering and retained the header signature"

  checkRefinementWriters fun entries =>
    scenario "weakly_fair" "go" false (given := entries) (bounded := true) (referenced := false)
  checkFairnessWriters fun entries useSpec =>
    scenario "weakly_fair" "go" false (given := entries) (bounded := true) (referenced := useSpec)

  let two := _root_.Surface.Expr.mk (.int 2) ⟨43,44⟩
  let name : _root_.Surface.Ident := ⟨"K",21,22⟩
  let typed := _root_.Surface.Item.const ⟨name,bounds,some two,⟨20,46⟩⟩
  let assigned := _root_.Surface.Item.const ⟨name,named "Int" 24,none,⟨20,28⟩⟩
  let localRange := _root_.Surface.Stmt.let_ (.mk (.path ⟨[⟨"z",30,31⟩],⟨30,31⟩⟩) ⟨30,31⟩)
    (some bounds) two ⟨29,45⟩
  let value := _root_.Surface.Expr.mk (.block (.mk [localRange] (.mk (.int 3) ⟨46,47⟩)
    ⟨28,48⟩)) ⟨28,48⟩
  let entry := _root_.Surface.ModelEntry.const name value ⟨27,48⟩
  for (decl,given) in [(typed,[]),(assigned,[entry])] do
    let graph := scenario "weakly_fair" "go" true "wf" decl given
    let final ← IO.ofExcept ((Check.checkModel graph "demo" true) |>.mapError (·.msg))
    let .ok _ := BodyLimits.roots final
      | throw <| IO.userError "non-header endpoint failed root selection"
    let some (.mk (.call ..) ⟨32,36⟩,0,false) := final.boundExprs.get? k
      | throw <| IO.userError "lost the non-header endpoint writer"
    let some (.fn "lo") := final.resAt.get? (0,32,34)
      | throw <| IO.userError "model lowering replaced a declaration name"
    let some (.fn [] .int) := final.callables.get? "lo"
      | throw <| IO.userError "missing non-header endpoint signature"
    let some (.fn "leaf::go") := final.resAt.get? (1,32,34)
      | throw <| IO.userError "missing imported fairness resolution"
  let clash := _root_.Surface.Expr.mk (.path ⟨[⟨"wf",32,34⟩],ref.sp⟩) ⟨54,57⟩
  let setting := _root_.Surface.ModelEntry.set ⟨"fairness",49,53⟩ clash ⟨49,57⟩
  let sameModel := _root_.Surface.Item.model ⟨⟨"demo",2,6⟩,none,[entry,setting],⟨0,59⟩⟩
  let derived := {law with body := .mk [] clash ⟨53,58⟩}
  for item in [sameModel,.struct {early with derived := [derived]}] do
    let .error (.alias 0 (.resolution,32,34)) := BodyLimits.checkSpans (headers [item])
      | throw <| IO.userError "accepted a second resolution inside the declaration item"
  IO.println "Checked declaration endpoints through constant types and model assignments and rejected setting and derived aliases"

  checkNamedBounds lo pathAt named (headers []) fun decl helper =>
    scenario "weakly_fair" "go" true "wf" decl [] helper

  for firstAction in [true,false] do
    let pair := if firstAction then [move,row] else [row,move]
    let main := headers ((lo :: pair ++ [law]).map _root_.Surface.Item.fn)
    let other : Check.SrcUnit := ⟨⟨[.fn lo]⟩,"leaf.spock","leaf::",none,[]⟩
    let src := {main with
      units := main.units.push other
      names := main.names.insert "State" (.def_ 0)
      types := #[⟨"State",.struct []⟩], typeUnits := #[0]}
    let (_,out) ← IO.ofExcept (Check.declareCallables.run src |>.mapError (·.msg))
    let some (.action [.range fromParam "5"] (.def_ 0)) := out.callables.get? "move"
      | throw <| IO.userError "missing action parameter bound after field lookup"
    let some (.fn [] (.range fromResult "4")) := out.callables.get? "row"
      | throw <| IO.userError "missing ordinary return bound"
    let some (.mk (.call ..) sp,0,false) := out.boundExprs.get? fromResult
      | throw <| IO.userError "missing first header occurrence"
    unless fromParam == fromResult && sp.lo == (if firstAction then 62 else 32) &&
        sp.hi == sp.lo + 4 && out.callableOrder.isEmpty do
      throw <| IO.userError "ordinary headers lost first-writer order"
    let some (.fn "lo") := out.resAt.get? (0,sp.lo,sp.lo+2)
      | throw <| IO.userError "lost the first header's resolution"
    let some (.fn [] .int) := out.callables.get? "lo"
      | throw <| IO.userError "second unit displaced the first signature"
    let some (.formula _ false 0) := out.callables.get? "law"
      | throw <| IO.userError "formula was not registered in its own unit"
    let some (.fn [] .int) := out.callables.get? "leaf::lo"
      | throw <| IO.userError "missing second-unit signature"
  IO.println "Checked shared parameter and return bounds across ordinary headers and units"
  let intrinsic (i : Nat) : _root_.Surface.TypeExpr :=
    let recv := Expr.mk (.set [.mk (.bool true) ⟨i+1,i+5⟩]) ⟨i,i+6⟩
    let len := Expr.mk (.method recv ⟨"len",i+7,i+10⟩ []) ⟨i,i+12⟩
    .mk (.range len (.mk (.int 5) ⟨i+15,i+16⟩) true) ⟨i,i+16⟩
  checkAliasTargets (intrinsic 300)
  let one := { row with ret := intrinsic 120 }
  let two := { row with name := ⟨"again",150,155⟩, ret := intrinsic 160 }
  for reverseOrder in [false,true] do
    let pair := if reverseOrder then [two,one] else [one,two]
    let src := headers (pair.map _root_.Surface.Item.fn)
    let (_,out) ← IO.ofExcept (Check.declareCallables.run src |>.mapError (·.msg))
    let some (.fn [] (.range k _)) := out.callables.get? "row"
      | throw <| IO.userError "missing first method bound"
    let some (.fn [] (.range other _)) := out.callables.get? "again"
      | throw <| IO.userError "missing repeated method bound"
    let some (.mk (.method _ f _) _,0,false) := out.boundExprs.get? k
      | throw <| IO.userError "missing method occurrence"
    unless other == k && f.span.lo == (if reverseOrder then 167 else 127) &&
        out.boundOwner k == "" && out.monoRes.isEmpty do
      throw <| IO.userError "shared builtin bound lost its ordinary writer"
    let name := "G<Int>::probe"
    let shadow := {out with monoRes := out.monoRes.insert (name,0,f.span.lo,f.span.hi) (.fn "wrong")}
    let caller : BodyLimits.ScanCx := { BodyLimits.stateScope shadow 0 with key := name }
    let some (.fn "wrong") := BodyLimits.resolved caller f.span
      | throw <| IO.userError "specialized method shadow was not installed"
    unless (BodyLimits.resolved (endpoint caller other 0) f.span).isNone do
      throw <| IO.userError "ordinary builtin inherited the caller's method resolution"
  IO.println "Checked unwritten method names across shared header bounds in both orders"
  let mixed := {row with params := [.mk ⟨"count",115,120⟩ (intrinsic 120) ⟨115,136⟩]}
  let upper := {lo with name := ⟨"hi",180,182⟩}
  let src := headers [.fn lo,.fn mixed,.fn two,.fn upper]
  let (_,types) ← IO.ofExcept (Check.declareTypes.run src |>.mapError (·.msg))
  let (_,consts) ← IO.ofExcept ((Check.declareConsts false).run types |>.mapError (·.msg))
  let (_,givens) ← IO.ofExcept (Check.checkGivens.run consts |>.mapError (·.msg))
  let (_,defs) ← IO.ofExcept (Check.defineTypes.run givens |>.mapError (·.msg))
  for state in [types,consts,givens,defs] do
    unless state.resAt.isEmpty && state.monoRes.isEmpty && state.resClash.isEmpty &&
        state.boundExprs.isEmpty && state.boundNames.isEmpty do
      throw <| IO.userError "an ordinary signature recorded a bound or name before registration"
  let (_,out) ← IO.ofExcept (Check.declareCallables.run defs |>.mapError (·.msg))
  let some (.fn [.range arg _] (.range ret _)) := out.callables.get? "row"
    | throw <| IO.userError "missing mixed parameter and return signature"
  let some (.fn [] (.range reuse _)) := out.callables.get? "again"
    | throw <| IO.userError "missing header reusing a parameter bound"
  let some (.fn "lo") := out.resAt.get? (0,32,34)
    | throw <| IO.userError "return call lost its ordinary resolution"
  unless arg == reuse && ret != arg && (out.resAt.get? (0,127,130)).isNone &&
      (out.resAt.get? (0,167,170)).isNone do
    throw <| IO.userError "a return call displaced a builtin or changed the shared bound"
  IO.println "Checked ordinary parameter and return resolutions under later header reuse"
  let (_,derived) ← IO.ofExcept (Check.declareDerived.run out |>.mapError (·.msg))
  let (_,specs) ← IO.ofExcept (Check.declareSpecs.run derived |>.mapError (·.msg))
  for state in [derived,specs] do
    let some (.fn "lo") := state.resAt.get? (0,32,34)
      | throw <| IO.userError "metadata pass lost the ordinary return call"
    let some (.mk (.method _ method _) _,0,false) := state.boundExprs.get? arg
      | throw <| IO.userError "metadata pass lost the shared parameter bound"
    unless method.span == Span.mk 127 130 && (state.resAt.get? (0,127,130)).isNone &&
        state.monoRes.isEmpty && state.resClash.isEmpty do
      throw <| IO.userError "metadata pass replaced the builtin or its first occurrence"
  IO.println "Checked written and unwritten endpoint names through intermediate declaration states"
  let (_,param) ← IO.ofExcept ((Check.withSelfTy none (Check.ty (intrinsic 120))).run out
    |>.mapError (·.msg))
  let (_,replay) ← IO.ofExcept ((Check.withSelfTy none (Check.ty bounds)).run param
    |>.mapError (·.msg))
  let some (.fn "lo") := replay.resAt.get? (0,32,34)
    | throw <| IO.userError "replaying the result lost the first ordinary name"
  unless (replay.resAt.get? (0,127,130)).isNone && !replay.resClash.contains (none,0,32,34) do
    throw <| IO.userError "rechecking a signature introduced a name or conflict"
  -- A builtin does not write its method name. An inherited entry
  -- therefore needs a source exclusion, even on a clean replay.
  let (_,seeded) ← IO.ofExcept ((Check.noteRes ⟨127,130⟩ (.fn "lo")).run replay
    |>.mapError (·.msg))
  let (_,silent) ← IO.ofExcept ((Check.withSelfTy none (Check.ty (intrinsic 120))).run seeded
    |>.mapError (·.msg))
  let some (.fn "lo") := silent.resAt.get? (0,127,130)
    | throw <| IO.userError "the builtin did not inherit the earlier name"
  if silent.resClash.contains (none,0,127,130) then
    throw <| IO.userError "the unwritten builtin name triggered a conflict"
  let other := _root_.Surface.Expr.mk (.path ⟨[⟨"hi",32,34⟩],⟨32,34⟩⟩) ⟨32,34⟩
  let changed : _root_.Surface.TypeExpr := .mk (.range (.mk (.call other []) ⟨32,36⟩)
    (.mk (.int 4) ⟨39,40⟩) true) ⟨32,40⟩
  let (_,clash) ← IO.ofExcept ((Check.withSelfTy none (Check.ty changed)).run replay
    |>.mapError (·.msg))
  let some (.fn "hi") := clash.resAt.get? (0,32,34)
    | throw <| IO.userError "the conflicting replay did not reach the original call site"
  unless clash.resClash.contains (none,0,32,34) do
    throw <| IO.userError "a conflicting return call silently replaced the original name"
  IO.println "Checked ordinary names and conflicting writes on repeated header checks"
  let app (name : String) (ts : List _root_.Surface.TypeExpr) : _root_.Surface.TypeExpr :=
    .mk (.path ⟨[⟨name,100,105⟩],⟨100,105⟩⟩ ts) ⟨100,179⟩
  let wrap : _root_.Surface.TypeItem :=
    ⟨⟨"Wrap",190,194⟩,[⟨"T",195,196⟩],.alias (named "T" 200),⟨185,201⟩⟩
  checkNestedWriters (headers []) intrinsic app wrap int
  let nested (first : _root_.Surface.TypeExpr) :=
    app "Map" [first,app "Wrap" [.mk (.tuple [app "Option" [intrinsic 120],second]) ⟨110,178⟩]]
  let source (first : _root_.Surface.TypeExpr) :=
    headers [.type wrap,.fn lo,.fn {row with ret := nested first}]
  let src := source bounds
  let .ok () := BodyLimits.checkSpans src
    | throw <| IO.userError "nested header sites should be distinct"
  let (_,cold) ← IO.ofExcept (Check.declareCallables.run
    {src with genericTypes := src.genericTypes.insert "Wrap" (wrap,0)} |>.mapError (·.msg))
  let some (.fn [] (.map (.range left _) (.tuple [.option (.range middle _),.range right _]))) :=
      cold.callables.get? "row" | throw <| IO.userError "unexpected nested result signature"
  unless left == right && middle != left && !cold.monoTypes.isEmpty do
    throw <| IO.userError "nested header failed to share the call key or cache Wrap"
  let (_,warm) ← IO.ofExcept ((Check.ty (nested bounds)).run cold |>.mapError (·.msg))
  for state in [cold,warm] do
    let some (.fn "lo") := state.resAt.get? (0,32,34)
      | throw <| IO.userError "missing Map key call"
    let some (.fn "lo") := state.resAt.get? (0,62,64)
      | throw <| IO.userError "missing later tuple sibling call"
    unless (state.resAt.get? (0,127,130)).isNone do
      throw <| IO.userError "nested builtin inherited a sibling name"
  let aliasRef := Expr.mk (.path ⟨[⟨"lo",127,130⟩],⟨127,130⟩⟩) ⟨127,130⟩
  let collision := source (.mk (.range (.mk (.call aliasRef []) ⟨32,36⟩)
    (.mk (.int 4) ⟨39,40⟩) true) ⟨32,40⟩)
  let (_,aliased) ← IO.ofExcept (Check.declareCallables.run
    {collision with genericTypes := collision.genericTypes.insert "Wrap" (wrap,0)} |>.mapError (·.msg))
  let some (.fn "lo") := aliased.resAt.get? (0,127,130)
    | throw <| IO.userError "sibling mutation failed to reach the builtin name"
  if aliased.resClash.contains (none,0,127,130) then
    throw <| IO.userError "sibling mutation should be silent at the builtin"
  let .error (.alias 0 (.resolution,127,130)) := BodyLimits.checkSpans collision
    | throw <| IO.userError "accepted a sibling call at the nested builtin's name"
  IO.println "Checked nested header names through cold and cached type arguments and a sibling alias"
  for upper in [false,true] do
    let receiver := Expr.mk (.set [.mk (.bool true) ⟨121,125⟩]) ⟨120,126⟩
    let len := Expr.mk (.method receiver ⟨"len",127,130⟩ []) ⟨120,132⟩
    let low := if upper then Expr.mk (.int 0) ⟨115,116⟩ else len
    let high := if upper then len else Expr.mk (.int 5) ⟨135,136⟩
    let ty := app "Option" [.mk (.tuple [int,.mk (.range low high true) ⟨114,137⟩]) ⟨111,138⟩]
    let cell := {early with fields := [⟨⟨"x",95,96⟩,ty,⟨95,138⟩⟩]}
    let graph := scenario "weakly_fair" "go" true "wf" (.struct cell)
    let final ← IO.ofExcept ((Check.checkModel graph "demo" true) |>.mapError (·.msg))
    let .ok _ := BodyLimits.roots final
      | throw <| IO.userError "nested field failed selection"
    let some (.def_ id) := final.names.get? "Cell"
      | throw <| IO.userError "missing nested field owner"
    let some ⟨_,.struct [⟨"x",.option (.tuple [.int,.range l r])⟩]⟩ := final.types[id]?
      | throw <| IO.userError "lost the range under Option and tuple"
    let key := if upper then r else l
    let some (e,0,false) := final.boundExprs.get? key
      | throw <| IO.userError "missing field endpoint"
    let scan (st : Check.St) := BodyLimits.boundVisit (endpoint (BodyLimits.stateScope st 0) key 0) 100 e
    let .ok () := scan final
      | throw <| IO.userError "failed to visit the original receiver"
    let damaged := {final with tyAt := final.tyAt.erase (0,120,126)}
    let .error ⟨.limit .unclassifiedIntrinsic,0,"",⟨127,130⟩,"len"⟩ := scan damaged
      | throw <| IO.userError "an untyped receiver should stop at intrinsic dispatch"
    let element := {final with monoClash := final.monoClash.insert (final.boundOwner key,0,121,125)}
    let .error ⟨.limit .siteConflict,0,"",⟨121,125⟩,_⟩ := scan element
      | throw <| IO.userError s!"conflicting element did not stop in the child: {repr (scan element)}"
  IO.println "Checked both field range endpoints through tuple and Option arguments and distinguished receiver and element failures"
  let twin := {two with body := .mk [] (.mk (.int 2) ⟨211,212⟩) ⟨208,214⟩}
  let recv := Expr.mk (.set [.mk (.bool true) ⟨161,165⟩]) ⟨160,166⟩
  let len := Expr.mk (.method recv ⟨"len",127,130⟩ []) ⟨160,172⟩
  let shared := {twin with ret := .mk (.range len (.mk (.int 5) ⟨175,176⟩) true) ⟨160,176⟩}
  for reverseOrder in [false,true] do
    let pair (other : _root_.Surface.FnItem) := headers (if reverseOrder then [.fn other,.fn one] else [.fn one,.fn other])
    let clean := pair twin
    let .ok () := BodyLimits.checkSpans clean
      | throw <| IO.userError "rejected distinct method names on equal bounds"
    let (_,registered) ← IO.ofExcept (Check.declareCallables.run clean |>.mapError (·.msg))
    unless registered.callables.contains "row" && registered.callables.contains "again" do
      throw <| IO.userError "expected both ordinary headers to register"
    let .error duplicate := Check.declareCallables.run registered
      | throw <| IO.userError "registered the same header twice"
    let first := if reverseOrder then twin.name else one.name
    unless duplicate.msg == s!"{first.text} is defined twice" &&
        duplicate.span.lo == first.span.lo && duplicate.span.hi == first.span.hi do
      throw <| IO.userError s!"expected duplicate registration, got {duplicate.msg}"
    let (_,both) ← IO.ofExcept (Check.declareCallables.run (pair shared) |>.mapError (·.msg))
    unless both.callables.contains "row" && both.callables.contains "again" do
      throw <| IO.userError "name collision did not reach both headers"
    let .error (.alias 0 (.resolution,127,130)) := BodyLimits.checkSpans (pair shared)
      | throw <| IO.userError "accepted two distinct headers sharing one method name site"
  IO.println "Checked single registration of ordinary signature names in both header orders"
  let owner : _root_.Surface.StructItem := ⟨⟨"S",110,111⟩,[],
    [⟨⟨"x",217,218⟩,intrinsic 220,⟨217,236⟩⟩],[one],⟨110,237⟩⟩
  let generic : _root_.Surface.StructItem := ⟨⟨"G",240,241⟩,[⟨"T",242,243⟩],
    [⟨⟨"v",246,247⟩,named "T" 249,⟨246,250⟩⟩],[],⟨240,252⟩⟩
  for collide in [false,true] do
    let callee := if collide then aliasRef else again
    let ret : _root_.Surface.TypeExpr := .mk (.range (.mk (.call callee []) ⟨62,66⟩)
      (.mk (.int 5) ⟨69,70⟩) true) ⟨62,70⟩
    let impl : _root_.Surface.ImplItem := ⟨[⟨"T",255,256⟩],[],none,[],⟨"G",260,261⟩,
      [named "T" 262],[{twin with ret := ret}],⟨254,280⟩⟩
    let src := headers [.fn lo,.type wrap,.struct generic,.struct owner,.impl impl]
    let (_,decl) ← IO.ofExcept (Check.declareTypes.run src |>.mapError (·.msg))
    let (_,defs) ← IO.ofExcept (Check.defineTypes.run decl |>.mapError (·.msg))
    let (_,rows) ← IO.ofExcept (Check.declareCallables.run defs |>.mapError (·.msg))
    unless rows.callables.contains "S::row" && rows.pending.isEmpty &&
        (rows.resAt.get? (0,127,130)).isNone do
      throw <| IO.userError "expected an unwritten derived name before lazy registration"
    let target := app "Wrap" [app "G" [int]]
    let (.def_ id,inst) ← IO.ofExcept ((Check.ty target).run rows |>.mapError (·.msg))
      | throw <| IO.userError "generic alias missed its struct instance"
    let (_,stamp) ← IO.ofExcept ((Check.ensureMonoAt 100 id).run inst |>.mapError (·.msg))
    let (.def_ cached,hit) ← IO.ofExcept ((Check.ty target).run stamp |>.mapError (·.msg))
      | throw <| IO.userError "generic alias changed its target on reuse"
    let (_,again) ← IO.ofExcept ((Check.ensureMonoAt 100 cached).run hit |>.mapError (·.msg))
    for state in [stamp,again] do
      unless cached == id && state.pending.map (·.key) == ["G<Int>::again"] do
        throw <| IO.userError "lazy method registration did not run exactly once"
      let some (.fn "lo") := state.resAt.get? (if collide then (0,127,130) else (0,62,64))
        | throw <| IO.userError "lazy return bound lost its ordinary name"
      unless (state.resAt.get? (0,127,130)).isSome == collide &&
          !state.resClash.contains (none,0,127,130) do
        throw <| IO.userError "unexpected ordinary name at the derived method"
    if collide then
      let .error (.alias 0 (.resolution,127,130)) := BodyLimits.checkSpans src
        | throw <| IO.userError "accepted a lazy signature sharing the derived method name"
    else
      let .ok () := BodyLimits.checkSpans src
        | throw <| IO.userError "rejected distinct direct and lazy signature names"
  IO.println "Checked derived endpoint names across generic aliases and cold and cached method registration"
  let band : _root_.Surface.TypeItem := ⟨⟨"Band",280,284⟩,[],.alias (intrinsic 300),⟨275,316⟩⟩
  let imported (i : Nat) : _root_.Surface.TypeExpr :=
    .mk (.path ⟨[⟨"leaf",i,i+4⟩,⟨"Band",i+6,i+10⟩],⟨i,i+10⟩⟩ []) ⟨i,i+10⟩
  let relay : _root_.Surface.TypeItem :=
    ⟨⟨"Relay",250,255⟩,[],.alias (imported 260),⟨245,270⟩⟩
  let entry : Check.SrcUnit := ⟨⟨[.type relay,.fn {one with ret := named "Relay" 320},
    .fn {twin with ret := imported 340}]⟩,"main.spock","",none,[("leaf",1)]⟩
  let leaf : Check.SrcUnit := ⟨⟨[.type band,.fn two]⟩,"leaf.spock","leaf::",none,[]⟩
  let src := {headers [] with units := #[entry,leaf]}
  let .ok () := BodyLimits.checkSpans src
    | throw <| IO.userError "rejected separate alias and result sites"
  let (_,decl) ← IO.ofExcept (Check.declareTypes.run src |>.mapError (·.msg))
  let (_,out) ← IO.ofExcept (Check.declareCallables.run decl |>.mapError (·.msg))
  let some (.range shared _) := out.aliasTys.get? "leaf::Band"
    | throw <| IO.userError "alias not cached under its declaration key"
  let some (.range forwarded _) := out.aliasTys.get? "Relay"
    | throw <| IO.userError "bare alias chain did not cache its entry key"
  unless forwarded == shared do throw <| IO.userError "bare alias displaced the imported bound"
  for name in ["row","again","leaf::again"] do
    let some (.fn [] (.range low _)) := out.callables.get? name
      | throw <| IO.userError s!"missing shared range in {name}"
    unless low == shared do throw <| IO.userError s!"{name} did not share the bound"
  let some (.mk (.method _ m _) _,1,false) := out.boundExprs.get? shared
    | throw <| IO.userError "registering unit replaced the alias's declaration unit"
  unless m.span == Span.mk 307 310 && out.boundOwner shared == "" do
    throw <| IO.userError "later direct spelling displaced the first alias occurrence"
  IO.println "Checked first bound writer through imported alias, cached signature and later defining unit"
  -- Mutate only the member lookup. The function still has a definition
  -- but its signature is missing. No constructor is valid at this index.
  let recv := Expr.mk (.int 1) ⟨360,361⟩
  let member : _root_.Surface.Ident := ⟨"extra",362,367⟩
  let record (r : Check.Res) : Check.St :=
    { last with
      callables := last.callables.erase "lo",
      resAt := last.resAt.insert (0,362,367) r,
      tyAt := (last.tyAt.insert (0,360,361) .int).insert (0,360,369) .int }
  unless last.fnDefs.contains "lo" && last.callables.contains "lo" do
    throw <| IO.userError "missing member control needs a registered function"
  let scan (r : Check.Res) (e : _root_.Surface.Expr) :=
    BodyLimits.boundVisit (BodyLimits.stateScope (record r) 0) 100 e
  let field := Expr.mk (.field recv member) ⟨360,369⟩
  let method := Expr.mk (.method recv member []) ⟨360,369⟩
  for e in [field,method] do
    let .error ⟨.missingRecord,0,"",⟨362,367⟩,"lo"⟩ := scan (.fn "lo") e
      | throw <| IO.userError "missing function signature did not stop at the member name"
  let .ok () := scan (.ctor .bool 99) field
    | throw <| IO.userError "field lookup consulted the invalid constructor"
  let .error ⟨.limit .unclassifiedIntrinsic,0,"",⟨362,367⟩,"extra"⟩ := scan (.ctor .bool 99) method
    | throw <| IO.userError "method lookup consulted the invalid constructor"
  IO.println "Checked endpoint field and method lookup against a missing signature and an invalid constructor"

/-- Neither endpoint can be missing under a variant and a map. The
empty first row is skipped by the generated state predicate. -/
theorem missingPayloadBound {st : _root_.Surface.Check.St} {g m key i j lo hi k}
    (initial : st.callables.get? key = some (.action [] (.def_ i)))
    (visible : st.opaqueTys.contains i = false)
    (state : st.types[i]? = some ⟨"State",.struct [⟨"bucket",.def_ j⟩]⟩)
    (home : st.typeUnits[i]? = some 0)
    (payload : st.opaqueTys.contains j = false)
    (row : st.types[j]? = some ⟨"Bucket",.variant [⟨"Empty",[]⟩,
      ⟨"Slot",[⟨"entries",.map .bool (.option (.range lo hi))⟩]⟩]⟩)
    (side : k ∈ [lo,hi]) (missing : st.boundExprs.get? k = none) :
    _root_.Surface.Check.checkModel g m true ≠ .ok st := by
  intro hc
  have path : Path (BodyLimits.stateScope st 0) 5 (.def_ i) 1 (.range lo hi) :=
    .child (.child (.child (.child .here rfl (.field visible state home (.head _)))
      rfl (.payload payload row (.tail _ (.head _)) (.head _)))
      rfl .value) rfl .option
  exact path.recorded hc initial side missing

/-- The translator ignores the lower adjustment. Even a present entry
with that bit flipped cannot be the result of the recording check. -/
theorem adjustedMapKey {st : _root_.Surface.Check.St} {g m key i lo hi e u}
    (initial : st.callables.get? key = some (.action [] (.def_ i)))
    (visible : st.opaqueTys.contains i = false)
    (state : st.types[i]? = some ⟨"State",.struct [⟨"m",.map (.range lo hi) .bool⟩]⟩)
    (home : st.typeUnits[i]? = some 0)
    (wrong : st.boundExprs.get? lo = some (e,u,true)) :
    _root_.Surface.Check.checkModel g m true ≠ .ok st := by
  intro hc
  have path : Path (BodyLimits.stateScope st 0) 3 (.def_ i) 1 (.range lo hi) :=
    .child (.child .here rfl (.field visible state home (.head _))) rfl .key
  obtain ⟨_,_,_,_,_,_,_,run,frame⟩ := path.origin hc initial
  obtain ⟨⟨x,v,hit⟩,_⟩ := intervalPresent run
  have saved := (show BodyHistory.Pass.BoundFrame _ st from frame) lo _ hit
  exact nomatch (wrong.symm.trans saved.1)

/-- Keeping the recorded payload but deleting its scope cannot be the
result of checking, including for keys shared across units. -/
theorem orphanedEndpoint {st : _root_.Surface.Check.St} {g m key e u adj}
    (hit : st.boundExprs.get? key = some (e,u,adj))
    (lost : st.boundNames.get? key = none) :
    _root_.Surface.Check.checkModel g m true ≠ .ok st := by
  intro hc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,scope⟩ := endpointSource hc hit
  rw [lost] at scope
  contradiction

open _root_.Surface in
theorem checkedBlockEndpoint {st : Check.St} {g m key b sp u adj}
    (hc : Check.checkModel g m true = .ok st)
    (hit : st.boundExprs.get? key = some (.mk (.block b) sp,u,adj)) :
    ∃ d s v z name, BodyHistory.Stable s st ∧ s.cur = u ∧
      BodyHistory.Pass.modeBits st = BodyHistory.Pass.modeBits s ∧
      (Check.exprAt d (.mk (.block b) sp) (some .int)).run
        {s with body := Check.freshBody (.const false)} = .ok (v,z) ∧
      st.boundNames.get? key = some (z.boundInfo name) :=
  (endpointSource hc hit).computed (by intro i span eq; cases eq)

/-- Only the second zipped tuple component consumes the final two
levels. The comparison reaches the leaf with zero fuel. -/
theorem pairedConversion {c : Cx} {s : _root_.Surface.Span} :
    BodyLimits.conversion c s 3
      (.tuple [.bool,.option (.map .bool .nat)])
      (.tuple [.bool,.option (.map .bool .int)]) ≠ .ok () := by
  apply Comparison.rejects
  exact .descend rfl (.tuple (.tail _ (.head _)))
    (.descend rfl .option (.descend rfl .map .exhausted))

/-- Both effective lookup paths must exclude a dangling nominal,
including under an Option. -/
theorem danglingRead {c : Cx} {g m s i}
    (hit : c.tyAtRec c.unit s = some (.option (.def_ i)))
    (dangling : c.st.types[i]? = none) :
    _root_.Surface.Check.checkModel g m true ≠ .ok c.st := by
  intro hc
  have lt := BodyHistory.Index.Good.allocated
    (BodyHistory.Index.Good.optTy (recordedType hc hit))
  rw [Array.getElem?_eq_getElem lt] at dangling
  contradiction

theorem cycleRejects {st : _root_.Surface.Check.St} {i d}
    (visible : st.opaqueTys.contains i = false)
    (row : st.types[i]? = some ⟨"Node",.struct [⟨"child",.option (.def_ i)⟩]⟩) :
    Front.lay st (d+3) (.def_ i) = none := by
  have why : Diagnosis st (.def_ i) (.limit .recursiveLayout) { depth := d+3 } :=
    .inl (.field visible (by simp) row (.head _) (.option (.cycle visible (.head _))))
  exact why.missing

open _root_.Surface NamedDispatch in
/-- A call in a spread's explicit field crosses both literals, with a
shorthand write before the spread and another after the field. -/
theorem spreadCall {c : BodyLimits.ScanCx} {outer inner callee : _root_.Surface.Path}
    {before field after : Ident} {a b loc sp : Span} {args : List _root_.Surface.Arg}
    {g : Graph} {m : String} {rs : BodyLimits.RequestRoots c.st} {n i err}
    (seen : Framed c (.mk (.struct outer [] [(before,none)] (some
      (.mk (.struct inner [] [(field,some (.mk (.call (.mk (.path callee) sp) args) loc)),
        (after,none)] none) b))) a))
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (lookup : CompoundLookup c n (.call (.mk (.path callee) sp) args) loc err)
    (gap : Frontier err i (.job c n (.value (.mk (.call (.mk (.path callee) sp) args) loc))))
    (bad : Child.run i (.job c n (.value (.mk (.call (.mk (.path callee) sp) args) loc))) = .error err) :
    False := by
  refine Framed.noCall (seen.child ?_) hc selected lookup gap bad
  exact ChildVisit.trans (ChildVisit.recordInput (name := default) (.tail _ (.head _)))
    (ChildVisit.recordInput (name := field) (.head _))

open _root_.Surface NamedDispatch in
/-- Follow an ordinary call inside a generic argument, itself an
argument to the receiver of a second method. Both neighboring
actuals and both dispatch writes must leave the inner slot alone. -/
theorem nestedCallSlots {generic plain : _root_.Surface.Path} {ts : List _root_.Surface.TypeExpr}
    {first last x recv : _root_.Surface.Expr} {outer inner member : Ident}
    {a b c d e f : Span}
    (enabled : Check.pathText plain ≠ "enabled") (steps : Check.pathText plain ≠ "steps_to") :
    ChildVisit (.mk (.method (.mk (.method recv inner [.mk none first,
      .mk none (.mk (.call (.mk (.genericPath generic ts (some member)) c)
        [.mk none (.mk (.call (.mk (.path plain) e) [.mk none x]) f)]) d),
      .mk none last]) b) outer []) a) x :=
  ChildVisit.trans ChildVisit.receiver
    (ChildVisit.trans (ChildVisit.methodArgument (.tail _ (.head _)))
      (ChildVisit.trans (ChildVisit.specializedArgument (.head _))
        (ChildVisit.namedArgument enabled steps (.head _))))

open _root_.Surface NamedDispatch in
/-- A specialized action has no receiver. Its actual still belongs
to the caller, even when the checker instantiates the callee. -/
theorem enabledActual {c : BodyLimits.ScanCx} {p generic : _root_.Surface.Path}
    {ts : List _root_.Surface.TypeExpr} {member : Ident} {arg : _root_.Surface.Expr}
    {s sp a h : Span} (en : Check.pathText p = "enabled")
    (seen : Framed c (.mk (.call (.mk (.path p) sp)
      [.mk none (.mk (.call (.mk (.genericPath generic ts (some member)) h) [.mk none arg]) a)]) s)) :
    Framed c arg := by
  obtain ⟨_,_,eq,probe⟩ := seen.enabled en
  cases eq
  exact (probe.inputs .function).2 (.head _)

open _root_.Surface NamedDispatch in
/-- The method receiver and actual precede the target. The target's
own interval crosses the entire probe in the opposite direction. -/
theorem stepsToInputs {c : BodyLimits.ScanCx} {p : _root_.Surface.Path} {f : Ident}
    {recv arg target : _root_.Surface.Expr} {s sp a : Span} (st : Check.pathText p = "steps_to")
    (seen : Framed c (.mk (.call (.mk (.path p) sp)
      [.mk none (.mk (.method recv f [.mk none arg]) a),.mk none target]) s)) :
    Framed c recv ∧ Framed c arg ∧ Framed c target := by
  obtain ⟨_,_,_,_,eq,probe,last⟩ := seen.stepsTo st
  cases eq
  obtain ⟨first,actual⟩ := probe.inputs .method
  exact ⟨first rfl,actual (.head _),last⟩

open _root_.Surface NamedDispatch BodyHistory in
/-- A call under two projections in a constant can be supplied by
another file. Resolve it there even when no callable owns the key. -/
theorem suppliedReceiver {c : BodyLimits.ScanCx} {callee : _root_.Surface.Path}
    {row : Check.ConstDef} {key : String} {outer inner : Ident}
    {a b loc sp : Span} {args : List _root_.Surface.Arg}
    {g : Graph} {m : String} {rs : BodyLimits.RequestRoots c.st} {n i err}
    {hist : History g m c.st} {phase : Phases hist}
    (visit : ConstantRows.Visit c.st phase.declared key row
      (.mk (.field (.mk (.field (.mk (.call (.mk (.path callee) sp) args) loc) inner) b) outer) a))
    (assigned : row.value = some
      (.mk (.field (.mk (.field (.mk (.call (.mk (.path callee) sp) args) loc) inner) b) outer) a))
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (lookup : CompoundLookup (PathVisit.home c key row) n (.call (.mk (.path callee) sp) args) loc err)
    (gap : Frontier err i (.job (PathVisit.home c key row) n
      (.value (.mk (.call (.mk (.path callee) sp) args) loc))))
    (bad : Child.run i (.job (PathVisit.home c key row) n
      (.value (.mk (.call (.mk (.path callee) sp) args) loc))) = .error err) :
    False := by
  have seen := constantFrame (c := PathVisit.home c key row) visit selected assigned rfl rfl
  exact Framed.noCall (seen.child (ChildVisit.trans ChildVisit.field ChildVisit.field))
    hc selected lookup gap bad

open _root_.Surface NamedDispatch in
/-- The same visit supplies both slots for the second domain, the
filter and the value. The value comes first in the source walk. -/
theorem filteredSlots {seq : Bool} {first : _root_.Surface.Binder} {pat : _root_.Surface.Pattern}
    {dom keep value : _root_.Surface.Expr} {s loc : Span} :
    let root := _root_.Surface.Expr.mk (BinderVisit.collect seq value
      [first,.mk pat (.in_ dom) loc] (some keep)) s
    ChildVisit root dom ∧ ChildVisit root keep ∧ ChildVisit root value := by
  obtain ⟨ds,project,filter⟩ := BinderVisit.collection (seq := seq) (s := s)
    (bs := [first,.mk pat (.in_ dom) loc]) (e := value) (g := some keep)
  exact ⟨ChildVisit.binder (ds (.tail _ (.head _))),ChildVisit.binder (filter _ rfl),
    ChildVisit.binder project⟩

open _root_.Surface NamedDispatch in
/-- The tuple key is checked before leaving the binder scope.
The value is checked after installing the tuple components. -/
theorem tupleMapSlots {bs : List _root_.Surface.Binder} {xs : List _root_.Surface.Expr}
    {value : _root_.Surface.Expr} {s loc : Span} :
    let key := _root_.Surface.Expr.mk (.tuple xs) loc
    let root := _root_.Surface.Expr.mk (.mapOf key value bs) s
    ChildVisit root key ∧ ChildVisit root value := by
  obtain ⟨_,project,keyed⟩ := BinderVisit.map (s := s) (bs := bs) (e := value)
    (key := .mk (.tuple xs) loc)
  exact ⟨ChildVisit.binder (keyed xs rfl),ChildVisit.binder project⟩

open _root_.Surface NamedDispatch in
/-- Follow a sequence element in a sum domain and a membership
operand inside the sum block. Neither child needs a new visit. -/
theorem sumSlots {c : BodyLimits.ScanCx} {pat localPat : _root_.Surface.Pattern}
    {x y l r result : _root_.Surface.Expr} {s loc dom b m stmt : Span}
    (seen : Framed c (.mk (.quant .sum [.mk pat (.in_ (.mk (.seq [x,y]) dom)) loc]
      (.mk [.let_ localPat none (.mk (.binary .in_ l r) m) stmt] result b)) s)) :
    Framed c y ∧ Framed c l ∧ Framed c r ∧ Framed c result := by
  obtain ⟨ds,block⟩ := BinderVisit.quantified (q := .sum) (s := s)
    (bs := [.mk pat (.in_ (.mk (.seq [x,y]) dom)) loc])
    (body := .mk [.let_ localPat none (.mk (.binary .in_ l r) m) stmt] result b)
  have input := seen.child (ChildVisit.binder (ds (.head _)))
  obtain ⟨tail,locals⟩ := seen.quantified block
  obtain ⟨_,_,_,_,eq,_,member⟩ := locals _ (.head _)
  cases eq
  exact ⟨input.child (ChildVisit.item .seq (.tail _ (.head _))),
    member.child ChildVisit.membership.1,member.child ChildVisit.membership.2,tail⟩

open _root_.Surface in
/-- The second tuple child spends an extra unit. Child zero still has
one unit at this budget, while child one fails at its own span. -/
theorem tupleChildBudget {a : Cx} {s first second : Span} :
    PatternIssue a false 3 (.tuple [.bool,.bool])
      (.mk (.tuple [.mk (.bool true) first,.mk .wild second]) s) second (.limit .bodyFuel) :=
  .child .tuple (i := 1) (pat := .mk .wild second) (u := .bool)
    (.tail _ (.head _)) .spent

open _root_.Surface in
/-- A failed constructor lookup cannot be counted as a named limit. -/
theorem unresolvedPattern {a : Cx} {ty : Check.Ty} {path : _root_.Surface.Path} {s : Span}
    (absent : BodyLimits.constructorFields a ty path = none)
    (bad : BodyLimits.pattern a false 4 ty (.mk (.positional path []) s) = .error p) :
    p.kind = .missingRecord := by
  rw [BodyLimits.pattern] at bad
  simp only [absent] at bad
  cases bad
  rfl

open _root_.Surface in
theorem nestedGuard {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {before after : List _root_.Surface.Stmt} {x tail : _root_.Surface.Expr}
    {s first second guardSpan blockSpan : Span}
    (body : rs.next.fn.body = .mk (before ++ .requireLet
      (.mk (.tuple [.mk (.bool true) first,.mk .wild second]) s) x guardSpan :: after) tail blockSpan)
    (read : BodyLimits.typed (BodyLimits.Failure.rootCx st rs.next) x.sp = some (.tuple [.bool,.bool]))
    (cost : afterPrefix true before = 4)
    (selected : BodyLimits.roots st = .ok rs) : BodyLimits.scan st ≠ .ok () := by
  refine RequestLimit.rejects (s := second) (tag := .bodyFuel) (.guard .next body (.pattern read ?_)) selected
  rw [cost]
  exact tupleChildBudget

open _root_.Surface in
/-- One unit suffices for an immediate operand at a clean site. Sending
it through the general value path would reject it at zero fuel. -/
theorem immediateBoundary {c : BodyLimits.ScanCx} {d : Nat} {s : Span} {i : Int}
    (typed : BodyLimits.typed c s = some (.bv false 8)) (clean : BodyLimits.site c s = .ok ())
    (fits : BodyLimits.validLiteral c s (.int i) = true) :
    BodyLimits.Failure.expected (d+1) c 1 (.mk (.int i) s) = .ok () ∧
    BodyLimits.Failure.visit (d+1) c 0 (.value (.mk (.int i) s)) ≠ .ok () := by
  constructor
  · rw [BodyLimits.Failure.expectedSucc]
    simp only [BodyLimits.Failure.immediate,_root_.Surface.Expr.sp,_root_.Surface.Expr.k,
      typed,↓reduceIte,BodyLimits.immediateCheck,clean,BodyLimits.literalCheck,fits]
    rfl
  exact ValueLimit.rejects (.spent (Nat.zero_le _))

/-- Even when a suffix fails the scan, an absent guard observation
contradicts the recording and selection of the next action. -/
theorem missingGuardRead {p : Input} {rs : BodyLimits.RequestRoots p.st}
    {g : _root_.Surface.Graph} {m : String}
    {xs ys : List _root_.Surface.Stmt} {pat e s tail sp}
    (hc : _root_.Surface.Check.checkModel g m true = .ok p.st)
    (input : BodySound.InputFor p rs) (selected : BodyLimits.roots p.st = .ok rs)
    (body : rs.next.fn.body = .mk (xs ++ .requireLet pat e s :: ys) tail sp)
    (miss : BodyLimits.typed (BodyLimits.Failure.rootCx p.st rs.next) e.sp = none) :
    False := by
  have init : p.st.callables.get? rs.initial.key = some (.action [] rs.state) := by
    rw [input.initial]; exact input.initSig
  have next : p.st.callables.get? rs.next.key = some (.action [rs.state] rs.state) := by
    rw [input.next]; exact input.nextSig
  obtain ⟨_,_,_,_,_,read,_⟩ := RootAt.recordedGuard init next .next hc selected body
  exact nomatch (read.symm.trans miss)

/-- A missing lookup at any child of the recorded pattern would
contradict the actual checker traversal, even before a successful scan. -/
theorem missingGuardConstructor {p : Input} {rs : BodyLimits.RequestRoots p.st}
    {g : _root_.Surface.Graph} {m : String}
    {xs ys : List _root_.Surface.Stmt} {pat e s tail sp}
    (hc : _root_.Surface.Check.checkModel g m true = .ok p.st)
    (input : BodySound.InputFor p rs) (selected : BodyLimits.roots p.st = .ok rs)
    (body : rs.next.fn.body = .mk (xs ++ .requireLet pat e s :: ys) tail sp)
    {ty n loc}
    (read : BodyLimits.typed (BodyLimits.Failure.rootCx p.st rs.next) e.sp = some ty)
    (bad : PatternIssue (BodyLimits.Failure.rootCx p.st rs.next) false n ty pat loc .missingRecord) :
    False := by
  have init : p.st.callables.get? rs.initial.key = some (.action [] rs.state) := by
    rw [input.initial]; exact input.initSig
  have next : p.st.callables.get? rs.next.key = some (.action [rs.state] rs.state) := by
    rw [input.next]; exact input.nextSig
  obtain ⟨_,_,_,_,_,hit,_,_,_,_,known⟩ := RootAt.recordedGuard init next .next hc selected body
  cases Option.some.inj (hit.symm.trans read)
  exact known bad rfl

open _root_.Surface NamedDispatch in
/-- The second binder is followed by both a filter and a projection.
Deleting its pattern slot contradicts the committed visit, without any
assumption that the type-site scan succeeded. -/
theorem missingFilteredPattern {seq : Bool} {first : _root_.Surface.Binder}
    {pat : _root_.Surface.Pattern} {dom keep value : _root_.Surface.Expr}
    {s loc : Span} {c : BodyLimits.ScanCx}
    (seen : Framed c (.mk (BinderVisit.collect seq value
      [first,.mk pat (.in_ dom) loc] (some keep)) s))
    (miss : c.patTyRec c.unit pat.sp = none) : False := by
  obtain ⟨_,read⟩ := (seen.collectionPatterns (.tail _ (.head _))).present
  exact nomatch (read.symm.trans miss)

open _root_.Surface NamedDispatch in
/-- A single named key is not evaluated as an expression. Its binding
still carries a pattern type after the value and scope exit. -/
theorem missingMapPattern {c : BodyLimits.ScanCx} {p : _root_.Surface.Path}
    {dom : _root_.Surface.Domain} {pos sp key s : Span} {value : _root_.Surface.Expr}
    (seen : Framed c (.mk (.mapOf (.mk (.path p) key) value
      [.mk (.mk (.path p) sp) dom pos]) s))
    (miss : c.patTyRec c.unit sp = none) : False := by
  obtain ⟨_,read⟩ := (seen.mapPatterns (.head _)).present
  exact nomatch (read.symm.trans miss)

open _root_.Surface NamedDispatch in
theorem missingChoicePattern {c : BodyLimits.ScanCx} {s pos : Span}
    {pat : _root_.Surface.Pattern} {dom : _root_.Surface.Domain} {body : _root_.Surface.AnyBody}
    (slot : ActionSlot c (.mk (.any [.mk pat dom pos] body) s))
    (miss : c.patTyRec c.unit pat.sp = none) : False := by
  obtain ⟨_,read⟩ := (BinderPath.actionPatterns slot (.head _)).present
  exact nomatch (read.symm.trans miss)

open _root_.Surface NamedDispatch in
/-- For an action choice the clean pattern slot must contain the type
returned by this domain check, even for an ordinary callable. -/
theorem choicePatternType {c : BodyLimits.ScanCx} {s pos : Span}
    {pat : _root_.Surface.Pattern} {dom : _root_.Surface.Domain} {body : _root_.Surface.AnyBody}
    (slot : ActionSlot c (.mk (.any [.mk pat dom pos] body) s))
    (clean : BodyLimits.typeSite c pat.sp .pattern = .ok ()) :
    ∃ d start t a, (BinderPath.domainAt d false dom).run start = .ok (t,a) ∧
      c.patTyRec c.unit pat.sp = some t := by
  obtain ⟨d,start,loop,within⟩ := BinderPath.choice (Choices.trace slot)
  have split : [_root_.Surface.Binder.mk pat dom pos] = [] ++ [.mk pat dom pos] := rfl
  obtain ⟨_,_,_,_,_,pre,domain,_⟩ := loop.recorded (prior := []) (rest := [])
    (pat := pat) (dom := dom) (loc := pos) split
  exact ⟨_,_,_,_,domain,loop.read within (prior := []) (rest := [])
    (pat := pat) (dom := dom) (loc := pos) split pre domain clean⟩

open _root_.Surface in
/-- The second quantifier binder remains readable across all later
declarations, including a specialized write at an ordinary site. -/
theorem endpointSecondBinder {c : BodyLimits.ScanCx} {cut : Check.St} {q first p dom loc body s}
    (seen : EndpointValue c cut (.mk (.quant q [first,.mk p dom loc] body) s)) :
    ∃ t, c.patTyRec c.unit p.sp = some t := by
  obtain ⟨_,entry,keep⟩ := seen.patternEntry
  obtain ⟨_,_,_,_,path,known,suffix⟩ := entry.quantifierPath
  have sites := (path.loop known suffix).sites
  exact earlierPattern keep (sites (p := p) (dom := dom) (pos := loc) (by simp)).present

open _root_.Surface in
/-- An action under a bound can be reached through a nested probe.
It cannot be a value leaf in the original writer's interval. -/
theorem endpointActionBoundary {g : Graph} {model : String} {c a : BodyLimits.ScanCx}
    {rs : BodyLimits.RequestRoots c.st} {key e u adj} {err : BodyLimits.Problem}
    {n i j f : Nat} {action : _root_.Surface.Expr}
    (hc : Check.checkModel g model true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j (.job a f (.action action)))
    (gap : Frontier err j (.job a f (.action action))) :
    NameBoundary g model (endpoint c key u) i j (.job a f (.action action)) := by
  obtain ⟨_,_,_,_,run⟩ := path.endpointRun hc stored gap
  rcases (run.selectedValue selected).route hc selected path gap with ⟨_,_,eq,_⟩ | out
  · cases eq
  exact out

open _root_.Surface in
/-- A repeated receiver supplies just its final root slot. An action
probe can visit this map twice without a frame for its children. -/
theorem repeatedMapLookup {g : Graph} {model : String} {c : BodyLimits.ScanCx}
    {rs : BodyLimits.RequestRoots c.st} {key value : _root_.Surface.Expr}
    {bs : List _root_.Surface.Binder} {s : Span} {err : BodyLimits.Problem} {n j : Nat}
    (twice : StatementSlot.Replayed c (.mk (.mapOf key value bs) s))
    (hc : Check.checkModel g model true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (gap : Frontier err j (.job c n (.value (.mk (.mapOf key value bs) s))))
    (bad : Child.run j (.job c n (.value (.mk (.mapOf key value bs) s))) = .error err) : False := by
  obtain ⟨_,member | ⟨_,_,_,eq,_⟩⟩ := (twice.lookup hc gap bad).dispatch hc selected
  · cases member
  contradiction

open _root_.Surface NamedDispatch in
/-- A second binder shadows the first under a fresh function name.
Only a constant assignment can lack a callable owner. -/
theorem shadowedPatternType {seq : Bool} {first : _root_.Surface.Binder}
    {pat : _root_.Surface.Pattern} {dom value : _root_.Surface.Expr}
    {s pos : Span} {c : BodyLimits.ScanCx} {visit : BodyLimits.ValueVisit} {n : Nat}
    (seen : Framed c (.mk (BinderVisit.collect seq value
      [first,.mk pat (.in_ dom) pos] none) s))
    (scan : BodyQuant.BinderScan c visit n (.mk pat (.in_ dom) pos))
    (name scope : String) :
    let cx := ({ c.toCx with fn := scope } : Cx).bind name
    ∃ d b t a m, (Check.valueDomainAt d dom none seq).run b = .ok (t,a) ∧
      (Check.notePat pat.sp t).run a = .ok ((),m) ∧ BodyHistory.Pass.During m c.st ∧
      (m.within = none ∨ cx.patTyRec cx.unit pat.sp = some t) := by
  obtain ⟨_,_,_,_,path,known,later⟩ := seen.comprehensionPath
  obtain ⟨_,_,_,_,hit,_,note,record,post⟩ := path.valueWrite (prior := [first])
    (rest := []) (pat := pat) (e := dom) (loc := pos) rfl known later
  refine ⟨_,_,_,_,_,hit,note,post,?_⟩
  rcases record.origin with outside | owner
  · exact .inl outside
  right
  exact (record.checked (cx := ({ c.toCx with fn := scope } : Cx).bind name)
    post owner rfl note scan).1

open _root_.Surface BodyHistory NamedDispatch in
/-- The second binder shares the caller's lookup key, even when its
assignment lives in a different file. No callable owns the actual write. -/
theorem assignedSecondPattern {g : Graph} {model : String} {st : Check.St}
    {hist : History g model st} {phase : Phases hist} {key : String} {row : Check.ConstDef}
    {rs : BodyLimits.RequestRoots st} {idx : Nat} {q : BodyHistory.Block}
    {first : _root_.Surface.Binder} {dom value keep : _root_.Surface.Expr} {s pos : Span}
    {pat : _root_.Surface.Pattern} {c : BodyLimits.ScanCx}
    (visit : ConstantRows.Visit st phase.declared key row
      (.mk (.setOf value [first,.mk pat (.in_ dom) pos] (some keep)) s))
    (selected : BodyLimits.roots st = .ok rs)
    (assigned : row.value = some (.mk (.setOf value [first,.mk pat (.in_ dom) pos] (some keep)) s))
    (caller : At hist idx q) (state : c.st = st) (owner : c.key = q.key)
    (clean : BodyLimits.typeSite (PathVisit.home c key row) pat.sp .pattern = .ok ()) :
    ∃ d b t a m, (Check.valueDomainAt d dom none false).run b = .ok (t,a) ∧
      (Check.notePat pat.sp t).run a = .ok ((),m) ∧ m.within = none ∧
      (PathVisit.home c key row).patTyRec row.valueUnit pat.sp = some t := by
  obtain ⟨_,_,_,_,_,hit,note,empty,_,read⟩ := constantCollectionRead
    (c := PathVisit.home c key row) (seq := false) (prior := [first]) (rest := [])
    (e := value) (filter := some keep) (pat := pat) (dom := .in_ dom) (loc := pos)
    (bs := [first,.mk pat (.in_ dom) pos]) (s := s) visit selected assigned caller state owner rfl rfl clean
  exact ⟨_,_,_,_,_,hit,note,empty,read⟩

open _root_.Surface BodyHistory NamedDispatch in
/-- Single-key maps bypass the general binder loop. A competing
specialized write for their key is impossible before any scan. -/
theorem assignedMapShadow {g : Graph} {model : String} {st : Check.St}
    {hist : History g model st} {phase : Phases hist} {key : String} {row : Check.ConstDef}
    {rs : BodyLimits.RequestRoots st} {idx : Nat} {q : BodyHistory.Block}
    {p : _root_.Surface.Path} {dom : _root_.Surface.Domain} {value : _root_.Surface.Expr}
    {s pos sp name : Span} {other : Check.Ty}
    (visit : ConstantRows.Visit st phase.declared key row
      (.mk (.mapOf (.mk (.path p) name) value [.mk (.mk (.path p) sp) dom pos]) s))
    (selected : BodyLimits.roots st = .ok rs)
    (assigned : row.value = some (.mk (.mapOf (.mk (.path p) name) value
      [.mk (.mk (.path p) sp) dom pos]) s))
    (caller : At hist idx q)
    (shadow : st.monoPat.get? (q.key,row.valueUnit,sp.lo,sp.hi) = some other) : False := by
  obtain ⟨_,mem,hit⟩ := Option.bind_eq_some_iff.mp caller.position
  have site := PatternSite.map (key := .mk (.path p) name) (e := value) (s := s)
    (pat := .mk (.path p) sp) (dom := dom) (loc := pos) (bs := [.mk (.mk (.path p) sp) dom pos]) (.head _)
  exact nomatch shadow.symm.trans (visit.patternAbsent selected assigned site.cost (List.mem_of_getElem? mem) hit)

open _root_.Surface NamedDispatch in
/-- For a one-name choice, even a local layout or size failure cannot
be a missing record. No premise about the selected pattern type. -/
theorem choiceNameGap {c : BodyLimits.ScanCx} {s sp loc pos : Span}
    {p : _root_.Surface.Path} {dom : _root_.Surface.Domain} {body : _root_.Surface.AnyBody} {g m}
    (hc : Check.checkModel g m true = .ok c.st)
    (slot : ActionSlot c (.mk (.any [.mk (.mk (.path p) sp) dom pos] body) s))
    (gap : Requirements.BinderGap c [.mk (.mk (.path p) sp) dom pos] loc) : False := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  apply (BinderPath.actionPatterns slot).patternOnly (BodyHistory.Index.recorded history) gap
  intro pat domain atSite t depth hit _ _ why
  cases List.mem_singleton.mp hit
  cases why with
  | child fs _ _ => cases fs

open _root_.Surface in
/-- The first constructor has no fields. The second reaches a range
through the option payload, with two units left for its lower bound. -/
theorem optionLowerKey {c : BodyLimits.ScanCx} {sp : Span} {lo hi : String} {g m}
    (hc : Check.checkModel g m true = .ok c.st)
    (read : c.patTyRec c.unit sp = some (.option (.range lo hi)))
    (missing : c.st.boundExprs.get? lo = none) : False := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  have inv := BodyHistory.Index.recorded history
  apply Sizing.retained (c := c) inv.types 9 .typeDom _ (recordedPattern inv read)
    (key := lo) (fuel := 2) _ missing
  have absent : lo ∉ c.st.boundExprs := by simpa using missing
  simp [Sizing.ofType, BodyLimits.ctors, Sizing.fold, Sizing.product, Sizing.next,
    Sizing.interval, Sizing.bound, Sizing.count, absent, BodyLimits.cap, maxTyVals]

open _root_.Surface NamedDispatch in
/-- The second component of a later binder contains a positional
constructor. Even an otherwise well-recorded loop cannot accept it. -/
theorem nestedConstructorBinder {c : BodyLimits.ScanCx} {d seq start} {first : _root_.Surface.Binder}
    {dom : _root_.Surface.Domain} {pos outer inner wild loc : Span} {p : _root_.Surface.Path}
    (loop : BinderPath.Loop c d seq [first, .mk (.mk (.tuple [.mk .wild wild,
      .mk (.tuple [.mk (.positional p []) loc]) inner]) outer) dom pos] start) : False := by
  have bad : PatternIssue c true 8 (.tuple [.bool,.tuple [.bool]])
      (.mk (.tuple [.mk .wild wild,.mk (.tuple [.mk (.positional p []) loc]) inner]) outer)
      loc .missingRecord :=
    .child .tuple (i := 1) (u := .tuple [.bool])
      (pat := .mk (.tuple [.mk (.positional p []) loc]) inner) (.tail _ (.head _))
      (.child .tuple (i := 0) (u := .bool) (pat := .mk (.positional p []) loc)
        (.head _) (.positional rfl))
  exact loop.checkedPatterns.known (.tail _ (.head _)) bad

open _root_.Surface in
/-- An arbitrary inner pattern needs no extra lookup premise at an
action choice. The checker visit supplies its nested binding proof. -/
theorem nestedChoiceGap {c : BodyLimits.ScanCx} {pos s loc outer inner : Span}
    {p : _root_.Surface.Pattern} {dom : _root_.Surface.Domain} {body : _root_.Surface.AnyBody} {g m}
    (hc : Check.checkModel g m true = .ok c.st)
    (trace : Choices.Trace c [.mk (.mk (.tuple [.mk (.tuple [p]) inner]) outer) dom pos] body s)
    (gap : Requirements.BinderGap c [.mk (.mk (.tuple [.mk (.tuple [p]) inner]) outer) dom pos] loc) :
    False :=
  trace.noGap hc gap

open _root_.Surface in
/-- A shared key read from another specialization still identifies
the original expression visit, in the writer's unit and owner. -/
theorem borrowedEndpoint {c : BodyLimits.ScanCx} {g m u adj key} {e : _root_.Surface.Expr}
    {i n j leaf err}
    (hc : Check.checkModel g m true = .ok c.st)
    (hit : c.st.boundExprs.get? key = some (e,u,adj))
    (named : c.st.boundOwner key ≠ "") (other : c.key ≠ c.st.boundOwner key)
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j leaf)
    (gap : Frontier err j leaf) :
    ∃ d b z v, EndpointRun (endpoint c key u) key e d b z v ∧ b.cur = u ∧
      b.within = some (c.st.boundOwner key) ∧ b.within ≠ some c.key ∧
      BodyHistory.Slots.Write e z := by
  obtain ⟨d,b,z,v,run⟩ := path.endpointRun hc hit gap
  have owner := (run.specialized named).2
  exact ⟨_,_,_,_,run,run.unit,owner,fun eq => other (Option.some.inj (eq.symm.trans owner)),
    run.recorded.1⟩

/-- A key visible before the visit has its own first writer and
retains its payload through the check of this endpoint. -/
theorem earlierEndpoint {c key e d b z v earlier payload}
    (run : EndpointRun c key e d b z v) (first : b.boundExprs.get? earlier = some payload) :
    earlier ≠ key ∧ BodyHistory.Index.FirstWrite b earlier payload (b.boundNames.get? earlier) ∧
      z.boundExprs.get? earlier = some payload := by
  refine ⟨?_,run.valid.entries _ _ first,(run.progress.bounds _ _ first).1⟩
  rintro rfl
  exact nomatch first.symm.trans run.absent

/-- Even if a specialized lookup would mask the fallback, the ordinary
recording itself still exists after both pending queues. -/
theorem ordinaryEndpointSlot {c key e d b z v}
    (run : EndpointRun c key e d b z v) (ordinary : (z.inMono || z.synthetic) = false) :
    CheckedValue c e ∧ c.st.tyAt.get? (c.unit,e.sp.lo,e.sp.hi) ≠ none := by
  exact ⟨run.checkedValue,run.ordinary ordinary⟩

open _root_.Surface in
/-- A named writer cannot be satisfied by an ordinary slot at the
same span. This also exercises the scanner's lookup under a shared key. -/
theorem specializedEndpointSlot {c : BodyLimits.ScanCx} {g m key u adj e}
    (hc : Check.checkModel g m true = .ok c.st)
    (hit : c.st.boundExprs.get? key = some (e,u,adj))
    (nonlit : ∀ i sp, e ≠ .mk (.int i) sp)
    (named : c.st.boundOwner key ≠ "") :
    CheckedValue (endpoint c key u) e ∧
      c.st.monoTy.get? (c.st.boundOwner key,u,e.sp.lo,e.sp.hi) ≠ none := by
  obtain ⟨_,_,_,_,run⟩ := endpointRun hc hit nonlit
  exact ⟨run.checkedValue,run.named named⟩

/-- The default text cannot turn an absent owner into an installed
empty-string key. Check the specialized table directly. -/
theorem emptyEndpointOwner {c key e d b z v}
    (run : EndpointRun c key e d b z v)
    (on : (z.inMono || z.synthetic) = true) (empty : c.key = "") :
    z.within = some "" ∧ c.st.monoTy.get? ("",c.unit,e.sp.lo,e.sp.hi) ≠ none := by
  have stored := run.occupied
  rw [on,empty] at stored
  exact ⟨(run.owned on).trans (congrArg some empty),stored⟩

open _root_.Surface in
/-- Selection need not supply a caller key or a separate mode witness
to enter a failed endpoint. -/
theorem failedEndpointValue {c : BodyLimits.ScanCx} {g m u adj key i n j leaf err e}
    (hc : Check.checkModel g m true = .ok c.st)
    (hit : c.st.boundExprs.get? key = some (e,u,adj))
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j leaf)
    (gap : Frontier err j leaf) : CheckedValue (endpoint c key u) e := by
  obtain ⟨_,_,_,_,run⟩ := path.endpointRun hc hit gap
  exact run.checkedValue

/-- A named endpoint cannot revert from Nat to an earlier integer
observation or satisfy its read from an unrelated ordinary entry. -/
theorem stableNatEndpoint {c key e d b z v}
    (run : EndpointRun c key e d b z v) (ok : BodyLimits.site c.toCx e.sp = .ok ())
    (named : c.key ≠ "") (nat : v.ty = .nat) : BodyLimits.typed c.toCx e.sp = some .nat := by
  have on := PathVisit.exprOwner run.checked
  have mode := (Prod.mk.inj on).2.trans (run.specialized named).1
  rcases run.specializedAgreement ok mode with same | ⟨bad,_⟩
  · rw [nat] at same; exact same
  rw [nat] at bad
  contradiction

open _root_.Surface in
#eval show IO Unit from do
  let start : Check.St := { units := #[default], model := default, record := true }
  let slot (st : Check.St) (x : _root_.Surface.Expr) := st.tyAt.get? (0,x.sp.lo,x.sp.hi)
  let num (i : Nat) := _root_.Surface.Expr.mk (.int 1) ⟨i,i+1⟩
  let sum (i : Nat) :=
    let left := _root_.Surface.Expr.mk (.binary .add (num i) (num (i+2))) ⟨i,i+3⟩
    _root_.Surface.Expr.mk (.binary .add left (num (i+4))) ⟨i,i+5⟩
  -- A range annotation runs before the initializer. The later
  -- initializer has its own scope and the outer tail runs last.
  let ann := _root_.Surface.TypeExpr.mk (.range (num 12) (sum 16) true) ⟨12,21⟩
  let first := _root_.Surface.Stmt.let_ (.mk .wild ⟨9,10⟩) (some ann) (sum 24) ⟨5,30⟩
  let inner := _root_.Surface.Stmt.let_ (.mk .wild ⟨42,43⟩) none (sum 46) ⟨38,52⟩
  let rhs := _root_.Surface.Expr.mk (.block (.mk [inner] (sum 54) ⟨37,60⟩)) ⟨37,60⟩
  let second := _root_.Surface.Stmt.let_ (.mk .wild ⟨34,35⟩) none rhs ⟨31,61⟩
  let block := _root_.Surface.Expr.mk (.block (.mk [first,second] (sum 62) ⟨4,68⟩)) ⟨4,68⟩
  let (_,body) ← IO.ofExcept ((Check.exprBodyAt 60 block (some .int)).run start |>.mapError (·.msg))
  unless (slot body block).isNone && slot body rhs == some .int && slot body (num 12) == some .int do
    throw <| IO.userError "block scope lost the inner visit or stamped its own wrapper"
  for i in [16,24,46,54,62] do
    unless [i,i+2,i+4].all (fun j => slot body (num j) == some .int) &&
        slot body (sum i) == some .int && (body.tyAt.get? (0,i,i+3)).isNone do
      throw <| IO.userError s!"wrong operand or skipped prefix in block at {i}"
  -- With no expected type, the nonempty sequence supplies the seed.
  -- Move it between the first row, the later row and the peeled else.
  for seed in [0,1,2] do
    let row (j i : Nat) := _root_.Surface.Expr.mk
      (.seq (if j == seed then [sum (i+1)] else [])) ⟨i,i+7⟩
    let g := _root_.Surface.Expr.mk (.bool true) ⟨73,77⟩
    let h := _root_.Surface.Expr.mk (.bool false) ⟨96,101⟩
    let yes := _root_.Surface.Block.mk [] (row 0 79) ⟨78,87⟩
    let later := _root_.Surface.Block.mk [] (row 1 103) ⟨102,111⟩
    let last := _root_.Surface.Expr.mk (.block (.mk [] (row 2 114) ⟨113,122⟩)) ⟨113,122⟩
    let nested := _root_.Surface.Expr.mk (.if_ h later (some last)) ⟨93,122⟩
    let root := _root_.Surface.Expr.mk (.if_ g yes (some nested)) ⟨70,122⟩
    let (_,out) ← IO.ofExcept ((Check.exprBodyAt 60 root none).run start |>.mapError (·.msg))
    unless [g,h].all (fun x => slot out x == some .bool) &&
        [row 0 79,row 1 103,row 2 114,nested].all (fun x => slot out x == some (.seq .int)) &&
        (slot out root).isNone && (slot out last).isNone do
      throw <| IO.userError s!"incorrect guard, branch or final stamp with seed {seed}"
    let i := [80,104,115][seed]!
    unless slot out (sum i) == some .int && (out.tyAt.get? (0,i,i+3)).isNone do
      throw <| IO.userError s!"missing seed or spurious arithmetic prefix at {i}"
  IO.println "Checked operand writes in scoped lets, inference seeds and nested conditional stamps"
  for seed in [0,1] do
    let row (j i : Nat) := _root_.Surface.Expr.mk
      (.seq (if j == seed then [sum (i+1)] else [])) ⟨i,i+7⟩
    let arms : List _root_.Surface.Arm := [
      .mk (.mk (.int 0) ⟨140,141⟩) (row 0 144) ⟨140,151⟩,
      .mk (.mk (.path ⟨[⟨"y",153,154⟩],⟨153,154⟩⟩) ⟨153,154⟩) (row 1 157) ⟨153,164⟩]
    let root := _root_.Surface.Expr.mk (.match_ (sum 132) arms) ⟨125,166⟩
    let (found,_) ← IO.ofExcept (((List.range 2).findM? (ValueArms.infer (ValueArms.plain arms))).run
      start |>.mapError (·.msg))
    let (_,out) ← IO.ofExcept ((Check.exprBodyAt 60 root none).run start |>.mapError (·.msg))
    unless found == some seed && (slot out root).isNone &&
        [row 0 144,row 1 157].all (fun e => slot out e == some (.seq .int)) do
      throw <| IO.userError s!"incorrect match inference or arm types with seed {seed}"
    for i in [132,if seed == 0 then 145 else 158] do
      unless slot out (sum i) == some .int && (out.tyAt.get? (0,i,i+3)).isNone &&
          [i,i+2,i+4].all (fun j => slot out (num j) == some .int) do
        throw <| IO.userError s!"incorrect match operand or skipped prefix at {i}"
  -- Resolve the alias only when checking the qualified constructor.
  -- Obtain the scrutinee type independently, leaving the input cache cold.
  let bounds := _root_.Surface.TypeExpr.mk (.range (num 180) (sum 184) true) ⟨180,189⟩
  let target := _root_.Surface.TypeExpr.mk
    (.path ⟨[⟨"Option",173,179⟩],⟨173,179⟩⟩ [bounds]) ⟨173,190⟩
  let cold := {start with names := start.names.insert "R" (.alias target 0)}
  let (ty,_) ← IO.ofExcept ((Check.tyAt 60 target).run cold |>.mapError (·.msg))
  let (_,initial) ← IO.ofExcept ((Check.bind "x" ty).run cold |>.mapError (·.msg))
  let x := _root_.Surface.Expr.mk (.path ⟨[⟨"x",200,201⟩],⟨200,201⟩⟩) ⟨200,201⟩
  let pat := _root_.Surface.Pattern.mk
    (.path ⟨[⟨"R",204,205⟩,⟨"None",207,211⟩],⟨204,211⟩⟩) ⟨204,211⟩
  let arms : List _root_.Surface.Arm := [.mk pat (num 215) ⟨204,216⟩,
    .mk (.mk .wild ⟨218,219⟩) (num 223) ⟨218,224⟩]
  let root := _root_.Surface.Expr.mk (.match_ x arms) ⟨194,226⟩
  let (_,out) ← IO.ofExcept ((Check.exprBodyAt 60 root none).run initial |>.mapError (·.msg))
  unless (slot initial (sum 184)).isNone && out.aliasTys.get? "R" == some ty &&
      slot out (sum 184) == some .int && (out.tyAt.get? (0,184,187)).isNone do
    throw <| IO.userError "qualified pattern lost its alias endpoint or stamped a skipped prefix"
  IO.println "Checked match scrutinee, reordered arms and qualified pattern endpoint writes"
  -- The second alternative binds y in a temporary scope before forcing
  -- Relay = leaf::R. Even in a specialized caller, the declaration owns
  -- its endpoint. A hit at the terminal alias skips the entire target.
  let main := { (default : Check.SrcUnit) with uses := [("leaf",1)] }
  let leaf := { (default : Check.SrcUnit) with pre := "leaf::" }
  let relay := _root_.Surface.TypeExpr.mk
    (.path ⟨[⟨"leaf",232,236⟩,⟨"R",238,239⟩],⟨232,239⟩⟩ []) ⟨232,239⟩
  let setup := {start with
    units := #[main,leaf]
    names := (start.names.insert "Relay" (.alias relay 0)).insert "leaf::R" (.alias target 1)}
  let (inner,_) ← IO.ofExcept ((Check.tyAt 60 target).run {setup with cur := 1} |>.mapError (·.msg))
  let localPat (i : Nat) := _root_.Surface.Pattern.mk
    (.path ⟨[⟨"y",i,i+1⟩],⟨i,i+1⟩⟩) ⟨i,i+1⟩
  let direct := _root_.Surface.Pattern.mk
    (.path ⟨[⟨"None",245,249⟩],⟨245,249⟩⟩) ⟨245,249⟩
  let via := _root_.Surface.Pattern.mk
    (.path ⟨[⟨"Relay",257,262⟩,⟨"None",264,268⟩],⟨257,268⟩⟩) ⟨257,268⟩
  let alt := _root_.Surface.Pattern.mk (.or [
    .mk (.tuple [localPat 242,direct]) ⟨241,250⟩,
    .mk (.tuple [localPat 254,via]) ⟨253,269⟩]) ⟨241,269⟩
  for cached in [false,true] do
    let caller := {setup with
      within := some "G<Int>::test", inMono := true
      aliasTys := if cached then setup.aliasTys.insert "leaf::R" inner else setup.aliasTys}
    let (_,done) ← IO.ofExcept ((Check.patternAt 60 alt (.tuple [.int,inner]) none).run caller
      |>.mapError (·.msg))
    unless done.aliasTys.get? "Relay" == some inner && done.aliasTys.get? "leaf::R" == some inner &&
        done.cur == 0 && done.inMono && done.within == caller.within &&
        done.tyAt.get? (1,184,189) == (if cached then none else some .int) &&
        (done.tyAt.get? (1,184,187)).isNone && (slot done (sum 184)).isNone && done.monoTy.isEmpty do
      throw <| IO.userError s!"wrong declaration owner or cache behavior in pattern (cached={cached})"
  IO.println "Checked scoped pattern alias writes across units on cache miss and hit"
  -- The generic argument, shorthand constant, explicit value and
  -- spread each contain a different flattened arithmetic chain.
  let param := _root_.Surface.TypeExpr.mk (.path ⟨[⟨"T",291,292⟩],⟨291,292⟩⟩ []) ⟨291,292⟩
  let intTy (i : Nat) := _root_.Surface.TypeExpr.mk
    (.path ⟨[⟨"Int",i,i+3⟩],⟨i,i+3⟩⟩ []) ⟨i,i+3⟩
  let cell : _root_.Surface.StructItem :=
    ⟨⟨"Cell",277,281⟩,[⟨"T",282,283⟩],
      [⟨⟨"a",288,289⟩,param,⟨288,292⟩⟩,⟨⟨"K",294,295⟩,intTy 297,⟨294,300⟩⟩,
       ⟨⟨"b",302,303⟩,intTy 305,⟨302,308⟩⟩],[],⟨270,310⟩⟩
  let range (i : Nat) := _root_.Surface.TypeExpr.mk (.range (num i) (sum (i+4)) true) ⟨i,i+9⟩
  let k : Check.ConstDef := ⟨⟨⟨"K",318,319⟩,range 320,none,⟨312,330⟩⟩,0,none,0,false⟩
  let recordState := {start with
    consts := start.consts.insert "K" k
    genericStructs := start.genericStructs.insert "Cell" (cell,0)}
  let spread := _root_.Surface.Expr.mk (.struct ⟨[⟨"Cell",373,377⟩],⟨373,377⟩⟩ []
    [(⟨"b",380,381⟩,some (sum 383)),(⟨"K",390,391⟩,some (num 393)),
     (⟨"a",396,397⟩,some (num 399))] none) ⟨373,401⟩
  let update := _root_.Surface.Expr.mk (.struct ⟨[⟨"Cell",334,338⟩],⟨334,338⟩⟩ [range 341]
    [(⟨"K",354,355⟩,none),(⟨"b",358,359⟩,some (sum 361))] (some spread)) ⟨334,403⟩
  let (_,out) ← IO.ofExcept ((Check.exprBodyAt 60 update none).run recordState |>.mapError (·.msg))
  unless slot out spread == some (.def_ 0) && (slot out update).isNone &&
      out.constTys.contains "K" && (out.tyAt.get? (0,354,355)).isNone do
    throw <| IO.userError "missing record spread or unexpected expression stamp for shorthand"
  for i in [345,324,361,383] do
    unless slot out (sum i) == some .int && (out.tyAt.get? (0,i,i+3)).isNone &&
        [i,i+2,i+4].all (fun j => slot out (num j) == some .int) do
      throw <| IO.userError s!"missing record operand or spurious prefix at {i}"
  let variant := _root_.Surface.Expr.mk (.struct
    ⟨[⟨"R",410,411⟩,⟨"None",413,417⟩],⟨410,417⟩⟩ [] [] none) ⟨410,420⟩
  let (_,tagged) ← IO.ofExcept ((Check.exprBodyAt 60 variant none).run cold |>.mapError (·.msg))
  let some (.ctor owner 0) := tagged.resAt.get? (0,410,417)
    | throw <| IO.userError "missing final qualified constructor recording"
  unless owner == ty && slot tagged (sum 184) == some .int &&
      (tagged.tyAt.get? (0,184,187)).isNone && (slot tagged variant).isNone do
    throw <| IO.userError "incorrect alias endpoint or variant wrapper stamp"
  IO.println "Checked generic record, shorthand constant, explicit field, spread and variant writes"
  let some owner := out.types[0]? | throw <| IO.userError "missing Cell instance"
  let getter := owner.name ++ "::extra"
  let member := owner.name ++ "::put"
  let fieldState := {recordState with derived := [(0,"extra",getter,.int)]}
  for (name,expected) in [("b",none),("extra",some (Check.Res.fn getter))] do
    let access := _root_.Surface.Expr.mk (.field update ⟨name,425,430⟩) ⟨334,430⟩
    let (_,st) ← IO.ofExcept ((Check.exprBodyAt 60 access none).run fieldState |>.mapError (·.msg))
    unless slot st update == some (.def_ 0) && slot st (sum 383) == some .int &&
        (st.tyAt.get? (0,383,386)).isNone && (st.tyAt.get? (0,425,430)).isNone &&
        st.resAt.get? (0,425,430) == expected do
      throw <| IO.userError s!"field {name} changed receiver stamps or chose the wrong getter"
  let arg := sum 438
  let call := _root_.Surface.Expr.mk (.method update ⟨"put",432,435⟩ [.mk none arg]) ⟨334,444⟩
  let ps : List Check.Ty := [.def_ 0,.int]
  let methodState := {recordState with callables := start.callables.insert member (.fn ps .int)}
  let (none,probe) ← IO.ofExcept ((Check.actionCallAt 60 call).run methodState |>.mapError (·.msg))
    | throw <| IO.userError "value method unexpectedly resolved as an action"
  unless slot probe update == some (.def_ 0) && slot probe (sum 383) == some .int &&
      (probe.tyAt.get? (0,383,386)).isNone && (slot probe arg).isNone &&
      (probe.resAt.get? (0,432,435)).isNone do
    throw <| IO.userError "negative probe lost a receiver write or entered a value argument"
  let (_,value) ← IO.ofExcept ((Check.exprBodyAt 61 call none).run probe |>.mapError (·.msg))
  let actionState := {recordState with callables := start.callables.insert member (.action ps (.def_ 0))}
  let (some _,action) ← IO.ofExcept ((Check.actionCallAt 60 call).run actionState |>.mapError (·.msg))
    | throw <| IO.userError "missing action dispatch"
  for st in [value,action] do
    unless slot st update == some (.def_ 0) && slot st (sum 383) == some .int &&
        slot st arg == some .int && (st.tyAt.get? (0,383,386)).isNone &&
        (st.tyAt.get? (0,438,441)).isNone && (slot st call).isNone &&
        st.resAt.get? (0,432,435) == some (.fn member) do
      throw <| IO.userError "method dispatch lost a receiver or argument, or stamped a skipped prefix"
  IO.println "Checked stored and derived fields, action receivers and value retry after a negative probe"
  -- Resolving a generic implementation can enter its return type even
  -- when the probe subsequently discovers that put is a value method.
  for isAction in [false,true] do
    let put : _root_.Surface.FnItem := ⟨false,if isAction then .action else .fn,
      ⟨"put",480,483⟩,some ⟨.move,484,488⟩,
      [.mk ⟨"n",490,491⟩ (intTy 493) ⟨490,496⟩],range 500,
      .mk [] (num 512) ⟨510,514⟩,⟨477,514⟩,[]⟩
    let imp : _root_.Surface.ImplItem := ⟨[⟨"A",458,459⟩],[],none,[],⟨"Cell",461,465⟩,
      [.mk (.path ⟨[⟨"A",466,467⟩],⟨466,467⟩⟩ []) ⟨466,467⟩],[put],⟨452,516⟩⟩
    -- Give the type argument, declaration field, result and value
    -- argument disjoint chains. Only the first two belong to instantiation.
    let bounded := {cell with fields := [⟨⟨"a",596,597⟩,range 602,⟨596,611⟩⟩]}
    let base := {start with
      genericStructs := start.genericStructs.insert "Cell" (bounded,0)
      genericImpls := .ofList [("Cell",[(0,{imp with items := [{put with selfParam := none}]})])]}
    let head := _root_.Surface.Expr.mk
      (.genericPath ⟨[⟨"Cell",612,616⟩],⟨612,616⟩⟩ [range 620] (some ⟨"put",632,635⟩)) ⟨612,635⟩
    let applied := _root_.Surface.Expr.mk (.call head [.mk none (sum 642)]) ⟨612,648⟩
    let probe := Check.actionCallAt 60 applied
    let value := Check.exprBodyAt 61 applied none
    let (selected,first) ← IO.ofExcept (probe.run base |>.mapError (·.msg))
    let some row := first.types[0]? | throw <| IO.userError "generic probe skipped instantiation"
    let key := row.name ++ "::put"
    let check (st : Check.St) (fresh entered : Bool) : IO Unit := do
      unless st.types.size == 1 && st.pending.map (·.key) == [key] &&
          slot st (sum 624) == some .int && (slot st head).isNone && (slot st applied).isNone &&
          slot st (sum 606) == (if fresh then some .int else none) &&
          slot st (sum 504) == (if fresh then some .int else none) &&
          slot st (sum 642) == (if entered then some .int else none) &&
          st.resAt.get? (0,612,616) == (if entered then some (.fn key) else none) &&
          [624,606,504,642].all (fun i => (st.tyAt.get? (0,i,i+3)).isNone) do
        throw <| IO.userError s!"wrong generic writes (action={isAction}, fresh={fresh}, entered={entered})"
    unless selected.isSome == isAction do throw <| IO.userError "wrong generic probe result"
    check first true isAction
    let cached := {first with tyAt := {}, resAt := {}}
    let (retry,replayed) ← IO.ofExcept (probe.run cached |>.mapError (·.msg))
    unless retry.isSome == isAction do throw <| IO.userError "generic probe changed on cache hit"
    check replayed false isAction
    if !isAction then
      let (_,direct) ← IO.ofExcept (value.run base |>.mapError (·.msg))
      let (_,afterProbe) ← IO.ofExcept (value.run cached |>.mapError (·.msg))
      check direct true true
      check afterProbe false true
    let fresh := {recordState with genericImpls := .ofList [("Cell",[(0,imp)])]}
    let (result,first) ← IO.ofExcept ((Check.actionCallAt 60 call).run fresh |>.mapError (·.msg))
    unless result.isSome == isAction && (slot first arg).isSome == isAction &&
        (first.resAt.get? (0,432,435)).isSome == isAction &&
        slot first (sum 504) == some .int && (first.tyAt.get? (0,504,507)).isNone &&
        first.pending.map (·.key) == [member] do
      throw <| IO.userError s!"wrong registration or argument write on first probe (action={isAction})"
    -- Erasing just the recorded result makes a second type check observable.
    let cached := {first with tyAt := first.tyAt.erase (0,504,509)}
    let (again,last) ← IO.ofExcept ((Check.actionCallAt 60 call).run cached |>.mapError (·.msg))
    unless again.isSome == isAction && (slot last (sum 504)).isNone &&
        last.pending.map (·.key) == [member] do
      throw <| IO.userError s!"cached probe rechecked a method signature (action={isAction})"
    if !isAction then
      let (_,direct) ← IO.ofExcept ((Check.exprBodyAt 61 call none).run fresh |>.mapError (·.msg))
      unless direct.pending.map (·.key) == [member] && slot direct (sum 504) == some .int &&
          slot direct arg == some .int && direct.resAt.get? (0,432,435) == some (.fn member) &&
          (direct.tyAt.get? (0,504,507)).isNone && (direct.tyAt.get? (0,438,441)).isNone do
        throw <| IO.userError "direct value call skipped registration or argument checking"
      -- A built-in receiver goes through pureMethodAt and selfCallAt.
      -- The second run must check the argument again but reuse the signature.
      let intImpl : _root_.Surface.ImplItem :=
        ⟨[],[],none,[],⟨"Int",461,464⟩,[],[put],⟨452,516⟩⟩
      let ext := _root_.Surface.Expr.mk
        (.method (sum 520) ⟨"put",526,529⟩ [.mk none (sum 530)]) ⟨520,536⟩
      let run := Check.exprBodyAt 61 ext none
      let (_,cold) ← IO.ofExcept (run.run {start with builtinImpls := [(0,intImpl)]} |>.mapError (·.msg))
      let (_,warm) ← IO.ofExcept (run.run {cold with tyAt := {}} |>.mapError (·.msg))
      for (st,ret) in [(cold,some Check.Ty.int),(warm,none)] do
        unless st.pending.map (·.key) == ["Int::put"] && slot st (sum 504) == ret &&
            slot st (sum 520) == some .int && slot st (sum 530) == some .int &&
            st.resAt.get? (0,526,529) == some (.fn "Int::put") && (slot st ext).isNone &&
            [504,520,530].all (fun i => (st.tyAt.get? (0,i,i+3)).isNone) do
          throw <| IO.userError "extension dispatch confused signature and argument writes"
  IO.println "Checked first and cached implementation writes on both method probe outcomes"
  let seq := _root_.Surface.Expr.mk (.seq [num 540]) ⟨539,542⟩
  let change := _root_.Surface.Expr.mk
    (.method seq ⟨"update",543,549⟩ [.mk none (sum 550),.mk none (sum 556)]) ⟨539,562⟩
  let (_,changed) ← IO.ofExcept ((Check.exprBodyAt 61 change none).run start |>.mapError (·.msg))
  unless slot changed seq == some (.seq .int) && slot changed (sum 550) == some .int &&
      slot changed (sum 556) == some .int && (changed.resAt.get? (0,543,549)).isNone &&
      (changed.tyAt.get? (0,550,553)).isNone && (changed.tyAt.get? (0,556,559)).isNone do
    throw <| IO.userError "built-in update lost an argument or stamped its skipped prefix"
  IO.println "Checked ordinary method registration, cached extension lookup and built-in argument writes"
  let callee := _root_.Surface.Expr.mk
    (.path ⟨[⟨"Relay",570,575⟩,⟨"Some",577,581⟩],⟨570,581⟩⟩) ⟨570,581⟩
  let ctor := _root_.Surface.Expr.mk (.call callee [.mk none (sum 582)]) ⟨570,588⟩
  for cached in [false,true] do
    let caller := {setup with
      aliasTys := if cached then setup.aliasTys.insert "leaf::R" inner else setup.aliasTys}
    let (result,st) ← IO.ofExcept ((Check.exprBodyAt 61 ctor none).run caller |>.mapError (·.msg))
    unless result.ty == inner && st.resAt.get? (0,570,581) == some (.ctor inner 1) &&
        (slot st callee).isNone && (slot st ctor).isNone && slot st (sum 582) == some .int &&
        (st.tyAt.get? (0,582,585)).isNone && (st.tyAt.get? (1,184,187)).isNone &&
        st.tyAt.get? (1,184,189) == (if cached then none else some .int) &&
        (slot st (sum 184)).isNone do
      throw <| IO.userError s!"qualified call confused alias and argument writes (cached={cached})"
  IO.println "Checked named constructor writes across units with and without a cached alias"
  let tag : _root_.Surface.TypeItem := ⟨⟨"Tag",650,653⟩,[⟨"T",654,655⟩],
    .variant [⟨⟨"Box",660,663⟩,.positional [range 666],⟨660,676⟩⟩,
      ⟨⟨"Nil",677,680⟩,.none,⟨677,680⟩⟩],⟨645,680⟩⟩
  let owner := {start with genericTypes := start.genericTypes.insert "Tag" (tag,0)}
  let head := _root_.Surface.Expr.mk
    (.genericPath ⟨[⟨"Tag",680,683⟩],⟨680,683⟩⟩ [range 686] (some ⟨"Box",698,701⟩)) ⟨680,701⟩
  let construct := _root_.Surface.Expr.mk (.call head [.mk none (sum 702)]) ⟨680,708⟩
  let (none,miss) ← IO.ofExcept ((Check.actionCallAt 60 construct).run owner |>.mapError (·.msg))
    | throw <| IO.userError "variant resolved as an action"
  unless miss.types.isEmpty && miss.tyAt.isEmpty && miss.resAt.isEmpty do
    throw <| IO.userError "negative probe instantiated a variant"
  let (_,tagged) ← IO.ofExcept ((Check.exprBodyAt 61 construct none).run miss |>.mapError (·.msg))
  unless tagged.resAt.get? (0,680,683) == some (.ctor (.def_ 0) 0) && tagged.pending.isEmpty &&
      [670,690,702].all (fun i => slot tagged (sum i) == some .int &&
        (tagged.tyAt.get? (0,i,i+3)).isNone) do
    throw <| IO.userError "generic variant lost a declaration, type argument or payload write"
  IO.println "Checked generic instantiation, registration and arguments across action probes and cache hits"
  let plain := _root_.Surface.Expr.mk (.path ⟨[⟨"K",711,712⟩],⟨711,712⟩⟩) ⟨710,713⟩
  let (value,first) ← IO.ofExcept ((Check.exprBodyAt 61 plain none).run recordState |>.mapError (·.msg))
  let (_,again) ← IO.ofExcept ((Check.exprAt 63 plain none).run first |>.mapError (·.msg))
  unless first.resAt.get? (0,711,712) == some (.const "K") && (slot first plain).isNone &&
      (first.tyAt.get? (0,711,712)).isNone && slot first (sum 324) == some .int &&
      (first.tyAt.get? (0,324,327)).isNone && slot again plain == some value.ty &&
      again.typed.size == first.typed.size + 1 do
    throw <| IO.userError "constant path confused resolution, declaration and wrapper writes"
  let empty := _root_.Surface.Expr.mk
    (.genericPath ⟨[⟨"Tag",680,683⟩],⟨680,683⟩⟩ [range 686] (some ⟨"Nil",698,701⟩)) ⟨680,701⟩
  let (_,first) ← IO.ofExcept ((Check.exprBodyAt 61 empty none).run owner |>.mapError (·.msg))
  let (_,again) ← IO.ofExcept ((Check.exprAt 63 empty none).run first |>.mapError (·.msg))
  let extra := (again.typed.toList.drop first.typed.size).map (·.2.1)
  unless first.resAt.get? (0,680,683) == some (.ctor (.def_ 0) 1) &&
      (first.tyAt.get? (0,680,683)).isNone && (slot first empty).isNone &&
      [670,690].all (fun i => slot first (sum i) == some .int &&
        (first.tyAt.get? (0,i,i+3)).isNone) && slot again empty == some (.def_ 0) &&
      extra == [(num 686).sp,(num 690).sp,(num 692).sp,(num 694).sp,(sum 690).sp,empty.sp] do
    throw <| IO.userError s!"generic path lost type writes or replayed a cached declaration: {repr extra}"
  let .error bad := (Check.exprBodyAt 61 head none).run owner
    | throw <| IO.userError "bare generic constructor accepted a required payload"
  unless bad.span == head.sp && bad.msg.contains "takes fields" do
    throw <| IO.userError s!"unexpected bare constructor rejection: {bad.msg}"
  IO.println "Checked declaration and argument writes on cold and cached ordinary and generic paths"
  let cond := _root_.Surface.Expr.mk (.bool true) ⟨1008,1012⟩
  let block := _root_.Surface.Block.mk [] (num 1015) ⟨1014,1017⟩
  for (kind,reason) in ([
      (.hole,"isn't a value"), (.try_ (num 1015),"unsupported try"),
      (.within 1 block,"temporal property"), (.closure [] cond,"predicate"),
      (.lambda .pipe [] none cond,"unsupported closure"), (.any [] (.block block),"chooses between"),
      (.random ⟨"i",1003,1004⟩ (num 1006) block,"terminal step"),
      (.if_ cond block none,"needs an `else`")] : List (_root_.Surface.ExprKind × String)) do
    let x := _root_.Surface.Expr.mk kind ⟨1000,1018⟩
    let .error bad := (Check.exprBodyAt 60 x none).run start
      | throw <| IO.userError s!"expected non-value rejection for {reason}"
    unless bad.span == x.sp && bad.msg.contains reason do
      throw <| IO.userError s!"wrong non-value diagnostic for {reason}: {bad.msg}"
  let guard := _root_.Surface.Expr.mk (.binary .eq (sum 1030) (num 1037)) ⟨1030,1038⟩
  let empty := _root_.Surface.Expr.mk (.seq []) ⟨1040,1042⟩
  let seed := _root_.Surface.Expr.mk (.seq [sum 1051]) ⟨1050,1057⟩
  let guarded := _root_.Surface.Expr.mk (.guardedMatch (sum 1020) [
    (.mk (.mk .wild ⟨1027,1028⟩) empty ⟨1027,1042⟩,some guard),
    (.mk (.mk .wild ⟨1045,1046⟩) seed ⟨1045,1057⟩,none)]) ⟨1019,1058⟩
  for infer in [true,false] do
    let want := if infer then none else some (Check.Ty.seq .int)
    let (_,st) ← IO.ofExcept ((Check.exprBodyAt 60 guarded want).run start |>.mapError (·.msg))
    let order := st.typed.toList.filterMap fun (_,sp,_) =>
      if [guard.sp,empty.sp,seed.sp].contains sp then some sp.lo else none
    unless order == (if infer then [1050,1030,1040] else [1030,1040,1050]) &&
        (slot st guarded).isNone && slot st guard == some .bool &&
        [1020,1030,1051].all (fun i => slot st (sum i) == some .int &&
          (st.tyAt.get? (0,i,i+3)).isNone) do
      throw <| IO.userError s!"wrong guarded match writes (inference={infer}): {order}"
  let action := {start with body := {start.body with ctx := .action}}
  let .error bad := (Check.exprBodyAt 60 guarded none).run action
    | throw <| IO.userError "action accepted a guarded value match"
  unless bad.span == guarded.sp && bad.msg.contains "unsupported action match guards" do
    throw <| IO.userError s!"wrong action guard diagnostic: {bad.msg}"
  IO.println "Checked non-value rejections and guarded match writes in inferred and expected order"
  let invoke (name : String) (i : Nat) (args : List _root_.Surface.Arg) (whole : Span) :=
    let pos : Span := ⟨i,i+name.length⟩
    _root_.Surface.Expr.mk (.call (.mk (.path ⟨[⟨name,pos.lo,pos.hi⟩],pos⟩) pos) args) whole
  let step := invoke "move" 730 [.mk none (sum 736)] ⟨730,742⟩
  let calls := {start with
    within := some "caller"
    callables := (start.callables.insert "move" (.action [.int] .bool)).insert "dest" (.fn [.int] .bool)}
  let pureMove := {calls with callables := calls.callables.insert "move" (.fn [.int] .bool)}
  let (none,miss) ← IO.ofExcept ((Check.actionCallAt 60 step).run pureMove |>.mapError (·.msg))
    | throw <| IO.userError "direct probe selected a pure function"
  unless miss.tyAt.isEmpty && miss.resAt.isEmpty && miss.refs.isEmpty do
    throw <| IO.userError "negative direct probe entered its arguments"
  let (some act,exit) ← IO.ofExcept ((Check.actionCallAt 60 step).run calls |>.mapError (·.msg))
    | throw <| IO.userError "direct probe missed the action"
  unless act.key == "move" && act.state == .bool && exit.refs.isEmpty &&
      exit.resAt.get? (0,730,734) == some (.fn "move") && (slot exit step).isNone &&
      slot exit (sum 736) == some .int && (exit.tyAt.get? (0,736,739)).isNone do
    throw <| IO.userError "direct action probe lost an argument or stamped the call"
  -- Reuse the action's argument span in the last target. Both visits
  -- write Int, so only the ordered history exposes the second visit.
  for target in [none,some 752,some 736] do
    let dest := invoke "dest" 746 [.mk none (sum (target.getD 752))] ⟨746,758⟩
    let pred := if target.isSome then invoke "steps_to" 720 [.mk none step,.mk none dest] ⟨720,759⟩
      else invoke "enabled" 720 [.mk none step] ⟨720,743⟩
    let (v,st) ← IO.ofExcept ((Check.exprBodyAt 62 pred none).run calls |>.mapError (·.msg))
    let roots := st.typed.toList.filterMap fun (_,sp,_) =>
      if sp.hi == sp.lo + 5 then some sp.lo else none
    unless v.ty == .bool && roots == [736] ++ target.toList &&
        st.refs.get? "caller" == some (if target.isSome then ["dest","move"] else ["move"]) &&
        (slot st step).isNone && (slot st pred).isNone && slot st dest == target.map (fun _ => .bool) &&
        st.resAt.get? (0,730,734) == some (.fn "move") &&
        (st.tyAt.get? (0,736,739)).isNone && (st.tyAt.get? (0,752,755)).isNone do
      throw <| IO.userError s!"action predicate lost probe or target order at {target}"
  let wrong := invoke "steps_to" 720 [.mk none step,.mk none (sum 752)] ⟨720,759⟩
  let .error err := (Check.exprBodyAt 62 wrong none).run calls
    | throw <| IO.userError "steps_to accepted an Int target for a Bool action"
  unless err.span.lo == 752 && err.span.hi == 757 && err.msg.contains "Bool" && err.msg.contains "Int" do
    throw <| IO.userError s!"steps_to failed outside the target check: {err.msg}"
  IO.println "Checked direct action arguments and ordered enabled and steps_to writes"
  let named (name : String) (i : Nat) : _root_.Surface.Path := ⟨[⟨name,i,i+1⟩],⟨i,i+1⟩⟩
  let localAt (name : String) (i : Nat) :=
    _root_.Surface.Expr.mk (.path (named name i)) ⟨i,i+1⟩
  let first := _root_.Surface.Binder.mk (.mk (.path (named "i" 796)) ⟨796,797⟩)
    (.type (range 800)) ⟨796,809⟩
  let second (seq : Bool) :=
    let items := [sum 824]
    let domain := _root_.Surface.Expr.mk (if seq then .seq items else .set items) ⟨823,830⟩
    _root_.Surface.Binder.mk (.mk (.path (named "j" 816)) ⟨816,817⟩) (.in_ domain) ⟨816,830⟩
  let guard := _root_.Surface.Expr.mk (.binary .eq (localAt "j" 846) (sum 850)) ⟨846,855⟩
  let ordered (kind : ExprKind) (expected : List Nat) : IO Check.St := do
    let root := _root_.Surface.Expr.mk kind ⟨760,900⟩
    let (_,st) ← IO.ofExcept ((Check.exprBodyAt 70 root none).run start |>.mapError (·.msg))
    let writes := st.typed.toList.filterMap fun (_,sp,_) =>
      if sp.hi == sp.lo + 5 then some sp.lo else none
    unless writes == expected && (slot st root).isNone &&
        st.body.scopes.map List.length == start.body.scopes.map List.length &&
        expected.all (fun i => slot st (sum i) == some .int &&
          (st.tyAt.get? (0,i,i+3)).isNone) do
      throw <| IO.userError s!"binder visits {writes} did not retain chains in order {expected}"
    return st
  -- The result appears first in source but the filter is checked first.
  for seq in [false,true] do
    let bs := [first,second seq]
    let st ← ordered (BinderVisit.collect seq (sum 774) bs (some guard)) [804,824,850,774]
    unless slot st (localAt "j" 846) == some .int && st.patTy.get? (0,816,817) == some .int do
      throw <| IO.userError "comprehension filter lost its second binder"
  let single := localAt "j" 762
  let st ← ordered (.mapOf single (sum 774) [second false]) [824,774]
  unless (slot st single).isNone do throw <| IO.userError "map binder acquired a key expression stamp"
  let pair := _root_.Surface.Expr.mk (.tuple [localAt "i" 762,localAt "j" 765]) ⟨761,767⟩
  let st ← ordered (.mapOf pair (sum 774) [first,second false]) [804,824,774]
  unless (slot st pair).isSome && slot st (localAt "j" 765) == some .int do
    throw <| IO.userError "tuple key was skipped in the binder scope"
  let stmt := _root_.Surface.Stmt.let_ (.mk .wild ⟨836,837⟩) none (sum 838) ⟨834,844⟩
  for q in [_root_.Surface.Quant.all,.exists_,.choose,.sum] do
    let isSum := match q with | .sum => true | _ => false
    let tail := if isSum then sum 850 else guard
    let _ ← ordered (.quant q [first,second isSum] (.mk [stmt] tail ⟨831,856⟩)) [804,824,838,850]
  let invalid := _root_.Surface.Expr.mk (.quant .all [second true] (.mk [] guard ⟨831,856⟩)) ⟨760,900⟩
  let .error bad := (Check.exprBodyAt 70 invalid none).run start
    | throw <| IO.userError "universal quantifier accepted a sequence domain"
  unless bad.span == (⟨823,830⟩ : Span) && bad.msg.contains "takes a set" do
    throw <| IO.userError s!"wrong failing binder in quantifier: {bad.msg}"
  IO.println "Checked ordered binder writes in set, sequence, both map forms and all four quantifiers"
  let literal (kind : ExprKind) (want : Option Check.Ty) (chains : List Nat) : IO Check.St := do
    let root := _root_.Surface.Expr.mk kind ⟨910,990⟩
    let (_,st) ← IO.ofExcept ((Check.exprBodyAt 70 root want).run start |>.mapError (·.msg))
    let actual := st.typed.toList.filterMap fun (_,sp,_) =>
      if sp.hi == sp.lo + 5 then some sp.lo else none
    unless actual == chains && (slot st root).isNone && chains.all (fun i =>
        slot st (sum i) == some .int && (st.tyAt.get? (0,i,i+3)).isNone) do
      throw <| IO.userError s!"literal chain visits {actual} differ from {chains} or stamped a prefix"
    return st
  let _ ← literal (.tuple [sum 912,sum 922]) (some (.tuple [.int,.int])) [912,922]
  -- The empty first item needs context. Only inference moves the
  -- second item ahead of it, and the seed is checked exactly once.
  let empty := _root_.Surface.Expr.mk (.seq []) ⟨912,914⟩
  let seed := _root_.Surface.Expr.mk (.seq [sum 922]) ⟨921,928⟩
  let last := _root_.Surface.Expr.mk (.seq [sum 932]) ⟨931,938⟩
  let items := [empty,seed,last]
  for (kind,ty) in [(ExprKind.set items,Check.Ty.set (.seq .int)),(.seq items,.seq (.seq .int))] do
    for want in [none,some ty] do
      let st ← literal kind want [922,932]
      let visits := st.typed.toList.filterMap fun (_,sp,_) =>
        if items.any (·.sp == sp) then some sp.lo else none
      let expected := if want.isSome then [912,921,931] else [921,912,931]
      unless visits == expected && slot st empty == some (.seq .int) do
        throw <| IO.userError s!"context-dependent literal visits {visits} differ from {expected}"
  let rows := [(sum 942,sum 952),(sum 962,sum 972)]
  let _ ← literal (.map rows) none [942,952,962,972]
  let _ ← literal (.map [(sum 942,sum 952),(sum 962,sum 942)]) (some (.map .int .int))
    [942,952,962,942]
  for (kind,ty) in [(ExprKind.tuple [],Check.Ty.tuple []),(.set [],.set .int),(.seq [],.seq .int),
      (.map [],.map .int .int),(.set [],.map .int .int)] do
    let st ← literal kind (some ty) []
    unless st.typed.isEmpty && st.tyAt.isEmpty do
      throw <| IO.userError "empty literal body wrote an element type"
  let badMap := _root_.Surface.Expr.mk
    (.map [(sum 942,sum 952),(sum 962,.mk (.bool true) ⟨972,976⟩)]) ⟨910,990⟩
  let .error bad := (Check.exprBodyAt 70 badMap none).run start
    | throw <| IO.userError "second map value ignored the first value's Int type"
  unless bad.span == (⟨972,976⟩ : Span) && bad.msg.contains "Int" && bad.msg.contains "Bool" do
    throw <| IO.userError s!"map rejected the wrong entry: {bad.msg}"
  IO.println "Checked tuple, set, sequence and map writes in inferred and supplied literal order"
  let tuple := _root_.Surface.Expr.mk (.tuple [sum 912,sum 922]) ⟨911,928⟩
  let projection ← literal (.component tuple 1 ⟨929,930⟩) none [912,922]
  unless slot projection tuple == some (.tuple [.int,.int]) do
    throw <| IO.userError "tuple projection lost its base type"
  let _ ← literal (.unary .neg (sum 912)) none [912]
  let test := _root_.Surface.Expr.mk (.binary .eq (sum 912) (num 920)) ⟨911,922⟩
  let _ ← literal (.unary .not test) none [912]
  -- The I8 minimum fits only after negation. The fixed-width probe
  -- bypasses the magnitude visit, while the ordinary Int check visits it.
  let magnitude := _root_.Surface.Expr.mk (.int 128) ⟨913,916⟩
  let plain ← literal (.unary .neg magnitude) none []
  let signed ← literal (.unary .neg magnitude) (some (.bv true 8)) []
  unless slot plain magnitude == some .int && signed.tyAt.isEmpty && signed.typed.isEmpty do
    throw <| IO.userError "unexpected magnitude recording for -128 at Int or i8"
  let tooLow := _root_.Surface.Expr.mk (.unary .neg (.mk (.int 129) ⟨913,916⟩)) ⟨912,916⟩
  let .error bad := (Check.exprBodyAt 70 tooLow (some (.bv true 8))).run start
    | throw <| IO.userError "-129 accepted at i8"
  unless bad.span == tooLow.sp && bad.msg.contains "does not fit" do
    throw <| IO.userError s!"wrong fixed-width diagnostic: {bad.msg}"
  let _ ← literal (.index (.mk (.seq [sum 912]) ⟨911,918⟩) (sum 922)) none [912,922]
  let keyed := _root_.Surface.Expr.mk (.map [(.mk (.bool true) ⟨912,916⟩,sum 922)]) ⟨911,928⟩
  let key := _root_.Surface.Expr.mk (.binary .eq (sum 932) (num 940)) ⟨931,942⟩
  let indexed ← literal (.index keyed key) none [922,932]
  unless slot indexed key == some .bool do
    throw <| IO.userError "map index lost the Boolean key type"
  for closed in [false,true] do
    let _ ← literal (.range (sum 912) (sum 922) closed) none [912,922]
  IO.println "Checked projection, unary, index and range writes including the fixed-width negation shortcut"
  -- Flatten only a same-operator left prefix. The right subtree
  -- always gets a full visit, even with the same operator.
  let flag (i : Nat) := _root_.Surface.Expr.mk (.bool true) ⟨i,i+4⟩
  for op in [_root_.Surface.BinaryOp.and,.or,.implies] do
    let left := _root_.Surface.Expr.mk (.binary op (flag 912) (flag 922)) ⟨912,926⟩
    let right := _root_.Surface.Expr.mk (.binary op (flag 942) (flag 952)) ⟨942,956⟩
    let st ← literal (.binary op left right) none []
    let actual := st.typed.toList.map fun (_,sp,_) => sp
    let expected := [(flag 912).sp,(flag 922).sp] ++ (if op == .implies then [left.sp] else []) ++
      [(flag 942).sp,(flag 952).sp,right.sp]
    unless actual == expected && slot st right == some .bool &&
        slot st left == (if op == .implies then some .bool else none) do
      throw <| IO.userError "wrong logical chain order or skipped implication operand"
  let domain := _root_.Surface.Expr.mk (.set [sum 942]) ⟨940,949⟩
  let range := _root_.Surface.Expr.mk (.range (sum 942) (sum 952) false) ⟨940,959⟩
  let emptySet := _root_.Surface.Expr.mk (.set []) ⟨940,942⟩
  let numbers := _root_.Surface.Expr.mk (.set [num 942,num 946]) ⟨940,948⟩
  let byte := _root_.Surface.Expr.mk (.bitVec "1u8") ⟨912,915⟩
  for (x,dom,ty,chains,elementFirst) in
      [(sum 912,domain,Check.Ty.int,[942,912],false),(sum 912,range,.int,[942,952,912],false),
       (sum 912,emptySet,.int,[912],true),(sum 912,numbers,.int,[912],true),
       (byte,numbers,.bv false 8,[],true)] do
    let st ← literal (.binary .in_ x dom) none chains
    let actual := st.typed.toList.filterMap fun (_,sp,_) =>
      if sp == x.sp || sp == dom.sp then some sp else none
    let expected := if elementFirst then [x.sp,dom.sp] else [dom.sp,x.sp]
    unless actual == expected && slot st x == some ty && slot st dom == some (.set ty) do
      throw <| IO.userError "membership lost the checker order or element type"
    if dom.sp == numbers.sp then
      unless [942,946].all (fun i => slot st (num i) == some ty) do
        throw <| IO.userError "membership literal ignored the element probe"
  let wide := _root_.Surface.Expr.mk (.int 256) ⟨946,949⟩
  let badSet := _root_.Surface.Expr.mk (.set [num 942,wide]) ⟨940,950⟩
  let badMember := _root_.Surface.Expr.mk (.binary .in_ byte badSet) ⟨910,990⟩
  let .error bad := (Check.exprBodyAt 70 badMember none).run start
    | throw <| IO.userError "u8 membership accepted 256 in a literal set"
  unless bad.span == wide.sp && bad.msg.contains "does not fit" do
    throw <| IO.userError s!"wrong membership literal diagnostic: {bad.msg}"
  IO.println "Checked logical prefix writes and membership in domain, context and literal probe order"

open _root_.Surface in
#eval show IO Unit from do
  let a := _root_.Surface.Expr.mk (.int 64) ⟨10,12⟩
  let b := _root_.Surface.Expr.mk (.int 9) ⟨15,16⟩
  let c := _root_.Surface.Expr.mk (.int 3) ⟨19,20⟩
  let d := _root_.Surface.Expr.mk (.int 2) ⟨23,24⟩
  let bin (op : _root_.Surface.BinaryOp) (l r : _root_.Surface.Expr) :=
    _root_.Surface.Expr.mk (.binary op l r) ⟨l.sp.lo,r.sp.hi⟩
  let start : Check.St := { units := #[default], model := default, record := true }
  let slot (s : Check.St) (e : _root_.Surface.Expr) := s.tyAt.get? (0,e.sp.lo,e.sp.hi)
  for op in ([.add,.sub,.mul,.div,.rem] : List _root_.Surface.BinaryOp) do
    let left := bin op a b
    let mid := bin op left c
    let right := bin op c d
    let other := bin (if op == .add then .sub else .add) a b
    for (root,visited,skipped) in
        [(bin op mid d,[],[left,mid]), (bin op left right,[right],[left]),
         (bin op other right,[other,right],[])] do
      let (_,body) ← IO.ofExcept ((Check.exprBodyAt 40 root (some .int)).run start |>.mapError (·.msg))
      unless ([a,b,c,d] ++ visited).all (fun x => slot body x == some .int) &&
          (root :: skipped).all (fun x => (slot body x).isNone) do
        throw <| IO.userError s!"{Check.opText op} wrote a skipped prefix or missed an operand"
  IO.println "Checked first writes at arithmetic operands across flattened and typed chains"
  -- Compare all three exits. Only the intrinsic and full checks
  -- record the wrapper. Even a folded chain must record every leaf.
  let check (op : _root_.Surface.BinaryOp) (l r : SExpr) (ty : Check.Ty)
      (children : List SExpr) : IO Unit := do
    let root := bin op l r
    let visits := children.map (·.sp)
    for (work,wrapper) in [(Check.exprBodyAt 40 root none,false),
        (Check.exprInnerAt 41 root none,true),(Check.exprAt 42 root none,true)] do
      let (v,st) ← IO.ofExcept (work.run start |>.mapError (·.msg))
      let seen := st.typed.toList.map fun (_,sp,_) => sp
      let expected := if wrapper then visits ++ [root.sp] else visits
      unless v.ty == ty && seen == expected && (slot st root == if wrapper then some ty else none) &&
          children.all (fun child => (slot st child).isSome) do
        throw <| IO.userError s!"wrong {Check.opText op} write order {repr seen}, expected {repr expected}"
  for op in [_root_.Surface.BinaryOp.add,.sub,.mul,.div,.rem] do
    check op (bin op a b) c .int [a,b,c]
  let flag (x : SExpr) := _root_.Surface.Expr.mk (.bool true) x.sp
  for op in [_root_.Surface.BinaryOp.and,.or,.implies,.eq,.ne] do
    let left := bin op (flag a) (flag b)
    let prior := if op == .and || op == .or then [] else [left]
    check op left (flag c) .bool ([flag a,flag b] ++ prior ++ [flag c])
  let byte := _root_.Surface.Expr.mk (.bitVec "1u8") ⟨15,18⟩
  for op in [_root_.Surface.BinaryOp.lt,.le,.gt,.ge,.xor,.shl,.shr] do
    let bits := op == .xor || op == .shl || op == .shr
    check op a byte (if bits then .bv false 8 else .bool) [byte,a]
  let wrap (seq : Bool) (x : SExpr) :=
    _root_.Surface.Expr.mk (if seq then .seq [x] else .set [x]) ⟨x.sp.lo-1,x.sp.hi+1⟩
  for op in [_root_.Surface.BinaryOp.union,.intersect,.concat] do
    let seq := op == .concat
    let xs := wrap seq a
    let ys := wrap seq b
    let zs := wrap seq c
    check op (bin op xs ys) zs (if seq then .seq .int else .set .int) [a,xs,b,ys,c,zs]
  check .in_ a (wrap false b) .bool [a,b,wrap false b]
  let invalid := bin .xor a (.mk (.int 1) b.sp)
  let .error bad := (Check.exprAt 42 invalid none).run start
    | throw <| IO.userError "xor accepted untyped Int operands"
  unless bad.span == invalid.sp && bad.msg.contains "doesn't apply" do
    throw <| IO.userError s!"unexpected xor rejection: {bad.msg}"
  IO.println "Checked body, intrinsic and full write order for all 21 binary operators"
  let scalars := {start with staticOnly := true, body := {start.body with hasSelf := true, selfTy := .int}}
  for kind in ([.bool true,.int 1,.floatLit "1.5f64",.charLit 'c',.strLit "s",.bitVec "1u8",.selfValue] :
      List _root_.Surface.ExprKind) do
    let x := _root_.Surface.Expr.mk kind ⟨30,36⟩
    let (raw,body) ← IO.ofExcept ((Check.exprBodyAt 40 x none).run scalars |>.mapError (·.msg))
    let (_,inner) ← IO.ofExcept ((Check.exprInnerAt 41 x none).run scalars |>.mapError (·.msg))
    let (_,full) ← IO.ofExcept ((Check.exprAt 42 x none).run scalars |>.mapError (·.msg))
    unless body.tyAt.isEmpty && [inner,full].all (fun st =>
        st.tyAt.size == 1 && slot st x == some raw.ty) do
      throw <| IO.userError "scalar check did not first write at its wrapper"
  IO.println "Checked wrapper-only type writes for all seven scalar leaves"

open _root_.Surface in
#eval show IO Unit from do
  let x := _root_.Surface.Expr.mk (.int 1) ⟨18,19⟩
  let y := _root_.Surface.Expr.mk (.int 2) ⟨22,23⟩
  let z := _root_.Surface.Expr.mk (.int 3) ⟨26,27⟩
  let left := _root_.Surface.Expr.mk (.binary .add x y) ⟨18,23⟩
  let sum := _root_.Surface.Expr.mk (.binary .add left z) ⟨18,27⟩
  let slot (s : Check.St) (e : _root_.Surface.Expr) := s.tyAt.get? (0,e.sp.lo,e.sp.hi)
  let start : Check.St := { units := #[default,default], model := default, record := true }
  let (_,body) ← IO.ofExcept ((Check.exprBodyAt 30 sum (some .int)).run start |>.mapError (·.msg))
  let (_,inner) ← IO.ofExcept ((Check.exprInnerAt 31 sum (some .int)).run start |>.mapError (·.msg))
  let (_,full) ← IO.ofExcept ((Check.exprAt 32 sum (some .int)).run start |>.mapError (·.msg))
  for s in [body,inner,full] do
    unless [x,y,z].all (fun e => slot s e == some .int) && (slot s left).isNone do
      throw <| IO.userError "operand check wrote a flattened prefix or missed a leaf"
  unless (slot body sum).isNone && slot inner sum == some .int && slot full sum == some .int do
    throw <| IO.userError "failed to isolate the root write after the arithmetic body"
  -- A literal starts as Int. Only the expected-type pass records Nat.
  let owner := "G<Int>::measure"
  for (mono,syn) in [(false,false),(true,false),(false,true)] do
    let st := {start with inMono := mono, synthetic := syn, within := some owner}
    let cell (s : Check.St) := if mono || syn then s.monoTy.get? (owner,0,18,19) else slot s x
    let (_,raw) ← IO.ofExcept ((Check.exprBodyAt 10 x (some .nat)).run st |>.mapError (·.msg))
    let (_,probe) ← IO.ofExcept ((Check.exprInnerAt 11 x (some .nat)).run st |>.mapError (·.msg))
    let (_,done) ← IO.ofExcept ((Check.exprAt 12 x (some .nat)).run st |>.mapError (·.msg))
    unless (cell raw).isNone && cell probe == some .int && cell done == some .nat do
      throw <| IO.userError "expected an intrinsic Int recording before narrowing to Nat"
    if mono || syn then
      unless (slot probe x).isNone && (slot done x).isNone do
        throw <| IO.userError "private recording populated the ordinary slot"
  let (_,other) ← IO.ofExcept ((Check.exprAt 12 x (some .nat)).run {start with cur := 1}
    |>.mapError (·.msg))
  unless (slot other x).isNone && other.tyAt.get? (1,18,19) == some .nat do
    throw <| IO.userError "narrowing leaked into another source unit"
  IO.println "Checked first writes in expression bodies and intrinsic probes before narrowing"

open _root_.Surface in
#eval show IO Unit from do
  let x := _root_.Surface.Expr.mk (.int 7) ⟨18,19⟩
  for owner in ([none,some "G<Int>::make"] : List (Option String)) do
    let st : Check.St := { units := #[default], model := default, record := true,
                           inMono := owner.isSome, within := owner }
    let (v,first) ← IO.ofExcept (((Check.exprAt 12 x (some .int)).run st).mapError (·.msg))
    let cell := fun state => BodyHistory.Index.cells state owner (0,18,19)
    unless cell first == (some .int,false) do
      throw <| IO.userError "missing clean initial Int observation"
    let (_,next) ← IO.ofExcept (((Check.expectedV x v (some .nat)).run first).mapError (·.msg))
    unless cell next == (some .nat,false) do
      throw <| IO.userError "valid literal narrowing lost its clean Nat slot"
    let (_,last) ← IO.ofExcept (((Check.expectedV x v (some .nat)).run next).mapError (·.msg))
    unless cell last == (some .nat,true) do
      throw <| IO.userError "stale Int predecessor did not conflict with the narrowed Nat"
  IO.println "Checked clean narrowing and stale predecessor conflicts in both endpoint tables"

open _root_.Surface in
/-- A specialized endpoint with an empty owner would occupy a slot
which no committed visit could have written. -/
theorem noEmptyWriter {c : BodyLimits.ScanCx} {g m key e d b z v}
    (hc : Check.checkModel g m true = .ok c.st) (run : EndpointRun c key e d b z v)
    (empty : c.key = "") : (z.inMono || z.synthetic) = false := by
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  apply Bool.eq_false_iff.mpr
  intro on
  exact (emptyEndpointOwner run on empty).2 (BodyHistory.Slots.emptyKey w c.unit e.sp).1

open _root_.Surface in
/-- Under the default key a failed visit and its children use ordinary
slots even when their expression, path and pattern spans differ. -/
theorem ordinaryEndpointReads {c : BodyLimits.ScanCx} {g m key e d b z v}
    (hc : Check.checkModel g m true = .ok c.st) (run : EndpointRun c key e d b z v)
    (empty : c.key = "") (clean : BodyLimits.site c.toCx e.sp = .ok ()) (p q : Span) :
    BodyHistory.Index.Agrees v.ty (c.st.tyAt.get? (c.unit,e.sp.lo,e.sp.hi)) ∧
    c.toCx.resAtRec c.unit p = c.st.resAt.get? (c.unit,p.lo,p.hi) ∧
    c.toCx.patTyRec c.unit q = c.st.patTy.get? (c.unit,q.lo,q.hi) := by
  have read := run.ordinaryReads hc (noEmptyWriter hc run empty)
  rw [← (read e.sp).1]
  exact ⟨run.agreement hc clean,(read p).2.1,(read q).2.2⟩

open _root_.Surface in
/-- A failed scan through a projection must reach the checked operand.
The child can have its own expectation and a different source span. -/
theorem endpointProjection {c : BodyLimits.ScanCx} {g m key u adj x idx pos sp i n j leaf err}
    (hc : Check.checkModel g m true = .ok c.st)
    (hit : c.st.boundExprs.get? key = some (.mk (.component x idx pos) sp,u,adj))
    (path : ChildPath i (.job (endpoint c key u) n (.value (.mk (.component x idx pos) sp))) j leaf)
    (gap : Frontier err j leaf) :
    CheckedValue (endpoint c key u) x ∧
    ∃ k fuel, k < i ∧ ChildPath k (.job (endpoint c key u) fuel (.value x)) j leaf := by
  obtain ⟨_,_,_,_,run⟩ := path.endpointRun hc hit gap
  obtain ⟨_,_,lt,operand,tail⟩ := run.value.single .component path gap
  exact ⟨operand.checked,_,_,lt,tail⟩

open _root_.Surface in
/-- Follow the key through the preceding collection check and the
enclosing expression's final writes. No clean-site premise is needed. -/
theorem endpointIndexKey {c key d b z v base x sp}
    (run : EndpointRun c key (.mk (.index base x) sp) d b z v) :
    CheckedValue c x := run.value.indexKey.checked

open _root_.Surface in
/-- A clean read of an intrinsic Boolean at a nested site cannot have
acquired the Int type expected at the enclosing range endpoint. -/
theorem endpointBoolChild {c : BodyLimits.ScanCx} {g m d b x w z v a cut}
    (hc : Check.checkModel g m true = .ok c.st)
    (r : EndpointRegion c cut b z) (run : ValueRun d b x w z)
    (raw : (Check.exprBodyAt d x w).run b = .ok (v,a)) (ty : v.ty = .bool)
    (ok : BodyLimits.site c.toCx x.sp = .ok ()) :
    BodyLimits.typed c.toCx x.sp = some .bool := by
  rcases r.agreement run hc ok raw with same | ⟨bad,_⟩
  · rwa [ty] at same
  rw [ty] at bad
  contradiction

open _root_.Surface in
/-- Two later key visits separate the innermost collection from the
final endpoint read. Neither key needs to share the collection's type. -/
theorem endpointNestedIndex {c key d b z v base k₁ k₂ s sp}
    (run : EndpointRun c key (.mk (.index (.mk (.index base k₁) s) k₂) sp) d b z v) :
    CheckedValue c base ∧ CheckedValue c k₁ ∧ CheckedValue c k₂ := by
  obtain ⟨inner,last⟩ := run.value.indexPair
  obtain ⟨first,middle⟩ := inner.indexPair
  exact ⟨first.checked,middle.checked,last.checked⟩

open _root_.Surface in
/-- The first key and first value survive the second row and the lookup. -/
theorem endpointMapRows {c key d b z v k₁ v₁ k₂ v₂ idx s sp}
    (run : EndpointRun c key
      (.mk (.index (.mk (.map [(k₁,v₁),(k₂,v₂)]) s) idx) sp) d b z v) :
    CheckedValue c k₁ ∧ CheckedValue c v₁ := by
  have rows := run.value.indexPair.1
  exact ⟨(rows.element .map (.head _)).checked,(rows.element .map (.tail _ (.head _))).checked⟩

open _root_.Surface in
/-- Select an element by source position even when another element
was checked first to obtain the expected type. -/
theorem endpointSeqHead {c key d b z v x y idx s sp}
    (run : EndpointRun c key (.mk (.index (.mk (.seq [x,y]) s) idx) sp) d b z v) :
    CheckedValue c x := (run.value.indexPair.1.element .seq (.head _)).checked

open _root_.Surface BodyHistory in
/-- Literal narrowing cannot broaden an already recorded Nat to Int.
Require a conflict-free slot only for the type equality. -/
theorem siblingNat {d b x w z o p} (run : ValueRun d b x w z)
    (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w)
    (old : (Index.cells b o p).1 = some .nat) (clean : (Index.cells z o p).2 = false) :
    (Index.cells z o p).1 = some .nat := by
  have keep := Index.Extent.trail (run.growth valid good).1
  rcases (keep.types o p clean).2 _ old with same | narrowed
  · exact same
  exact narrowed.2

open BodyHistory in
/-- A name written before the final argument is still present in the
completed model if the final resolution is uncontested. This includes
a missing final entry, which would contradict the original write. -/
theorem endpointNameSurvives {c b z d x w o p r cut}
    (region : EndpointRegion c cut b z) (run : ValueRun d b x w z)
    (good : Index.Good (Index.extent b) w)
    (old : Pass.resolution b o p = some r) (clean : Pass.Uncontested c.st o p) :
    Pass.resolution c.st o p = some r := by
  have first := Index.Extent.trail (run.growth region.valid good).1
  exact ((first.resolutions.trans region.later.resolutions) o p clean).2 r old

open _root_.Surface in
/-- An empty sequence gets its element type from the right operand.
Both slots survive the index check and the enclosing range bound. -/
theorem endpointConcat {c key d b z v rhs idx left s sp}
    (run : EndpointRun c key
      (.mk (.index (.mk (.binary .concat (.mk (.seq []) left) rhs) s) idx) sp) d b z v) :
    CheckedValue c (.mk (.seq []) left) ∧ CheckedValue c rhs := by
  obtain ⟨xs,ys⟩ := run.value.indexPair.1.direct (by rfl)
  exact ⟨xs.checked,ys.checked⟩

open _root_.Surface in
/-- The middle operand is recorded even when the first subtraction
is only an accumulator and has no expression slot of its own. -/
theorem endpointMiddle {c key d b z v x y r t s}
    (run : EndpointRun c key
      (.mk (.binary .sub (.mk (.binary .sub x y) t) r) s) d b z v) :
    CheckedValue c y := by
  obtain ⟨_,_,_,_,_,body,good,reg⟩ := run.value.body
  obtain ⟨_,chain⟩ := Operand.Chain.checked .sub body
  exact (reg.typedChain good .sub (.prior trivial .last) chain).checked

open _root_.Surface in
/-- A membership test inside a bound can skip the range root on the
scan path. Its lower and upper operands must both have recordings. -/
theorem endpointMemberRange {c x lo hi closed t s cut}
    (seen : EndpointValue c cut (.mk (.binary .in_ x (.mk (.range lo hi closed) t)) s)) :
    CheckedValue c x ∧ CheckedValue c lo ∧ CheckedValue c hi := by
  obtain ⟨elem,domain⟩ := seen.membership
  obtain ⟨lower,upper⟩ := domain.rangePair
  exact ⟨elem.checked,lower.checked,upper.checked⟩

open _root_.Surface in
#eval show IO Unit from do
  -- ([] ++ [1])[0] + (9 - 2 - 1) exercises right-first concatenation,
  -- an intrinsic right operand and a flattened subtraction in one bound.
  let empty := _root_.Surface.Expr.mk (.seq []) ⟨10,12⟩
  let one := _root_.Surface.Expr.mk (.seq [.mk (.int 1) ⟨17,18⟩]) ⟨16,19⟩
  let xs := _root_.Surface.Expr.mk (.binary .concat empty one) ⟨10,19⟩
  let lhs := _root_.Surface.Expr.mk (.index xs (.mk (.int 0) ⟨21,22⟩)) ⟨9,23⟩
  let first := _root_.Surface.Expr.mk
    (.binary .sub (.mk (.int 9) ⟨27,28⟩) (.mk (.int 2) ⟨31,32⟩)) ⟨27,32⟩
  let rhs := _root_.Surface.Expr.mk (.binary .sub first (.mk (.int 1) ⟨35,36⟩)) ⟨27,36⟩
  let bound := _root_.Surface.Expr.mk (.binary .add lhs rhs) ⟨9,37⟩
  for owner in ([none,some "G<Int>::make"] : List (Option String)) do
    let st : Check.St := { units := #[default], model := default, record := true,
                           inMono := owner.isSome, within := owner }
    let (_,z) ← IO.ofExcept (((Check.boundConstAt checkDepth bound false).run st).mapError (·.msg))
    for (sp,ty) in [(empty.sp,Check.Ty.seq .int),(one.sp,.seq .int),(lhs.sp,.int),
        (⟨31,32⟩,.int),(rhs.sp,.int),(bound.sp,.int)] do
      unless BodyHistory.Index.cells z owner (0,sp.lo,sp.hi) == (some ty,false) do
        throw <| IO.userError s!"missing or conflicting operand at {sp.lo}..{sp.hi}"
  IO.println "Checked right-first inference and flattened operands in both endpoint tables"

open _root_.Surface in
/-- Crossing the second binding and leaving the block preserves both
initializers as well as the tail. -/
theorem endpointScopedLets {c key d b z v p ann x h p' ann' y h' t loc s}
    (run : EndpointRun c key
      (.mk (.block (.mk [.let_ p ann x h,.let_ p' ann' y h'] t loc)) s) d b z v) :
    CheckedValue c x ∧ CheckedValue c y ∧ CheckedValue c t := by
  obtain ⟨tail,lets⟩ := run.value.block
  obtain ⟨_,_,_,_,eq,_,one⟩ := lets _ (.head _)
  obtain ⟨_,_,_,_,other,_,two⟩ := lets _ (.tail _ (.head _))
  cases eq
  cases other
  exact ⟨one.checked,two.checked,tail.checked⟩

open _root_.Surface in
/-- Empty first alternatives may be visited after a later branch.
Both guards and both tails remain available in source order. -/
theorem endpointElseIf {c key d b z v x y t a e loc loc' pos s}
    (run : EndpointRun c key (.mk (.if_ x (.mk [] t loc)
      (some (.mk (.if_ y (.mk [] a loc') (some e)) pos))) s) d b z v) :
    CheckedValue c x ∧ CheckedValue c t ∧ CheckedValue c y ∧ CheckedValue c a := by
  cases run.value.conditional with
  | last final => exact False.elim (final _ _ _ rfl)
  | more guard yes later =>
    cases later with
    | last final => exact False.elim (final _ _ _ rfl)
    | more next second _ => exact ⟨guard.checked,yes.1.checked,next.checked,second.1.checked⟩

open _root_.Surface in
theorem endpointBranchPath {c : BodyLimits.ScanCx} {g m key u adj kind sp i n j leaf err}
    (hc : Check.checkModel g m true = .ok c.st)
    (hit : c.st.boundExprs.get? key = some (.mk kind sp,u,adj))
    (form : Conditions.Form kind)
    (path : ChildPath i (.job (endpoint c key u) n (.value (.mk kind sp))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ CheckedValue (endpoint c key u) y ∧
      ChildPath k (.job (endpoint c key u) f (.value y)) j leaf := by
  obtain ⟨_,_,_,_,run⟩ := path.endpointRun hc hit gap
  obtain ⟨_,_,_,lt,child,tail⟩ := run.value.branchPath form path gap
  exact ⟨_,_,_,lt,child.checked,tail⟩

open _root_.Surface in
#eval show IO Unit from do
  -- Infer [] from a later branch containing a scoped binding.
  let empty := _root_.Surface.Expr.mk (.seq []) ⟨11,13⟩
  let rhs := _root_.Surface.Expr.mk (.int 5) ⟨41,42⟩
  let bind := _root_.Surface.Stmt.let_ (.mk .wild ⟨37,38⟩) none rhs ⟨33,43⟩
  let seed := _root_.Surface.Expr.mk (.seq [.mk (.int 2) ⟨45,46⟩]) ⟨44,47⟩
  let last := _root_.Surface.Expr.mk (.seq [.mk (.int 3) ⟨58,59⟩]) ⟨57,60⟩
  let nested := _root_.Surface.Expr.mk (.if_ (.mk (.bool false) ⟨25,30⟩)
    (.mk [bind] seed ⟨31,49⟩) (some last)) ⟨22,60⟩
  let xs := _root_.Surface.Expr.mk (.if_ (.mk (.bool true) ⟨4,8⟩)
    (.mk [] empty ⟨9,15⟩) (some nested)) ⟨1,60⟩
  let bound := _root_.Surface.Expr.mk (.index xs (.mk (.int 0) ⟨62,63⟩)) ⟨0,64⟩
  for owner in ([none,some "G<Int>::make"] : List (Option String)) do
    let st : Check.St := { units := #[default], model := default, record := true,
                           inMono := owner.isSome, within := owner }
    let (_,z) ← IO.ofExcept (((Check.boundConstAt checkDepth bound false).run st).mapError (·.msg))
    for (sp,ty) in [(empty.sp,Check.Ty.seq .int),(seed.sp,.seq .int),(last.sp,.seq .int),
        (xs.sp,.seq .int),(nested.sp,.seq .int),(rhs.sp,.int),(bound.sp,.int),
        (⟨4,8⟩,.bool),(⟨25,30⟩,.bool)] do
      unless BodyHistory.Index.cells z owner (0,sp.lo,sp.hi) == (some ty,false) do
        throw <| IO.userError s!"missing or conflicting branch slot at {sp.lo}..{sp.hi}"
    -- The closing write replaces an ordinary slot but retains a specialized one.
    -- Both must flag a conflict with the previous Boolean observation.
    let old := _root_.Surface.Expr.mk (.bool true) nested.sp
    let (_,prior) ← IO.ofExcept (((Check.exprAt checkDepth old none).run st).mapError (·.msg))
    let (_,after) ← IO.ofExcept (((Check.boundConstAt checkDepth bound false).run prior).mapError (·.msg))
    let expected := if owner.isSome then Check.Ty.bool else .seq .int
    unless BodyHistory.Index.cells after owner (0,nested.sp.lo,nested.sp.hi) == (some expected,true) do
      throw <| IO.userError "conditional closing lost a conflicting branch observation"
  IO.println "Checked branch inference and scoped bindings in both endpoint tables"

open _root_.Surface in
/-- Even with an or-pattern first and a later inference seed, both
source arms keep their own visits through the enclosing index. -/
theorem endpointMatchInputs {c key d b z v x ps p y q r a h s i loc}
    (run : EndpointRun c key (.mk (.index (.mk (.match_ x
      [.mk (.mk (.or ps) p) y q,.mk r a h]) s) i) loc) d b z v) :
    CheckedValue c x ∧ CheckedValue c y ∧ CheckedValue c a := by
  obtain ⟨input,arms⟩ := run.value.indexPair.1.matching
  exact ⟨input.checked,(arms (.head _)).checked,(arms (.tail _ (.head _))).checked⟩

open _root_.Surface in
/-- At a checked bound, a positional alternative followed by a named
payload also descends without any assumption on later declarations. -/
theorem endpointPayloadDescent {c key d b z v x p ps r rs a h y q site s i loc depth fuel j leaf err}
    (run : EndpointRun c key (.mk (.index (.mk (.match_ x
      [.mk (.mk (.or [.mk (.positional p ps) a,.mk (.named r rs false) h]) site) y q]) s) i) loc)
      d b z v)
    (path : ChildPath depth (.job c fuel (.value (.mk (.match_ x
      [.mk (.mk (.or [.mk (.positional p ps) a,.mk (.named r rs false) h]) site) y q]) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k n child, k < depth ∧ EndpointValue c z child ∧
      ChildPath k (.job c n (.value child)) j leaf :=
  run.value.indexPair.1.matchDescent path gap

open _root_.Surface in
/-- A match on two scalar alternatives cannot stop at a missing
constructor, including after a later narrowing of the scrutinee. -/
theorem endpointScalarArms {c d z i j a b s t u v e f}
    (gap : EndpointPatternGap c d [.mk (.mk (.or [.mk (.int i) a,.mk (.int j) b]) s) e t,
      .mk (.mk .wild u) f v] z) : False := by
  obtain ⟨_,_,_,_,hit,_,miss⟩ := gap
  rcases List.mem_cons.mp hit with eq | later
  · cases eq
    apply miss
    apply ArmPlan.AlternativesKnown.or
    intro pat mem q alt
    rcases List.mem_cons.mp mem with rfl | last
    · cases alt; exact PatternKnown.simple rfl
    obtain rfl := List.mem_singleton.mp last
    cases alt; exact PatternKnown.simple rfl
  obtain eq := List.mem_singleton.mp later
  cases eq
  apply miss
  intro pat alt
  cases alt; exact PatternKnown.simple rfl

open _root_.Surface in
#eval show IO Unit from do
  -- (match 7 { 0 | 1 => [], y => [y] })[0]
  let src := _root_.Surface.Expr.mk (.int 7) ⟨7,8⟩
  let empty := _root_.Surface.Expr.mk (.seq []) ⟨20,22⟩
  let read := _root_.Surface.Expr.mk (.path ⟨[⟨"y",30,31⟩],⟨30,31⟩⟩) ⟨30,31⟩
  let seed := _root_.Surface.Expr.mk (.seq [read]) ⟨29,32⟩
  let arms : List _root_.Surface.Arm := [
    .mk (.mk (.or [.mk (.int 0) ⟨11,12⟩,.mk (.int 1) ⟨15,16⟩]) ⟨11,16⟩) empty ⟨11,22⟩,
    .mk (.mk (.path ⟨[⟨"y",24,25⟩],⟨24,25⟩⟩) ⟨24,25⟩) seed ⟨24,32⟩]
  let xs := _root_.Surface.Expr.mk (.match_ src arms) ⟨1,34⟩
  let bound := _root_.Surface.Expr.mk (.index xs (.mk (.int 0) ⟨36,37⟩)) ⟨0,38⟩
  for owner in ([none,some "G<Int>::make"] : List (Option String)) do
    let st : Check.St := { units := #[default], model := default, record := true,
                           inMono := owner.isSome, within := owner }
    let .ok (some 1,_) := ((List.range 2).findM? (ValueArms.infer (ValueArms.plain arms))).run st
      | throw <| IO.userError "the second arm must supply the sequence type"
    let (key,z) ← IO.ofExcept (((Check.boundConstAt checkDepth bound false).run st).mapError (·.msg))
    for (sp,ty) in [(src.sp,Check.Ty.int),(empty.sp,.seq .int),(seed.sp,.seq .int),
        (read.sp,.int),(xs.sp,.seq .int),(bound.sp,.int)] do
      unless BodyHistory.Index.cells z owner (0,sp.lo,sp.hi) == (some ty,false) do
        throw <| IO.userError s!"missing or conflicting match slot at {sp.lo}..{sp.hi}"
    let .ok (none,_) := (Check.lookup "y").run z
      | throw <| IO.userError "match-local binding escaped the endpoint"
    let scan := fun state => BodyLimits.Failure.visit 32
      (endpoint { st := state, unit := 0, fn := "run", source := Thunk.mk fun _ => some state } key 0)
      64 (.value bound)
    let .ok () := scan z | throw <| IO.userError "recorded endpoint match failed to scan"
    let missing := match owner with
      | none => {z with tyAt := z.tyAt.erase (0,7,8)}
      | some k => {z with monoTy := z.monoTy.erase (k,0,7,8)}
    let .error problem := scan missing | throw <| IO.userError "missing scrutinee escaped detection"
    unless problem.kind == .missingRecord && problem.span == src.sp do
      throw <| IO.userError "wrong missing-scrutinee diagnostic"
  IO.println "Checked ordered match inference and scrutinee deletion in both endpoint tables"

/-- A stored or derived field may itself return the record that
supplies the indexed sequence. Each receiver keeps its own visit. -/
theorem endpointFieldInputs {c key d b z v x f g i s t loc}
    (run : EndpointRun c key (.mk (.index
      (.mk (.field (.mk (.field x f) s) g) t) i) loc) d b z v) :
    CheckedValue c x ∧ CheckedValue c (.mk (.field x f) s) ∧ CheckedValue c i := by
  obtain ⟨base,idx⟩ := run.value.indexPair
  exact ⟨base.field.field.checked,base.field.checked,idx.checked⟩

/-- A two-argument update used as a receiver keeps both recordings.
The index has to survive the value check as well as both dispatches. -/
theorem endpointMethodInputs {c key d b z v recv update idx val len inner outer}
    (run : EndpointRun c key (.mk (.method (.mk (.method recv update
      [.mk none idx,.mk none val]) inner) len []) outer) d b z v) :
    CheckedValue c recv ∧ CheckedValue c idx ∧ CheckedValue c val := by
  have call := run.value.method
  exact ⟨call.method.checked,(call.methodArgument (.head _)).checked,
    (call.methodArgument (.tail _ (.head _))).checked⟩

/-- The inner call writes its dispatch after the selected argument.
The outer call checks a sibling before recording its own dispatch. -/
theorem endpointCallInputs {c key d b z v p q ts mem x y a h s t}
    (run : EndpointRun c key (.mk (.call (.mk (.genericPath p ts (some mem)) h)
      [.mk none (.mk (.call (.mk (.path q) a) [.mk none x]) s),.mk none y]) t) d b z v)
    (enabled : _root_.Surface.Check.pathText q ≠ "enabled")
    (steps : _root_.Surface.Check.pathText q ≠ "steps_to") :
    CheckedValue c x ∧ CheckedValue c y := by
  have inner := run.value.specializedArgument (.head _)
  exact ⟨(inner.namedArgument enabled steps (.head _)).checked,
    (run.value.specializedArgument (.tail _ (.head _))).checked⟩

open _root_.Surface in
/-- Dispatch in the first argument survives the outer call, even if
the specialized type name could otherwise select an action predicate. -/
theorem endpointNestedDispatch {g m c key d b z v p ts mem a s t recv f y}
    (run : EndpointRun c key (.mk (.method recv f
      [.mk none (.mk (.call (.mk (.genericPath p ts (some mem)) a) []) s),
       .mk none y]) t) d b z v)
    (hc : Check.checkModel g m true = .ok c.st)
    (clean : BodyLimits.Failure.resolutionClash c p.span = false) :
    ∃ r, BodyLimits.resolved c p.span = some r ∧ Specialized.Target r :=
  (run.value.methodArgument (.head _)).specializedTarget hc clean

open _root_.Surface BodyHistory BodyHistory.Index in
/-- At registration the lookup and the callable suffix use the same
indexed state, even if checking the result type installed the bound. -/
theorem endpointBeforeRegistration {s t : Check.St} {n key owner f bound e u adj}
    (valid : State (extent s) s) (ty : Good (extent s) owner)
    (fresh : s.callables.get? key = none)
    (run : (Check.declareMonoAt n key owner f).run s = .ok ((),t))
    (hit : t.boundExprs.get? bound = some (e,u,adj)) :
    ∃ a : Check.St, t.callableOrder = key :: a.callableOrder ∧
      FirstWrite a bound (e,u,adj) (t.boundNames.get? bound) ∧
      TypeTrail a t ∧ Pass.CallFrame a t ∧
      ∃ depth original entry v z, State (extent entry) entry ∧
        (Check.exprAt depth original (some .int)).run
          {entry with body := Check.freshBody (.const false)} = .ok (v,z) ∧
        z.boundExprs.get? bound = none ∧ TypeTrail z a ∧
        (HeaderLog a → Pass.CallFrame z t) := by
  obtain ⟨_,_,a,mid,_,order,values,names,trail,calls⟩ :=
    (Index.step n).declareMonoAt valid ty fresh run
  rw [← values] at hit
  have writer := mid.entries _ _ hit
  obtain ⟨depth,original,_,entry,v,z,post,_,_,ok,early,slots,types,res,_,_,_,_,expr,rfl,_,_,_,_,miss,_⟩ :=
    firstExit writer
  exact ⟨a,order,by rw [← names]; exact writer,trail,calls,depth,original,entry,v,z,ok,expr,
    miss,⟨slots,types,res⟩,fun log => (early.1.frame log).trans calls⟩

open _root_.Surface BodyHistory BodyHistory.Pass in
/-- Selection after both drains supplies the separation needed at the
ordinary write. The signature may itself have checked the new bound. -/
theorem endpointOrdinaryHeader {g m st rs s t key e u adj js}
    {w : History g m st} (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (valid : Index.State (Index.extent s) s)
    (run : Check.declareCallables.run s = .ok ((),t))
    (fresh : s.boundExprs.get? key = none) (hit : t.boundExprs.get? key = some (e,u,adj))
    (suffix : Stage t p.declared js) :
    ∃ a : Check.St, ∃ name row,
      Index.FirstWrite a key (e,u,adj) (t.boundNames.get? key) ∧
      a.callables.get? name = none ∧ st.callables.get? name = some row ∧
      Index.TypeTrail a t ∧ CallFrame a st ∧
      ∃ depth original entry v z, Index.State (Index.extent entry) entry ∧
        (Check.exprAt depth original (some .int)).run
          {entry with body := Check.freshBody (.const false)} = .ok (v,z) ∧
        z.boundExprs.get? key = none ∧
        Index.TypeTrail z a ∧ CallFrame z a ∧ CallFrame z st := by
  have d := BodyLimits.roots_distinctDeclarations selected
  have prior := suffix.trail.unique ((direct p.calls).effect.toEffect.trail.unique
    ((logs p).1.unique (unique d)))
  have env := (Index.headerEnv w).earlier ((declare run).trail.env.trans
    (suffix.trail.env.trans ((direct p.calls).effect.toEffect.env.trans (logs p).1.env)))
  obtain ⟨a,name,row,_,_,log,writer,absent,sig,trail,calls⟩ :=
    (Index.ordinaryHeaders env valid run).writers prior key _ fresh hit
  have last := headerCalls p suffix d
  obtain ⟨depth,original,_,entry,v,z,post,_,_,ok,early,slots,types,res,_,_,_,_,expr,rfl,_,_,_,_,miss,_⟩ :=
    firstExit writer
  have before := early.1.frame log
  exact ⟨a,name,row,writer,absent,last.read (unique d).order sig,trail,calls.trans last,
    depth,original,entry,v,z,ok,expr,miss,⟨slots,types,res⟩,before,before.trans (calls.trans last)⟩

open _root_.Surface BodyHistory BodyHistory.Pass in
/-- An action observed by the lower endpoint can still be dispatched
after the upper endpoint, later headers and the two pending queues.
Obtain the definition from the committed job, including its home unit. -/
theorem endpointActionSurvives {g m st rs s t d lo hi incl sp l h v a k ps r js}
    {w : History g m st} (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (range : (Check.tyAt (d+2) (.mk (.range lo hi incl) sp)).run s = .ok (.range l h,t))
    (lower : (Check.withBody (Check.freshBody (.const false))
      (Check.exprAt d lo (some .int))).run s = .ok (v,a))
    (hit : a.callables.get? k = some (.action ps r))
    (suffix : Stage t p.declared js) :
    ∃ i q, At w i q ∧ q.key = k ∧
      Declaration st k q.item q.start.cur ⟨ps,true,r⟩ := by
  obtain ⟨_,_,_,_,first,_,calls,_⟩ := intervalCalls range
  cases first.symm.trans lower
  have distinct := BodyLimits.roots_distinctDeclarations selected
  exact (calls.trans (headerCalls p suffix distinct)).committed w selected hit rfl

open _root_.Surface in
#eval show IO Unit from do
  let call (name : String) (pos : Span) (args : List _root_.Surface.Arg) (whole : Span) :=
    _root_.Surface.Expr.mk (.call (.mk (.path ⟨[⟨name,pos.lo,pos.hi⟩],pos⟩) pos) args) whole
  let move := call "move" ⟨20,24⟩ [] ⟨20,26⟩
  let target := call "dest" ⟨28,32⟩ [] ⟨28,34⟩
  for owner in ([none,some "G<Int>::make"] : List (Option String)) do
    let start : Check.St := {
      units := #[default], model := default, record := true, inMono := owner.isSome, within := owner
      callables := (∅ : Std.HashMap String Check.Callable).insert "move" (.action [] .int)
        |>.insert "dest" (.fn [] .int) }
    for name in ["enabled","steps_to"] do
      let more := if name == "steps_to" then [_root_.Surface.Arg.mk none target] else []
      let test := call name ⟨10,18⟩ (.mk none move :: more) ⟨10,35⟩
      let yes := _root_.Surface.Block.mk [] (.mk (.int 1) ⟨38,39⟩) ⟨36,41⟩
      let bound := _root_.Surface.Expr.mk (.if_ test yes (some (.mk (.int 2) ⟨47,48⟩))) ⟨7,48⟩
      let nested := _root_.Surface.Expr.mk (.block (.mk [] bound ⟨5,50⟩)) ⟨4,51⟩
      for expr in [bound,nested] do
        let (key,st) ← IO.ofExcept (((Check.boundConstAt checkDepth expr false).run start).mapError (·.msg))
        let cx := endpoint (BodyLimits.stateScope st 0) key 0
        unless cx.key == owner.getD "" && BodyLimits.Failure.boundKey cx move == some "move" do
          throw <| IO.userError s!"{name} lost the original probe signature"
        if name == "steps_to" then
          let some (.fn "dest") := BodyLimits.resolved cx ⟨28,32⟩
            | throw <| IO.userError "steps_to lost the later target resolution"
        let wrong := {st with callables := st.callables.insert "move" (.fn [] .int)}
        let bad := endpoint (BodyLimits.stateScope wrong 0) key 0
        unless (BodyLimits.Failure.boundKey bad move).isNone do
          throw <| IO.userError s!"{name} dispatched a pure function as an action"
  IO.println "Checked endpoint action predicates through target writes in both recording modes"

open _root_.Surface in
/-- The action is a probe, while its two inputs and the later target
are all checked values in this conditional bound. -/
theorem endpointStepsTo {c key d b z v p a x f y loc t pos yes no blk s}
    (run : EndpointRun c key (.mk (.if_ (.mk (.call (.mk (.path p) a)
      [.mk none (.mk (.method x f [.mk none y]) loc),.mk none t]) pos)
      (.mk [] yes blk) (some no)) s) d b z v)
    (st : Check.pathText p = "steps_to") :
    CheckedValue c x ∧ CheckedValue c y ∧ CheckedValue c t := by
  cases run.value.conditional with
  | last final => exact False.elim (final _ _ _ rfl)
  | more guard _ _ =>
    obtain ⟨_,_,_,_,eq,probe,target⟩ := guard.stepsTo st
    cases eq
    obtain ⟨recv,args⟩ := probe.inputs .method
    exact ⟨(recv rfl).checked,(args (.head _)).checked,target.checked⟩

open _root_.Surface in
#eval show IO Unit from do
  let named (n : String) (i : Nat) : Ident := ⟨n,i,i+n.length⟩
  let variant (name : String) (i : Nat) : _root_.Surface.Item :=
    let int := named "Int" (i+12)
    .type ⟨named name i,[],.variant [
      ⟨named "Pack" (i+6),.positional [.mk (.path ⟨[int],int.span⟩ []) int.span],⟨i+6,i+16⟩⟩],
      ⟨i,i+17⟩⟩
  let pack := named "Pack" 44
  let ref := Expr.mk (.path ⟨[pack],pack.span⟩) pack.span
  let call := Expr.mk (.call ref [.mk none (.mk (.int 1) ⟨49,50⟩)]) ⟨44,51⟩
  let bind := _root_.Surface.Stmt.let_ (.mk .wild ⟨40,41⟩) none call ⟨36,52⟩
  let hi := Expr.mk (.block (.mk [bind] (.mk (.int 2) ⟨53,54⟩) ⟨34,56⟩)) ⟨34,56⟩
  let range := TypeExpr.mk (.range (.mk (.int 0) ⟨30,31⟩) hi true) ⟨30,56⟩
  let object := _root_.Surface.Item.struct ⟨named "S" 23,[],[⟨named "x" 27,range,⟨27,56⟩⟩],[],⟨22,58⟩⟩
  let define (items : List _root_.Surface.Item) : Except Check.Diag (Unit × Check.St) := do
    let st : Check.St :=
      { units := #[{ (default : Check.SrcUnit) with file := ⟨items⟩ }], model := default, record := true }
    let (_,declared) ← Check.declareTypes.run st
    Check.defineTypes.run declared
  let first := variant "Left" 0
  let last := variant "Right" 60
  let (_,st) ← IO.ofExcept ((define [first,object,last]).mapError (·.msg))
  let some (.ctor (.def_ 0) 0) := st.resAt.get? (0,44,48)
    | throw <| IO.userError "endpoint lost its earlier Pack resolution"
  let some [(0,0),(2,0)] := st.ctors.get? "Pack"
    | throw <| IO.userError "expected two owners of Pack after the endpoint"
  let some (Check.TypeDef.mk "Left" (.variant [⟨"Pack",[⟨"0",.int⟩]⟩])) := st.types[0]?
    | throw <| IO.userError "later declaration changed the earlier payload"
  let .error err := define [first,last,object]
    | throw <| IO.userError "ambiguous Pack resolved without an expected type"
  unless err.span.lo == 44 && err.span.hi == 48 && err.msg == "Pack is a constructor of several types" do
    throw <| IO.userError s!"wrong ambiguous constructor diagnostic {err.msg}"
  -- The local Pack index is selected through the expected Box<Int>.
  -- A later Box<Bool> allocates its own row without publishing either.
  let ty (n : String) (i : Nat) :=
    TypeExpr.mk (.path ⟨[named n i],⟨i,i+n.length⟩⟩ []) ⟨i,i+n.length⟩
  let box := _root_.Surface.Item.type ⟨named "Box" 0,[named "T" 4],.variant [
    ⟨named "Pack" 7,.positional [ty "T" 12],⟨7,14⟩⟩],⟨0,15⟩⟩
  let boxTy (n : String) (i : Nat) :=
    TypeExpr.mk (.path ⟨[named "Box" i],⟨i,i+3⟩⟩ [ty n (i+4)]) ⟨i,i+5+n.length⟩
  let typed := _root_.Surface.Stmt.let_ (.mk .wild ⟨32,33⟩) (some (boxTy "Int" 34)) call ⟨28,52⟩
  let endpt := Expr.mk (.block (.mk [typed] (.mk (.int 2) ⟨53,54⟩) ⟨26,56⟩)) ⟨26,56⟩
  let interval := TypeExpr.mk (.range (.mk (.int 0) ⟨22,23⟩) endpt true) ⟨22,56⟩
  let holder := _root_.Surface.Item.struct ⟨named "S" 16,[],[⟨named "x" 19,interval,⟨19,56⟩⟩,
    ⟨named "y" 59,boxTy "Bool" 62,⟨59,71⟩⟩],[],⟨16,72⟩⟩
  let (_,localRows) ← IO.ofExcept ((define [box,holder]).mapError (·.msg))
  let some (.ctor (.def_ 1) 0) := localRows.resAt.get? (0,44,48)
    | throw <| IO.userError "endpoint lost its expected-type Pack index"
  let some (Check.TypeDef.mk _ (.variant [⟨"Pack",[⟨"0",.int⟩]⟩])) := localRows.types[1]?
    | throw <| IO.userError "later Box instance changed the endpoint payload"
  let some (Check.TypeDef.mk _ (.variant [⟨"Pack",[⟨"0",.bool⟩]⟩])) := localRows.types[2]?
    | throw <| IO.userError "missing distinct Box<Bool> specialization"
  unless localRows.ctors.isEmpty do
    throw <| IO.userError "expected only unpublished generic constructors"
  IO.println "Checked endpoint constructor registration before and after name ambiguity"

open _root_.Surface in
/-- The checker exit precedes the second declaration. The later global
lookup need not be a singleton for the original constructor to exist. -/
theorem endpointEarlierConstructor {c key d b z v e g m rs name id i id' j}
    (run : EndpointRun c key e d b z v)
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (early : z.ctors.get? name = some [(id,i)])
    (late : (id',j) ∈ c.st.ctors.getD name []) :
    (∃ row, (BodyLimits.ctors c (.def_ id))[i]? = some row) ∧
      (∃ row, (BodyLimits.ctors c (.def_ id'))[j]? = some row) := by
  exact ⟨publishedConstructor hc selected (run.published.singleton early),
    publishedConstructor hc selected late⟩

open _root_.Surface NamedDispatch in
/-- Both ends of one annotation, including the later action probe.
Use the owner from each checker visit even if the two keys differ. -/
theorem endpointAnnotationMembers {g m c f act before after pat x loc tail bodySpan s
    recv field lo base method args hi inc rs}
    (evidence : RecordedSuffix g m c f act (before ++ .let_ pat (some (.mk (.range
      (.mk (.field recv field) lo) (.mk (.method base method args) hi) inc) s)) x loc :: after) tail)
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (body : f.body = .mk (before ++ .let_ pat (some (.mk (.range
      (.mk (.field recv field) lo) (.mk (.method base method args) hi) inc) s)) x loc :: after)
        tail bodySpan) :
    ∀ e ∈ [Expr.mk (.field recv field) lo, .mk (.method base method args) hi],
      ∃ d b z, ValueRun d b e (some .int) z ∧
        ∀ {target : BodyLimits.ScanCx}, target.st = c.st → target.unit = c.unit →
          target.key = (if b.inMono || b.synthetic then c.key else "") →
          ∀ {fuel pos}, ¬ (Requirements.forValue target fuel e.sp e.k).issue pos .missingRecord := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,lower,upper⟩ := annotationBounds evidence selected body
  intro e which
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with rfl | rfl
  · obtain ⟨_,checked⟩ := lower.visit
    obtain ⟨_,run⟩ := ValueRun.full checked
    exact ⟨_,_,_,run,lower.noMember hc selected .field⟩
  obtain ⟨_,checked⟩ := upper.visit
  obtain ⟨_,run⟩ := ValueRun.full checked
  exact ⟨_,_,_,run,upper.noMember hc selected .method⟩

open _root_.Surface NamedDispatch in
/-- A constant assignment records both endpoints before body checks.
Use the saved owner even for a reader in a specialization. -/
theorem assignedRangeMembers {g m key before after pat x loc tail outer s site
    recv field lo base method args hi inc} {c : BodyLimits.ScanCx} {row : Check.ConstDef} {rs}
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (found : c.st.consts.get? key = some row)
    (assigned : row.value = some (.mk (.block (.mk (before ++ .let_ pat (some (.mk (.range
      (.mk (.field recv field) lo) (.mk (.method base method args) hi) inc) site)) x loc :: after)
        tail s)) outer)) :
    ∃ d b z l r, (Check.tyAt d (.mk (.range (.mk (.field recv field) lo)
        (.mk (.method base method args) hi) inc) site)).run b = .ok (.range l r,z) ∧
      c.st.boundOwner l = "" ∧ c.st.boundOwner r = "" ∧
      (∀ {fuel pos}, ¬ (Requirements.forValue (endpoint c l row.valueUnit)
        fuel lo (.field recv field)).issue pos .missingRecord) ∧
      (∀ {fuel pos}, ¬ (Requirements.forValue (endpoint c r row.valueUnit)
        fuel hi (.method base method args)).issue pos .missingRecord) := by
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  obtain ⟨_,_,_,_,l,r,_,_,run,_,_,left,right,lower,upper⟩ :=
    assignmentBounds (c := c) w selected found assigned
  refine ⟨_,_,_,_,_,run,left,right,lower.noMember (target := endpoint c l row.valueUnit)
    hc selected .field rfl rfl ?_,upper.noMember (target := endpoint c r row.valueUnit)
    hc selected .method rfl rfl ?_⟩
  · rw [show (endpoint c l row.valueUnit).key = "" from left]; split <;> rfl
  rw [show (endpoint c r row.valueUnit).key = "" from right]; split <;> rfl

open _root_.Surface NamedDispatch.HeaderName in
/-- Exercise the nested visit proof on the same path as the executable
control, including the generic argument and the later tuple sibling. -/
theorem nestedHeaderPath {x y range : _root_.Surface.TypeExpr} {p q r outer mid pair inner} :
    Nested range (.mk (.path p [x,.mk (.path q [
      .mk (.tuple [.mk (.path r [range]) inner,y]) pair]) mid]) outer) :=
  .child .path (.tail _ (.head _)) (.child .path (.head _)
    (.child .tuple (.head _) (.child .path (.head _) .here)))

open _root_.Surface NamedDispatch in
/-- After registration and a second annotation check the first
ordinary name comes from one of the actual type visits. -/
theorem headerReplay {s a t : Check.St} {o te ty p r}
    (registered : Check.declareCallables.run s = .ok ((),a))
    (distinct : BodyHistory.Pass.Unique a)
    (again : (Check.withSelfTy o (Check.ty te)).run a = .ok (ty,t))
    (clean : t.resClash.contains (none,p) = false)
    (empty : s.resAt.get? p = none) (hit : t.resAt.get? p = some r) :
    HeaderName.First s t p r :=
  ((HeaderName.Segment.register registered distinct).trans
    (.selfType again)).first _ _ (.inl clean) empty hit

open _root_.Surface NamedDispatch in
/-- A missing method record on a parameter or result range would
require an ordinary entry at that exact method name. -/
theorem headerMethodFailure {g m u o iface f key adj x method args s lo hi inc site fuel pos}
    {c : BodyLimits.ScanCx} {rs}
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (slot : BodyHistory.Pass.Valid c.st (u,o,iface,f))
    (mem : TypeExpr.mk (.range lo hi inc) site ∈ HeaderName.types f)
    (side : Expr.mk (.method x method args) s = lo ∨ Expr.mk (.method x method args) s = hi)
    (stored : c.st.boundExprs.get? key = some (.mk (.method x method args) s,u,adj))
    (bad : (Requirements.forValue (endpoint c key u) fuel s (.method x method args)).issue
      pos .missingRecord) :
    c.st.resAt.get? (u,method.span.lo,method.span.hi) ≠ none ∧
    ∀ owner, c.st.monoRes.get? (owner,u,method.span.lo,method.span.hi) = none := by
  obtain ⟨_,_,_,_,writer⟩ := endpointRun (c := c) hc stored (by intros _ _ eq; cases eq)
  obtain ⟨_,_,_,_,run,_,region⟩ := writer.selectedValue selected
  have site := HeaderName.ofEndpoint slot mem side (region.methodGap run hc selected bad)
  obtain ⟨hist⟩ := BodyHistory.checkedHistory hc
  refine ⟨?_,site.ordinary hist selected⟩
  rcases site.gap (c := c) (key := key) hc selected (Requirements.methodGap bad) with
    ⟨_,hit,_⟩ | ⟨_,_,hit,_⟩ <;> rw [hit] <;> simp

open _root_.Surface NamedDispatch in
/-- For two field accesses that share a key, the
second check cannot claim ownership. A reader in a different unit or
specialization still uses the first writer's lookup. -/
theorem sharedAnnotationMembers {g m c f act before after pat x loc tail bodySpan s
    recv field lo other name hi rs} {reader : BodyLimits.ScanCx}
    (evidence : RecordedSuffix g m c f act (before ++ .let_ pat (some (.mk (.range
      (.mk (.field recv field) lo) (.mk (.field other name) hi) true) s)) x loc :: after) tail)
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (body : f.body = .mk (before ++ .let_ pat (some (.mk (.range
      (.mk (.field recv field) lo) (.mk (.field other name) hi) true) s)) x loc :: after)
        tail bodySpan) (state : reader.st = c.st) :
    ∃ d b mid z l r a t,
      (Check.tyAt (d+2) (.mk (.range (.mk (.field recv field) lo)
        (.mk (.field other name) hi) true) s)).run b = .ok (.range l r,z) ∧
      ClearEndpoint c l false (.mk (.field recv field) lo) d (boundStart b) a ∧
      ClearEndpoint c r false (.mk (.field other name) hi) d (boundStart mid) t ∧
      (l = r → PriorEndpoint c r t) ∧
      (PriorEndpoint c l a ∨
        (c.st.boundExprs.get? l = some (.mk (.field recv field) lo,c.unit,false) ∧
          ∀ {fuel pos}, ¬ (Requirements.forValue (endpoint reader l c.unit) fuel lo
            (.field recv field)).issue pos .missingRecord)) := by
  obtain ⟨_,_,_,_,_,_,_,_,ty,left,_,lower,upper⟩ := annotationBounds evidence selected body
  refine ⟨_,_,_,_,_,_,_,_,ty,lower,upper,?_,lower.memberAtWriter hc selected .field state⟩
  rintro rfl
  obtain ⟨_,_,_,hit,_⟩ := endpointPresent left
  exact upper.reused hit

open _root_.Surface in
/-- A specialized call retains its constructor row or its function
signature without an extra target-resolution hypothesis. -/
theorem endpointSpecializedCall {c key d b z v p ts mem sp args s g m rs n loc}
    (run : EndpointRun c key (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s) d b z v)
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    : ¬ (Requirements.forValue c n s (.call (.mk (.genericPath p ts (some mem)) sp) args)).issue
      loc .missingRecord := by
  exact (run.selectedValue selected).specializedGap hc selected

open _root_.Surface in
/-- The nested guard receives both histories directly from selection.
There is no separate assumption about the outer block's callable reads. -/
theorem endpointNestedPredicate {c key d b z v p a args pos yes no s ss blk loc g m rs i n j leaf err}
    (run : EndpointRun c key (.mk (.block (.mk ss
      (.mk (.if_ (.mk (.call (.mk (.path p) a) args) pos) yes (some no)) s) blk)) loc) d b z v)
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (st : Check.pathText p = "steps_to")
    (path : ChildPath i (.job c n (.value (.mk (.call (.mk (.path p) a) args) pos))) j leaf)
    (gap : Frontier err j leaf) :
    (∃ k f e, k < i ∧ EndpointValue c c.st e ∧ ChildPath k (.job c f (.value e)) j leaf) ∨
      ∃ k child, k < i ∧ StatementSlot.BlockTarget c.st child ∧ ChildPath k child j leaf := by
  cases (run.selectedValue selected).block.1.conditional with
  | last final => exact False.elim (final _ _ _ rfl)
  | more guard _ _ => exact guard.predicatePath hc selected (.predicate (.inr st)) path gap

open BodyHistory in
/-- A bound cannot inherit an unsigned specialization, even if the
same expression is later read inside a method. Recover both ends of
the model-lowering interval for the name in the diagnostic. -/
theorem ordinaryInheritedName {g m} {c : BodyLimits.ScanCx} {pos key x err}
    {hist : History g m c.st} {rs : BodyLimits.RequestRoots c.st}
    (p : Phases hist) (selected : BodyLimits.roots c.st = .ok rs)
    (miss : Inherited c key x pos err) :
    let site := (c.unit,pos.lo,pos.hi)
    p.defined.resAt.get? site = none ∧
      ∃ name, p.lowered.resAt.get? site = some (.fn name) ∧
        c.st.resAt.get? site = some (.fn name) ∧ signature (c.st.callables.get? name) = none := by
  obtain ⟨name,missing,_,_,hit,empty,created⟩ := miss.read.origin p selected
  exact ⟨empty,name,created,hit,missing⟩

open BodyHistory in
/-- A selected predicate cannot end in a dispatch with a name
introduced by model lowering. No separate span premise is needed. -/
theorem residualRootTail {g m st idx r j err fuel} {hist : History g m st}
    {rs : BodyLimits.RequestRoots st} (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (init : st.callables.get? rs.initial.key = some (.action [] rs.state))
    (next : st.callables.get? rs.next.key = some (.action [rs.state] rs.state))
    (member : RootAt rs idx false r) :
    ¬ RemainingSite g m st j (.job (BodyLimits.Failure.rootCx st r) fuel
      (.value (_root_.Surface.Check.blockTail r.fn.body))) err := by
  intro miss
  obtain ⟨outside,used⟩ := miss.excluded p selected
  exact used (outside.root selected init next member).blockTail

open _root_.Surface BodyHistory in
/-- A receiver in a constant value uses the assignment unit, even
when the caller and the assignment were defined in different files. -/
theorem residualConstantReceiver {g m st key row x f args s j err fuel}
    {hist : History g m st} {rs : BodyLimits.RequestRoots st} {c : BodyLimits.ScanCx}
    (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (found : st.consts.get? key = some row)
    (assigned : row.value = some (.mk (.method x f args) s)) (unit : c.unit = row.valueUnit) :
    ¬ RemainingSite g m st j (.job c fuel (.value x)) err := by
  intro miss
  obtain ⟨outside,used⟩ := miss.excluded p selected
  have clear := (outside.assignment found assigned).ofMk.takeExprKind_method.1
  rw [← unit] at clear
  exact used clear

open _root_.Surface in
/-- Even when the recording mixes shared, specialized and local range
bounds, a refusal has the reported source location and a named tag. -/
theorem selectedFailureSite {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {g m problem} (hc : Check.checkModel g m true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (init : st.callables.get? rs.initial.key = some (.action [] rs.state))
    (next : st.callables.get? rs.next.key = some (.action [rs.state] rs.state))
    (bad : BodyLimits.scan st = .error problem) :
    ∃ c tag, problem.unit = c.unit ∧ problem.key = c.key ∧
      problem.kind = .limit tag ∧ RequestLimit rs c problem.span tag := by
  rcases selectedCases hc selected init next with ⟨_,_,ok⟩ | ⟨_,failed,why⟩
  · exact nomatch bad.symm.trans ok
  cases Except.error.inj (failed.symm.trans bad)
  obtain ⟨c,s,tag,loc,kind,limit⟩ := why
  exact ⟨c,tag,loc.unit,loc.owner,kind,loc.site.symm ▸ limit⟩

theorem noMissingRecord {p : Input} {rs : BodyLimits.RequestRoots p.st}
    {frame g m problem} (v : Valid frame g m p) (input : BodySound.InputFor p rs)
    (selected : BodyLimits.roots p.st = .ok rs)
    (bad : BodyLimits.scan p.st = .error problem) : problem.kind ≠ .missingRecord := by
  have init : p.st.callables.get? rs.initial.key = some (.action [] rs.state) := by
    rw [input.initial]; exact input.initSig
  have next : p.st.callables.get? rs.next.key = some (.action [rs.state] rs.state) := by
    rw [input.next]; exact input.nextSig
  obtain ⟨_,_,_,_,kind,_⟩ := selectedFailureSite v.checked selected init next bad
  rw [kind]
  nofun

/-- All body paths, including action probes, are covered when
the recording contains no stored range endpoints. -/
theorem withoutStoredBounds {p : Input} {rs : BodyLimits.RequestRoots p.st} {frame g m}
    (v : Valid frame g m p) (input : BodySound.InputFor p rs)
    (selected : BodyLimits.roots p.st = .ok rs)
    (empty : ∀ key, p.st.boundExprs.get? key = none) :
    (∃ S, Covered (BodySound.checkedBodies Source) { p with S }) ∨
      ∃ problem, BodyLimits.scan p.st = .error problem ∧ Named rs problem := by
  rcases requestBoundCases v input selected with covered | ⟨problem,bad,limit | miss⟩
  · exact .inl covered
  · exact .inr ⟨problem,bad,limit⟩
  cases miss with
  | entry _ _ _ stored => exact nomatch (empty _).symm.trans stored

open _root_.Surface NamedDispatch.HeaderName in
/-- A shared key can point to either side of a nested declaration.
The writer's declaration is sufficient even for a different reader. -/
theorem onlyDeclaredBounds {p : Input} {rs : BodyLimits.RequestRoots p.st} {frame g m problem}
    (v : Valid frame g m p) (input : BodySound.InputFor p rs)
    (selected : BodyLimits.roots p.st = .ok rs)
    (bad : BodyLimits.scan p.st = .error problem)
    (declared : ∀ key e u adj, p.st.boundExprs.get? key = some (e,u,adj) →
      ∃ te lo hi inc sp, DeclarationType p.st u te ∧
        Nested (.mk (.range lo hi inc) sp) te ∧ (e = lo ∨ e = hi)) :
    Named rs problem := by
  rcases requestBoundCases v input selected with ⟨_,covered⟩ | ⟨_,failed,why⟩
  · obtain ⟨_,request,_⟩ := covered.layout
    exact nomatch bad.symm.trans request.scan
  cases Except.error.inj (failed.symm.trans bad)
  rcases why with limit | miss
  · exact limit
  cases miss with
  | entry _ _ write stored _ cost =>
    obtain ⟨_,_,_,_,_,source,inside,side⟩ := declared _ _ _ _ stored
    exact (write.notDeclaration selected source inside side cost).elim

open BodyHistory BodyHistory.Slots in
/-- A late specialization can first introduce a key in a local
annotation. Its enclosing source body is disjoint from the model write. -/
theorem lateBoundBody {g m st err key e adj} {hist : History g m st}
    (p : Phases hist) (outside : OutsideDispatch hist err)
    (empty : p.lowered.boundExprs.get? key = none)
    (stored : st.boundExprs.get? key = some (e,err.unit,adj)) :
    ∃ (q : BodyHistory.Block) (d : _root_.Surface.Check.St),
      Good ((ordinaryName err.unit err.span).home q.start.cur) q.item.body ∧
      (checkBlock q.sig q.item).run q.start = .ok ((),d) ∧
      BoundOrigin.Inserted key (e,err.unit,adj) q.start d := by
  obtain ⟨v,mem,q,d,pos,run,hit⟩ := BoundOrigin.late p ⟨empty,stored⟩
  refine ⟨q,d,?_,run,hit⟩
  rw [(BodyExpr.Registry.blockMode pos).1]
  exact outside.body (by rw [p.visits]; exact List.mem_append_right _ mem) pos

open BodyHistory in
/-- Reusing an earlier key during model lowering cannot make the
model its writer, even if the payload happens to be identical. -/
theorem sharedBoundBeforeModel {g m st key value other} {hist : History g m st}
    (p : Phases hist) (stored : p.declared.boundExprs.get? key = some value) :
    ¬ BoundOrigin.Inserted key other p.defined p.lowered := by
  intro hit
  have keep := (NamedDispatch.HeaderName.Lookup.schedule p).1.bounds key value stored
  exact nomatch hit.absent.symm.trans keep.1

open BodyHistory BodyHistory.Slots in
/-- An assignment may come from an imported given. Disjointness
uses the value unit of the first writer, including when it is zero. -/
theorem boundInAssignment {g m st err key value a b} {hist : History g m st}
    (p : Phases hist) (outside : OutsideDispatch hist err)
    (start : ConstantRows.headers.run (BodyEntry.recordingStart st) = .ok ((),a))
    (types : ConstantRows.Visits ConstantRows.checkType a a.constOrder b)
    (write : BoundOrigin.ConstantAt ConstantRows.checkValue b p.declared a.constOrder key value) :
    ∃ k row x, ∃ v : ConstantRows.Visit st p.declared k row x,
      Good ((ordinaryName err.unit err.span).home row.valueUnit) x ∧
      BoundOrigin.Inserted key value (ConstantRows.entering v.before row) v.after := by
  obtain ⟨k,row,x,found,val,_,_,v,hit⟩ := BoundOrigin.assignment p start types write
  exact ⟨k,row,x,v,outside.assignment found val,hit⟩

open _root_.Surface BodyHistory BodyHistory.Slots in
/-- A constant type and its assigned expression can belong to different
files. The type visit uses the file of the declaration. -/
theorem boundInConstantType {g m st err key value a b} {hist : History g m st}
    (p : Phases hist) (outside : OutsideDispatch hist err)
    (values : ConstantRows.Visits ConstantRows.checkValue b a.constOrder p.declared)
    (write : BoundOrigin.ConstantAt ConstantRows.checkType a b a.constOrder key value) :
    ∃ k ∈ a.constOrder, ∃ row y z ty, st.consts.get? k = some row ∧
      Good ((ordinaryName err.unit err.span).home row.unit) row.item.ty ∧
      (Check.tyAt (checkDepth - 1) row.item.ty).run (BoundOrigin.constantStart y k row) =
        .ok (ty,z) ∧ BoundOrigin.Inserted key value (BoundOrigin.constantStart y k row) z := by
  obtain ⟨k,mem,row,y,z,ty,found,decl,_,_,run,hit⟩ := BoundOrigin.constantType p values write
  exact ⟨k,mem,row,y,z,ty,found,outside.declaration decl,run,hit⟩

open _root_.Surface in
/-- Reusing a cached constant type never creates a new endpoint. -/
theorem cachedConstantBound {s t : Check.St} {k key value d pos ty cached}
    (found : s.constTys.get? k = some cached)
    (run : (Check.constTyAt (d+1) k pos).run s = .ok (ty,t)) :
    ¬ BoundOrigin.Inserted key value s t := by
  intro hit
  exact nomatch (hit.constTy run).1.symm.trans found

open _root_.Surface in
/-- A hit at the entry key cannot claim a write by any other alias. -/
theorem cachedAliasBound {s t : Check.St} {k key value d name ty target u cached}
    (decl : s.names.get? k = some (.alias target u))
    (found : s.aliasTys.get? k = some cached)
    (run : (Check.typeNamedAt (d+1) k name).run s = .ok (ty,t)) :
    ¬ BoundOrigin.Inserted key value s t := by
  rw [BodyHistory.Pass.aliasCached decl found name d] at run
  cases run
  intro hit
  exact nomatch hit.absent.symm.trans hit.present

open _root_.Surface BodyHistory BodyHistory.Slots in
/-- Follow a type supplied at a use site or declared in its own file
down to the first writing child, with the source name exclusion. -/
theorem nestedAliasWriter {g m st err s key value d ty} {hist : History g m st}
    (p : Phases hist) (outside : OutsideDispatch hist err)
    (same : st.names = s.names) (hit : BoundOrigin.AliasWrite s d key value ty) :
    ∃ u te x n b z v, DeclarationType st u te ∧ NamedDispatch.HeaderName.Nested x te ∧
      Good ((ordinaryName err.unit err.span).home u) x ∧ n ≤ d ∧ b.cur = u ∧
      (Check.tyAt n x).run b = .ok (v,z) ∧ BoundOrigin.Inserted key value b z ∧
      BoundOrigin.Terminal key value b z n x := by
  obtain ⟨_,te,u,_,_,_,decl,_,run,write⟩ := hit.source p same
  obtain ⟨x,n,b,z,v,path,depth,pre,check,new,stop,_⟩ := write.nested run
  exact ⟨u,te,x,n,b,z,v,decl,path,BoundOrigin.nestedGood path (outside.declaration decl),
    depth,pre.cur,check,new,stop⟩

open _root_.Surface BodyHistory.Slots BodyLimits.Occurrence in
/-- A nested block can force another range through a let annotation.
The stored endpoint still cannot charge an absent name in the block. -/
theorem nestedBlockBound {s t : Check.St} {err : BodyLimits.Problem} {key adj d b sp want v e}
    (inputs : BoundOrigin.Flow.Inputs (ordinaryName err.unit err.span) s)
    (away : BoundOrigin.OutsideName err s.cur (.mk (.block b) sp))
    (run : (Check.exprAt d (.mk (.block b) sp) want).run s = .ok (v,t))
    (hit : BoundOrigin.Inserted key (e,err.unit,adj) s t)
    (cost : ∀ i, ByRole.Cost err.span (visit i (.expr e)) 1 .resolution) : False :=
  BoundOrigin.chargedName (err := err) cost (inputs.expression away run hit)

open BodyHistory BodyHistory.Slots BodyLimits.Occurrence in
/-- A method queued by model lowering has the same exclusion as an
ordinary definition, including bounds created during owner lookup. -/
theorem queuedMethodBound {g m st err key e adj}
    {hist : History g m st} {v : Visit} {p : Phases hist}
    (queued : v ∈ p.late) (outside : OutsideDispatch hist err)
    (model : ModelWrite p err) {rs : BodyLimits.RequestRoots st}
    (selected : BodyLimits.roots st = .ok rs)
    (hit : BoundOrigin.Inserted key (e,err.unit,adj) v.before v.after)
    (cost : ∀ i, ByRole.Cost err.span (visit i (.expr e)) 1 .resolution) : False := by
  have mem : v ∈ hist.visits := by rw [p.visits]; exact List.mem_append_right _ queued
  exact BoundOrigin.chargedName (err := err) cost (BoundOrigin.Flow.visit model selected outside mem hit)

open _root_.Surface BodyHistory BodyHistory.Slots BodyLimits.Occurrence in
/-- A bound forced during registration is protected even when the
header consults an implementation collected between signatures. -/
theorem firstRegistrationBound {g m st s t err key e adj}
    {hist : History g m st} {p : Phases hist} {rs : BodyLimits.RequestRoots st}
    (model : ModelWrite p err) (selected : BodyLimits.roots st = .ok rs)
    (outside : OutsideDispatch hist err)
    (front : Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),s))
    (calls : Check.declareCallables.run s = .ok ((),t))
    (hit : NamedDispatch.HeaderName.Registered s t st key (e,err.unit,adj))
    (cost : ∀ i, ByRole.Cost err.span (visit i (.expr e)) 1 .resolution) : False :=
  BoundOrigin.chargedName (err := err) cost
    (BoundOrigin.Flow.registered model selected outside front calls hit)

open BodyHistory BodyHistory.Slots BodyLimits.Occurrence in
/-- An earlier writer wins even if the model later requests the same key.
A missing model signature cannot charge that earlier endpoint. -/
theorem reusedBoundBeforeModel {g m st err key e adj}
    {hist : History g m st} {p : Phases hist} {rs : BodyLimits.RequestRoots st}
    (model : ModelWrite p err) (selected : BodyLimits.roots st = .ok rs)
    (outside : OutsideDispatch hist err)
    (earlier : p.defined.boundExprs.get? key = some (e,err.unit,adj))
    (cost : ∀ i, ByRole.Cost err.span (visit i (.expr e)) 1 .resolution) : False := by
  obtain ⟨_,middle,after⟩ := NamedDispatch.HeaderName.Lookup.schedule p
  have retained := ((middle.trans after).bounds _ _ earlier).1
  have first := BoundOrigin.Flow.inModel model selected outside
    (BoundOrigin.stored p selected retained) (BoundOrigin.chargedName (err := err) cost)
  cases first.absent.symm.trans earlier

open _root_.Surface BodyHistory.Slots BodyLimits.Occurrence in
/-- The generic method reference itself may occupy the protected name.
Only its type arguments can supply a bound during instantiation. -/
theorem modelGenericReference {s t : Check.St} {key p ts m sp what result e adj}
    {err : BodyLimits.Problem}
    (entry : BoundOrigin.Flow.Inputs (ordinaryName err.unit err.span) s)
    (args : Good ((ordinaryName err.unit err.span).home s.cur) ts)
    (run : (Check.callable (.mk (.genericPath p ts (some m)) sp) what).run s = .ok (result,t))
    (hit : BoundOrigin.Inserted key (e,err.unit,adj) s t)
    (paid : ∀ i, ByRole.Cost err.span (visit i (.expr e)) 1 .resolution) : False := by
  have guard : ∀ q us j, ExprKind.genericPath p ts (some m) = .genericPath q us (some j) →
      Good ((ordinaryName err.unit err.span).home s.cur) us := by
    intro q us j eq
    cases eq
    exact args
  have after := (BoundOrigin.Flow.Safe.callable (.mk (.genericPath p ts (some m)) sp) what
    guard (entry.start hit.absent) run).1
  exact BoundOrigin.chargedName (err := err) paid (after.payload hit.present)

open _root_.Surface BodyHistory.Slots BodyLimits.Occurrence BoundOrigin.Flow.Lower in
/-- The argument exclusion follows from the head's occurrence budget.
No disjointness hypothesis on the generic type arguments is needed. -/
theorem modelGenericHead {s t : Check.St} {key ts m sp what result e adj depth}
    {p : _root_.Surface.Path} {err : BodyLimits.Problem}
    (entry : BoundOrigin.Flow.Inputs (ordinaryName err.unit err.span) s)
    (head : p.span = err.span)
    (room : ByRole.Room err.span
      (visit depth (.expr (.mk (.genericPath p ts (some m)) sp))) 1 .resolution)
    (run : (Check.callable (.mk (.genericPath p ts (some m)) sp) what).run s = .ok (result,t))
    (hit : BoundOrigin.Inserted key (e,err.unit,adj) s t)
    (paid : ∀ i, ByRole.Cost err.span (visit i (.expr e)) 1 .resolution) : False := by
  apply modelGenericReference entry _ run hit paid
  by_cases same : s.cur = err.unit
  · rw [same]
    exact Direct.arguments (err := err) (.generic rfl head) room _ .here
  exact Operand.other (x := .genericPath p ts (some m)) same

open _root_.Surface BodyHistory.Slots BodyLimits.Occurrence BoundOrigin.Flow.Lower in
/-- A quantified fairness binder and a named fairness in its tail
cannot both consume the same ordinary resolution slot. -/
theorem fairnessTailApart {bs loc pos bsp depth} {err : BodyLimits.Problem}
    {p : _root_.Surface.Path}
    (used : ¬ Good ((ordinaryName err.unit err.span).home err.unit)
      (bs : List _root_.Surface.Binder))
    (room : ByRole.Room err.span (visit depth (.expr
      (.mk (.quant .all bs (.mk [] (.mk (.path p) pos) bsp)) loc))) 1 .resolution) :
    p.span ≠ err.span := by
  intro same
  apply Spent.noReference (err := err) _ room
  · exact ⟨_,.next (.quant rfl) .here,.path rfl same⟩
  exact ⟨_,.here,used⟩

open _root_.Surface BodyHistory BoundOrigin.Flow.Lower in
/-- A setting in a spec and the tail of a fairness function in that
unit use separate resolution slots, even when the spec is imported. -/
theorem importedFairnessApart {g m st} (h : History g m st)
    {rs : BodyLimits.RequestRoots st} (selected : BodyLimits.roots st = .ok rs)
    {err : BodyLimits.Problem} {item : _root_.Surface.SpecItem} {id x pos} {f : _root_.Surface.FnItem}
    {p : _root_.Surface.Path} (spec : _root_.Surface.Item.spec item ∈ st.units[err.unit]!.file.items)
    (setting : _root_.Surface.ModelEntry.set id x pos ∈ item.entries)
    (listed : BodyExpr.Registry.Listed st err.unit f) (paid : Spent err x)
    (tail : (Check.blockTail f.body).k = .path p) : p.span ≠ err.span :=
  fun same => Root.apart h (BodyLimits.roots_spanInjective selected)
    (.spec spec setting) (.formula listed) paid ⟨_,.here,.path tail same⟩

open _root_.Surface BodyHistory BoundOrigin.Flow.Lower in
/-- The two settings need not come from distinct model declarations. -/
theorem modelSettingsApart {g m st} (h : History g m st)
    {rs : BodyLimits.RequestRoots st} (selected : BodyLimits.roots st = .ok rs)
    {err : BodyLimits.Problem} {id x pos id' y pos' ts field}
    {p : _root_.Surface.Path} (unit : err.unit = 0)
    (one : _root_.Surface.ModelEntry.set id x pos ∈ st.model.entries)
    (two : _root_.Surface.ModelEntry.set id' y pos' ∈ st.model.entries)
    (paid : Spent err x) (head : y.k = .genericPath p ts (some field)) : p.span ≠ err.span := by
  have src : Root st err.unit x := unit.symm ▸ Root.model one
  have free := paid.exterior h (BodyLimits.roots_spanInjective selected) src
  exact fun same => free _ _ (.model two) unit.symm ⟨_,.here,.generic head same⟩

open _root_.Surface BodyHistory BoundOrigin.Flow.Lower NamedDispatch.HeaderName in
/-- The inner endpoint of a named formula can itself call a function.
Allow that resolution and demand its actual final signature. -/
theorem formulaEndpointSignature {g m st} {h : History g m st} (p : Phases h)
    {rs : BodyLimits.RequestRoots st} (selected : BodyLimits.roots st = .ok rs)
    {err : BodyLimits.Problem} {f : _root_.Surface.FnItem} {name}
    (listed : BodyExpr.Registry.Listed st err.unit f)
    (paid : Spent err (Check.blockTail f.body))
    (hit : st.resAt.get? (err.unit,err.span.lo,err.span.hi) = some (.fn name)) :
    Lookup.Signed st name :=
  (paid.exterior h (BodyLimits.roots_spanInjective selected) (.formula listed)).signed
    p selected hit

open _root_.Surface in
/-- Recover a constant assignment from a path in the receiver of a
method. The resolution and expression can have distinct source spans. -/
theorem endpointReceiverConstant {g m c key d b z v p a f xs s k}
    (run : EndpointRun c key (.mk (.method (.mk (.path p) a) f xs) s) d b z v)
    (hc : Check.checkModel g m true = .ok c.st)
    (clean : BodyLimits.Failure.resolutionClash c p.span = false)
    (read : BodyLimits.resolved c p.span = some (.const k)) :
    ∃ row x, c.st.consts.get? k = some row ∧ row.value = some x := by
  obtain ⟨_,_,decl,saved⟩ := run.value.method.pathRead .plain hc clean
  exact ConstantRows.value hc (decl k (Option.some.inj (saved.symm.trans read)))

open _root_.Surface in
/-- A shorthand between an explicit input and a spread has its own
resolution. The two value children retain their separate type slots. -/
theorem endpointRecordInputs {g m c key d b z v p ts left x mid base s f loc}
    (run : EndpointRun c key (.mk (.field (.mk (.struct p ts
      [(left,some x),(mid,none)] (some base)) s) f) loc) d b z v)
    (hc : Check.checkModel g m true = .ok c.st)
    (clean : BodyLimits.Failure.resolutionClash c mid.span = false) :
    CheckedValue c x ∧ CheckedValue c base ∧
      ∃ r, BodyLimits.resolved c mid.span = some r ∧ ∀ k, r ≠ Check.Res.fn k := by
  have seen := run.value.field
  exact ⟨(seen.recordInput (name := left) (.head _)).checked,
    (seen.recordInput (name := default) (.tail _ (.tail _ (.head _)))).checked,
    seen.shorthand hc (.tail _ (.head _)) clean⟩

open _root_.Surface NamedDispatch in
/-- Either input of a projected literal can leave an unwritten name.
The shorthand between them writes only its own resolution. -/
theorem endpointRecordVacancy {c key d b z v p ts left x mid base s f loc rs pos}
    (run : EndpointRun c key (.mk (.field (.mk (.struct p ts
      [(left,some x),(mid,none)] (some base)) s) f) loc) d b z v)
    (selected : BodyLimits.roots c.st = .ok rs)
    (site : Unwritten c x pos ∨ Unwritten c base pos) :
    NamedDispatch.Vacant (.mk (.field (.mk (.struct p ts
      [(left,some x),(mid,none)] (some base)) s) f) loc) pos b z := by
  refine Unwritten.writer (Unwritten.child ?_ ChildVisit.field) run selected
  rcases site with explicit | spread
  · exact explicit.child (ChildVisit.recordInput (name := left) (.head _))
  exact spread.child (ChildVisit.recordInput (name := default) (.tail _ (.tail _ (.head _))))

open _root_.Surface in
/-- The first domain and filter survive a later type domain and
projection. Source order places the projection before the filter. -/
theorem endpointComprehension {c key d b z v seq x first a second te loc keep project s f outer}
    (run : EndpointRun c key (.mk (.method (.mk (BinderVisit.collect seq project
      [.mk first (.in_ x) a,.mk second (.type te) loc] (some keep)) s) f []) outer) d b z v) :
    CheckedValue c x ∧ CheckedValue c keep ∧ CheckedValue c project := by
  obtain ⟨domains,value,filter⟩ := BinderVisit.collection (seq := seq) (s := s)
    (bs := [.mk first (.in_ x) a,.mk second (.type te) loc]) (e := project) (g := some keep)
  have seen := run.value.method
  exact ⟨EndpointValue.checked (seen.binderPart (domains (.head _))),
    EndpointValue.checked (seen.binderPart (filter _ rfl)),EndpointValue.checked (seen.binderPart value)⟩

open _root_.Surface in
/-- A sequence element and quantified block tail both survive the
closing scope, even though the scan skips the sequence node. -/
theorem endpointSum {c key d b z v x y pat dom loc result blk s}
    (run : EndpointRun c key (.mk (.quant .sum [.mk pat (.in_ (.mk (.seq [x,y]) dom)) loc]
      (.mk [] result blk)) s) d b z v) : CheckedValue c y ∧ CheckedValue c result := by
  obtain ⟨domains,block⟩ := BinderVisit.quantified (q := .sum) (s := s)
    (bs := [.mk pat (.in_ (.mk (.seq [x,y]) dom)) loc]) (body := .mk [] result blk)
  have input : EndpointValue c z _ := run.value.binderPart (domains (.head _))
  obtain ⟨tail,_⟩ := run.value.binderPart block
  exact ⟨(input.element .seq (.tail _ (.head _))).checked,tail.checked⟩

/-- Scanning a range length skips the range node itself. The checker still
records the receiver range and both integer operands. -/
theorem endpointLengthInputs {c key d b z v lo hi closed sp f args s}
    (run : EndpointRun c key (.mk (.method (.mk (.range lo hi closed) sp) f args) s) d b z v) :
    CheckedValue c (.mk (.range lo hi closed) sp) ∧ CheckedValue c lo ∧ CheckedValue c hi := by
  have recv := run.value.method
  exact ⟨recv.checked,recv.rangePair.1.checked,recv.rangePair.2.checked⟩

#eval show Lean.CoreM Unit from do
  let names := [
    ``nothing, ``Reads.variable, ``Stable.here, ``Stable.less,
    ``Below.key, ``Below.outer, ``Stable.bound, ``Stable.payload,
    ``Reads.project, ``conjunction, ``batch, ``fields,
    ``product, ``natural, ``seqElements, ``distinctSeqNames,
    ``full, ``atSelf, ``setCheck, ``optionCheck,
    ``sequenceCheck, ``mapCheck, ``buildRows, ``branch,
    ``variant, ``FieldOf.scanned, ``Path.scanned, ``Path.structFields,
    ``Path.positive, ``Path.bound, ``Path.builds, ``Stable.state,
    ``generatedCheck, ``IntLiteral.value, ``Remaining.values, ``literals,
    ``endpointWriter, ``EndpointRun.integerVisit, ``IntegerVisit.recorded, ``endpointInteger,
    ``IntegerSite.noBits, ``IntegerSite.ready, ``IntegerSite.literal, ``IntegerSite.minus,
    ``IntegerVisit.noSuffix, ``IntegerVisit.operand, ``IntegerVisit.expectedChild,
    ``IntegerVisit.minusScan, ``IntegerTerm.value, ``IntegerSite.term,
    ``IntegerVisit.literal, ``IntegerVisit.minus, ``remainingOfComputed,
    ``EndpointRegion.integer, ``EndpointRegion.integerSiblings, ``EndpointRegion.integerPair,
    ``IntegerOp.values, ``EndpointRegion.integerDefault, ``IntegerVisit.direct,
    ``IntegerOp.Numeric.none, ``IntegerOp.inputs, ``IntegerOp.unwrapped,
    ``IntegerOp.term, ``IntegerVisit.binary,
    ``EndpointRegion.integerLast, ``EndpointRegion.arithmeticOperand,
    ``EndpointRegion.subtractionStep, ``EndpointRegion.subtractionOperand,
    ``IntegerVisit.atPosition, ``IntegerOp.fold, ``IntegerVisit.chain, ``fourOperands,
    ``BodyExpr.Coercion.checked, ``Skipped.under, ``Accumulator.same,
    ``Accumulator.spine, ``Accumulator.typed, ``Accumulator.cost,
    ``Accumulator.skipped, ``Skipped.bound, ``Accumulator.bound,
    ``Skipped.lower, ``Skipped.upper, ``Accumulator.range,
    ``SkippedType.keyedAt, ``SkippedType.ordinaryAt, ``SkippedType.absent,
    ``EndpointRun.skippedKeyed, ``IntegerOp.Root.unwritten,
    ``PrefixEmpty.read, ``PrefixEmpty.ofPlain, ``PrefixEmpty.body, ``SkippedType.letCost,
    ``Early.scheduled, ``Early.passes, ``Early.Passes.initial, ``Early.Passes.metadata,
    ``Early.Passes.writer, ``Early.declarationCases, ``ConstantRows.Visit.skipped,
    ``Accumulator.constant, ``assignedFour, ``beforeAnnotation,
    ``Early.Seen.one, ``Early.Seen.fields, ``Early.Seen.positional, ``Early.Seen.variants,
    ``Early.Written.typeNamed, ``Early.Written.named, ``Early.Written.definitions,
    ``Early.Passes.fills, ``Early.Passes.definitionWriter, ``Early.FillWriter.visit, ``Early.beforeBodies,
    ``BoundOrigin.bareCall, ``BoundOrigin.resultTables,
    ``Early.Written.cut, ``Early.Written.changed, ``Early.arguments,
    ``Early.Written.endpoint, ``Early.Written.range, ``Early.Written.nested, ``Early.skippedNested,
    ``Early.Environment.refl, ``Early.Environment.advance, ``Early.Environment.declaration,
    ``Early.Source.more, ``Early.Written.source, ``Early.FillWriter.source,
    ``Early.Written.instanceVisit, ``Early.Environment.trans, ``Early.Located.declared,
    ``Early.Source.resolve, ``Early.FillWriter.endpoint, ``definitionEndpoint,
    ``Early.Written.parameters, ``Early.Written.header, ``Early.HeaderVisit.endpoint,
    ``Early.Written.cutRegistration, ``Early.Written.registration, ``Early.Passes.headerEnv,
    ``Early.Passes.registrationWriter, ``Early.Passes.beforeConstants,
    ``Early.Written.constTy, ``Early.Written.checkType, ``Early.Passes.headers,
    ``Early.Passes.constantTypeWriter, ``Early.Passes.beforeValues,
    ``Early.Written.checkValue, ``Early.Passes.constantValueWriter, ``Early.AssignmentWrite.notSkippedChild,
    ``Early.declarationWrites, ``Early.expressionWriter,
    ``Early.Written.stamp, ``Early.Written.notExpected, ``Early.Written.inner,
    ``Early.Written.beforeExpected, ``Early.Written.value, ``Early.Written.below,
    ``Early.declarationExpression,
    ``BodyExpr.contextState, ``Early.ChildWrite.under, ``Early.Written.pair,
    ``Early.Written.defaultPair, ``Early.Written.spine, ``Early.Written.typedChain,
    ``Early.Written.arithmetic,
    ``Conditions.nextWindow, ``Conditions.finalWindow, ``Conditions.inputWindow,
    ``Early.Safe.defOf, ``Early.Safe.showTy, ``Early.Safe.showQ, ``Early.Safe.bind,
    ``Early.Safe.structFields, ``Early.Safe.structPattern, ``Early.Safe.letPatternAt, ``Early.Safe.notePat,
    ``Early.Written.input, ``Early.Written.sequence, ``Early.Written.scoped, ``Early.Written.block,
    ``Early.Written.insertion, ``Early.Written.visits, ``Early.Written.closing, ``Early.Written.conditional,
    ``ValueArms.Schedule.unchanged, ``ValueArms.permuted, ``ValueArms.scopedWindow,
    ``StatementSlot.Slice.scrutinee, ``Early.Safe.variantCtors, ``Early.Safe.heads,
    ``Early.Safe.uncoveredAt, ``Early.Safe.uncovered, ``Early.Safe.missing, ``Early.Safe.exhaustive,
    ``Early.Written.arms, ``Early.Written.matching,
    ``Early.AliasWrite.before, ``Early.Written.pattern, ``Early.Written.matchInputs,
    ``RecordVisit.Ordered.visits, ``RecordVisit.schedule, ``RecordVisit.inputWindow,
    ``Early.Valid.constantStart, ``Early.Written.constructorLookup, ``Early.AliasWrite.source,
    ``Early.Written.generic, ``Early.Written.recordHeader, ``Early.Written.pathLookup,
    ``Early.Written.fieldVisits, ``Early.Written.recordInputs,
    ``NamedDispatch.NameSlice.field, ``NamedDispatch.NameSlice.receiver,
    ``Early.Safe.derivedField, ``Early.Safe.noteRes, ``Early.Written.fieldInput,
    ``Early.Written.methodReceiver, ``Early.Written.actionReceiver,
    ``ActionPredicate.methodSchedule, ``ActionPredicate.methodSetup, ``ActionPredicate.negativeReceiverAt,
    ``Early.Safe.defKey?At, ``Early.Safe.methodKey, ``Early.Written.afterActionReceiver,
    ``Early.Written.negativeReceiver, ``Early.Written.ordered, ``Early.Written.methodArgument,
    ``Early.Written.actionMethod,
    ``Early.Safe.expectTy, ``Early.Safe.addRef, ``Early.Safe.scalarType?,
    ``Arguments.Schedule.trace, ``Arguments.methodSchedule, ``Arguments.namedSchedule,
    ``Early.Written.dispatch, ``Early.Written.arguments, ``Early.Written.methodInputs,
    ``Early.Written.callArgument, ``Early.Written.namedInputs,
    ``Arguments.Instantiated.frame, ``Arguments.GenericSchedule.prepared,
    ``Arguments.genericSchedule, ``ActionPredicate.specializedSchedule,
    ``Early.Written.instantiated, ``Early.Written.genericSchedule,
    ``Early.Written.genericInputs, ``Early.Written.genericProbe,
    ``ActionPredicate.directSchedule, ``ActionPredicate.enabledWindow, ``ActionPredicate.stepsWindows,
    ``Early.Written.directProbe, ``Early.Written.probeUnder,
    ``Early.Written.enabledInputs, ``Early.Written.stepsInputs,
    ``BinderVisit.collectionSchedule, ``BinderVisit.quantifiedSchedule, ``BinderVisit.mapSchedule,
    ``Early.Safe.go, ``Early.Safe.finite, ``Early.Written.typeDomain, ``Early.Written.binderVisits,
    ``Early.Written.binderSchedule, ``Early.Written.collectionInputs, ``Early.Written.quantifiedInputs,
    ``Early.Written.mapInputs,
    ``Operand.Same.Search.unchanged, ``Operand.Same.order, ``Operand.Elements.order,
    ``Early.Written.literalInputs, ``Early.Written.mapLiteralInputs,
    ``Operand.Single.schedule, ``StatementSlot.Slice.single, ``Operand.rangeVisits,
    ``Early.Written.singleInput, ``Early.Written.joined,
    ``Early.Written.indexInputs, ``Early.Written.rangeInputs,
    ``Early.Written.orderedPair, ``Early.Written.logical, ``Early.Written.membership,
    ``StatementSlot.Position.smaller, ``Early.Written.binary,
    ``Early.ChildWrite.finish, ``Early.Written.binaryValue,
    ``Early.ScalarLeaf.unchanged, ``Early.Written.scalar, ``Early.Written.pathInputs,
    ``ValueArms.inferRun, ``ValueRecording.callBodyForm, ``Early.Written.guardedInputs,
    ``Early.BodyWrite.child, ``Early.Written.bodyWrite, ``Early.Written.firstWrite,
    ``Early.declarationFirstWrite,
    ``SignedBound.term, ``signedResult,
    ``Path.term, ``Path.range, ``construct, ``casesOfScan,
    ``result, ``families, ``nestedRange, ``literalResult,
    ``Path.failure, ``BoundFailure.depthPath, ``scanFailure, ``missingLower,
    ``members, ``failedBind, ``failedList, ``failedEach,
    ``Exhausted.missing, ``exhaustedOfWalk, ``layoutFailure, ``Diagnosis.kinds,
    ``classify, ``tupleBoundary, ``rowBoundary, ``widthPolicy,
    ``BodyHistory.Index.recorded, ``Fault.allocated, ``Diagnosis.checked,
    ``FirstFailure.position, ``rootFailure, ``checkedFailure, ``danglingPayload,
    ``endpointWrite, ``endpointPresent, ``retainedByWrite, ``intervalWrites, ``intervalMissing,
    ``BodyHistory.Pass.BoundFrame.same, ``BodyHistory.Pass.BoundFrame.trans,
    ``FieldOf.good, ``Path.origin, ``Path.recorded, ``missingPayloadBound, ``adjustedMapKey,
    ``endpointSource, ``EndpointSource.computed, ``orphanedEndpoint, ``checkedBlockEndpoint,
    ``recordedType, ``conversionFailure, ``Comparison.rejects, ``Diagnosis.missing,
    ``siteFailure, ``SiteLimit.rejects, ``siteRefused,
    ``pairedConversion, ``danglingRead, ``cycleRejects,
    ``BodyLimits.Failure.rootRun, ``BodyLimits.Failure.empty, ``BodyLimits.Failure.head,
    ``BodyLimits.Failure.valueSite, ``BodyLimits.Failure.valueStart, ``BodyLimits.Failure.leafRun,
    ``BodyLimits.Failure.direct, ``BodyLimits.Failure.actionZero, ``BodyLimits.Failure.boundRun,
    ``ValueLimit.rejects, ``valueFailure, ``TailLimit.rejects, ``tailFailure,
    ``splitSuffix, ``suffixTail, ``RootFailure.first, ``RootAt.scanned, ``RootAt.tail,
    ``Stops.notCleared, ``ValueRest.nonliteral, ``RequestLimit.rejects, ``visitFailure,
    ``Requirements.InvokeGap.noSignature, ``Requirements.CallGap.unresolved,
    ``Requirements.fieldReady, ``Requirements.methodReady, ``Requirements.callReady,
    ``DispatchTarget.excludes, ``DispatchTarget.fn, ``DispatchTarget.tag,
    ``ValueRun.dispatch, ``Specialized.dispatchWrite, ``CompoundLookup.noSpecialized,
    ``NamedDispatch.classify, ``NamedDispatch.Implicit.names, ``CompoundLookup.named,
    ``NamedDispatch.Overlap.inferred,
    ``BodyExpr.Registry.registered, ``BodyRecords.resolutionSetup, ``BodyRecords.directInitial,
    ``BodyRecords.specializedAbsent, ``BodyRecords.modelExit, ``BodyRecords.ordinaryAbsent,
    ``BodyRecords.recordedAbsent, ``NamedDispatch.Implicit.inferredAt, ``NamedDispatch.Inferred.vacant,
    ``NamedDispatch.Vacant.arguments,
    ``NamedDispatch.Vacant.last, ``NamedDispatch.VacantSuffix.prefix, ``NamedDispatch.VacantSuffix.absent,
    ``NamedDispatch.noGap, ``NamedDispatch.returned, ``NamedDispatch.noReturn,
    ``NamedDispatch.prefixStep, ``NamedDispatch.interval, ``StatementSlot.negative,
    ``NamedDispatch.VacantHead.suffix, ``NamedDispatch.Vacant.input, ``NamedDispatch.statement,
    ``NamedDispatch.Framed.letValue, ``NamedDispatch.Framed.letAction, ``NamedDispatch.Framed.tailValue,
    ``NamedDispatch.Framed.guard, ``NamedDispatch.Framed.matching, ``NamedDispatch.Framed.noCall,
    ``NamedDispatch.noLet,
    ``NamedDispatch.finishName, ``NamedDispatch.NameSlice.trans, ``NamedDispatch.NameSlice.finish,
    ``NamedDispatch.NameSlice.inside, ``NamedDispatch.ChildVisit.piece, ``NamedDispatch.ChildVisit.value,
    ``NamedDispatch.ChildVisit.trans, ``NamedDispatch.Framed.child, ``NamedDispatch.ChildVisit.single,
    ``NamedDispatch.Sibling.full, ``NamedDispatch.Sibling.inner, ``NamedDispatch.Sibling.chain,
    ``NamedDispatch.NameSlice.pair, ``NamedDispatch.NameSlice.reverse, ``NamedDispatch.NamePiece.full,
    ``NamedDispatch.NamePiece.under, ``NamedDispatch.NamePiece.pair, ``NamedDispatch.ChildVisit.index,
    ``NamedDispatch.ChildVisit.range, ``NamedDispatch.Sibling.visits, ``NamedDispatch.NamePiece.spine,
    ``NamedDispatch.ChildVisit.logical, ``NamedDispatch.ChildVisit.arithmetic,
    ``StatementSlot.Pieces.orderOf, ``StatementSlot.Pieces.branch, ``NamedDispatch.quiet,
    ``NamedDispatch.Quiet.trans, ``NamedDispatch.NameSlice.before, ``NamedDispatch.NamePiece.before,
    ``NamedDispatch.NamePiece.after, ``NamedDispatch.NamePiece.inner, ``NamedDispatch.Both.before,
    ``NamedDispatch.Both.pair, ``NamedDispatch.Both.ordinary, ``NamedDispatch.Both.peel,
    ``NamedDispatch.NamePiece.typed, ``NamedDispatch.ChildVisit.direct, ``NamedDispatch.ChildVisit.typed,
    ``NamedDispatch.ChildVisit.operand, ``NamedDispatch.Framed.operands,
    ``Operand.focusByRole, ``StatementSlot.MemberOrder.pieces, ``StatementSlot.MemberOrder.literal,
    ``StatementSlot.MemberOrder.checked, ``StatementSlot.memberDescent, ``NamedDispatch.NameSlice.item,
    ``NamedDispatch.NamePiece.item, ``NamedDispatch.NamePiece.same, ``NamedDispatch.ChildVisit.item,
    ``NamedDispatch.Both.member, ``NamedDispatch.ChildVisit.membership, ``NamedDispatch.Framed.memberPath,
    ``NamedDispatch.Framed.checked, ``NamedDispatch.Framed.collectionPath, ``NamedDispatch.Framed.collections,
    ``Conditions.OrderedInput.next, ``Conditions.OrderedInput.entered, ``Conditions.orderedInputs,
    ``NamedDispatch.Vacant.sequence, ``NamedDispatch.PartSlice.block, ``NamedDispatch.PartSlice.input,
    ``NamedDispatch.PartSlice.inputs, ``NamedDispatch.Framed.body, ``NamedDispatch.Framed.block,
    ``NamedDispatch.BlockInputs.descend,
    ``Conditions.closeSafeAt, ``Conditions.countCostAt, ``Conditions.countPositiveAt,
    ``Conditions.countRoomAt, ``Conditions.Chain.costAt, ``Conditions.Visits.safeAt,
    ``Conditions.Chain.isolateAt, ``Conditions.selectFramed, ``NamedDispatch.PartSlice.ofFrame,
    ``NamedDispatch.PartSlice.expr, ``NamedDispatch.Quiet.probes, ``NamedDispatch.Framed.conditional,
    ``NamedDispatch.Framed.branchPath, ``NamedDispatch.Framed.branches,
    ``MatchSlot.valueAt, ``MatchSlot.costOfAt, ``MatchSlot.separateAt,
    ``ValueArms.Schedule.intervalAt, ``ValueArms.Steps.safeAt, ``ValueArms.separateAt,
    ``ValueArms.enteredFramed, ``StatementSlot.matchDescent, ``NamedDispatch.Framed.bodyInterval,
    ``NamedDispatch.Vacant.scrutinee, ``NamedDispatch.Framed.scrutinee, ``NamedDispatch.Framed.arm,
    ``NamedDispatch.Framed.recording, ``NamedDispatch.Framed.matchPath, ``NamedDispatch.Framed.matches,
    ``NamedDispatch.tailMatches,
    ``RecordVisit.traceAt, ``RecordVisit.Visits.safeAt, ``RecordVisit.enteredFramed,
    ``NamedDispatch.ChildVisit.recordInput, ``NamedDispatch.Framed.recordPath,
    ``NamedDispatch.Framed.records, ``spreadCall,
    ``Arguments.FrameAt.refl, ``Arguments.FrameAt.trans, ``Arguments.FrameAt.types,
    ``Arguments.TraceAt.types, ``Arguments.methodAt, ``Arguments.namedAt, ``Arguments.genericAt,
    ``NamedDispatch.orderNames, ``NamedDispatch.NamePiece.argument, ``NamedDispatch.NamePiece.receiver,
    ``NamedDispatch.ChildVisit.receiver, ``NamedDispatch.ChildVisit.methodArgument,
    ``NamedDispatch.ChildVisit.namedArgument, ``NamedDispatch.ChildVisit.specializedArgument,
    ``Frontier.compoundIssue, ``NamedDispatch.methodInput, ``NamedDispatch.namedInput,
    ``NamedDispatch.Framed.calls, ``nestedCallSlots,
    ``Arguments.frameAt, ``ActionPredicate.callBody, ``ActionPredicate.directTrace,
    ``ActionPredicate.specializedTrace, ``ActionPredicate.methodTrace,
    ``NamedDispatch.NameSlice.argument, ``NamedDispatch.NamePiece.methodArgument,
    ``NamedDispatch.NamePiece.namedArgument, ``NamedDispatch.NamePiece.specializedArgument,
    ``NamedDispatch.NamePiece.probeInputs, ``NamedDispatch.ProbeSlice.enabled, ``NamedDispatch.ProbeSlice.stepsTo,
    ``NamedDispatch.FramedProbe.inputs, ``NamedDispatch.NameSlice.probe,
    ``NamedDispatch.Framed.enabled, ``NamedDispatch.Framed.stepsTo,
    ``NamedDispatch.Framed.predicatePath, ``NamedDispatch.Framed.probes,
    ``enabledActual, ``stepsToInputs,
    ``FieldVisit.checkAt, ``NamedDispatch.ChildVisit.field,
    ``ConstantRows.Assignment.otherAt, ``ConstantRows.Assignment.supportAt, ``ConstantRows.Visit.apartAt,
    ``NamedDispatch.nameStart, ``NamedDispatch.otherNames, ``NamedDispatch.declaredVacancy,
    ``NamedDispatch.constantAbsent, ``NamedDispatch.constantFrame, ``NamedDispatch.constantPath,
    ``NamedDispatch.Framed.fields, ``suppliedReceiver,
    ``BinderVisit.Step.safeAt, ``BinderVisit.Visits.safeAt, ``BinderVisit.Uses.costAt, ``BinderVisit.Uses.roomAt,
    ``NamedDispatch.PartSlice.binder, ``NamedDispatch.ChildVisit.binder, ``NamedDispatch.Framed.quantified,
    ``NamedDispatch.Framed.binderPath, ``NamedDispatch.Framed.binders,
    ``filteredSlots, ``tupleMapSlots, ``sumSlots,
    ``NamedDispatch.Framed.noMethod, ``NamedDispatch.Framed.fieldGetter,
    ``NamedDispatch.Framed.noField, ``BodyHistory.Pass.registeredGetters,
    ``BodyHistory.Pass.During.getter, ``BodyHistory.Pass.During.derivedField,
    ``BodyQuant.patternPresent, ``BodyQuant.patternLookup, ``BodyQuant.BinderScan.checked,
    ``NamedDispatch.BinderPath.Path.loop, ``NamedDispatch.BinderPath.Path.valueWrite,
    ``NamedDispatch.BinderPath.Loop.write, ``NamedDispatch.BinderPath.Loop.recorded,
    ``NamedDispatch.BinderPath.Loop.sites, ``NamedDispatch.BinderPath.Noted.present,
    ``NamedDispatch.BinderPath.choice, ``NamedDispatch.BinderPath.actionPatterns,
    ``NamedDispatch.Framed.patternEntry, ``NamedDispatch.Framed.comprehensionPath,
    ``NamedDispatch.Framed.quantifierPath, ``NamedDispatch.Framed.mapPatterns,
    ``NamedDispatch.Framed.collectionPatterns, ``NamedDispatch.Framed.quantifierPatterns,
    ``NamedDispatch.BinderPath.Recorded.resolve,
    ``missingFilteredPattern, ``missingMapPattern, ``missingChoicePattern,
    ``BodyHistory.Slots.ordinaryTables, ``BodyHistory.Slots.tablesAt, ``BodyHistory.Slots.committedWithTables,
    ``Saved.ofCommitted, ``NamedDispatch.BinderPath.Recording.history,
    ``NamedDispatch.BinderPath.Recording.origin, ``NamedDispatch.BinderPath.Recording.checked,
    ``NamedDispatch.BinderPath.Loop.afterDomain, ``NamedDispatch.BinderPath.Loop.read,
    ``choicePatternType, ``shadowedPatternType,
    ``BodyHistory.Slots.child.pattern, ``BodyHistory.Slots.Protected.pattern,
    ``BodyHistory.Slots.ObservedWrite.pattern, ``BodyHistory.Slots.observationOrigin,
    ``BodyHistory.Slots.observationAt, ``ConstantRows.Visit.patternAbsent,
    ``BodyQuant.patternLookupAt, ``NamedDispatch.BinderPath.collectionRun,
    ``NamedDispatch.PatternSite.cost, ``NamedDispatch.PatternSite.collection,
    ``NamedDispatch.PatternSite.quantifier, ``NamedDispatch.PatternSite.map,
    ``NamedDispatch.PatternSite.absent, ``NamedDispatch.PatternSite.read,
    ``NamedDispatch.constantCollectionRead, ``assignedSecondPattern, ``assignedMapShadow,
    ``recordedPattern, ``Sizing.constructors, ``Sizing.retained,
    ``NamedDispatch.BinderPath.Recorded.patternOnly, ``choiceNameGap, ``optionLowerKey,
    ``NamedDispatch.BinderPath.Loop.checkedPatterns, ``NamedDispatch.Framed.checkedMap,
    ``NamedDispatch.BinderPath.CheckedPatterns.noGap, ``Choices.Trace.noGap,
    ``NamedDispatch.Framed.noCollectionGap, ``NamedDispatch.Framed.noQuantifierGap,
    ``NamedDispatch.Framed.noLookup, ``NamedDispatch.Framed.exit,
    ``nestedConstructorBinder, ``nestedChoiceGap,
    ``BodyHistory.Pass.historyModes, ``BodyHistory.Index.Indexed.withEntries, ``endpointSnapshot,
    ``endpointRun, ``ChildPath.endpointRun, ``EndpointRun.indices, ``EndpointRun.progress,
    ``EndpointRun.absent, ``EndpointRun.recorded, ``EndpointRun.entryOwner, ``EndpointRun.specialized,
    ``borrowedEndpoint, ``earlierEndpoint,
    ``BodyHistory.Index.KeepsSlots.refl, ``BodyHistory.Index.KeepsSlots.ofTables,
    ``BodyHistory.Index.KeepsSlots.insert, ``BodyHistory.Index.KeepsSlots.insertIfNew,
    ``BodyHistory.Index.Entries.keep, ``BodyHistory.Index.keepSame, ``BodyExpr.innerActive,
    ``BodyExpr.ActiveType.expected, ``BodyHistory.Slots.Write.occupied, ``EndpointRun.occupied,
    ``EndpointRun.present, ``EndpointRun.checkedValue, ``EndpointRun.ordinary, ``EndpointRun.named,
    ``ordinaryEndpointSlot, ``specializedEndpointSlot,
    ``BodyHistory.Index.Owned.marked, ``BodyHistory.Index.Owned.quiet,
    ``BodyHistory.Index.initialMode, ``BodyHistory.Index.directIndices,
    ``BodyHistory.Index.Safe.instanceVisit, ``EndpointRun.owned,
    ``emptyEndpointOwner, ``failedEndpointValue,
    ``BodyHistory.Index.PreservesTypes.trans, ``BodyHistory.Index.PreservesTypes.inner,
    ``BodyHistory.Index.PreservesTypes.expected, ``EndpointRun.written, ``EndpointRun.physical,
    ``EndpointRun.agreement, ``EndpointRun.specializedAgreement, ``EndpointRun.exactType,
    ``EndpointRun.layoutType, ``stableNatEndpoint,
    ``BodyHistory.Index.Good.qualifiedKey, ``BodyHistory.Slots.Chain.vacantAt,
    ``BodyHistory.Slots.specializedOwner, ``BodyHistory.Slots.emptyKey,
    ``EndpointRun.noShadow, ``EndpointRun.ordinaryReads, ``noEmptyWriter, ``ordinaryEndpointReads,
    ``EndpointRun.physicalAt, ``EndpointRun.readSlot, ``BodyHistory.Index.TypeTrail.refl,
    ``BodyHistory.Index.TypeTrail.trans, ``BodyHistory.Index.TypeTrail.inner,
    ``BodyHistory.Index.TypeTrail.expected, ``ValueRun.typeTrail, ``EndpointRun.region,
    ``EndpointRegion.before, ``EndpointRegion.after, ``EndpointRegion.body,
    ``EndpointRegion.intrinsic, ``EndpointRegion.occupied, ``EndpointRegion.checkedValue,
    ``EndpointRegion.agreement, ``EndpointRegion.full, ``EndpointRun.valueThrough, ``EndpointRun.value,
    ``EndpointValue.checked, ``EndpointValue.body, ``EndpointValue.single, ``EndpointValue.indexKey,
    ``endpointProjection, ``endpointIndexKey, ``endpointBoolChild,
    ``BodyHistory.Index.Extent.trail, ``BodyHistory.Index.Extent.write,
    ``BodyHistory.Index.Safe.noteRes, ``endpointNameSurvives,
    ``BodyHistory.Index.afterTypeWrite, ``ValueRun.growth, ``EndpointRegion.siblings,
    ``EndpointRegion.pair, ``EndpointValue.indexPair, ``EndpointValue.rangePair, ``EndpointValue.paired,
    ``Operand.Order.trail, ``EndpointRegion.element, ``EndpointRegion.inferred,
    ``EndpointValue.element, ``EndpointValue.collection, ``endpointNestedIndex,
    ``endpointMapRows, ``endpointSeqHead, ``siblingNat,
    ``EndpointRegion.afterContext, ``EndpointRegion.pairState, ``EndpointRegion.intrinsicRight,
    ``EndpointRegion.inferredPair, ``EndpointRegion.beforeBinary, ``EndpointRegion.defaultPair,
    ``EndpointValue.direct, ``EndpointRegion.lastOperand, ``EndpointRegion.spine,
    ``EndpointRegion.peel, ``EndpointRegion.typedChain, ``EndpointValue.binary,
    ``EndpointRegion.member, ``EndpointValue.membership, ``EndpointValue.operator,
    ``endpointConcat, ``endpointMiddle, ``endpointMemberRange,
    ``NamedDispatch.BlockInputs.follow, ``EndpointRegion.sequence, ``EndpointRegion.block,
    ``EndpointValue.block, ``Conditions.Closing.trail, ``Conditions.Part.growth,
    ``Conditions.Visits.trail, ``EndpointRegion.part, ``EndpointValue.conditional,
    ``EndpointValue.branchPath, ``endpointScopedLets, ``endpointElseIf, ``endpointBranchPath,
    ``StatementSlot.cleanBeforeMissing, ``StatementSlot.scrutineeSite,
    ``ValueArms.Steps.during, ``ValueArms.Steps.endpoints, ``EndpointRegion.matchVisits, ``EndpointValue.matching,
    ``EndpointRegion.inferredType, ``PatternKnown.narrowed, ``EndpointPatternGap.excludes,
    ``PatternKnown.ofReplay, ``ArmPlan.AlternativesKnown.ofReplay, ``ArmPlan.Issue.noMissing,
    ``Frontier.matchRecorded, ``EndpointValue.matchDescent, ``endpointPayloadDescent,
    ``EndpointRegion.matchGap, ``EndpointValue.matchPath, ``endpointMatchInputs, ``endpointScalarArms,
    ``EndpointRegion.receiver, ``EndpointValue.field, ``EndpointValue.fieldPath, ``endpointFieldInputs,
    ``EndpointValue.method, ``EndpointValue.lengthPath, ``endpointLengthInputs,
    ``EndpointRegion.argument, ``EndpointValue.methodArgument, ``EndpointValue.methodPath,
    ``endpointMethodInputs, ``EndpointValue.namedArgument, ``EndpointValue.specializedArgument,
    ``endpointCallInputs, ``EndpointValue.specializedTarget, ``EndpointValue.namedPath,
    ``endpointNestedDispatch, ``EndpointValue.enabled, ``EndpointValue.stepsTo,
    ``EndpointProbe.inputs, ``EndpointProbe.resolved, ``endpointStepsTo, ``endpointNestedPredicate,
    ``ActionPredicate.probeRead, ``ActionPredicate.noFallbackOfAction,
    ``predicateSignature, ``endpointAction,
    ``EndpointValue.predicatePath, ``Conditions.firstGuard, ``guardSignature,
    ``BodyHistory.Index.KeepsConstants.refl, ``BodyHistory.Index.KeepsConstants.insert,
    ``EndpointValue.freeAt, ``EndpointValue.pathRead, ``EndpointValue.pathComplete,
    ``endpointReceiverConstant, ``RecordVisit.Visits.trail, ``EndpointValue.recordInput,
    ``EndpointValue.shorthand, ``EndpointValue.recordGap, ``EndpointValue.recordPath,
    ``endpointRecordInputs, ``endpointRecordVacancy, ``BinderVisit.Passage.enter, ``BinderVisit.Passage.leave,
    ``BinderVisit.Visits.trail, ``EndpointValue.binderPart, ``EndpointValue.binderPath,
    ``endpointComprehension, ``endpointSum,
    ``requestCases, ``requestFailure, ``requestPending, ``requestLocalized, ``requestResidual,
    ``NamedDispatch.BinderPath.entryOfSaved, ``NamedDispatch.BinderPath.entryOfRoot,
    ``NamedDispatch.BinderPath.Entry.comprehensionPath, ``NamedDispatch.BinderPath.Entry.quantifierPath,
    ``NamedDispatch.BinderPath.Entry.checkedMap, ``repeatedMapLookup,
    ``UnsignedRead.notSeparate, ``DispatchSite.unsigned, ``Inherited.outside,
    ``UnsignedRead.origin, ``ordinaryInheritedName,
    ``NamedDispatch.HeaderName.Lookup.bodyAtModel, ``UnsignedRead.bodyApart,
    ``UnsignedRead.assignmentApart, ``UnsignedRead.outside, ``OutsideDispatch.atBlock,
    ``OutsideDispatch.root, ``OutsideDispatch.callee, ``DispatchSite.notAway,
    ``RemainingSite.excluded, ``residualRootTail, ``residualConstantReceiver,
    ``NamedDispatch.HeaderName.Lookup.gettersBetween, ``NamedDispatch.HeaderName.Lookup.beforeOwner,
    ``NamedDispatch.HeaderName.Lookup.specializedSignature,
    ``ChildPath.dispatchFailure, ``CompoundLookup.dispatch, ``RecursiveSite.residual,
    ``MemberChild.next, ``EndpointValue.binderStep, ``EndpointValue.advance, ``EndpointValue.route,
    ``EndpointGap.noRoot, ``EndpointValue.localFailure, ``RecursiveSite.route,
    ``requestRoutes, ``endpointActionBoundary,
    ``Requirements.callInputs, ``BranchChild.away, ``CollectionLiteral.Entry.away,
    ``RecordVisit.Edge.away, ``ValueOperands.Edge.away, ``MemberVisit.Edge.away,
    ``Requirements.StatementPlan.away, ``ControlChild.away, ``Requirements.Actual.away,
    ``OutsideDispatch.compound, ``OutsideDispatch.actionCall, ``ChildEdge.away,
    ``VisitStart.away, ``ChildPath.dispatch, ``RemainingSite.boundPath,
    ``UnsignedRead.modelWrite, ``RemainingSite.modelWrite, ``RemainingSite.boundDispatch,
    ``selectedFailure, ``selectedCases,
    ``requestNamedCases, ``requestCoverage, ``selectedFailureSite, ``noMissingRecord,
    ``ModelWrite.notDeclaration, ``requestBoundCases, ``withoutStoredBounds,
    ``onlyDeclaredBounds,
    ``BoundOrigin.Inserted.cut, ``BoundOrigin.constantAt, ``BoundOrigin.job,
    ``BoundOrigin.afterSetup, ``BoundOrigin.stored, ``BoundOrigin.assignment,
    ``BoundOrigin.late, ``BoundDispatch.source, ``lateBoundBody,
    ``sharedBoundBeforeModel, ``boundInAssignment,
    ``BoundOrigin.Inserted.declaration, ``BoundOrigin.Inserted.constTy,
    ``BoundOrigin.Inserted.constant, ``BoundOrigin.constantType,
    ``boundInConstantType, ``cachedConstantBound,
    ``BoundOrigin.declarationExit, ``BoundOrigin.Inserted.typeNamed, ``BoundOrigin.Inserted.named,
    ``BoundOrigin.JobSource.resolve, ``cachedAliasBound,
    ``ConstantRows.givenTypeSource, ``BoundOrigin.AliasTarget.source, ``BoundOrigin.definitionNames,
    ``BoundOrigin.aliasTarget, ``BoundOrigin.AliasWrite.source, ``BoundOrigin.JobSource.locate,
    ``BodyHistory.Index.PatternSlots.refl, ``BodyHistory.Index.PatternSlots.trans,
    ``NamedDispatch.BinderPath.Present.resolve, ``NamedDispatch.BinderPath.Present.patternOnly,
    ``earlierPattern, ``EndpointValue.patternEntry, ``checkedEndpointBinders,
    ``EndpointGap.onlyRecord, ``endpointSecondBinder,
    ``BodyLimits.Failure.expectedZero, ``BodyLimits.Failure.expectedSucc,
    ``BodyLimits.Failure.guardRun, ``BodyLimits.Failure.matchRun,
    ``PatternFields.run, ``PatternIssue.rejects, ``patternFailure, ``PatternIssue.kinds,
    ``suffixAfter, ``ExpectedLimit.rejects, ``expectedFailure, ``Stops.guard, ``Stops.matchGuard,
    ``GuardLimit.rejects, ``guardFailure, ``tupleChildBudget, ``unresolvedPattern,
    ``nestedGuard, ``immediateBoundary,
    ``matchingSlot, ``RootAt.request, ``RootAt.recordedGuard, ``guardReads, ``missingGuardRead,
    ``FieldsKnown.cons, ``FieldsKnown.child, ``PatternKnown.simple, ``PatternKnown.tuple,
    ``PatternKnown.positional, ``PatternKnown.named, ``PatternKnown.struct,
    ``BodyStmt.Guard.orderedFacts, ``BodyHistory.committedPattern, ``missingGuardConstructor,
    ``expressionFrame, ``intervalPresent, ``intervalRecorded, ``definitionFrame, ``visitFrame,
    ``BodyHistory.Pass.NewBounds.same, ``BodyHistory.Pass.NewBounds.trans,
    ``BodyHistory.Pass.firstBoundCall, ``BodyHistory.Pass.CallFrame.committed,
    ``endpointCallSnapshot, ``ChildPath.endpointCalls,
    ``BodyHistory.Pass.Stage.calls, ``headerCalls, ``definitionHistory, ``intervalCalls, ``endpointActionSurvives,
    ``BodyHistory.Index.monoHeader, ``BodyHistory.Index.monoWriteFrame,
    ``BodyHistory.Index.advance_declareMonoAt, ``BodyHistory.Index.advance_stampImplAt,
    ``endpointBeforeRegistration, ``BodyHistory.Pass.HeaderMeta.trans, ``BodyHistory.Pass.declareWalk,
    ``BodyHistory.Pass.HeaderInput.types, ``BodyHistory.Pass.Registrations.walk,
    ``BodyHistory.Pass.registrations,
    ``BodyHistory.Index.headerTypes, ``BodyHistory.Index.headerFresh,
    ``BodyHistory.Index.HeaderInterval.trans, ``BodyHistory.Index.headerInterval,
    ``BodyHistory.Index.ordinaryHeaders, ``BodyHistory.Index.Safe.declareCallables,
    ``endpointOrdinaryHeader,
    ``BodyHistory.Index.sameInput, ``BodyHistory.Index.HeaderEnv.later,
    ``BodyHistory.Index.HeaderEnv.earlier, ``BodyHistory.Index.HeaderEnv.log,
    ``BodyHistory.Index.HeaderEnv.unique, ``BodyHistory.Index.HeaderLog.earlier,
    ``BodyHistory.Index.CallTrail.frame, ``BodyHistory.Index.CallTrail.ofFrame,
    ``BodyHistory.Index.CallTrail.same, ``BodyHistory.Index.CallTrail.trans,
    ``BodyHistory.Index.Safe.declarations, ``BodyHistory.Index.headerEnv,
    ``firstExit, ``EndpointRun.selectedValue, ``EndpointValue.selectedBinderPath,
    ``BodyHistory.Index.GetterIndex.keep, ``BodyHistory.Index.GetterIndex.append,
    ``BodyHistory.Index.Safe.declareDerived, ``DispatchTarget.functionAt, ``LocalWrite.commit,
    ``ValueRun.resolvedWrite, ``Specialized.localWrite, ``NamedDispatch.classifyAt,
    ``NamedDispatch.MethodName.classify, ``NamedDispatch.methodVacant, ``NamedDispatch.fieldVacant,
    ``NamedDispatch.fieldName, ``EndpointRegion.nameRead, ``EndpointRegion.localRow, ``EndpointRegion.callGap,
    ``RecordVisit.observed, ``recordedLiteral, ``EndpointRegion.payloadField,
    ``EndpointValue.literalRows, ``EndpointValue.recordMissing,
    ``EndpointRegion.suppliedField, ``EndpointRun.localConstructor, ``BodyHistory.Index.Entries.rows,
    ``BodyHistory.Index.PopulatedRows.refl, ``BodyHistory.Index.PopulatedRows.trans,
    ``BodyHistory.Index.PopulatedRows.push, ``BodyHistory.Index.PopulatedRows.fill,
    ``BodyHistory.Index.PopulatedRows.later,
    ``EndpointValue.specializedGap, ``EndpointRegion.namedGap, ``EndpointRegion.methodGap,
    ``EndpointRegion.fieldGap, ``endpointSpecializedCall, ``NamedDispatch.Implicit.inferredWith,
    ``ValueRun.methodName, ``NamedDispatch.boundVisit, ``NamedDispatch.Vacant.lower,
    ``NamedDispatch.Vacant.upper, ``NamedDispatch.VacantType.annotation, ``NamedDispatch.annotationVisit,
    ``BodyHistory.Index.firstPayload, ``NamedDispatch.boundOrigin, ``NamedDispatch.ClearEndpoint.absent,
    ``NamedDispatch.ClearEndpoint.reused, ``NamedDispatch.ClearEndpoint.memberAtWriter,
    ``BodyHistory.Slots.declarationSlots, ``BodyHistory.Slots.ownerCases,
    ``NamedDispatch.prefixOwner, ``NamedDispatch.checkedBounds,
    ``NamedDispatch.declarationNames, ``NamedDispatch.declarationWriter, ``NamedDispatch.declarationRead,
    ``NamedDispatch.assignmentAnnotation, ``NamedDispatch.assignmentBounds, ``assignedRangeMembers,
    ``NamedDispatch.HeaderName.sites, ``NamedDispatch.HeaderName.ofType,
    ``NamedDispatch.HeaderName.ofSlot, ``NamedDispatch.HeaderName.ofEndpoint,
    ``NamedDispatch.HeaderName.Source.other, ``NamedDispatch.HeaderName.Source.partition,
    ``NamedDispatch.HeaderName.Source.siblings, ``NamedDispatch.HeaderName.Source.bodies,
    ``NamedDispatch.HeaderName.Source.assignment, ``NamedDispatch.HeaderName.Source.ordinary,
    ``NamedDispatch.HeaderName.Source.read, ``NamedDispatch.HeaderName.Source.gap, ``headerMethodFailure,
    ``NamedDispatch.HeaderName.Segment.same, ``NamedDispatch.HeaderName.Segment.trans,
    ``NamedDispatch.HeaderName.Segment.one, ``NamedDispatch.HeaderName.Segment.selfType,
    ``NamedDispatch.HeaderName.Segment.parameters, ``NamedDispatch.HeaderName.Segment.header,
    ``NamedDispatch.HeaderName.Segment.walk, ``NamedDispatch.HeaderName.Segment.register,
    ``NamedDispatch.HeaderName.Segment.origin, ``NamedDispatch.HeaderName.Source.preserve,
    ``NamedDispatch.HeaderName.Children.Ordered.children, ``NamedDispatch.HeaderName.Children.orderedTuple,
    ``NamedDispatch.HeaderName.Children.orderedGeneric, ``NamedDispatch.HeaderName.Children.orderedPath,
    ``BodyRecords.readSettings, ``BodyRecords.qualifyRead,
    ``BoundOrigin.Flow.Lower.Context.body, ``BoundOrigin.Flow.Lower.Rule.inUnit,
    ``BoundOrigin.Flow.Lower.fairnessPath, ``BoundOrigin.Flow.Lower.fairnessCall,
    ``BoundOrigin.Flow.Lower.fairness, ``BoundOrigin.Flow.Lower.fair,
    ``BoundOrigin.Flow.Lower.temporalProbability, ``BoundOrigin.Flow.Lower.temporalCall,
    ``BoundOrigin.Flow.Lower.temporal, ``BoundOrigin.Flow.Lower.fairnessWriter,
    ``BoundOrigin.Flow.Lower.FormulaRun.origin,
    ``BoundOrigin.Flow.Lower.Settings.lookup, ``BoundOrigin.Flow.Lower.Rule.callable,
    ``BoundOrigin.Flow.Lower.Rule.behavior, ``BoundOrigin.Flow.Lower.Rule.actionsOf,
    ``BoundOrigin.Flow.Lower.properties, ``BoundOrigin.Flow.Lower.predicates,
    ``BoundOrigin.Flow.Lower.fairnessList, ``BoundOrigin.Flow.Lower.refinementFairness,
    ``BoundOrigin.Flow.Lower.Supplied.interior, ``BoundOrigin.Flow.Lower.modelEntries,
    ``BoundOrigin.Flow.Lower.specSettings, ``BoundOrigin.Flow.Lower.findSpec,
    ``BoundOrigin.Flow.Lower.installed, ``BoundOrigin.Flow.Lower.selectSpec,
    ``BoundOrigin.Flow.Lower.Imports.ordinary,
    ``BoundOrigin.Flow.Lower.Imports.formulas,
    ``BoundOrigin.Flow.Lower.Imports.refinement,
    ``BoundOrigin.Flow.Lower.refinement,
    ``BoundOrigin.Flow.Lower.refinements,
    ``BoundOrigin.Flow.Lower.checks,
    ``BoundOrigin.Flow.Lower.behavior,
    ``BoundOrigin.Flow.Lower.lowering,
    ``BoundOrigin.Flow.Lower.origin,
    ``BoundOrigin.Flow.Lower.Child.clean, ``BoundOrigin.Flow.Lower.Reference.clean,
    ``BoundOrigin.Flow.Lower.Spent.noReference, ``fairnessTailApart,
    ``NamedDispatch.HeaderName.inItem, ``BoundOrigin.Flow.Lower.Root.site,
    ``BoundOrigin.Flow.Lower.Site.room, ``BoundOrigin.Flow.Lower.Site.apart,
    ``BoundOrigin.Flow.Lower.Root.apart, ``BoundOrigin.Flow.Lower.Spent.exterior,
    ``BoundOrigin.Flow.Lower.Exterior.free, ``BoundDispatch.exterior,
    ``importedFairnessApart, ``modelSettingsApart,
    ``BoundOrigin.Flow.Lower.SignedAt.ordinary, ``BoundOrigin.Flow.Lower.SignedAt.noteRes,
    ``BoundOrigin.Flow.Lower.SignedAt.callable, ``BoundOrigin.Flow.Lower.Interior.region,
    ``BoundOrigin.Flow.Lower.Exterior.region, ``BoundOrigin.Flow.Lower.Exterior.signed,
    ``formulaEndpointSignature, ``BoundDispatch.impossible,
    ``BoundDispatch.operand, ``BoundOrigin.Flow.Lower.Direct.arguments,
    ``BoundOrigin.Flow.Lower.Reference.used, ``BoundOrigin.Flow.Lower.Spent.used,
    ``BoundOrigin.Flow.Lower.charged, ``modelGenericHead,
    ``BoundOrigin.Flow.Frame.record, ``BoundOrigin.Flow.step, ``BoundOrigin.Flow.Safe.checkBlock,
    ``BoundOrigin.Flow.Inputs.expression, ``BoundOrigin.Flow.Inputs.job,
    ``BodyHistory.Pass.locatedWalk, ``NamedDispatch.HeaderName.Lookup.Separate.sourceHeader,
    ``BoundOrigin.Flow.Frame.registration, ``BoundOrigin.Flow.inputs, ``BoundOrigin.Flow.visit,
    ``BoundOrigin.Flow.walk, ``BoundOrigin.Flow.headerStart, ``BoundOrigin.Flow.registered,
    ``BoundOrigin.definitionTables, ``BoundOrigin.Flow.indexedLocated,
    ``BoundOrigin.Flow.constantStart, ``BoundOrigin.Flow.constant, ``BoundOrigin.Flow.modelStart,
    ``BoundOrigin.Flow.definitions, ``BoundOrigin.Flow.definitionStart, ``BoundOrigin.Flow.defined,
    ``BoundOrigin.Flow.inModel, ``BoundDispatch.lowering, ``reusedBoundBeforeModel,
    ``BoundOrigin.Flow.Safe.liftFn, ``BoundOrigin.Flow.Safe.liftAction,
    ``BoundOrigin.Flow.Safe.callable, ``modelGenericReference,
    ``nestedBlockBound, ``queuedMethodBound, ``firstRegistrationBound,
    ``BoundOrigin.Inserted.rangeOrigin, ``BoundOrigin.RangeOrigin.endpoint,
    ``BoundOrigin.RangeOrigin.exclusion, ``BoundOrigin.chargedName,
    ``BoundOrigin.Inserted.expressionWrite, ``BoundOrigin.constantWrite,
    ``BoundOrigin.genericRows, ``BoundOrigin.GenericWrite.source,
    ``BoundOrigin.Inserted.instantiation, ``BoundOrigin.GenericPart.source,
    ``BoundOrigin.Inserted.nested, ``BoundOrigin.Inserted.record, ``BoundOrigin.Inserted.endpoint,
    ``BoundOrigin.Inserted.range, ``BoundOrigin.nestedGood, ``BoundOrigin.endpointGood,
    ``OutsideDispatch.nestedRange, ``nestedAliasWriter,
    ``NamedDispatch.HeaderName.Children.tuple, ``NamedDispatch.HeaderName.Children.generic,
    ``NamedDispatch.HeaderName.Children.path, ``NamedDispatch.HeaderName.Wrapper.sites,
    ``NamedDispatch.HeaderName.Wrapper.children, ``NamedDispatch.HeaderName.Wrapper.focus,
    ``NamedDispatch.HeaderName.Nested.visit, ``NamedDispatch.HeaderName.Nested.range,
    ``NamedDispatch.HeaderName.Nested.header, ``NamedDispatch.HeaderName.Nested.letBounds,
    ``NamedDispatch.HeaderName.Nested.assignmentBounds, ``nestedHeaderPath,
    ``NamedDispatch.HeaderName.uniqueHeader, ``NamedDispatch.HeaderName.trail,
    ``NamedDispatch.HeaderName.noSecond, ``NamedDispatch.HeaderName.splitAt,
    ``NamedDispatch.HeaderName.Away.free, ``NamedDispatch.HeaderName.Away.types,
    ``NamedDispatch.HeaderName.Away.signature, ``NamedDispatch.HeaderName.checked,
    ``BodyExpr.headerSource, ``NamedDispatch.HeaderName.usedItem,
    ``NamedDispatch.HeaderName.Owner.apart, ``NamedDispatch.HeaderName.Owner.declaration,
    ``NamedDispatch.HeaderName.Owner.fields, ``NamedDispatch.HeaderName.Owner.genericStruct,
    ``NamedDispatch.HeaderName.Owner.stamped, ``NamedDispatch.HeaderName.Owner.registries,
    ``NamedDispatch.HeaderName.Owner.registered, ``NamedDispatch.HeaderName.Owner.ofRegistration,
    ``NamedDispatch.HeaderName.Owner.inputs,
    ``NamedDispatch.HeaderName.cut, ``NamedDispatch.HeaderName.indexedCut,
    ``NamedDispatch.HeaderName.sides, ``NamedDispatch.HeaderName.writer,
    ``NamedDispatch.HeaderName.committed, ``NamedDispatch.HeaderName.Registered.interval,
    ``BodyHistory.Index.registrationEnv, ``ConstantRows.headersValid,
    ``BodyHistory.Index.registrationInput, ``NamedDispatch.HeaderName.registrationCases,
    ``NamedDispatch.HeaderName.Prefix.early, ``NamedDispatch.HeaderName.Prefix.before,
    ``NamedDispatch.HeaderName.Prefix.after, ``NamedDispatch.HeaderName.Prefix.sameResolution,
    ``NamedDispatch.HeaderName.Prefix.intervals,
    ``Requirements.fieldInvocation, ``Requirements.methodInvocation,
    ``NamedDispatch.HeaderName.Prefix.origin, ``NamedDispatch.HeaderName.receiverOrigin,
    ``NamedDispatch.HeaderName.fieldOrigin, ``NamedDispatch.HeaderName.methodOrigin,
    ``NamedDispatch.HeaderName.Lookup.Safe.noteRes, ``NamedDispatch.HeaderName.Lookup.step,
    ``NamedDispatch.HeaderName.Lookup.defined, ``NamedDispatch.HeaderName.Lookup.registered,
    ``NamedDispatch.HeaderName.Lookup.declared, ``NamedDispatch.HeaderName.Lookup.excludes,
    ``NamedDispatch.HeaderName.Lookup.empty, ``NamedDispatch.HeaderName.Lookup.memberAfter,
    ``NamedDispatch.HeaderName.Lookup.Frame.sound, ``NamedDispatch.HeaderName.Lookup.Safe.queue,
    ``NamedDispatch.HeaderName.Lookup.ordinaryBodies, ``NamedDispatch.HeaderName.Lookup.beforeModel,
    ``NamedDispatch.HeaderName.Lookup.lateGetters, ``NamedDispatch.HeaderName.Lookup.lateBodies,
    ``NamedDispatch.HeaderName.Lookup.modelWrite, ``NamedDispatch.HeaderName.Lookup.memberAtModel,
    ``NamedDispatch.HeaderName.Lookup.declarationHistory,
    ``NamedDispatch.HeaderName.Lookup.specsAtModel,
    ``NamedDispatch.HeaderName.Lookup.formulasAtModel,
    ``NamedDispatch.HeaderName.Lookup.atModel,
    ``NamedDispatch.HeaderName.Lookup.Guard.progress,
    ``NamedDispatch.HeaderName.Lookup.Guard.noteRes,
    ``NamedDispatch.HeaderName.Lookup.Guard.callable,
    ``NamedDispatch.HeaderName.Lookup.Guard.behavior,
    ``NamedDispatch.HeaderName.Lookup.Guard.actionsOf,
    ``BodyRecords.modelFairness, ``BodyRecords.modelTemporal, ``BodyRecords.modelLowering,
    ``NamedDispatch.HeaderName.Lookup.lowered, ``NamedDispatch.HeaderName.Lookup.headerSignature,
    ``NamedDispatch.HeaderName.Lookup.noMember, ``NamedDispatch.HeaderName.Lookup.noField,
    ``NamedDispatch.HeaderName.Lookup.noMethod,
    ``NamedDispatch.HeaderName.Lookup.siteSignature,
    ``NamedDispatch.HeaderName.Lookup.Separate.header,
    ``NamedDispatch.HeaderName.Lookup.Separate.constant,
    ``NamedDispatch.HeaderName.Lookup.Separate.typeDecl,
    ``NamedDispatch.HeaderName.Lookup.Separate.field,
    ``NamedDispatch.HeaderName.Lookup.Separate.assignment,
    ``NamedDispatch.HeaderName.Lookup.Separate.givenType,
    ``NamedDispatch.HeaderName.Lookup.Separate.implArg,
    ``NamedDispatch.HeaderName.Lookup.Separate.read,
    ``EndpointValue.memberGap,
    ``EndpointValue.memberPath, ``MemberChild.strict,
    ``ChildPath.memberBound,
    ``NamedDispatch.HeaderName.Nested.cost,
    ``ChildPath.declarationMember,
    ``ChildPath.fieldBound,
    ``ChildPath.headerBound,
    ``NamedDispatch.Implicit.notInt,
    ``EndpointRun.noNamedGap,
    ``EndpointValue.callPath,
    ``ChildPath.callBound,
    ``EndpointValue.nestedCall,
    ``EndpointRegion.nameReadThrough, ``EndpointRegion.callGapThrough,
    ``NamedDispatch.Implicit.vacant, ``Unwritten.call, ``Unwritten.child,
    ``Unwritten.writer, ``ChildPath.operandNames, ``ChildPath.boundOperandNames,
    ``ChildPath.operandVisits, ``Frontier.namedRead,
    ``NamedDispatch.BlockInputs.step, ``NamedDispatch.conditionalInputs,
    ``NamedDispatch.BlockInputs.uniform, ``Conditions.Covered.uniform,
    ``NameInput.ofRun, ``NameInput.child, ``NameInput.block, ``NameInput.conditional,
    ``NameInput.branchPath, ``ChildPath.branchNames, ``ChildPath.boundBranchNames,
    ``NamedDispatch.Vacant.scrutineeBody, ``StatementSlot.matchStep,
    ``NameStep.branches, ``ChildPath.namesThrough, ``ChildPath.boundNamesThrough,
    ``NamedDispatch.ChildVisit.scrutinee, ``NamedDispatch.ChildVisit.arm, ``NamedDispatch.ChildVisit.matchPath,
    ``NameStep.matchesAt, ``ChildPath.boundMatchNames,
    ``NameStep.records, ``ChildPath.boundRecordNames,
    ``NamedDispatch.fieldInput, ``receiverInput, ``ChildPath.receiverNames, ``ChildPath.boundReceiverNames,
    ``NameSource.descend, ``NameSource.input, ``NameSource.named, ``NameSource.noFallback,
    ``ProbeInput.inputs, ``NameInput.enabled, ``NameInput.stepsTo, ``NameSource.call,
    ``NameInput.quantified, ``NameBoundary.weaken, ``PathVisit.Edge.nameBoundary,
    ``NameInput.binder, ``NameSource.turn, ``ChildPath.endpointNames, ``ChildPath.boundNames,
    ``NameOperand.step, ``ChildPath.endpointVisit, ``WriterNames.child,
    ``NamedDispatch.ClearEndpoint.names, ``DispatchSite.compound, ``WriterNames.excludes,
    ``ChildPath.writerBoundary, ``NamedDispatch.ClearEndpoint.protectedAt, ``RangeProtection.ofChecked,
    ``callableProtection, ``assignmentProtection,
    ``EndpointRegion.specializedGapThrough, ``EndpointRegion.fieldGapThrough,
    ``EndpointRegion.methodGapThrough, ``DispatchSite.unwritten, ``DispatchSite.separated,
    ``DeclarationType.separate, ``ChildPath.declaredDispatch,
    ``ConstructorHistory.knownTag, ``ConstructorHistory.localRow, ``ConstructorHistory.Known.keep,
    ``ConstructorHistory.Frame.fill, ``ConstructorHistory.Safe.noteRes, ``ConstructorHistory.Safe.resolve,
    ``ConstructorHistory.Safe.inspectRows, ``ConstructorHistory.step, ``ConstructorHistory.definitions,
    ``ConstructorHistory.recorded, ``ConstructorHistory.Known.row, ``ConstructorHistory.resolvedRow,
    ``ConstructorHistory.missingImpossible, ``Requirements.CallGap.missingSignature,
    ``ChildPath.declarationBoundary,
    ``headerReplay, ``sharedAnnotationMembers, ``NamedDispatch.absentAt, ``NamedDispatch.annotationBounds,
    ``NamedDispatch.ClearEndpoint.noDispatch,
    ``NamedDispatch.ClearEndpoint.noMember, ``endpointAnnotationMembers,
    ``BodyHistory.Pass.Published.refl, ``BodyHistory.Pass.Published.trans,
    ``BodyHistory.Pass.Published.insert, ``BodyHistory.Pass.Published.singleton,
    ``BodyHistory.Pass.Ready.single, ``BodyHistory.Pass.definitionFills,
    ``BodyHistory.Pass.declaredVariant, ``BodyHistory.Pass.beforeDefinition, ``BodyHistory.Index.definitionIndices,
    ``publishedConstructor, ``endpointEarlierConstructor]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} generated layout axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
