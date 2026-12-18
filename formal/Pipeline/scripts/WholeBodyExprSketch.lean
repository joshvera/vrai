import Pipeline.Surface.Tr.Whole.Records.BodyExpr

/-! Ungated expression induction sketch for F0019, #440. Each placeholder
names a remaining obligation. The gate checks the completed rules in
BodyExpr and audits them in WholeBodyExprTest. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyEntry (Extends scopeExtend)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat} {sp : Span}
  {before after : St} {want : Option Check.Ty} {v : V} {e : SExpr}

variable {st : St} {rs : BodyLimits.RequestRoots st}

variable {result : V} {out : St} {τ : Ty}

set_option maxHeartbeats 1000000 in
example (visit : ExprReached rs d before e want v after result out (k+1) Φ Γ cx τ) :
    ∃ t, tr (k+1) Φ Γ cx e = .ok ⟨τ,t⟩ := by
  refine (bodyInduction visit.selected visit.body (fun i b x w r z => ∀ y q n f g c t,
    ExprReached rs i b x w r z y q (n+1) f g c t →
    Ready (n+1) f g c x t) ?_ result out k Φ Γ cx τ visit).1
  intro depth b kind s w r z checked spans ih value last n Φ Γ c target reached
  have projection : PathBudget rs c ∧ (∀ x arms, kind = .guardedMatch x arms →
      ∃ j, BodyLimits.Scanned j c (n+1) (.value (.mk kind s))) := by
    sorry -- [scanPathBudget] recover the site, fuel and guarded-match visit from the root scan
  obtain ⟨budget,guarded⟩ := projection
  have stable : PathStable rs c := by
    sorry -- [operandFrame] restore scope, owner and recording mode after a successful operand
  have clean : LogicPlain rs c := by
    sorry -- [booleanMeet] no effective coercion on Bool or unrecorded chain intermediates
  have go : Descent rs depth Φ Γ c :=
    ⟨reached.selected,reached.scan,reached.functions,budget,stable,
      fun i le b x w v m y z n τ h => ih i le b x w v m h.body y z n Φ Γ c τ h⟩
  by_cases direct : c.wantAtRec c.unit s = none ∧
      Front.lay st Front.layDepth r.ty = some target
  case neg =>
    sorry -- [effectiveMeet] effective coercion write or absence, met re-entry, conversion and NatDepth
  obtain ⟨plain,rawLayout⟩ := direct
  have recording : ScalarRecording rs c := by
    sorry -- [numericRecording] effective scalar class and width survive ordinary and instance writes
  have flat : FlatArithmetic rs c := by
    intro i b op l r sp w n path kind
    obtain ⟨_,_,_,_,tree⟩ := path.skippedArithmetic kind
    apply flatAt tree
    sorry -- [flatArithmeticRecording] prefix vacancy, operand body separation and later write stability
  have bases : BaseRecording rs c := by
    sorry -- [baseRecording] effective tuple, map or sequence type at a base checked without expectation
  have numeric : NumericSite kind → NumericRead c s target := by
    intro num
    obtain ⟨t,ty⟩ := numericScalar num checked
    obtain ⟨σ,lay,read⟩ := scalarRead recording reached.path reached.toTrace reached.finalState
      reached.site ty
    rw [scalarLayout ty,lay] at rawLayout
    cases rawLayout
    exact read
  have digits : Digits rs c := by
    sorry -- [bitDigits] recover checked literal bounds and suffixes, including direct index keys
  by_cases setForm : ∃ es, kind = .set es
  · obtain ⟨es,rfl⟩ := setForm
    sorry -- [setElements] sibling join, EmptyLiteralType and trAt on nonempty bit-vector sets
  apply readyOfValue (e := .mk kind s) setForm
  suffices ∃ σ, Front.lay st Front.layDepth r.ty = some σ ∧
      ∃ t, tr (n+1) Φ Γ c (.mk kind s) = .ok ⟨σ,t⟩ by
    obtain ⟨σ,layout,translated⟩ := this
    rw [rawLayout] at layout
    cases layout
    exact translated
  cases kind with
  | bool value =>
    obtain ⟨_,ty,h⟩ := checkedBool (Φ := Φ) (Γ := Γ) (k := n) checked plain
    exact ⟨.bool,by rw [ty] <;> rfl,_,h⟩
  | int _ =>
    exact ⟨target,rawLayout,integerTerm checked rawLayout (numeric trivial) plain (digits.valid reached.path)⟩
  | bitVec _ =>
    exact ⟨target,rawLayout,suffixTerm checked rawLayout (numeric trivial) plain (digits.valid reached.path)⟩
  | selfValue =>
    obtain ⟨x,τ,name,layout,bound⟩ :=
      reached.selfPresent (Δ := Γ) (fun _ _ bound => bound)
    exact ⟨τ,layout,_,receiver plain name bound⟩
  | path p =>
    cases resolution : c.resAtRec c.unit p.span with
    | none => sorry -- [pathRecorded] reached path resolution write survives ordinary and instance fallback
    | some res =>
      cases res with
      | local_ name =>
        have binding : ∃ info, (b.body.scopes.findSome? fun sc => sc.lookup name) =
            some (r.ty,info) := by
          sorry -- [localResolution] effective local agrees with the checker lookup at this occurrence
        obtain ⟨info,visible⟩ := binding
        have enough := (budget reached.path).2.2.1 p rfl
        cases n with
        | zero => omega
        | succ m => exact lexicalRead reached.toFrame plain resolution visible
      | const key => sorry -- [constReplay] constant value unit, bound owner and substitution-indexed const cache
      | atom => sorry -- [atomLayout] scoped model atom identity and declared layout
      | ctor => sorry -- [ctorPayload] nullary constructor owner and substitution-indexed alias cache
      | fn => sorry -- [bareFunction] resolution stability excludes a standalone function
  | genericPath _ _ member =>
    cases member with
    | none =>
      rw [Check.exprBodyAt.eq_def] at checked
      simp only [_root_.Surface.Expr.k] at checked
      obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun checked
      contradiction
    | some _ => sorry -- [genericInstance] selected instance and specialized constructor resolution
  | field => sorry -- [fieldOwner] stored slot or derived key agrees with the checked owner
  | component => exact go.componentTerm bases plain reached.toFrame reached.path checked
  | index =>
    exact ⟨target,rawLayout,go.indexTerm digits bases plain reached.toFrame reached.path checked rawLayout⟩
  | unary op x =>
    cases op with
    | not =>
      have noBits : ∀ a u, (Check.exprAt depth x none).run b = .ok (a,u) →
          Check.isBv a.ty ≠ true := by
        sorry -- [bitNotRecording] a bit-vector operand makes the selected scan stop at BitNot
      obtain ⟨ty,term⟩ := go.notTerm plain reached.toFrame reached.path checked noBits
      exact ⟨.bool,by rw [ty]; rfl,term⟩
    | neg =>
      exact ⟨target,rawLayout,go.negativeTerm plain reached.toFrame reached.path checked
        rawLayout (numeric trivial) digits recording⟩
  | binary op l h =>
    cases op with
    | implies | or | and =>
      obtain ⟨ty,term⟩ := go.binaryLogic (by simp [Logical]) clean reached.toFrame reached.path checked
      exact ⟨.bool,by rw [ty]; rfl,term⟩
    | eq => sorry -- [equalPair] paired layout after range type equality under substitution
    | ne => sorry -- [unequalPair] paired layout after range type equality under substitution
    | lt =>
      exact ⟨target,rawLayout,go.scalarTerm .lt recording plain reached.toFrame reached.path checked rawLayout⟩
    | le => sorry -- [lessOrSubset] effective left layout selects subset or numeric comparison
    | gt =>
      exact ⟨target,rawLayout,go.scalarTerm .gt recording plain reached.toFrame reached.path checked rawLayout⟩
    | ge =>
      exact ⟨target,rawLayout,go.scalarTerm .ge recording plain reached.toFrame reached.path checked rawLayout⟩
    | in_ => sorry -- [membership] probe type, literal set or range bound owner
    | union => sorry -- [unionChain] typed chain, sibling join or bitwise union
    | intersect => sorry -- [intersectionChain] typed chain, set probe or bitwise intersection
    | xor =>
      exact ⟨target,rawLayout,go.scalarTerm .xor recording plain reached.toFrame reached.path checked rawLayout⟩
    | shl =>
      exact ⟨target,rawLayout,go.scalarTerm .shl recording plain reached.toFrame reached.path checked rawLayout⟩
    | shr =>
      exact ⟨target,rawLayout,go.scalarTerm .shr recording plain reached.toFrame reached.path checked rawLayout⟩
    | add =>
      exact ⟨target,rawLayout,go.arithmeticTerm .add recording flat plain reached.toFrame
        reached.path checked rawLayout⟩
    | sub => sorry -- [subtractionChain] typed chain, difference or checked subtraction
    | concat => sorry -- [concatChain] sequence sibling join through the typed chain
    | mul =>
      exact ⟨target,rawLayout,go.arithmeticTerm .mul recording flat plain reached.toFrame
        reached.path checked rawLayout⟩
    | div =>
      exact ⟨target,rawLayout,go.arithmeticTerm .div recording flat plain reached.toFrame
        reached.path checked rawLayout⟩
    | rem =>
      exact ⟨target,rawLayout,go.arithmeticTerm .rem recording flat plain reached.toFrame
        reached.path checked rawLayout⟩
  | range lo hi inclusive =>
    obtain ⟨ty,term⟩ := go.intervalTerm plain reached.toFrame reached.path checked
    exact ⟨.set .int,by rw [ty]; rfl,term⟩
  | call =>
    sorry -- [callableIdentity] #440 must distinguish State::init from free init and preserve the signature
  | method =>
    -- Receiver dispatch also needs builtin signatures and substitution-indexed lookup.
    sorry -- [methodDispatch] #440 recursive body fuel, see E1 and E200 in WholeBodyLimitsTest
  | tuple =>
    exact ⟨target,rawLayout,go.tupleTerm plain reached.toFrame reached.path checked rawLayout⟩
  | set es => exact False.elim (setForm ⟨es,rfl⟩)
  | map => sorry -- [mapEntries] key and value induction
  | seq => sorry -- [sequenceElements] sibling join and EmptyLiteralType
  | setOf => sorry -- [setBinder] set binder induction
  | mapOf => sorry -- [mapBinder] map binder induction
  | seqOf => sorry -- [sequenceBinder] sequence binder induction
  | quant => sorry -- [quantifierBlock] quantified block induction and bound owner identity
  | struct => sorry -- [recordFields] row induction, including shorthand and spread
  | if_ => sorry -- [branchJoin] branch induction and sibling join
  | block => sorry -- [nestedBlock] scoped statement induction
  | match_ => sorry -- [matchArms] ordered arm and pattern induction
  | floatLit _ | charLit _ | strLit _ =>
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [_root_.Surface.Expr.k,StateT.run_bind,StateT.run_get,pure_bind,
      reached.ordinary] at checked
    contradiction
  | guardedMatch x arms =>
    obtain ⟨_,scan⟩ := guarded x arms rfl
    exact False.elim scan.notGuarded
  | hole | try_ | within | random | closure | lambda =>
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [_root_.Surface.Expr.k] at checked
    contradiction
  | any bs _ =>
    cases bs <;> rw [Check.exprBodyAt.eq_def] at checked <;>
      simp only [_root_.Surface.Expr.k] at checked <;> contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
