import Pipeline.Surface.Tr.Whole.Records.BodyExprDispatch
import Pipeline.Surface.Tr.Whole.Records.BodyExprResolution
import Pipeline.Surface.Tr.Whole.Records.BodyExprIndices
import Pipeline.Surface.Tr.Whole.Records.BodyExprGetter
import Pipeline.Surface.Tr.Whole.Records.BodyExprImmediate
import Pipeline.Surface.Tr.Whole.Records.BodyExprVisitEdges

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
    BodyUse rs i b x w r z y q (n+1) f g c t →
    Ready (n+1) f g c x t) ?_ result out k Φ Γ cx τ visit.useBody).1
  intro depth b kind s w r z checked spans ih value last n Φ Γ c target reached
  have scans : ∀ scope, ScanTrace rs scope := by
    intro scope
    apply VisitScan.trace
    intro actual i start x hint fuel path
    sorry -- [scanVisits] project the selected walk to the occurrence at its actual fuel
  have budgets : ∀ scope, PathBudget rs scope := fun scope => (scans scope).budgetAt
  have budget : PathBudget rs c := budgets c
  have bounds : ∀ scope, DirectLiteralBounds rs scope :=
    fun scope => directLiteralBounds reached.selected reached.scan (scans scope)
  have atScope : ∀ cx Δ, Descent rs depth Φ Δ cx := fun cx Δ =>
    ⟨reached.selected,reached.scan,reached.functions,budgets cx,bounds cx,
      fun i le b x w v m y z n τ h => ih i le b x w v m h.finish.body y z n Φ Δ cx τ h⟩
  have go := atScope c Γ
  have rawLayout := (reached.finish.layout st Front.layDepth).symm.trans reached.layout
  have sites := visitSites rs
  have histories := typeHistory reached.selected reached.scan
  have history : TypeHistory rs c := histories c
  have recording : LayoutRecording rs c := history.layouts reached.selected budget
  have read : RecordedLayout c s target := reached.directRead recording rawLayout
  have constant : ∀ {p : _root_.Surface.Path} {key a pos}, kind = .path p →
      (Check.noteRes p.span (.const key)).run b = .ok ((),a) →
      (Check.constTyAt (depth-1) key pos).run a = .ok (r.ty,z) →
      ConstantResult n Φ Γ c target p s := by
    intro p key a pos eq write look
    subst kind
    apply reached.constantTerm (scans c) read write look
    intro q j item x t same free found assigned slot layout pass
    apply reached.constantAssignment same found assigned write look rawLayout layout pass
    intro g model h phase sc name row value budget depth mark dest visit home
    intro route state owner declared body cached destination saved pairs source recorded
    intro regular nonTree other nonGeneric nonLeaf k spent seen
    sorry -- [constReplay] remaining assignments outside paths, leaves and ConstantTree (including ranges, reads and unary operators)
  by_cases plain : c.wantAtRec c.unit s = none
  case neg =>
    obtain ⟨dst,want⟩ := Option.ne_none_iff_exists'.mp plain
    have inputs : MeetInputs n Φ Γ c (.mk kind s) target dst := by
      refine reached.meetInputs read want ?_
      obtain ⟨j,seen,room⟩ := reached.markedScan (scans c) want
      by_cases literal : ScanLiteral kind
      · exact reached.markedLiteral budget read want room literal
      by_cases self : kind = .selfValue
      · subst kind
        exact reached.markedSelf want room
      by_cases boolean : ∃ val, kind = .bool val
      · obtain ⟨val,rfl⟩ := boolean
        exact reached.markedBool want room
      by_cases suffix : ∃ raw, kind = .bitVec raw
      · obtain ⟨raw,rfl⟩ := suffix
        exact reached.markedSuffix budget read want room
      refine reached.markedPaths (scans c) want seen ?_
      rintro (remaining | ⟨p,key,a,pos,rfl,write,look⟩)
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt room)
        refine reached.markedFields (scans c) want ?_
        sorry -- [effectiveMeet] marked pending calls and other remaining non-path forms
      simpa only [ConstantResult,want] using constant rfl write look
    exact inputs.ready reached.path.unmet reached.site read want
  obtain ⟨clean,flat⟩ := Ordinary.flatRecordings reached.selected (sites c) reached.finalState
  have flatTyped : FlatTyped rs c := Ordinary.typedRecordings reached.selected (sites c) reached.finalState
  have writes : PathRecording rs c := pathRecorded reached.selected reached.finalState (scans c)
  have ctors : CtorRecording rs c := ctorPayload reached.selected reached.finalState
  by_cases setForm : ∃ es, kind = .set es
  · obtain ⟨es,rfl⟩ := setForm
    exact go.setTerm plain reached.toFrame reached.path checked rawLayout (collectionRead read)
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
    exact ⟨target,rawLayout,integerTerm checked rawLayout read plain (PathBudget.digits budget reached.path)⟩
  | bitVec _ =>
    exact ⟨target,rawLayout,suffixTerm checked rawLayout read plain (PathBudget.digits budget reached.path)⟩
  | selfValue =>
    obtain ⟨x,τ,name,layout,bound⟩ :=
      reached.toFrame.selfPresent (Δ := Γ) checked (fun _ _ bound => bound)
    exact ⟨τ,layout,_,receiver plain name bound⟩
  | path p =>
    cases depth with
    | zero =>
      rw [Check.exprBodyAt.eq_def] at checked
      simp only [_root_.Surface.Expr.k,Check.pathExprAt.eq_def] at checked
      contradiction
    | succ depth =>
      have resolved := writes (.simple (p := p)) reached.path checked
      have enough := (budget reached.path).2.2.1 p .simple
      obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
      cases pathRun checked with
      | local_ single visible write =>
        have recorded := reached.path.bodyRecording reached.selected checked
        exact lexicalRead reached.toFrame plain (resolved.read recorded write) visible
      | const home name declared write look =>
        refine ⟨target,rawLayout,?_⟩
        simpa only [ConstantResult,plain] using constant rfl write look
      | atom _ _ _ _ ctx _ =>
        rw [reached.path.noModelConst] at ctx
        contradiction
      | ctor pick decl empty write =>
        exact ⟨target,rawLayout,ctorTerm reached.selected .simple budget writes ctors reached.finalState plain reached.path checked
          (reached.finalState.symm ▸ rawLayout) decl (.inl ⟨rfl,pick⟩) empty write⟩
  | genericPath p args member =>
    cases member with
    | none =>
      rw [Check.exprBodyAt.eq_def] at checked
      simp only [_root_.Surface.Expr.k] at checked
      obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun checked
      contradiction
    | some m =>
      obtain ⟨_,_,_,_,_,_,_,_,decl,hit,empty,write⟩ := genericRun checked
      have bound := (List.findIdx?_eq_some_iff_findIdx_eq.mp hit).1
      exact ⟨target,rawLayout,ctorTerm reached.selected .member budget writes ctors reached.finalState plain reached.path checked
        (reached.finalState.symm ▸ rawLayout) decl (.inr bound) empty write⟩
  | field x f =>
    by_cases stored : c.resAtRec c.unit f.span = none
    · have fields : FieldRecording rs c := fieldOwner reached.selected reached.finalState (scans c)
      exact go.storedTerm history fields plain stored reached.toFrame reached.path checked
    · refine ⟨target,rawLayout,reached.getterTerm (k := n) (mark := c.met) (scans c)
        (by simp [BodyLimits.Failure.charge,plain]) (.inl plain) stored ?_⟩
      intro id key ρ site
      obtain ⟨_,_,_,seen,_⟩ := site.scanned
      refine reached.getterArguments (mark := c.met) site.child site.layout seen ?_
      intro _
      refine reached.pendingGetter go site.child site.layout plain site.resolved seen ?_
      intro recv translated
      obtain ⟨fn,home,t,decl,receiver,empty⟩ :=
        site.declaration reached.path.checkedModel reached.selected reached.finalState
      refine site.inlineTerm decl receiver empty reached.path reached.selected reached.finalState rawLayout recv
        (reached.getterBinding site seen translated)
        (fun _ second computed => reached.replayComputed (mark := c.met) site second computed) ?_
      sorry -- [derivedField] replay receivers outside ReplayOperand and translate bodies outside LeafBody or establish a body-triggered retry
  | component => exact go.componentTerm (history.bases reached.selected budget) plain reached.toFrame reached.path checked
  | index =>
    exact ⟨target,rawLayout,go.indexTerm recording plain reached.toFrame reached.path checked rawLayout⟩
  | unary op x =>
    cases op with
    | not =>
      obtain ⟨ty,term⟩ := go.notTerm plain reached.toFrame reached.path checked history
      exact ⟨.bool,by rw [ty]; rfl,term⟩
    | neg =>
      exact ⟨target,rawLayout,go.negativeTerm plain reached.toFrame reached.path checked
        rawLayout read recording⟩
  | binary op l h =>
    cases op with
    | implies | or | and =>
      obtain ⟨ty,term⟩ := go.binaryLogic (by simp [Logical]) clean plain reached.toFrame reached.path checked
      exact ⟨.bool,by rw [ty]; rfl,term⟩
    | eq =>
      obtain ⟨ty,term⟩ := go.equalityTerm .eq recording plain reached.toFrame reached.path checked
      exact ⟨.bool,by rw [ty]; rfl,term⟩
    | ne =>
      obtain ⟨ty,term⟩ := go.equalityTerm .ne recording plain reached.toFrame reached.path checked
      exact ⟨.bool,by rw [ty]; rfl,term⟩
    | lt =>
      exact ⟨target,rawLayout,go.scalarTerm .lt recording plain reached.toFrame reached.path checked rawLayout⟩
    | le =>
      obtain ⟨ty,term⟩ := go.lessTerm recording plain reached.toFrame reached.path checked
        (fun _ => atScope _)
      exact ⟨.bool,by rw [ty]; rfl,term⟩
    | gt =>
      exact ⟨target,rawLayout,go.scalarTerm .gt recording plain reached.toFrame reached.path checked rawLayout⟩
    | ge =>
      exact ⟨target,rawLayout,go.scalarTerm .ge recording plain reached.toFrame reached.path checked rawLayout⟩
    | in_ =>
      have ranges : RangeRecording rs c := VisitSites.ranges (sites c) reached.selected
      obtain ⟨ty,term⟩ := go.memberTerm recording ranges plain reached.toFrame reached.path checked
      exact ⟨.bool,by rw [ty]; rfl,term⟩
    | union | intersect | sub | concat =>
      exact ⟨target,rawLayout,go.typedTerm (by constructor) recording flatTyped plain
        reached.toFrame reached.path checked rawLayout⟩
    | xor =>
      exact ⟨target,rawLayout,go.scalarTerm .xor recording plain reached.toFrame reached.path checked rawLayout⟩
    | shl =>
      exact ⟨target,rawLayout,go.scalarTerm .shl recording plain reached.toFrame reached.path checked rawLayout⟩
    | shr =>
      exact ⟨target,rawLayout,go.scalarTerm .shr recording plain reached.toFrame reached.path checked rawLayout⟩
    | add =>
      exact ⟨target,rawLayout,go.arithmeticTerm .add recording flat plain reached.toFrame
        reached.path checked rawLayout⟩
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
  | map =>
    have buffer : EntryDescent rs depth Φ c := ⟨reached.path.entrySpace,fun _ => atScope _⟩
    exact ⟨target,rawLayout,go.mapTerm buffer plain reached.toFrame reached.path checked rawLayout
      (collectionRead read)⟩
  | seq =>
    exact ⟨target,rawLayout,go.seqTerm plain reached.toFrame reached.path checked rawLayout
      (collectionRead read)⟩
  | setOf x bs filter =>
    have nonempty : bs ≠ [] := (budget reached.path).2.2.2
    cases bs with
    | nil => exact False.elim (nonempty rfl)
    | cons => sorry -- [setBinder] nonempty binder list, pattern and filtered value induction
  | mapOf key x bs =>
    have shape : bs ≠ [] ∧ BodyLimits.keyMatches key bs = true := (budget reached.path).2.2.2
    cases bs with
    | nil => exact False.elim (shape.1 rfl)
    | cons => sorry -- [mapBinder] binder and value induction for matching keys
  | seqOf x bs filter =>
    cases bs with
    | nil =>
      exact ⟨target,rawLayout,go.seqLeaf plain reached.toFrame reached.path checked rawLayout
        (collectionRead read) (fun _ => atScope _)⟩
    | cons b bs =>
      obtain ⟨a,info,h,u,y,m,enter,binders,guard,value,ty,leave⟩ := seqBodyRun checked
      have layout := rawLayout
      rw [ty] at layout
      obtain ⟨σ,rfl,elem⟩ := seqLayout layout
      have node := (budget reached.path).2.2.2
      have room : 1 < n+1 := node.1
      obtain ⟨walkDepth,steps⟩ := node.2.2 plain
      obtain ⟨id,ps,p,dom,sp,recorded,t,rfl,record,lay⟩ := node.2.1
      obtain ⟨i,ty,pre,post,bound,depth,domain,write,localRun,suffix⟩ := seqConsRun binders
      obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
      have inputs : SeqInputs Φ σ x filter (k+1) Γ c
          (.mk (.mk (.path ⟨[id],ps⟩) p) dom sp :: bs) := by
        sorry -- [sequenceBinder] initial domain, scoped children and reads for each visited suffix
      exact ⟨_,rawLayout,inputs.translate plain (collectionRead read)⟩
  | quant => sorry -- [quantifierBlock] quantified block induction and bound owner identity
  | struct p args gs base =>
    refine ⟨target,rawLayout,?_⟩
    by_cases pending : Pending c r.ty (.struct p args gs base)
    · sorry -- [recordFields] variants and shorthand fields
    refine reached.recordTerm go history plain pending ?_ reached.rowWork
    intro _ _ j a e t k path
    exact atScope _
  | if_ test yes tail =>
    obtain ⟨other,rfl,visits⟩ := (budget reached.path).2.2.2
    obtain ⟨walk,seen⟩ := visits plain
    obtain ⟨j,a,hint,y,depth,first,shape,last⟩ := valueChainRun checked
    have branches : IfBranches n Φ Γ c target yes other := by
      sorry -- [branchJoin] destructuring then block, flattened else-if or recorded meet at a stripped wrapper
    refine ⟨target,rawLayout,go.ifTerm plain reached.toFrame reached.path depth first seen
      (collectionRead read) ((shape _ _).trans rawLayout) last branches ?_⟩
    intro i ss tail p m cx z e t k _ _ _ _ _
    exact ⟨TypeHistory.layouts (histories cx) reached.selected (budgets cx),atScope cx⟩
  | block b =>
    obtain ⟨ss,tail,p⟩ := b
    by_cases names : NamedLets c ss
    · refine ⟨target,rawLayout,go.namedBlock plain reached.toFrame reached.path checked rawLayout names ?_⟩
      intro i a cx u e t k _ _ _ _
      exact ⟨TypeHistory.layouts (histories cx) reached.selected (budgets cx),atScope cx⟩
    · sorry -- [nestedBlock] Nat layout agreement and destructuring pattern and tail reads
  | match_ x arms =>
    have descend : ScopedDescent rs depth Φ Γ c := ⟨go,fun _ _ => atScope _⟩
    exact ⟨target,rawLayout,reached.checkedMatch descend history plain read⟩
  | floatLit _ | charLit _ | strLit _ =>
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [_root_.Surface.Expr.k,StateT.run_bind,StateT.run_get,pure_bind,
      reached.ordinary] at checked
    contradiction
  | guardedMatch => exact False.elim (budget reached.path).2.2.2
  | hole | try_ | within | random | closure | lambda =>
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [_root_.Surface.Expr.k] at checked
    contradiction
  | any bs _ =>
    cases bs <;> rw [Check.exprBodyAt.eq_def] at checked <;>
      simp only [_root_.Surface.Expr.k] at checked <;> contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
