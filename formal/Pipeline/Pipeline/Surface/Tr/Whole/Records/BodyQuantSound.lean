import Pipeline.Surface.Tr.Whole.Records.JointTrace
import Pipeline.Surface.Tr.Whole.Records.BodyQuantDomainWant
import Pipeline.Surface.Tr.Whole.Records.BodyExprIndices
import Pipeline.Surface.Tr.Whole.Records.BodyExprResolution
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutSound
import Pipeline.Surface.Tr.Whole.Records.BodyQuantBinderPath
import Pipeline.Surface.Tr.Whole.Records.BodyQuantListed

/-! F0019, #440. Assemble the quantified action children at the
statement family's reached tails and draws. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyStmt (Separate)
open BodyLimits (RequestRoots)

variable {st : St} {rs : RequestRoots st} {S : Ty}

section
open BodyHistory BodyLayout BodyLayout.NamedDispatch

/-- At either statement depth the checker state and destination
index follow from the selected entry. The guard need not be
distinguished from a Boolean-valued return. -/
theorem statementIndices {d n : Nat} {b mid z : St} {e : SExpr} {c : Cx}
    {w raw result Φ Γ τ}
    (here : BodyExpr.ExprReached rs d b e w raw mid result z n Φ Γ c τ)
    (shallow : ¬ PendingWrite (d+2)) : BodyStmt.RhsIndices b w := by
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  exact ((statementBoundary here.path shallow).indices checked here.selected).1

/-- Follow a membership probe to an arbitrary checked descendant. The
resolution interval and the type snapshot refer to the same visit, even
when inference probes the right operand first or omits expectedV. -/
theorem membershipProbeRecording {l r x : SExpr} {sp : Span} {d n : Nat} {c : Cx}
    {b mid z : St} {w raw result Φ Γ τ}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.binary .in_ l r) sp)
      w raw mid result z n Φ Γ c τ)
    (valid : Index.State (Index.extent b) b)
    (path : ChildVisit (.mk (.binary .in_ l r) sp) x) :
    ∃ i a t u, ValueRun i a x t u ∧ Index.Good (Index.extent a) t ∧
      NameSlice b z (.mk (.binary .in_ l r) sp) a u x ∧ ∀ source, Saved ⟨c,source⟩ u x.sp := by
  obtain ⟨_,_,_,checked⟩ := here.continuation
  have run : ValueRun (d+2) b (.mk (.binary .in_ l r) sp) w z := ⟨_,.inl checked⟩
  have good : Index.Good (Index.extent b) w := by
    cases w with
    | none => exact Index.Good.none
    | some t =>
      rw [booleanExpected here.toTrace (BodyExpr.memberRun here.body).1]
      exact Index.Good.some (Index.Nominal.scalar (by trivial))
  obtain ⟨_,_,_,_,slice,want,hit⟩ := path.value run valid good
  have site := hit.choose_spec.elim (fun h => InsideValue.here h) (fun h => InsideValue.intrinsic h)
  exact ⟨_,_,_,_,hit,want,slice,membershipSavedAtVisit here (slice.inside site)⟩

variable {root e : SExpr} {d n : Nat} {c : Cx} {b mid z a u start : St}
    {w : Option Check.Ty} {raw result : Check.V} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    {seq : Bool} {bs prior rest : List SBinder} {pat : _root_.Surface.Pattern}
    {loc sp : Span} {acc : BodyQuant.History} {t : Check.Ty}

/-- Finish a slice at each possible parent exit. In particular, a
coercion on the parent does not need to be absent or to be replayed
at the domain. -/
theorem sliceWrites
    (here : BodyExpr.ExprReached rs d b root w raw mid result z n Φ Γ c τ)
    (quiet : ∀ {i a u}, (Check.actionCallAt i root).run a = .ok (none,u) → u = a)
    (slice : NameSlice b mid root a u e) :
    a.record = true ∧ WritesInside c a u e := by
  refine ⟨slice.types.pre.record.trans here.recording,?_⟩
  intro x post child
  exact (savedInRuns here quiet (fun run => (slice.finish run here.body).inside child)
    (Thunk.mk fun _ => none)).stable

theorem domainWrites {xs}
    (here : BodyExpr.ExprReached rs (d+2) b root w raw mid result z n Φ Γ c τ)
    (quiet : ∀ {i a u}, (Check.actionCallAt i root).run a = .ok (none,u) → u = a)
    (path : BinderPath.Path d seq bs b mid root start xs)
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (pre : (bindersFrom d seq ([],[]) prior).run start = .ok (acc,a))
    (hit : (Check.valueDomainAt d e none seq).run a = .ok (t,u)) :
    a.record = true ∧ WritesInside c a u e :=
  sliceWrites here quiet (BinderPath.namesAt (path.along split pre hit))

theorem quantifiedWrites {q : _root_.Surface.Quant} {body : SBlock}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.quant q bs body) sp)
      w raw mid result z n Φ Γ c τ)
    (valid : Index.State (Index.extent b) b)
    (enter : Check.enter.run b = .ok ((),start))
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (pre : (bindersFrom d (BinderPath.sequence q) ([],[]) prior).run start =
      .ok (acc,a))
    (hit : (Check.valueDomainAt d e none (BinderPath.sequence q)).run a =
      .ok (t,u)) :
    a.record = true ∧ WritesInside c a u e :=
  domainWrites here (by rintro (_|i) a u miss <;> cases miss <;> rfl)
    (BinderPath.quantified valid enter here.body) split pre hit

theorem collectionWrites {value : SExpr} {g : Option SExpr}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (BinderVisit.collect seq value bs g) sp)
      w raw mid result z n Φ Γ c τ)
    (valid : Index.State (Index.extent b) b) (dest : Index.Good (Index.extent b) w)
    (enter : Check.enter.run b = .ok ((),start))
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (pre : (bindersFrom d seq ([],[]) prior).run start = .ok (acc,a))
    (hit : (Check.valueDomainAt d e none seq).run a = .ok (t,u)) :
    a.record = true ∧ WritesInside c a u e :=
  domainWrites here (by cases seq <;> rintro (_|i) a u miss <;> cases miss <;> rfl)
    (BinderPath.collection valid dest enter here.body) split pre hit

/-- This is the write needed by SumChildren.keep. The shape of the
domain result is still unknown here. In particular the proof can
justify excluding a sequence without first assuming a set. -/
theorem singleDomainWrites {q : _root_.Surface.Quant} {body : SBlock}
    {dom : _root_.Surface.Domain} {i : Nat} {v : Check.V}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.quant q [.mk pat dom loc] body) sp)
      w raw mid result z n Φ Γ c τ)
    (valid : Index.State (Index.extent b) b)
    (enter : Check.enter.run b = .ok ((),start))
    (kind : dom = .in_ e) (depth : d = i+1)
    (run : (Check.exprAt i e none).run start = .ok (v,u)) :
    start.record = true ∧ WritesInside c start u e := by
  subst dom d
  have path := BinderPath.quantified valid enter here.body
  exact sliceWrites here (by rintro (_|j) a z miss <;> cases miss <;> rfl)
    (path.atValue (prior := []) (rest := []) (pat := pat) (loc := loc)
      (acc := ([],[])) rfl rfl run)

variable {items : List SExpr} {pos : Span} {l k budget : Nat} {Δ : TyEnv} {target : Cx}
  {body : SBlock} {q : _root_.Surface.Quant}

/-- A choose or sum domain is checked as a set for translation.
Match its expression step with the actual checker mode, which also
allows sequences for sum. Both uses may change the function environment. -/
theorem singleLiteralDomain {Ψ : FnTyEnv}
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.quant q [.mk pat (.in_ (.mk (.set items) pos)) loc] body) sp)
      w raw mid result z n Φ Γ c τ)
    (valid : Index.State (Index.extent b) b)
    (enter : Check.enter.run b = .ok ((),start))
    (domain : (checkDomain d (.in_ (.mk (.set items) pos))).run start = .ok (t,u))
    (tree : LiteralTree (fun p => c.wantAtRec c.unit p = none) (.mk (.set items) pos))
    (scope : BodyStmt.caller target = BodyStmt.caller c) :
    DomainIH l d k Ψ Δ c target start u (.in_ (.mk (.set items) pos)) t := by
  obtain ⟨_,_,depth,checked,_⟩ := domainValue domain
  obtain ⟨active,keep⟩ := singleDomainWrites here valid enter rfl depth checked
  exact DomainIH.literalSet tree (literalSourceOfCaller scope) active keep

private theorem entryState
    (here : BodyExpr.ExprReached rs d b root w raw mid result z n Φ Γ c τ)
    (nested : PendingWrite (d+2) → Index.State (Index.extent b) b) :
    Index.State (Index.extent b) b :=
  Classical.byCases nested fun shallow => (statementIndices here shallow).1

theorem literalNamedDomain {x : _root_.Surface.Ident} {path name : Span} {last : St}
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.quant q [.mk (.mk (.path ⟨[x],path⟩) name) (.in_ (.mk (.set items) pos)) loc] body) sp)
      w raw mid result z n Φ Γ c τ)
    (nested : PendingWrite (d+4) → Index.State (Index.extent b) b)
    (enter : Check.enter.run b = .ok ((),start))
    (tree : LiteralTree (fun p => c.wantAtRec c.unit p = none) (.mk (.set items) pos)) :
    NamedDomain l d k Φ Γ c start last x name (.in_ (.mk (.set items) pos)) t := by
  have valid := entryState here nested
  intro u m domain _ _
  exact ⟨singleLiteralDomain here valid enter domain tree rfl,by intro _ bad; contradiction⟩

/-- Select the domain at the checked suffix, including after a
shadowing binder. Only the scanner's unit must be recovered from
the translation prefix. The checker supplies the state and key. -/
theorem literalAtPrefix {xs}
    (here : BodyExpr.ExprReached rs (d+2) b root w raw mid result z n Φ Γ c τ)
    (quiet : ∀ {i a u}, (Check.actionCallAt i root).run a = .ok (none,u) → u = a)
    (path : BinderPath.Path d false bs b mid root start xs)
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest) (k+1) Φ Δ target)
    (domain : (checkDomain d (.in_ (.mk (.set items) pos))).run a = .ok (t,u))
    (tree : LiteralTree (fun p => c.wantAtRec c.unit p = none) (.mk (.set items) pos))
    (unit : target.unit = c.unit) :
    DomainIH l d k Φ Δ c target a u (.in_ (.mk (.set items) pos)) t := by
  obtain ⟨prior,split,pre,_⟩ := suffix.prefixRun
  obtain ⟨active,keep⟩ := domainWrites here quiet path split pre domain
  have same : literalSource target = literalSource c :=
    Prod.ext (suffix.sameState.trans here.finalState.symm) (Prod.ext unit suffix.owner)
  exact DomainIH.literalSet tree same active keep

theorem literalProjectionDomain {value : SExpr} {g : Option SExpr}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.setOf value bs g) sp)
      w raw mid result z n Φ Γ c τ)
    (nested : PendingWrite (d+4) → BodyStmt.RhsIndices b w)
    (enter : Check.enter.run b = .ok ((),start))
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest) (k+1) Φ Δ target)
    (translation : UnionPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest))
    (domain : (checkDomain d (.in_ (.mk (.set items) pos))).run a = .ok (t,u))
    (tree : LiteralTree (fun p => c.wantAtRec c.unit p = none) (.mk (.set items) pos)) :
    DomainIH l d k Φ Δ c target a u (.in_ (.mk (.set items) pos)) t := by
  have indices : BodyStmt.RhsIndices b w :=
    Classical.byCases nested (statementIndices here)
  have path := BinderPath.collection (seq := false) (bs := bs) (g := g) (e := value) (s := sp)
    indices.1 indices.2 enter here.body
  have unit := congrArg Cx.unit translation.caller
  exact literalAtPrefix here (by rintro (_|i) a u miss <;> cases miss <;> rfl)
    path suffix domain tree unit

/-- A later all or exists domain can follow a fresh function name
selected by quantScope. Its type and bit-width reads still belong
to the parent's recorded unit. -/
theorem literalBooleanDomain (all : Bool)
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.quant (if all then .all else .exists_) bs body) sp)
      w raw mid result z n Φ Γ c τ)
    (nested : PendingWrite (d+4) → Index.State (Index.extent b) b)
    (enter : Check.enter.run b = .ok ((),start))
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest) (k+1) Φ Δ target)
    (translation : QuantPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest))
    (domain : (checkDomain d (.in_ (.mk (.set items) pos))).run a = .ok (t,u))
    (tree : LiteralTree (fun p => c.wantAtRec c.unit p = none) (.mk (.set items) pos)) :
    DomainIH l d k Φ Δ c target a u (.in_ (.mk (.set items) pos)) t := by
  have path := BinderPath.quantified (entryState here nested) enter here.body
  have mode : BinderPath.sequence (if all then .all else .exists_) = false := by cases all <;> rfl
  rw [mode] at path
  exact literalAtPrefix here (by rintro (_|i) a u miss <;> cases miss <;> rfl)
    path suffix domain tree translation.unit

/-- The translation prefix can rename the caller. Read the domain
at the selected parent's recording key before projecting it. -/
theorem framedLiteralDomain (all : Bool)
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.quant (if all then .all else .exists_) bs body) sp)
      w raw mid result z n Φ Γ c τ)
    (shallow : ¬ PendingWrite (d+4))
    (read : DestinationReads c b z
      (.mk (.quant (if all then .all else .exists_) bs body) sp))
    (enter : Check.enter.run b = .ok ((),start))
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest) (k+1) Φ Δ target)
    (translation : QuantPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest))
    (domain : (checkDomain d (.in_ (.mk (.set items) pos))).run a = .ok (t,u))
    (tree : LiteralTree (fun _ => True) (.mk (.set items) pos)) :
    DomainIH l d k Φ Δ c target a u (.in_ (.mk (.set items) pos)) t := by
  have valid := (statementIndices here shallow).1
  have path := BinderPath.quantified valid enter here.body
  obtain ⟨prior,split,_,_⟩ := suffix.prefixRun
  have plain := quantifiedDomainPlain here read path split tree
  have mode : BinderPath.sequence (if all then .all else .exists_) = false := by cases all <;> rfl
  rw [mode] at path
  exact literalAtPrefix here (by rintro (_|i) a u miss <;> cases miss <;> rfl)
    path suffix domain plain translation.unit

/-- A Boolean predicate supplies both entry indices and destination
absence. The suffix and translation prefix may include earlier binders
which shadow the caller or rename the function in the lowering. -/
theorem predicateLiteralDomain (all : Bool)
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.quant (if all then .all else .exists_) bs body) sp)
      (some .bool) raw mid result z n Φ Γ c τ)
    (depth : d+4 = checkDepth-1)
    (enter : Check.enter.run b = .ok ((),start))
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest) (k+1) Φ Δ target)
    (translation : QuantPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest))
    (domain : (checkDomain d (.in_ (.mk (.set items) pos))).run a = .ok (t,u))
    (tree : LiteralTree (fun _ => True) (.mk (.set items) pos)) :
    DomainIH l d k Φ Δ c target a u (.in_ (.mk (.set items) pos)) t := by
  exact framedLiteralDomain all here (by unfold PendingWrite; omega)
    (fun ⦃_ _⦄ => predicatePlainAt here depth) enter suffix translation domain tree

/-- A guard may follow an arbitrary statement prefix, including lets
and earlier guards. A Boolean model state causes no ambiguity when
the statement occurrence is given. -/
theorem guardLiteralDomain (all : Bool) {tail : SExpr} {stmt : Span}
    {later : List SStmt} {scope : TyEnv}
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.quant (if all then .all else .exists_) bs body) sp)
      (some .bool) raw mid result z n Φ Γ c τ)
    (guard : BodyStmt.StmtPath rs tail true (d+5) b
      (.require (.mk (.quant (if all then .all else .exists_) bs body) sp) stmt :: later)
      (n+1) scope c)
    (enter : Check.enter.run b = .ok ((),start))
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest) (k+1) Φ Δ target)
    (translation : QuantPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest))
    (domain : (checkDomain d (.in_ (.mk (.set items) pos))).run a = .ok (t,u))
    (tree : LiteralTree (fun _ => True) (.mk (.set items) pos)) :
    DomainIH l d k Φ Δ c target a u (.in_ (.mk (.set items) pos)) t := by
  have depth := statementDepth guard
  exact framedLiteralDomain all here (by unfold PendingWrite; omega)
    (fun ⦃_ _⦄ => guardPlainAt here guard) enter suffix translation domain tree

/-- Both all and exists have dedicated action syntax. Their reached
Boolean value supplies its own guard or predicate schedule. -/
theorem statementLiteralDomain (all : Bool)
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.quant (if all then .all else .exists_) bs body) sp)
      (some .bool) raw mid result z n Φ Γ c τ)
    (shallow : ¬ PendingWrite (d+4))
    (enter : Check.enter.run b = .ok ((),start))
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest) (k+1) Φ Δ target)
    (translation : QuantPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest))
    (domain : (checkDomain d (.in_ (.mk (.set items) pos))).run a = .ok (t,u))
    (tree : LiteralTree (fun _ => True) (.mk (.set items) pos)) :
    DomainIH l d k Φ Δ c target a u (.in_ (.mk (.set items) pos)) t := by
  have read := nonReturnReads here shallow (by cases all <;> exact id)
  exact framedLiteralDomain all here shallow read enter suffix translation domain tree

/-- The reached parent supplies the indices and the destinations at
both uses of a sum domain. The recursive translation may extend the
function environment and enter a deeper temporary scope. -/
theorem expectedSingleDomain {Ψ : FnTyEnv}
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.quant q [.mk pat (.in_ (.mk (.set items) pos)) loc] body) sp)
      w raw mid result z n Φ Γ c τ)
    (shallow : ¬ PendingWrite (d+4)) (want : w ≠ none)
    (enter : Check.enter.run b = .ok ((),start))
    (domain : (checkDomain d (.in_ (.mk (.set items) pos))).run start = .ok (t,u))
    (tree : LiteralTree (fun _ => True) (.mk (.set items) pos))
    (scope : BodyStmt.caller target = BodyStmt.caller c) :
    DomainIH l d k Ψ Δ c target start u (.in_ (.mk (.set items) pos)) t := by
  have valid := (statementIndices here shallow).1
  have read := statementReads here shallow want (by intro _ a miss; cases miss; rfl)
  have path := BinderPath.quantified valid enter here.body
  have plain := quantifiedDomainPlain (prior := []) (rest := []) (pat := pat) (loc := loc)
    here read path rfl tree
  exact singleLiteralDomain here valid enter domain plain scope

/-- This discharges the named-domain input of choice and sum at
expected statement sites, including the ordinary return branch. -/
theorem expectedNamedDomain {x : _root_.Surface.Ident} {path name : Span} {last : St}
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.quant q [.mk (.mk (.path ⟨[x],path⟩) name) (.in_ (.mk (.set items) pos)) loc] body) sp)
      w raw mid result z n Φ Γ c τ)
    (shallow : ¬ PendingWrite (d+4)) (want : w ≠ none)
    (enter : Check.enter.run b = .ok ((),start))
    (tree : LiteralTree (fun _ => True) (.mk (.set items) pos)) :
    NamedDomain l d k Φ Γ c start last x name (.in_ (.mk (.set items) pos)) t := by
  intro u m domain _ _
  exact ⟨expectedSingleDomain here shallow want enter domain tree rfl,by intro _ bad; contradiction⟩

/-- Use the actual exit of this value visit, including when the
checker skipped expectedV. The same selected owner protects pattern
lookups at the input to the binder loop. -/
theorem binderRecording (source : Thunk (Option St))
    (here : BodyExpr.ExprReached rs d b root w raw mid result z n Φ Γ c τ) :
    BinderPath.Recording ⟨c,source⟩ b ∧ Pass.During mid c.st := by
  have later := here.path.afterExit here.selected here.body
  refine ⟨⟨here.recording,here.unit,fun _ => here.owner,?_⟩,by rwa [here.finalState]⟩
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨history⟩ := checkedHistory checked
  obtain ⟨full,⟨_,last,run⟩,_,_,_,_,boundary,lift⟩ := here.path.anchored
  have modes : PathVisit.owner last = PathVisit.owner b := by
    have step : ValueRun d b root w last := by
      cases full
      · exact ⟨_,.inr run⟩
      · exact ⟨_,.inl run⟩
    exact step.progressOwner.2
  obtain ⟨name,flags⟩ := Prod.mk.inj modes
  intro _ off
  refine .inr ⟨here.owner,?_⟩
  change ∀ p, c.st.monoPat.get? (c.key,p) = none
  rw [here.finalState]
  have nested := lift (x := root) (u := last)
  cases full
  · exact (nestedTables history here.selected boundary (nested (BodyExpr.InnerNested.here run))
      (name.trans here.owner) (flags.trans off)).patterns
  · exact (nestedTables history here.selected boundary (nested (BodyExpr.Nested.here run))
      (name.trans here.owner) (flags.trans off)).patterns

/-- Match the note to the actual binder prefix, then transport the
recording to the translation scope. The note can be followed by other
binders or a body which also records patterns. -/
theorem historyAtPrefix {xs} {dom : _root_.Surface.Domain} {post : St}
    (here : BodyExpr.ExprReached rs (d+2) b root w raw mid result z n Φ Γ c τ)
    (path : BinderPath.Path d false bs b mid root start xs)
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat dom loc :: rest) (k+1) Φ Δ target)
    (domain : (checkDomain d dom).run a = .ok (t,u))
    (note : (Check.notePat pat.sp t).run u = .ok ((),post))
    (unit : target.unit = c.unit) : PatternHistory post target pat.sp := by
  obtain ⟨known,later⟩ := binderRecording (Thunk.mk fun _ => none) here
  have loop := path.loop known later
  obtain ⟨prior,split,pre,_⟩ := suffix.prefixRun
  have check : (BinderPath.domainAt d false dom).run a = .ok (t,u) := by
    cases dom <;> exact domain
  obtain ⟨_,write,record,same,finish⟩ := loop.afterDomain split pre check
  rw [note] at write
  cases write
  have owner : start.within = some c.key := by cases path.enter; exact here.owner
  exact record.history finish (same.trans owner)
    (Prod.ext (suffix.sameState.trans here.finalState.symm) (Prod.ext unit suffix.owner))

/-- Supply the two recording inputs at the same binder. Tuple
freshness concerns the actual translation scope at this prefix. -/
theorem literalBinderInputs (all : Bool) {last : St}
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.quant (if all then .all else .exists_) bs body) sp)
      (some .bool) raw mid result z n Φ Γ c τ)
    (shallow : ¬ PendingWrite (d+4))
    (enter : Check.enter.run b = .ok ((),start))
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest) (k+1) Φ Δ target)
    (translation : QuantPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest))
    (tree : LiteralTree (fun _ => True) (.mk (.set items) pos))
    (slots : ∀ ps site, pat = .mk (.tuple ps) site →
      BodyStmt.TupleTargets (target.quantScope pat) ∧
        (target.quantScope pat).temp "b" ∉ (target.quantScope pat).live) :
    BinderInputs l d k Φ Δ c target (target.quantScope pat) a last pat
      (.in_ (.mk (.set items) pos)) := by
  have path := BinderPath.quantified (statementIndices here shallow).1 enter here.body
  have mode : BinderPath.sequence (if all then .all else .exists_) = false := by cases all <;> rfl
  rw [mode] at path
  intro t u post domain note _
  exact ⟨historyAtPrefix here path suffix domain note translation.unit,
    statementLiteralDomain all here shallow enter suffix translation domain tree,slots⟩

/-- Discharge every named binder in an all or exists with literal
sets. Match by the checked list prefix, including after shadowing. -/
theorem namedLiteralChildren (all : Bool)
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.quant (if all then .all else .exists_) bs body) sp)
      (some .bool) raw mid result z n Φ Γ c τ)
    (shallow : ¬ PendingWrite (d+4))
    (enter : Check.enter.run b = .ok ((),start))
    (each : ∀ ⦃p dom site⦄, _root_.Surface.Binder.mk p dom site ∈ bs →
      ∃ x path name values atSet, p = .mk (.path ⟨[x],path⟩) name ∧
        dom = .in_ (.mk (.set values) atSet) ∧
        LiteralTree (fun _ => True) (.mk (.set values) atSet)) :
    QuantChildren rs l d start bs budget Γ c Φ := by
  intro s m a r p dom site rest k Δ target suffix translation _
  obtain ⟨prior,split,_⟩ := suffix.prefixRun
  have mem : _root_.Surface.Binder.mk p dom site ∈ bs := split.symm ▸ List.mem_append_right _ (.head _)
  obtain ⟨_,_,_,_,_,rfl,rfl,tree⟩ := each mem
  exact literalBinderInputs all here shallow enter suffix translation tree (by intro _ _ eq; cases eq)

/-- In a predicate's first unannotated let, recover both inputs for the same
union step. The binder writes into the incoming translation context,
without the extra quantifier scope. -/
theorem projectionBinderInputs {value : SExpr} {g : Option SExpr} {last : St}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.setOf value bs g) sp)
      none raw mid result z n Φ Γ c τ)
    (depth : d+4 = checkDepth-1)
    (enter : Check.enter.run b = .ok ((),start))
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest) (k+1) Φ Δ target)
    (translation : UnionPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ (.mk (.set items) pos)) loc :: rest))
    (tree : LiteralTree (fun _ => True) (.mk (.set items) pos))
    (slots : ∀ ps site, pat = .mk (.tuple ps) site →
      BodyStmt.TupleTargets target ∧ target.temp "b" ∉ target.live) :
    BinderInputs l d k Φ Δ c target target a last pat (.in_ (.mk (.set items) pos)) := by
  have idx := statementIndices here (by unfold PendingWrite; omega)
  have path := BinderPath.collection (seq := false) (bs := bs) (g := g) (e := value) (s := sp)
    idx.1 idx.2 enter here.body
  obtain ⟨prior,split,_,_⟩ := suffix.prefixRun
  have plain := firstLetDomainPlain here depth path split tree
  have unit := congrArg Cx.unit translation.caller
  intro t u post domain note _
  exact ⟨historyAtPrefix here path suffix domain note unit,
    literalAtPrefix here (by rintro (_|i) a u miss <;> cases miss <;> rfl)
      path suffix domain plain unit,slots⟩

/-- The only binder is final. No enumeration, probe budget or
mapDomain temporary is needed, even for a closed element type. -/
theorem singleProjectionInputs {value : SExpr} {g : Option SExpr}
    {x : _root_.Surface.Ident} {path name : Span}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.setOf value
      [.mk (.mk (.path ⟨[x],path⟩) name) (.in_ (.mk (.set items) pos)) loc] g) sp)
      none raw mid result z n Φ Γ c τ)
    (depth : d+4 = checkDepth-1)
    (enter : Check.enter.run b = .ok ((),start))
    (tree : LiteralTree (fun _ => True) (.mk (.set items) pos)) :
    UnionInputs rs l d start
      [.mk (.mk (.path ⟨[x],path⟩) name) (.in_ (.mk (.set items) pos)) loc] budget Φ Γ c := by
  intro a last h r p dom site rest k Δ target suffix translation _
  obtain ⟨prior,split,_,_⟩ := suffix.prefixRun
  have len := congrArg List.length split
  simp only [List.length_cons,List.length_nil,List.length_append] at len
  have empty : prior = [] := List.length_eq_zero_iff.mp (by omega)
  subst prior
  rw [List.nil_append] at split
  cases split
  refine ⟨projectionBinderInputs here depth enter suffix translation tree
    (by intro _ _ eq; cases eq),?_⟩
  intro _ _ _ _ _
  exact ⟨fun ne => False.elim (ne rfl),fun _ _ => rfl⟩

private theorem closedAtState {left right : Cx} (same : left.st = right.st)
    (t : Check.Ty) : left.closedValues t = right.closedValues t := by
  cases t <;> try rfl
  case def_ => rw [Cx.closedValues,Cx.closedValues,same]
  case set u => exact closedAtState same u
termination_by structural t

/-- A block scan may clear the receiver. The pattern lookup uses only
the recorded state, unit and callable key, which it preserves. -/
private theorem expressionProbeFrom {origin : Cx} {value : SExpr} {typed : Bool}
    {σ : Ty} {term : Tm Φ Δ (.set σ)}
    (scan : UnionScan origin (budget+1) l bs value)
    (source : literalSource c = literalSource origin)
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat (.in_ e) loc :: rest) (k+1) Φ Δ target)
    (translation : UnionPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ e) loc :: rest))
    (read : binderDom (k+1) Φ Δ target pat.sp (.in_ e) = .ok (⟨.set σ,term⟩,t,typed))
    (later : rest ≠ []) :
    ProbeBudget (k+1) Φ Δ target t typed := by
  rw [binderDom] at read
  cases hit : target.patTyRec target.unit pat.sp with
  | none => rw [hit] at read; contradiction
  | some actual =>
    rw [hit] at read
    cases trm : tr k Φ Δ target e <;> simp only [trm,Bind.bind,Except.bind,pure,Except.pure] at read
    · contradiction
    cases read
    intro closed
    obtain ⟨prior,split,_,cost⟩ := suffix.prefixRun
    obtain ⟨base,same,entries,_⟩ := scan.entries
    rw [split] at entries
    have scope := (literalSourceOfCaller translation.caller).trans
      (source.trans (congrArg literalSource same.symm))
    obtain ⟨state,unit,key⟩ := Prod.mk.inj scope |>.imp_right Prod.mk.inj
    unfold Cx.patTyRec at hit
    rw [state,unit,key] at hit
    rw [closedAtState state] at closed
    obtain ⟨_,size⟩ := unionSizeAtPrefix entries cost later hit closed
    exact scannedClosedCost size

/-- Match the expression binder's returned type to the one used by
the scan. The actual translated prefix may have changed locals and
temporary depth, both irrelevant to this probe. -/
theorem UnionScan.expressionProbe {value : SExpr} {typed : Bool}
    {σ : Ty} {term : Tm Φ Δ (.set σ)}
    (scan : UnionScan c (budget+1) l bs value)
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat (.in_ e) loc :: rest) (k+1) Φ Δ target)
    (translation : UnionPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat (.in_ e) loc :: rest))
    (read : binderDom (k+1) Φ Δ target pat.sp (.in_ e) = .ok (⟨.set σ,term⟩,t,typed))
    (later : rest ≠ []) :
    ProbeBudget (k+1) Φ Δ target t typed :=
  expressionProbeFrom scan rfl suffix translation read later

/-- A named union step adds a source variable and keeps the temporary
depth. The initial free slot therefore survives every such prefix,
including shadowing and repeated use of the mapDomain slot. -/
theorem UnionPrefix.namedSpace (role : String)
    (path : UnionPrefix Φ Γ c bs budget k Δ target rest)
    (names : ∀ ⦃p dom site⦄, _root_.Surface.Binder.mk p dom site ∈ bs →
      ∃ x loc name, p = .mk (.path ⟨[x],loc⟩) name)
    (free : c.temp role ∉ c.live) : target.temp role ∉ target.live := by
  suffices rest ⊆ bs ∧ target.temp role ∉ target.live from this.2
  induction path with
  | start => exact ⟨fun _ h => h,free⟩
  | @step n Δ before p dom pos rest t σ typed x ls next u prior read paid bind ready sep ih =>
    obtain ⟨y,_,_,rfl⟩ := names (ih.1 List.mem_cons_self)
    rw [bindPat] at bind
    cases bind
    refine ⟨fun _ h => ih.1 (List.mem_cons_of_mem _ h),?_⟩
    change before.temp role ∉ before.name y.text :: before.live
    exact fun mem => (List.mem_cons.mp mem).elim (before.temp_ne_name before role _) ih.2

/-- Both domain forms pay for the actual probe at this union step.
Freshness matters only for a nonfinal expression domain whose closed
enumeration succeeds and installs the temporary. -/
theorem UnionScan.probeAt {origin : Cx} {value : SExpr} {dom : _root_.Surface.Domain}
    {typed : Bool} {σ : Ty} {term : Tm Φ Δ (.set σ)}
    (scan : UnionScan origin (budget+1) l bs value)
    (suffix : LocalBinders rs d start bs budget Δ c a acc
      (.mk pat dom loc :: rest) (k+1) Φ Δ target)
    (translation : UnionPrefix Φ Γ c bs budget (k+1) Δ target
      (.mk pat dom loc :: rest))
    (read : binderDom (k+1) Φ Δ target pat.sp dom = .ok (⟨.set σ,term⟩,t,typed))
    (fresh : ∀ e, dom = .in_ e → rest ≠ [] → typed = false → target.closedValues t = true →
      (∃ xs, outerElems (k+1) Φ Δ target t σ
        (Δ.extend (target.temp "mapDomain") (.set σ)) = .ok xs) →
      target.temp "mapDomain" ∉ target.live)
    (source : literalSource c = literalSource origin := by rfl) :
    (rest ≠ [] → ProbeBudget (k+1) Φ Δ target t typed) ∧
      BodyStmt.Preserves target Δ (unionBase (k+1) Φ Δ target t σ typed rest) := by
  cases dom with
  | in_ e => exact ⟨expressionProbeFrom scan source suffix translation read,
      unionPreserves (fresh e rfl)⟩
  | type te =>
    obtain ⟨paid,base⟩ := typedBinderProbe read
    rw [base]
    exact ⟨fun _ => paid,fun _ _ => rfl⟩

/-- Use the checked type after substitution. Listed fields have their
own enumeration, while outer sets and maps recurse through typeDom. -/
inductive BooleanCollection (st : St) : Check.Ty → Prop where
  | field {t : Check.Ty} : BooleanField st t → BooleanCollection st t
  | set {u : Check.Ty} : BooleanCollection st u → BooleanCollection st (.set u)
  | map {u v : Check.Ty} : BooleanCollection st u → BooleanCollection st v →
      BooleanCollection st (.map u v)

theorem BooleanCollection.inputs {base : Cx} (shape : BooleanCollection base.st t)
    (state : c.st = base.st) (clear : base.st.opaqueTys = [])
    (layout : Front.lay c.st Front.layDepth t = some τ) :
    TypedInputs l k Φ Γ base c t τ := by
  induction shape generalizing k Γ c τ with
  | field field => exact field.inputs state clear layout
  | set _ ih =>
    obtain ⟨σ,rfl,child⟩ := setLayout layout
    rw [TypedInputs]
    rintro _ eq
    cases eq
    exact ih state child
  | map _ _ key val =>
    obtain ⟨κ,ν,rfl,left,right⟩ := mapLayout layout
    rw [TypedInputs]
    rintro _ _ eq
    cases eq
    exact ⟨key state left,val state right,val state right⟩

/-- Expression domains are literal sets. Classify type domains at
the pattern slot retained by the selected checker run. -/
def ProjectionDomain (c : Cx) (p : _root_.Surface.Pattern) : _root_.Surface.Domain → Prop
  | .in_ e => ∃ items pos, e = .mk (.set items) pos ∧
      LiteralTree (fun _ => True) (.mk (.set items) pos)
  | .type _ => ∀ t, c.patTyRec c.unit p.sp = some t → BooleanCollection c.st t

/-- Supply the full union induction for mixed named domains.
Only a nonfinal expression binder can require the root slot.
Each probe and pattern read comes from the same scanned prefix. -/
theorem namedProjectionInputs {value : SExpr} {g : Option SExpr}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.setOf value bs g) sp)
      none raw mid result z n Φ Γ c τ)
    (depth : d+4 = checkDepth-1)
    (enter : Check.enter.run b = .ok ((),start))
    (scan : UnionScan (BodyStmt.scanCx c) (budget+1) l bs value)
    (each : ∀ ⦃p dom site⦄, _root_.Surface.Binder.mk p dom site ∈ bs →
      ∃ x path name, p = .mk (.path ⟨[x],path⟩) name ∧ ProjectionDomain c p dom)
    (free : (∃ prior p e loc rest, bs = prior ++ .mk p (.in_ e) loc :: rest ∧ rest ≠ []) →
      c.temp "mapDomain" ∉ c.live) :
    UnionInputs rs l d start bs budget Φ Γ c := by
  intro a last h r p dom site rest k Δ target suffix translation _
  obtain ⟨prior,split,_,cost⟩ := suffix.prefixRun
  have mem : _root_.Surface.Binder.mk p dom site ∈ bs := split.symm ▸ List.mem_append_right _ (.head _)
  obtain ⟨x,path,name,rfl,shape⟩ := each mem
  constructor
  · cases dom with
    | in_ e =>
      obtain ⟨_,_,rfl,tree⟩ := shape
      exact projectionBinderInputs here depth enter suffix translation tree (by intro _ _ eq; cases eq)
    | type te =>
      have idx := statementIndices here (by unfold PendingWrite; omega)
      have visit := BinderPath.collection (seq := false) (bs := bs) (g := g) (e := value) (s := sp)
        idx.1 idx.2 enter here.body
      intro t u post domain note _
      have unit := congrArg Cx.unit translation.caller
      have hist := historyAtPrefix here visit suffix domain note unit
      obtain ⟨base,same,entries,_⟩ := scan.entries
      rw [split] at entries
      have site := scanAtPrefix (mode := .union) rfl entries cost
      have saved := site.recorded same (suffix.sameState.trans here.finalState.symm)
        unit suffix.owner suffix.frame domain note hist
      obtain ⟨_,_,hc⟩ := here.path.checkedModel
      obtain ⟨history⟩ := checkedHistory hc
      have clear : c.st.opaqueTys = [] := by rw [here.finalState]; exact Pass.noOpaque history
      exact ⟨hist,fun _ layout => (shape t saved).inputs
        (suffix.sameState.trans here.finalState.symm) clear layout,by intro _ _ eq; cases eq⟩
  · intro t σ typed term read
    apply scan.probeAt suffix translation read
    intro e eq later _ _ _
    apply translation.namedSpace
    · intro q y pos member
      obtain ⟨x,path,name,eq,_⟩ := each member
      exact ⟨x,path,name,eq⟩
    · subst dom
      exact free ⟨prior,_,e,_,rest,split,later⟩

/-- The block scanner clears the receiver and locals. Restore its
literal scan or recover the type at the same pattern slot. The union
step uses the actual translation context at this prefix. -/
theorem firstLetUnionChildren {value : SExpr} {g : Option SExpr}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.setOf value bs g) sp)
      none raw mid result z n Φ Γ c τ)
    (scan : UnionScan (BodyStmt.scanCx c) (budget+1) l bs value)
    (each : ∀ ⦃p dom site⦄, _root_.Surface.Binder.mk p dom site ∈ bs →
      ProjectionDomain c p dom)
    (inputs : UnionInputs rs l d start bs budget Φ Γ c) :
    UnionChildren rs d start bs budget Φ Γ c := by
  obtain ⟨_,_,hc⟩ := here.path.checkedModel
  rw [← here.finalState] at hc
  obtain ⟨base,same,entries,child⟩ := scan.entries
  intro a last h r p dom site rest k Δ target suffix translation head
  obtain ⟨prior,split,_,cost⟩ := suffix.prefixRun
  have mem : _root_.Surface.Binder.mk p dom site ∈ bs := split.symm ▸ List.mem_append_right _ (.head _)
  have shape := each mem
  rw [split] at entries
  have checked := scanAtPrefix (mode := .union) rfl entries cost
  have unit := congrArg Cx.unit translation.caller
  obtain ⟨terms,probe⟩ := inputs _ _ _ _ _ _ _ _ _ _ _ suffix translation head
  have cleared : BinderInputs l d k Φ Δ (BodyStmt.scanCx c) target target a last p dom := by
    intro t m u domain note write
    obtain ⟨history,ih,slots⟩ := terms t m u domain note write
    refine ⟨history,?_,slots⟩
    cases dom with
    | in_ e =>
      obtain ⟨_,_,rfl,tree⟩ := shape
      intro σ layout i v depth run ty seen
      exact ih σ layout i v depth run ty (LiteralTree.scan hc tree seen)
    | type te =>
      have saved := checked.recorded same (suffix.sameState.trans here.finalState.symm)
        unit suffix.owner suffix.frame domain note history
      obtain ⟨run⟩ := checkedHistory hc
      exact fun _ layout => (shape t saved).inputs (base := BodyStmt.scanCx c)
        (suffix.sameState.trans here.finalState.symm) (Pass.noOpaque run) layout
  obtain ⟨t,σ,term,bind⟩ := checked.separated same
    (suffix.sameState.trans here.finalState.symm) unit
    suffix.owner child translation.separate suffix.frame head cleared
  obtain ⟨v,typed,read⟩ := term.term
  obtain ⟨paid,keep⟩ := probe t σ typed v read
  exact ⟨t,σ,v,typed,read,paid,bind _ keep⟩

/-- Start from the selected predicate itself. Recover the unhinted
visit, both levels of scope entry, the site layout, and the union scan
at the initializer's actual fuel. No scan or type for the initializer
is assumed. Follow the checked binder run to the final translation
scope, even when a later binder shadows an earlier name. -/
theorem checkedProjectionInputs {graph : Graph} {model : String} {r : BodyLimits.Root}
    {value tail : SExpr} {g : Option SExpr} {ss : List SStmt} {pos : Span}
    (hc : Check.checkModel graph model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scanned : BodyLimits.scan st = .ok ())
    (request : BodyEntry.Requested rs false r c) (binding : BodyStmt.StateBinding rs r c Γ)
    (body : r.fn.body = .mk (.let_ pat none (.mk (.setOf value bs g) sp) loc :: ss) tail pos)
    (each : ∀ ⦃p dom site⦄, _root_.Surface.Binder.mk p dom site ∈ bs →
      ∃ x path name, p = .mk (.path ⟨[x],path⟩) name ∧ ProjectionDomain c p dom) :
    ∃ b start, BodyEntry.Entry rs false r b c (.graph graph model) ∧
      Check.enter.run b = .ok ((),start) ∧
      UnionInputs rs 999 (checkDepth-5) start bs 995 .empty Γ c ∧
      UnionChildren rs (checkDepth-5) start bs 995 .empty Γ c ∧
      ∃ acc m j Δ target, (Check.bindersAt (checkDepth-5+1) bs false).run start = .ok (acc,m) ∧
        LocalBinders rs (checkDepth-5) start bs 995 Δ c m acc [] j .empty Δ target ∧
        UnionPrefix .empty Γ c bs 995 j Δ target [] := by
  obtain ⟨b,entry,frame,reach⟩ := BodyExpr.checkedReached hc selected scanned request binding
  have first : BodyExpr.RootSite rs r b false (checkDepth-1) b
      (.mk (.setOf value bs g) sp) none 997 := .firstLet body
  obtain ⟨i,raw,mid,v,z,depth,trace,finish⟩ := reach first
  have eq : i = checkDepth-5+2 := Nat.succ.inj (Nat.succ.inj depth.symm)
  subst i
  obtain ⟨_,_,_,run⟩ := trace.continuation
  have slot := visitSurvives selected scanned (.root hc entry first) run
    (by unfold PendingWrite; omega)
  obtain ⟨history⟩ := checkedHistory hc
  have replay := BodyStmt.stateEntry history
    (recordingStartOfStable (w := history) (resolvedInputStability history)) entry
  have path := BodyStmt.StmtPath.root (Γ := Γ) replay body
  obtain ⟨_,ann,seen,_⟩ := BodyLimits.BlockScan.ordinary (step := false) (j := 997)
    (path.scanned selected scanned) (by simp) (by simp)
  cases ann
  have scan : BodyLimits.Scanned 1000 (BodyStmt.scanCx c) 997
      (.value (.mk (.setOf value bs g) sp)) := seen
  have site := BodyStmt.scannedSite scan
  obtain ⟨τ,layout⟩ := BodyStmt.checkedLayout run frame.recording slot site
  rw [frame.finalState] at layout
  have modelCheck := hc
  rw [← frame.finalState] at modelCheck
  have clean := LiteralScan.restoreSite (c := ⟨c,Thunk.mk fun _ => none⟩)
    (sp := sp) modelCheck site
  have here := finish τ clean layout
  have plain := firstLetSetPlain here rfl
  have union : UnionScan (BodyStmt.scanCx c) (995+1) 999 bs value :=
    (setScan (d := 999) (c := BodyStmt.scanCx c) (sp := sp) plain scan).2.1
  obtain ⟨start,acc,m,_,_,_,enter,binders,_⟩ := setRun here.body
  have inputs : UnionInputs rs 999 (checkDepth-5) start bs 995 .empty Γ c := by
    by_cases one : ∃ p e atBinder, bs = [.mk p (.in_ e) atBinder]
    · obtain ⟨p,e,atBinder,rfl⟩ := one
      obtain ⟨_,_,_,rfl,shape⟩ := each (p := p) (dom := .in_ e) (site := atBinder)
        List.mem_cons_self
      obtain ⟨_,_,rfl,tree⟩ := shape
      exact singleProjectionInputs here rfl enter tree
    apply namedProjectionInputs here rfl enter union each
    intro _
    rw [request.2]
    unfold Cx.bindState
    split <;> simp [Cx.live,Cx.bindVar,Cx.temp,(generated_ne_state _ _).1]
  have children : UnionChildren rs (checkDepth-5) start bs 995 .empty Γ c := by
    apply firstLetUnionChildren here union _ inputs
    intro p dom s mem
    obtain ⟨_,_,_,_,shape⟩ := each mem
    exact shape
  refine ⟨b,start,entry,enter,inputs,children,?_⟩
  obtain ⟨active,recs,sep,_⟩ := visitScope Γ here.path
  have outer : BodyStmt.Frame b Γ c := ⟨frame.unit,frame.owner,active,frame.recording,frame.scope⟩
  have initial := LocalBinders.enter (d := checkDepth-5) (Φ := .empty) selected scanned outer
    frame.finalState (by simp [recs]) (Nat.le_of_lt_succ union.room) enter
  refine walkBinders binders initial (fun j Δ target rest =>
    UnionPrefix .empty Γ c bs 995 j Δ target rest →
      ∃ a z i Ω final, (Check.bindersAt (checkDepth-5+1) bs false).run start = .ok (a,z) ∧
        LocalBinders rs (checkDepth-5) start bs 995 Ω c z a [] i .empty Ω final ∧
        UnionPrefix .empty Γ c bs 995 i Ω final []) ?_ ?_ (.start sep)
  · exact fun _ _ _ last path => ⟨acc,m,_,_,_,binders,last,path⟩
  · intro s u h r p dom pos rest n Δ target suffix head _ ih path
    obtain ⟨_,_,_,_,read,paid,⟨_,_,_,bind,ready,next,same,key,functions⟩,keep⟩ :=
      children _ _ _ _ _ _ _ _ _ _ _ suffix path head
    exact ih _ _ next same key functions (.step path read paid bind ready (keep _ _ _ bind))

end

/-- A domain in the pending queue has no single-visit certificate.
In particular a zero candidate here does not establish BodyFuel. -/
theorem domainInconclusive {w : Joint.Work} {b : SBinder} (site : w.part = .domain b) :
    Joint.problem st w = some (.inconclusive w.pos) ∧
      ∀ ws n xs, ¬ Joint.Visits st (w :: ws) n xs := by
  have hazard : Joint.singleVisit st w = false := by
    simp [Joint.singleVisit, site]
  exact ⟨by simp [Joint.problem, hazard], fun _ _ _ h => h.noUnsafe (.here hazard)⟩

structure RandomInputs (d l k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (state : Check.Ty)
    (before after : St) (x : _root_.Surface.Ident) (set : SExpr)
    (ss : List SStmt) (tail : SExpr) (bsp : Span) (τ : Ty) : Prop where
  domain : ∀ i a m t, d = i+1 → (Check.exprAt i set none).run before = .ok (a,m) →
    a.ty = .set t → BodyLimits.Scanned l (BodyStmt.scanCx cx) k (.value set) →
    ∃ σ u, Front.lay cx.st Front.layDepth t = some σ ∧
      tr k Φ Γ cx set = .ok ⟨.set σ,u⟩
  body : ∀ t σ m s u a y,
    (Check.valueDomainAt d set none false).run before = .ok (t,m) →
    Front.lay cx.st Front.layDepth t = some σ → Check.enter.run m = .ok ((),s) →
    (Check.bind x.text t).run s = .ok ((),u) →
    (Check.blockAt d (.mk ss tail bsp) (some state)).run u = .ok (a,y) →
    Check.leave.run y = .ok ((),after) →
    BodyStmt.Frame u (Γ.extend (cx.name x.text) σ) (cx.bind x.text) →
    Separate (cx.bind x.text) →
    BodyLimits.Scanned l (BodyStmt.scanCx cx) k (.block false (.mk ss tail bsp)) →
    ∃ r, trBlock k Φ (Γ.extend (cx.name x.text) σ) (cx.bind x.text) ss tail = .ok ⟨τ,r⟩

/-- The unhandled tails exclude both any and random. The selected
continuation is the one for the action's state type. -/
def ActionInputs (rs : RequestRoots st) (S : Ty) : Prop :=
  ∀ {b e z n Γ c σ},
    BodyStmt.ActionReached rs (checkDepth-1) rs.state b [] e z n Γ c
      (Alg.act .empty S) (Out.top S) →
    BodySound.PendingStep (checkDepth-2) b e → Front.lay st Front.layDepth rs.state = some σ →
    match e with
    | .mk (.any whole body) _ =>
      (∀ s, Check.enter.run b = .ok ((),s) →
        AnyInputs rs 999 (checkDepth-3) s whole (n-2) .empty Γ c) ∧
      AnyBodyInputs rs (checkDepth-3) rs.state b z whole body (n-2) Γ c
        (Alg.act .empty S) (Out.top S)
    | .mk (.random x set (.mk ss tail pos)) _ =>
      RandomInputs (checkDepth-2) 999 (n-1) .empty Γ c rs.state b z x set ss tail pos σ
    | _ => BodyStmt.TailChildren Γ c (Alg.act .empty S) (Out.top S) rs.state σ
        (checkDepth-2) n b z e

theorem actionChildren (selected : BodyLimits.roots st = .ok rs)
    (children : ActionInputs rs S) : BodyStmt.PendingChildren rs S := by
  intro b e z n Γ c σ here pending layout
  have step := children here pending layout
  split at step
  · exact scannedAny (d := checkDepth-3) selected here step.1 step.2
  · have room := (here.site.scannedTail selected).actionRoom
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt room)
    exact scannedRandom (d := checkDepth-2) (l := 999) (k := k)
      here.site.frame here.site.path.separate step.domain step.body
  · exact step

open BodyStmt (StmtReached)

/-- At a statement occurrence the checked depth determines whether a
Boolean membership test is a guard or a predicate. Only the action case
needs the selected state to exclude a Boolean return. Both cases retain
the fuel of the actual expression visit. -/
theorem selectedMembership {p : Input} {rs : RequestRoots p.st} {d n : Nat} {c : Cx}
    {b mid out : St} {raw v : Check.V} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    {l : SExpr} {xs : List SExpr} {sp setPos : Span}
    (selected : BodySound.Selected p rs)
    (here : BodyExpr.BodyUse rs d b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (shallow : ¬ PendingWrite (d+2))
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    BodyExpr.Ready n Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) τ := by
  have here := statementReached here shallow
  have top := here.path.depth.1
  unfold PendingWrite at shallow
  by_cases depth : d+2 = checkDepth-1
  · exact reachedPredicateReady here depth lhs rhs
  have state : rs.state ≠ .bool := by rw [selected.input.state]; nofun
  obtain ⟨_,_,_,_,path⟩ := guardPath state here.path (by omega) rfl
  exact reachedGuardReady here path lhs rhs

/-- Specialize to guards at the successor budget of a body use. -/
theorem selectedGuard {p : Input} {rs : RequestRoots p.st} {i n : Nat} {c : Cx}
    {b mid out : St} {raw v : Check.V} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    {l : SExpr} {xs : List SExpr} {sp setPos : Span}
    (selected : BodySound.Selected p rs)
    (here : BodyExpr.ExprReached rs (i+1) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out (n+1) Φ Γ c τ)
    (depth : i+3 = checkDepth-2)
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) τ := by
  exact selectedMembership selected here.useBody (by unfold PendingWrite; omega) lhs rhs

structure ExpressionInputs (rs : RequestRoots st) : Prop where
  cases : ∀ {step d b ss tail n Γ c}, StmtReached rs step d b ss tail n Γ c → ValueInputs rs c
  probe : ∀ {d b e n Γ c u},
    StmtReached rs true (d+1) b [] e (n+1) Γ c → BodySound.CallForm e →
    (Check.actionCallAt d e).run b = .ok (none,u) →
    BodyExpr.Preserves b u ∧ calledAction c e = none

theorem expressionChildren (inputs : ExpressionInputs rs) : BodySound.Expressions rs where
  cases := fun site => (inputs.cases site).cases
  probe := inputs.probe

/-- The selected state fixes both action continuations. The layout
induction supplies the state predicate given its computed range bounds.
Other pending cases and the local children are still premises. -/
theorem soundOfChildren
    (bounds : ∀ {p : Input} {rs : RequestRoots p.st}, BodySound.Selected p rs →
      BodyLayout.Remaining (BodyLimits.stateScope p.st rs.initial.unit) 400 rs.state)
    (families : ∀ {p : Input} {rs : RequestRoots p.st}, BodySound.Selected p rs →
      Front.lay p.st Front.layDepth rs.state = some p.S →
      ExpressionInputs rs ∧ BodyStmt.RhsChildren rs .empty ∧
      BindingInputs rs p.S ∧ ActionInputs rs p.S) :
    Sound (BodySound.checkedBodies BodyLayout.Source) := by
  apply BodyLayout.families bounds
  intro p rs selected lay
  obtain ⟨inputs,rhs,bindings,actions⟩ := families selected lay
  have expr := expressionChildren inputs
  exact ⟨expr,BodyStmt.remainder selected.selected expr rhs
    (bindingChildren bindings) (actionChildren selected.selected actions)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
