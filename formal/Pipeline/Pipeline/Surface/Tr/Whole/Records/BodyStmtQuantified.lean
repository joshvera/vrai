import Pipeline.Surface.Tr.Whole.Records.BodyStmtLocalPath
import Pipeline.Surface.Tr.Whole.Records.BodyStmtMatch
import Pipeline.Surface.Tr.Whole.Records.BodyPatternHistory
import Pipeline.Surface.Tr.Whole.Records.BodyQuantCases

/-! F0019, #440. Boolean quantifiers in statement initializers. Keep
the statement scan and the translator's lexical context separate. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLayout.NamedDispatch
open BodyLimits (RequestRoots Scanned splitRun)
open BodyLimits.Failure (charge)
open BodyQuant (BooleanScan LocalBinders BinderChildren QuantPrefix)
open Front (lay layDepth)

variable {c : Cx} {b z st : St} {Γ : TyEnv} {d n depth : Nat} {s pos : Span}
  {bs : List SBinder} {xs : List SStmt} {tail : SExpr} {w : Option Check.Ty}
  {v : V} {σ : Ty} {mark : Option (Nat × Nat × Nat)}

/-- An outer conversion has already spent its expression step. Count
the binder prefix against the remaining fuel, even under a marker. -/
theorem scans (all : Bool) {block : SBlock}
    (seen : Scanned (depth+1) c n (.value (.mk
      (.quant (if all then .all else .exists_) bs block) s))) :
    BooleanScan c (n - charge c s) depth bs block := by
  by_cases plain : c.wantAtRec c.unit s = none
  · simpa only [charge,plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero]
      using BodyQuant.booleanScan all plain seen
  have parts : Scanned depth c (n - charge c s - 1 - bs.length - 2) (.block false block) ∧
      ∃ (q : BodyLimits.ScanCx) (done : Bool), q.toCx = c ∧
        BodyLimits.domains (BodyQuant.domainWalk depth) q (n - charge c s - 1) .set bs = .ok done ∧
        ∀ j e, BodyQuant.domainWalk depth q j e = .ok () → Scanned depth c j (.value e) := by
    cases all <;> unfold Scanned at seen
    all_goals
      obtain ⟨_,_,more⟩ := splitRun seen
      obtain ⟨_,_,more⟩ := splitRun more
      obtain ⟨_,dom,body⟩ := splitRun more
      exact ⟨body,_,_,rfl,dom,fun _ _ h => h⟩
  refine ⟨?_,parts.1,parts.2⟩
  have body := parts.1
  by_cases paid : n - charge c s - 1 - bs.length - 2 = 0
  · rw [paid] at body
    cases depth with
    | zero => contradiction
    | succ depth =>
      cases block
      unfold Scanned at body
      obtain ⟨_,bad,_⟩ := splitRun body
      contradiction
  omega

/-- These are facts of the selected caller, independent of any lexical
bindings or conversion marker installed during expression translation. -/
structure Support (c : Cx) : Prop where
  selected : ∃ rs, BodyLimits.roots c.st = .ok rs
  scan : BodyLimits.scan c.st = .ok ()
  active : c.active = [c.key]
  recs : c.recs = []
  space : BinderSpace c

theorem Support.deeper (support : Support c) : Support c.deeper :=
  ⟨support.selected,support.scan,support.active,support.recs,support.space.deeper⟩

/-- Follow the translator's prefix. The checker and translator may
choose different names for the same source pattern. -/
theorem prefixSpace {Φ : FnTyEnv} {k Δ target rest}
    (space : BinderSpace c) (path : QuantPrefix Φ Γ c bs n k Δ target rest) :
    BinderSpace target := by
  induction path with
  | start => exact space
  | step _ _ bind _ ih => exact (ih.scoped _).bindPat bind

/-- The final binder can rename the lexical context. The selected key
and final state still identify the same resolution history. -/
theorem afterBinders {target : Cx} {a : St} (post : RhsSuffix c a)
    (state : target.st = c.st) (key : target.key = c.key) : RhsSuffix target a := by
  refine ⟨by rw [state]; exact post.during,⟨by rw [state]; exact post.retained.toHistory,?_⟩⟩
  rw [state,key]
  exact post.retained.fallback

/-- Preserve the resolution log across the remaining binder loop,
including the list of forbidden references to tuple components. -/
private theorem suffixLog {acc result : BodyQuant.History}
    (run : (BodyQuant.bindersFrom d false acc bs).run b = .ok (result,z)) :
    Log.Progress true b z := by
  have ih := Log.step d
  refine Log.Safe.run ?_ run
  unfold BodyQuant.bindersFrom
  check_log

/-- Follow the committed prefix and singleton check. The suffix uses
the actual accumulator returned by this binder. -/
theorem domainLog {start a u m last : St} {prior rest : List SBinder}
    {p : _root_.Surface.Pattern} {dom loc t acc next result}
    (binders : (Check.bindersAt (d+1) bs false).run start = .ok (result,last))
    (later : Log.Retained c last)
    (split : bs = prior ++ .mk p dom loc :: rest)
    (pre : (BodyQuant.bindersFrom d false ([],[]) prior).run start = .ok (acc,a))
    (head : (BodyQuant.bindersFrom d false acc [.mk p dom loc]).run a = .ok (next,m))
    (note : (Check.notePat p.sp t).run b = .ok ((),u))
    (write : BodyQuant.BinderWrite d t u m p) : Log.Retained c b := by
  rw [BodyQuant.bindersRun,split] at binders
  obtain ⟨_,_,first,more⟩ := BodyQuant.bindersAppend binders
  rw [pre] at first
  cases first
  obtain ⟨_,_,one,tail⟩ := BodyQuant.bindersCons more
  rw [head] at one
  cases one
  have saved := later.before (suffixLog tail)
  apply Log.Retained.before _ ((Log.Safe.notePat _ _).run note)
  cases write with
  | name bind => exact saved.before ((Log.Safe.bind _ _ _).run bind)
  | tuple bind parts =>
    exact (saved.before (((Log.step d).letPatternAt _ _ _).run parts)).before
      ((Log.Safe.bind _ _ _).run bind)

/-- A local set needs the layout of the enclosing collection. Its
element layout alone does not supply the extra layer of layout fuel. -/
theorem localDomain {target : Cx} {p : _root_.Surface.Path} {t : Check.Ty}
    (same : (target.st,target.unit,target.key) = (c.st,c.unit,c.key))
    (frame : BodyExpr.Frame target.st b Γ target) (post : RhsSuffix target z)
    (visible : BodyRecords.LocalPath b p) (plain : c.wantAtRec c.unit s = none)
    (keep : BodyQuant.WritesInside (scanCx {c with met := none}) b z (.mk (.path p) s)) :
    BodyQuant.DomainIH depth d n .empty Γ (scanCx {c with met := none}) target b z
      (.in_ (.mk (.path p) s)) t := by
  intro σ element i v _ checked kind seen
  cases depth with
  | zero => contradiction
  | succ depth =>
    have paid := seen
    unfold Scanned at paid
    obtain ⟨site,_⟩ := BodyLimits.Failure.valueSite paid
    obtain ⟨_,hit,_,equal⟩ := TypeWrite.agreement checked frame.recording (keep (.here checked))
    rw [equal rfl,kind] at hit
    change c.tyAtRec c.unit s = some (.set t) at hit
    change BodyLimits.site (scanCx {c with met := none}) s = .ok () at site
    obtain ⟨τ,layout⟩ := BodyExpr.siteLayout site hit
    change lay c.st layDepth (.set t) = some τ at layout
    obtain ⟨_,rfl,inner⟩ := BodyQuant.setLayout layout
    obtain ⟨state,unit,key⟩ : target.st = c.st ∧ target.unit = c.unit ∧ target.key = c.key := by
      simpa only [Prod.mk.injEq] using same
    rw [state,inner] at element
    have result : lay target.st layDepth v.ty = some (.set σ) := by
      rw [state,kind,← Option.some.inj element]
      exact layout
    have free : target.wantAtRec target.unit s = none := by
      rw [Cx.wantAtRec,state,unit,key]; exact plain
    have term := Paths.localValue (src := {c with met := none}) (mark := target.met)
      visible (.inl free) frame post checked seen same result
    simpa only [charge,free,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero]
      using term

/-- A type domain uses the checked type, so aliases of Bool are
included. Literal sets use the scanner's ordinary reads throughout. -/
inductive DirectDomain (c : Cx) (a : St) : _root_.Surface.Domain → Check.Ty → Prop where
  | boolean {te} : DirectDomain c a (.type te) .bool
  | literal {xs sp t}
      (tree : BodyQuant.LiteralTree (fun p => c.wantAtRec c.unit p = none) (.mk (.set xs) sp)) :
      DirectDomain c a (.in_ (.mk (.set xs) sp)) t
  | name {p sp t} (visible : BodyRecords.LocalPath a p) (plain : c.wantAtRec c.unit sp = none) :
      DirectDomain c a (.in_ (.mk (.path p) sp)) t

/-- The scanner keeps the statement caller. The translator installs
the preceding binders and may carry an outer conversion marker. -/
def Domains (rs : RequestRoots c.st) (depth d : Nat) (start : St)
    (bs : List SBinder) (budget : Nat) (Γ : TyEnv) : Prop :=
  ∀ a m acc result p dom loc rest k Δ target,
    LocalBinders rs d start bs budget Δ c a acc (.mk p dom loc :: rest) (k+1) .empty Δ target →
    QuantPrefix .empty Γ c bs budget (k+1) Δ target (.mk p dom loc :: rest) →
    (BodyQuant.bindersFrom d false acc [.mk p dom loc]).run a = .ok (result,m) →
    ∀ t b u, (BodyQuant.checkDomain d dom).run a = .ok (t,b) →
      (Check.notePat p.sp t).run b = .ok ((),u) → BodyQuant.BinderWrite d t u m p →
      ¬ DirectDomain c a dom t → BodyQuant.DomainIH depth d k .empty Δ (scanCx {c with met := none})
        target a b dom t

/-- The domain scan is indexed by the checked prefix length. Repeated
binder syntax and spans retain their distinct fuel budgets. -/
theorem checkedDomains {rs : RequestRoots c.st} {start : St} {block : SBlock}
    {mid last : St} {root : SExpr} {out}
    (space : BinderSpace c)
    (ordinary : b.staticOnly = false)
    (binders : (Check.bindersAt (d+1) bs false).run start = .ok (out,last))
    (later : Log.Retained c last) (during : BodyHistory.Pass.During mid c.st)
    (path : BinderPath.Path d false bs b mid root start [.block block])
    (loop : BinderPath.Loop ⟨c,Thunk.mk fun _ => none⟩ d false bs start)
    (owner : start.within = some c.key)
    (keep : ∀ {a u e}, NameSlice b mid root a u e →
      BodyQuant.WritesInside (scanCx {c with met := none}) a u e)
    (scan : BooleanScan (scanCx {c with met := none}) (n+2) depth bs block)
    (work : Domains (c := c) rs depth d start bs n Γ) :
    BinderChildren rs d start bs n Γ c .empty := by
  intro a m acc result p dom loc rest k Δ target suffix translated head
  obtain ⟨t,b,u,checked,note,write⟩ := BodyQuant.binderWrite head
  have domain := work _ _ _ _ _ _ _ _ _ _ _ suffix translated head
    t b u checked note write
  obtain ⟨q,done,same,entries,child⟩ := scan.entries
  obtain ⟨prior,split,pre,cost⟩ := suffix.prefixRun
  have history : BodyQuant.PatternHistory u target p.sp := by
    have checkedAt : (BinderPath.domainAt d false dom).run a = .ok (t,b) := by
      cases dom <;> exact checked
    obtain ⟨_,saved,record,within,later⟩ := loop.afterDomain split pre checkedAt
    rw [note] at saved
    cases saved
    exact record.history later (within.trans owner)
      (Prod.ext suffix.sameState (Prod.ext translated.unit suffix.owner))
  have operand : BodyQuant.DomainIH depth d k .empty Δ (scanCx {c with met := none})
      target a b dom t := by
    by_cases direct : DirectDomain c a dom t
    · cases direct with
      | boolean =>
        intro σ _
        change BodyQuant.TypedInputs _ _ _ _ _ _ .bool σ
        rw [BodyQuant.TypedInputs.eq_def]
        trivial
      | literal tree =>
        have slice := BinderPath.namesAt (path.along split pre checked)
        exact BodyQuant.DomainIH.literalSet tree
          (Prod.ext suffix.sameState (Prod.ext translated.unit suffix.owner))
          suffix.frame.recording (keep slice)
      | name visible plain =>
        have slice := BinderPath.namesAt (path.along split pre checked)
        have post : RhsSuffix c b := ⟨slice.types.post.trans during,
          domainLog binders later split pre head note write⟩
        have active : BodyExpr.Frame target.st a Δ target :=
          ⟨⟨suffix.frame.scope.receiver,suffix.frame.scope.visible⟩,rfl,
            suffix.frame.unit,suffix.frame.owner,suffix.frame.recording,
            slice.types.pre.toEffect.staticOnly.trans ordinary⟩
        exact localDomain (Prod.ext suffix.sameState (Prod.ext translated.unit suffix.owner))
          active (afterBinders post suffix.sameState suffix.owner) visible plain (keep slice)
    exact domain direct
  rw [split] at entries
  have site := BodyQuant.scanAtPrefix (mode := .set) (fuel := n) rfl entries cost
  have state : target.st = q.st := by
    have eq := congrArg Cx.st same.symm
    exact suffix.sameState.trans eq
  have home : target.unit = q.unit := by
    have eq := congrArg Cx.unit same.symm
    exact translated.unit.trans eq
  have key : target.key = q.key := by
    have eq := congrArg Cx.key same.symm
    exact suffix.owner.trans eq
  have frame : Frame u Δ target := by
    have before := BodyQuant.checkDomainFrame suffix.frame checked
    unfold Check.notePat at note
    simp only [StateT.run_bind,StateT.run_get,pure_bind,before.recording,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,before.owner] at note
    split at note <;> cases note <;>
      exact ⟨before.unit,rfl,before.active,rfl,before.scope.receiver,before.scope.visible⟩
  obtain ⟨τ,value,layout,pattern⟩ :=
    site.domain same state home key child checked note frame history operand
  refine ⟨t,τ,value,?_⟩
  cases write with
  | name bind => exact BodyQuant.quantNameBinding frame bind layout
  | @tuple u ps sp bind parts =>
    let inner := target.quantScope (.mk (.tuple ps) sp)
    have safe : BinderSpace inner := (prefixSpace space translated).scoped _
    have targets : TupleTargets inner := safe.tuples inner.fn
    have free := safe.unused inner (Nat.le_refl _)
    have scope : Frame _ Δ inner :=
      ⟨frame.unit,frame.owner,frame.active,frame.recording,frame.scope.receiver,frame.scope.visible⟩
    have unused (x : String) : inner.name x ∉ target.live :=
      target.freshScope_avoids target.fn x
    have sep : Separate inner := by
      constructor
      · intro x eq
        apply unused x
        change target.self = some (inner.name x) at eq
        simp [Cx.live,eq]
      · intro y x mem
        exact False.elim (unused x (by simp only [Cx.live,List.mem_append]
                                       exact .inl (.inl (List.mem_map.mpr ⟨_,mem,rfl⟩))))
    exact (BodyQuant.tupleBinding (Φ := .empty) scope sep targets free bind parts
      layout (pattern rfl) (Nat.le_refl _)).1

/-- Leaving a checker scope restores names and keeps the resolution log. -/
theorem beforeLeave {a u : St} (post : RhsSuffix c u)
    (leave : Check.leave.run a = .ok ((),u)) : RhsSuffix c a :=
  post.before (BodyHistory.Pass.Safe.leave.progress (b := true) leave).during
    (Log.Safe.leave.run leave)

inductive DirectTail (b : St) (target : Cx) : SExpr → Prop where
  | literal {flag sp} (plain : target.wantAtRec target.unit sp = none) :
      DirectTail b target (.mk (.bool flag) sp)
  | name {p sp} (visible : BodyRecords.LocalPath b p)
      (plain : target.wantAtRec target.unit sp = none) : DirectTail b target (.mk (.path p) sp)

/-- Peel the block scope at the actual final binder state. An empty
scope preserves the local lookup even for shadowed tuple components. -/
theorem directTail {target : Cx}
    (same : (target.st,target.unit,target.key) = (c.st,c.unit,c.key))
    (frame : BodyExpr.Frame target.st b Γ target) (post : RhsSuffix target z)
    (body : (Check.blockAt (d+1) (.mk [] tail pos) (some .bool)).run b = .ok (v,z))
    (seen : Scanned (depth+1) (scanCx c) (n+1) (.value tail))
    (direct : DirectTail b target tail) :
    ∃ t, tr (n+1) .empty Γ target tail = .ok ⟨.bool,t⟩ := by
  cases direct with
  | literal plain => exact ⟨_,BodyExpr.boolValue _ plain⟩
  | @name p sp visible plain =>
    rw [blockRun] at body
    obtain ⟨a,u,enter,inside,leave⟩ := BodyHistory.scopeRun body
    obtain ⟨y,r,run,ret⟩ := BodyHistory.bindRun inside
    cases ret
    simp only [values,List.forIn_nil,pure_bind] at run
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
    have active := Branches.entered frame enter
    have loc : BodyRecords.LocalPath a p := by cases enter; exact visible
    have term := Paths.localValue (mark := target.met) loc (.inl plain) active
      (beforeLeave post leave) run seen same trace.boolLayout
    simpa only [charge,plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero]
      using term

/-- Prefix bindings do not change the expected type of the tail. -/
theorem booleanValues (run : (values d (some .bool) xs tail).run b = .ok (v,z)) :
    lay st layDepth v.ty = some .bool := by
  induction xs generalizing b with
  | nil =>
    simp only [values,List.forIn_nil,pure_bind] at run
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
    exact trace.boolLayout
  | cons _ _ ih =>
    obtain ⟨_,_,rest⟩ := valuesCons run
    exact ih rest

/-- A renamed binder scope changes lexical lookup but leaves the
scanner in its original context through every statement. -/
theorem statements {target : Cx}
    (frame : BodyExpr.Frame target.st b Γ target)
    (body : (Check.blockAt (d+1) (.mk xs tail pos) (some .bool)).run b = .ok (v,z))
    (seen : Scanned (depth+1) c (n+1) (.block false (.mk xs tail pos)))
    (children : ∀ {u}, Check.enter.run b = .ok ((),u) →
      Nested.Children c d depth (some .bool) tail .bool xs u Γ target (n+1)) :
    ∃ t, trBlock (n+1) .empty Γ target xs tail = .ok ⟨.bool,t⟩ := by
  rw [blockRun] at body
  obtain ⟨_,_,enter,inside,_⟩ := BodyHistory.scopeRun body
  obtain ⟨_,_,run,_⟩ := BodyHistory.bindRun inside
  unfold Scanned at seen
  change BodyLimits.Failure.visit (depth+1) _ (n+1) (.block false (.mk xs tail pos)) = .ok () at seen
  rw [BodyLayout.blockSucc] at seen
  cases depth with
  | zero =>
    have bad := BodyLayout.suffixTail seen
    rw [BodyLayout.depthZero] at bad
    contradiction
  | succ i =>
    exact Nested.sequence (Branches.entered frame enter) run (booleanValues run)
      rfl seen (children enter)

/-- The Boolean body is checked after the final binder. An empty
statement list exposes a single expression at the remaining fuel. -/
def BlockChildren (depth j d : Nat) (b : St) (caller target : Cx) (Δ : TyEnv)
    (xs : List SStmt) (tail : SExpr) : Prop :=
  match xs with
  | [] =>
    Scanned (depth-1) caller (j-2) (.value tail) →
    ¬ DirectTail b target tail →
    ∃ t, tr (j-2) .empty Δ target tail = .ok ⟨.bool,t⟩
  | _ :: _ => ∀ {u}, Check.enter.run b = .ok ((),u) →
      Nested.Children caller d (depth-1) (some .bool) tail .bool xs u Δ target (j-1)

theorem scopedBlock {j : Nat} {target : Cx}
    (same : (target.st,target.unit,target.key) = (c.st,c.unit,c.key))
    (frame : BodyExpr.Frame target.st b Γ target) (post : RhsSuffix target z)
    (body : (Check.blockAt (d+1) (.mk xs tail pos) (some .bool)).run b = .ok (v,z))
    (seen : Scanned depth (scanCx c) (j-1) (.block false (.mk xs tail pos)))
    (children : BlockChildren depth j d b (scanCx c) target Γ xs tail) :
    ∃ t, trBlockAt j .empty Γ target .bool xs tail = .ok t := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := by
      have enough : j-1 ≠ 0 := by
        intro bad
        rw [bad] at seen
        contradiction
      exact ⟨j-2,by omega⟩
    have block : ∃ t, trBlock (k+1) .empty Γ target xs tail = .ok ⟨.bool,t⟩ := by
      cases xs with
      | cons => exact statements (n := k) frame body seen children
      | nil =>
        unfold Scanned at seen
        change BodyLimits.Failure.visit (depth+1) _ (k+1)
          (.block false (.mk [] tail pos)) = .ok () at seen
        rw [BodyLayout.blockSucc,BodyLimits.Failure.empty] at seen
        cases depth with
        | zero => contradiction
        | succ depth =>
          have room := (BodyLimits.Failure.valueSite (d := depth) (e := tail) seen).2
          cases k with
          | zero => contradiction
          | succ k =>
            by_cases direct : DirectTail b target tail
            · obtain ⟨t,term⟩ := directTail (n := k) (depth := depth) same frame post body seen direct
              exact ⟨t,valueNil term⟩
            obtain ⟨t,term⟩ := children seen direct
            exact ⟨t,valueNil term⟩
    obtain ⟨t,term⟩ := block
    rw [trBlockAt,term]
    exact ⟨t,by simp [STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]⟩

/-- The binder lane supplies the prefix induction. Its domain and
pattern hypotheses are needed only for binders actually checked. -/
def Inputs (depth : Nat) (c : Cx) (Γ : TyEnv) (n d : Nat) (b : St)
    (all : Bool) (bs : List SBinder) (block : SBlock) (s : Span) : Prop :=
  let .mk xs tail _ := block
  ∀ {rs : RequestRoots c.st} {start mid budget result m a u},
    n = budget+2 →
    BodyLimits.roots c.st = .ok rs →
    BooleanScan (scanCx {c with met := none}) n depth bs block →
    BinderPath.Path d false bs b mid
      (.mk (.quant (if all then .all else .exists_) bs block) s) start [.block block] →
    (Check.bindersAt (d+1) bs false).run start = .ok (result,m) →
    (Check.blockAt (d+1) block (some .bool)).run m = .ok (a,u) →
    Domains (c := c) rs depth d start bs budget Γ ∧
    ∀ j Δ target, LocalBinders rs d start bs budget Δ c m result [] j .empty Δ target →
      QuantPrefix .empty Γ c bs budget j Δ target [] →
      Scanned depth (scanCx {c with met := none}) (j-1) (.block false block) →
      BlockChildren depth j d m (scanCx {c with met := none}) target Δ xs tail

theorem rhsBoolean (all : Bool) (support : Support c) (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.quant (if all then .all else .exists_) bs
      (.mk xs tail pos)) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (indices : RhsIndices b w)
    (tables : RhsTables c b z) (slots : RhsSlots c b z (.mk (.quant (if all then .all else .exists_) bs (.mk xs tail pos)) s))
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk
      (.quant (if all then .all else .exists_) bs (.mk xs tail pos)) s)))
    (layout : lay st layDepth v.ty = some σ)
    (work : Inputs depth {c with met := mark} Γ (n - charge c s) (d-4) b
      all bs (.mk xs tail pos) s) :
    ∃ t, tr (n - charge c s) .empty Γ {c with met := mark}
      (.mk (.quant (if all then .all else .exists_) bs (.mk xs tail pos)) s) = .ok ⟨σ,t⟩ := by
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have checked := trace.body
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by
    rintro rfl; rw [Check.exprBodyAt] at checked; contradiction)
  have intrinsic := trace.intrinsicLayout.trans layout
  rw [BodyQuant.booleanResult all checked] at intrinsic
  change some Ty.bool = some σ at intrinsic
  cases intrinsic
  rw [BodyQuant.booleanRun all] at checked
  obtain ⟨start,_,enter,inside,exitScope⟩ := BodyHistory.scopeRun checked
  obtain ⟨⟨ts,parts⟩,m,binders,more⟩ := BodyHistory.bindRun inside
  obtain ⟨a,u,body,done⟩ := BodyHistory.bindRun more
  cases done
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by
    rintro rfl; rw [Check.bindersAt] at binders; contradiction)
  have path := BinderPath.quantified indices.1 enter trace.body
  rw [show BinderPath.sequence (if all then .all else .exists_) = false by cases all <;> rfl] at path
  let cx := { c with met := mark }
  have visit : BooleanScan (scanCx {cx with met := none}) (n - charge c s) depth bs
      (.mk xs tail pos) := by
    change BooleanScan (scanCx {c with met := none}) _ _ _ _
    rw [← fresh]
    exact scans all seen
  obtain ⟨rs,selected⟩ := support.selected
  have room := visit.room
  obtain ⟨k,fuel⟩ : ∃ k, n - charge c s = k+2 := ⟨n - charge c s - 2,by omega⟩
  rw [fuel] at work visit ⊢
  obtain ⟨children,block⟩ := work rfl selected visit path binders body
  have caller : BodyStmt.Frame b Γ cx :=
    ⟨frame.unit,frame.owner,support.active,frame.recording,⟨frame.scope.receiver,frame.scope.visible⟩⟩
  have initial := LocalBinders.enter (d := i) (whole := bs) (budget := k) (Φ := .empty)
    selected support.scan caller rfl (by simp [cx,support.recs]) (by omega) enter
  have known : BinderPath.Recording ⟨cx,Thunk.mk fun _ => none⟩ b := by
    refine ⟨frame.recording,frame.unit,fun _ => frame.owner,?_⟩
    intro off
    exact .inr ⟨frame.owner,tables.patterns (by simp [Log.owner,off])⟩
  have outer := (tables.body run trace.body).toRhsSuffix
  have post := afterBinders (target := cx) (beforeLeave outer exitScope) rfl rfl
  have later : Log.Retained cx m :=
    post.retained.before (((Log.step (i+1)).blockAt _ _).run body)
  have loop := path.loop known outer.during
  have owner : start.within = some cx.key := by cases enter; exact frame.owner
  have space : BinderSpace cx := ⟨support.space.tuples,support.space.unused⟩
  have domains := checkedDomains (c := cx) space frame.ordinary binders later outer.during
      path loop owner (by
    intro a u e slice y post child
    exact slots trivial ((slice.finish ⟨v,.inl run⟩ trace.body).inside child)) visit children
  obtain ⟨t,term⟩ := BodyQuant.quantify (ss := xs) (tail := tail) all binders initial domains
    (by
      intro j Δ target suffix prefixRun
      obtain ⟨prior,eq,_,cost⟩ := suffix.prefixRun
      have scan := visit.body
      rw [eq,List.append_nil,show k+2-1-prior.length-2 = j-1 by omega] at scan
      have mode := ((BodyHistory.Pass.step (i+1)).bindersAt _ _).run (b := true) binders
      have active : BodyExpr.Frame target.st m Δ target :=
        ⟨⟨suffix.frame.scope.receiver,suffix.frame.scope.visible⟩,rfl,suffix.frame.unit,
          suffix.frame.owner,suffix.frame.recording,
          mode.staticOnly.trans (by cases enter; exact frame.ordinary)⟩
      exact scopedBlock (c := {cx with met := none})
        (Prod.ext suffix.sameState (Prod.ext prefixRun.unit suffix.owner)) active
        (afterBinders post suffix.sameState suffix.owner) body scan
        (block j Δ target suffix prefixRun scan))
  have bypass : cx.wantAtRec cx.unit s = none ∨
      ∃ dst, cx.wantAtRec cx.unit s = some dst ∧ (cx.met != some (cx.unit,s.lo,s.hi)) = false :=
    skipMeeting skip
  change ∃ t, tr _ .empty Γ cx _ = .ok ⟨_,t⟩
  cases all <;> rcases bypass with eq | ⟨_,eq,off⟩ <;>
    simp only [tr, *, Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind] <;> exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
