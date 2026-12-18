import Pipeline.Surface.Tr.Whole.Records.BodyStmtMatch
import Pipeline.Surface.Tr.Whole.Records.BodyQuantBinderPath
import Pipeline.Surface.Tr.Whole.Records.BodyQuantParent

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

theorem Support.deeper (support : Support c) : Support c.deeper :=
  ⟨support.selected,support.scan,support.active,support.recs⟩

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
    BinderChildren rs d start bs budget Γ c .empty ∧
    ∀ j Δ target, LocalBinders rs d start bs budget Δ c m result [] j .empty Δ target →
      QuantPrefix .empty Γ c bs budget j Δ target [] →
      Scanned depth (scanCx {c with met := none}) (j-1) (.block false block) →
      ∃ t, trBlockAt j .empty Δ target .bool xs tail = .ok t

theorem rhsBoolean (all : Bool) (support : Support c) (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.quant (if all then .all else .exists_) bs
      (.mk xs tail pos)) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (indices : RhsIndices b w)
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
  obtain ⟨start,_,enter,inside,_⟩ := BodyHistory.scopeRun checked
  obtain ⟨⟨ts,parts⟩,m,binders,more⟩ := BodyHistory.bindRun inside
  obtain ⟨a,u,body,_⟩ := BodyHistory.bindRun more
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
  obtain ⟨t,term⟩ := BodyQuant.quantify (ss := xs) (tail := tail) all binders initial children
    (by
      intro j Δ target suffix prefixRun
      apply block j Δ target suffix prefixRun
      obtain ⟨prior,eq,_,cost⟩ := suffix.prefixRun
      have scan := visit.body
      rw [eq,List.append_nil,show k+2-1-prior.length-2 = j-1 by omega] at scan
      exact scan)
  have bypass : cx.wantAtRec cx.unit s = none ∨
      ∃ dst, cx.wantAtRec cx.unit s = some dst ∧ (cx.met != some (cx.unit,s.lo,s.hi)) = false :=
    skipMeeting skip
  change ∃ t, tr _ .empty Γ cx _ = .ok ⟨_,t⟩
  cases all <;> rcases bypass with eq | ⟨_,eq,off⟩ <;>
    simp only [tr, *, Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind] <;> exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
