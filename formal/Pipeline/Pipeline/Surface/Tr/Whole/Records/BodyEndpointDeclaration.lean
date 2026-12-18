import Pipeline.Surface.Tr.Whole.Records.BodyEndpointVacant

/-! F0019, #440. A bound already stored at the declaration cut keeps
the writer's unit and ordinary resolution table. A later specialization
can read the key without contributing any of its own name slots. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyLimits (ScanCx)

variable {g : Graph} {m key : String} {st b z : St} {w : History g m st}
  {c : ScanCx} {x : Expr} {u : Nat} {adj : Bool}

/-- Specialization slots are absent even at intermediate cuts. Use
the history backwards, including for names whose resolution is absent
at the declaration boundary. -/
theorem declarationNames (p : Phases w) (later : Pass.ResFrame z p.declared)
    (owner : String) (site : Pass.NameSite) : z.monoRes.get? (owner,site) = none := by
  have empty := (Slots.declarationSlots p owner site.1 ⟨site.2.1,site.2.2⟩).vacant.owner site
  cases found : z.monoRes.get? (owner,site) with
  | none => rfl
  | some r =>
    have kept := (later (some owner) site (.inr empty)).2 r found
    exact nomatch empty.symm.trans kept

/-- Retain the writer's exact entry and exit before any job runs.
The stored expression can be a folded predecessor of the original. -/
theorem declarationWriter (p : Phases w)
    (hit : p.declared.boundExprs.get? key = some (x,u,adj)) :
    ∃ d original dec b v z name,
      (Check.exprAt d original (some .int)).run (boundStart b) = .ok (v,z) ∧
      Check.boundPayload original u dec = (x,u,adj) ∧ b.cur = u ∧
      z.boundExprs.get? key = none ∧ (z.inMono || z.synthetic) = false ∧
      st.boundExprs.get? key = some (x,u,adj) ∧ st.boundNames.get? key = some (z.boundInfo name) ∧
      Pass.ResFrame z p.declared ∧
      ∀ owner site, b.monoRes.get? (owner,site) = none ∧ z.monoRes.get? (owner,site) = none := by
  have setup := p.setup
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at setup
  have valid := (Index.Safe.declarations setup).1
  obtain ⟨d,e,dec,b,v,z,post,name,out,initial,_,saved,_,later,_,_,flags,_,expr,rfl,home,_,payload,_,
    fresh,_,info⟩ := firstExit (valid.entries _ _ hit)
  have active : b.record = true :=
    congrArg Prod.fst (flags.symm.trans (Pass.setupRun setup).2.1)
  have progress := ((Pass.step d).exprAt _ _).progress (b := true) expr
  have wrote : Slots.Write e z := ⟨d,_,boundStart b,v,active,.inl expr⟩
  have off : (z.inMono || z.synthetic) = false := by
    have occupied := wrote.occupied (progress.record.trans active)
    split at occupied
    · rename_i on
      cases who : z.within with
      | none =>
        have same := Prod.mk.inj (PathVisit.exprOwner expr)
        have present := initial.owned (same.2.symm.trans on)
        have missing : b.within = none := same.1.symm.trans who
        rw [missing] at present
        contradiction
      | some owner =>
        have kept := saved (some owner) (z.cur,e.sp.lo,e.sp.hi) (occupied owner who)
        exact (kept (Slots.declarationSlots p owner z.cur e.sp).stored.1).elim
    · exact Bool.eq_false_iff.mpr (by assumption)
  obtain ⟨final,context⟩ := (Pass.intervals p).total.bounds _ _ hit
  exact ⟨d,e,dec,b,v,z,name,expr,payload,home,fresh,off,final,context.trans info,later,
    fun owner site => ⟨declarationNames p (progress.resolutions.trans later) owner site,
      declarationNames p later owner site⟩⟩

/-- A bound from the declaration pass cannot inherit a specialization
from its eventual caller. The unit is the one in the stored payload. -/
theorem declarationRead {hist : History g m c.st} (p : Phases hist)
    (hit : p.declared.boundExprs.get? key = some (x,u,adj)) (pos : Span) :
    c.st.boundOwner key = "" ∧
      BodyLimits.resolved (endpoint c key u) pos = c.st.resAt.get? (u,pos.lo,pos.hi) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,off,_,saved,_⟩ := declarationWriter p hit
  have empty : c.st.boundOwner key = "" := by
    rw [Check.St.boundOwner,saved]
    simp [Check.St.boundInfo,off]
  refine ⟨empty,?_⟩
  change (c.st.monoRes.get? (c.st.boundOwner key,u,pos.lo,pos.hi)).orElse _ = _
  rw [empty,(Slots.emptyKey hist u pos).2.owner (u,pos.lo,pos.hi)]
  rfl

open BodyHistory.Slots BodyLimits.Occurrence StatementSlot Conditions
open ConstantRows

variable {row : Check.ConstDef} {p : Phases w} {rs : BodyLimits.RequestRoots st}
  {te : TypeExpr} {s loc outer : Span} {tail : Expr}
  {pat : Pattern} {before after : List Stmt}

/-- An annotation inside a scheduled constant value can be the first
writer of a bound reused in a later function. Carry a vacant occurrence
through the assignment's exact checker interval. -/
theorem assignmentAnnotation
    (visit : ConstantRows.Visit st p.declared key row
      (.mk (.block (.mk (before ++ .let_ pat (some te) x loc :: after) tail s)) outer))
    (selected : BodyLimits.roots st = .ok rs)
    (assigned : row.value = some
      (.mk (.block (.mk (before ++ .let_ pat (some te) x loc :: after) tail s)) outer)) :
    ∃ d b z t, (Check.tyAt d te).run b = .ok (t,z) ∧
      Index.State (Index.extent b) b ∧ b.cur = row.valueUnit ∧
      b.record = true ∧ (b.inMono || b.synthetic) = false ∧
      Pass.BoundFrame z p.declared ∧ Pass.During z st ∧
      ∀ {pos}, VacantType te pos b z → st.resAt.get? (row.valueUnit,pos.lo,pos.hi) = none := by
  have setup := (Pass.setupRun p.setup).2.1
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at setup
  have suffix := visit.suffixChecks.progress valueSafe
  obtain ⟨_,run⟩ := ValueRun.full visit.run
  obtain ⟨d,_,out,full,body,later⟩ := checkedBody run
  have block := body
  rw [Check.exprBodyAt.eq_def] at block
  simp only [Expr.k] at block
  cases d with
  | zero => rw [Check.blockAt] at block; contradiction
  | succ d =>
    rw [BodyStmt.blockRun] at block
    obtain ⟨_,_,enter,inner,leave⟩ := scopeRun block
    obtain ⟨_,_,seq,last⟩ := bindRun inner
    cases last
    have plain : visit.after.structLets = false :=
      suffix.structLets.symm.trans (congrArg (fun f => f.2.2) setup)
    have pre := Pass.Safe.enter.progress (b := true) enter
    have trace := BodyStmt.valueSuffixes
      (pre.structLets.trans (run.progressOwner.1.structLets.symm.trans plain)) seq
    obtain ⟨_,_,prior,head,_,more⟩ := StatementSlot.splitAt trace
    have entry := (Index.Safe.enter (Index.Extent.refl _) visit.indices.1 enter).2.1
    have valid := (prior.indices (r := .int) entry (Index.Nominal.scalar trivial)).1
    have prefixFacts := prefixOwner prior
    have unit := prefixFacts.1.cur.trans pre.cur
    have active := prefixFacts.1.record.trans (pre.record.trans
      (run.progressOwner.1.record.symm.trans visit.active))
    have mode := visit.prefixMode (BodyLimits.roots_spanInjective selected) ""
    have ordinary : (visit.before.inMono || visit.before.synthetic) = false := by
      rw [mode.instance_,mode.synthetic]; rfl
    have flags := (Prod.mk.inj prefixFacts.2).2
    have off : _ = false := flags.trans (by cases enter; exact ordinary)
    cases head with
    | value read rhs pattern _ _ =>
      rw [Option.mapM_some,← bind_pure_comp] at read
      obtain ⟨_,_,ty,ret⟩ := bindRun read
      cases ret
      have post := (((Pass.step d).exprAt _ _).progress (b := true) rhs).trans
        (((Pass.step d).letPatternAt _ _ _).progress pattern)
      have exit := (Pass.Safe.leave.progress (b := true) leave).during.trans later
      have rest := post.during.trans ((StatementSlot.during more).trans exit)
      refine ⟨_,_,_,_,ty,valid,unit,active,off,rest.bounds.trans suffix.bounds,rest.trans visit.later,?_⟩
      intro pos site
      have first : VacantHead (.let_ pat (some te) x loc) pos _ _ :=
        site.annotation fun {_} clear h =>
          ((Slots.step d).letPatternAt _ _ _ ((Slots.step d).exprAt _ _ clear h rhs).1 pattern).1
      have inside := (first.suffix more).prefix prior
      apply constantAbsent visit selected assigned
      have part : VacantPart (.block (.mk (before ++ .let_ pat (some te) x loc :: after) tail s))
          pos (entering visit.before row) out := by
        constructor
        · rintro (_|n)
          · intro _ _ h; contradiction
          simp only [Part.node,blockSites]
          exact inside.cost n
        intro k n eq room h
        cases n with
        | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
        | succ n =>
          simp only [Part.node,blockSites] at room
          exact (Safe.leave (inside.keep (n := n) eq room (Safe.enter h enter).1) leave).1
      have site := (PartSlice.block (s := outer) visit.indices.1).names part
      exact ⟨site.cost,fun eq room h => finishName full body (site.keep eq room h)⟩

variable {lo hi : Expr} {inc : Bool} {site : Span}

/-- Use the ordinary declaration context for both sides. Neither
a caller in a different unit nor a later specialization supplies names. -/
theorem assignmentBounds (hist : History g m c.st)
    {selectedRoots : BodyLimits.RequestRoots c.st}
    (selected : BodyLimits.roots c.st = .ok selectedRoots)
    (found : c.st.consts.get? key = some row)
    (assigned : row.value = some (.mk (.block (.mk (before ++
      .let_ pat (some (.mk (.range lo hi inc) site)) x loc :: after) tail s)) outer)) :
    ∃ d b mid z l r a t,
      (Check.tyAt (d+2) (.mk (.range lo hi inc) site)).run b = .ok (.range l r,z) ∧
      (Check.boundConstAt (d+1) lo false).run b = .ok (l,mid) ∧
      (Check.boundConstAt (d+1) hi (!inc)).run mid = .ok (r,z) ∧
      c.st.boundOwner l = "" ∧ c.st.boundOwner r = "" ∧
      ClearEndpoint {c with key := "", unit := row.valueUnit} l false lo d (boundStart b) a ∧
      ClearEndpoint {c with key := "", unit := row.valueUnit} r (!inc) hi d (boundStart mid) t := by
  obtain ⟨phase⟩ := phases hist
  obtain ⟨visit⟩ := ConstantRows.committed phase found assigned
  obtain ⟨depth,b,z,_,run,_,home,active,off,frame,later,keep⟩ := assignmentAnnotation visit selected assigned
  match depth with
  | 0 => rw [Check.tyAt] at run; contradiction
  | 1 =>
    rw [Check.tyAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,_,left,_⟩ := bindRun run
    rw [Check.boundConstAt] at left
    contradiction
  | d+2 =>
    let context : ScanCx := {c with key := "", unit := row.valueUnit}
    have read {pos} (vacant : VacantType (.mk (.range lo hi inc) site) pos b z) {target : ScanCx}
        (state : target.st = c.st) (unit : target.unit = row.valueUnit)
        (owner : target.key = "" ∨ target.key = "") : BodyLimits.resolved target pos = none := by
      rw [BodyLimits.resolved,Cx.resAtRec,state,unit,or_self_iff.mp owner,
        (Slots.emptyKey hist row.valueUnit pos).2.owner (row.valueUnit,pos.lo,pos.hi)]
      exact keep vacant
    obtain ⟨_,_,_,_,_,checked,left,right,ends⟩ := checkedBounds (c := context)
      run active (fun on => nomatch off.symm.trans on) home later read
    obtain ⟨⟨_,_,first⟩,_,_,_,last,_⟩ := intervalPresent checked
    exact ⟨_,_,_,_,_,_,_,_,checked,left,right,
      (declarationRead (c := c) phase (frame _ _ first).1 site).1,
      (declarationRead (c := c) phase (frame _ _ last).1 site).1,ends⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
