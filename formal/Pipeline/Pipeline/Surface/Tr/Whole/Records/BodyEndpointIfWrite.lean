import Pipeline.Surface.Tr.Whole.Records.BodyEndpointBlockWrite

/-! F0019, #440. A flattened conditional visits each input once,
possibly starting with a later branch. After those visits the checker
writes the joined type at nested conditionals, excluding the root. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory Conditions
open _root_.Surface.Check (St V)
open BodyHistory.Index (extent)
open BodyExpr.Lexical (Keeps)

variable {b a m z : St} {u d : Nat} {s t : Span} {x : Expr}
  {w : Option Check.Ty} {v : V} {q : _root_.Surface.Block}

variable {sites : Array Span} {ps : List Part}

private theorem probesUnchanged (pre : Probes b a) : a = b := by
  induction pre with
  | nil => rfl
  | more _ run ih => exact (BodyExpr.contextState run).trans ih

/-- Split by the change at the watched address in inference order.
Source membership alone would not identify the writing visit. -/
theorem Written.visits (hit : Written u t b z) (order : Visits b ps z) :
    ∃ ls p rs a m d w v, ps = ls ++ p :: rs ∧ Visits b ls a ∧
      (Part.run d w p).run a = .ok (v,m) ∧ Index.Good (extent a) w ∧
      Written u t a m ∧ Visits m rs z := by
  induction order with
  | nil => exact (hit.changed rfl).elim
  | @cons b p w d v a ps z run good rest ih =>
    rcases hit.cut a with early | late
    · exact ⟨[],p,ps,b,a,d,w,v,rfl,.nil,run,good,early,rest⟩
    obtain ⟨ls,q,rs,_,_,_,_,_,rfl,pre,check,dest,write,post⟩ := ih late
    exact ⟨p::ls,q,rs,_,_,_,_,_,rfl,.cons run good pre,check,dest,write,post⟩

private def ClosingSlot (b : St) (u : Nat) (t : Span) (sites : Array Span) (a : St) :=
  a.cur = b.cur ∧ (a.inMono || a.synthetic) = (b.inMono || b.synthetic) ∧
    (a.tyAt.get? (u,t.lo,t.hi) = none ∨
      (b.cur = u ∧ (b.inMono || b.synthetic) = false ∧ t ∈ sites.toList))

private theorem ClosingSlot.insert {sp ty} (prior : ClosingSlot b u t sites a)
    (mem : sp ∈ sites.toList) (plain : ¬ (a.inMono || a.synthetic) = true)
    (unit : z.cur = a.cur) (mode : (z.inMono || z.synthetic) = (a.inMono || a.synthetic))
    (write : z.tyAt = a.tyAt.insert (a.cur,sp.lo,sp.hi) ty) :
    ClosingSlot b u t sites z := by
  obtain ⟨cur,owner,empty | found⟩ := prior
  · refine ⟨unit.trans cur,mode.trans owner,?_⟩
    by_cases vacant : z.tyAt.get? (u,t.lo,t.hi) = none
    · exact .inl vacant
    obtain ⟨same,rfl⟩ := (show Written u t a z from ⟨empty,vacant⟩).insertion write
    exact .inr ⟨cur.symm.trans same,owner.symm.trans (Bool.eq_false_iff.mpr plain),mem⟩
  exact ⟨unit.trans cur,mode.trans owner,.inr found⟩

set_option maxHeartbeats 900000 in
theorem Written.closing (hit : Written u t b z) (finish : Closing sites b z) :
    b.cur = u ∧ b.record = true ∧ (b.inMono || b.synthetic) = false ∧ t ∈ sites.toList := by
  obtain ⟨first,vs,last,out,run⟩ := finish
  unfold close at run
  cases first <;> dsimp only at run
  all_goals
    obtain ⟨ty,a,join,post⟩ := bindRun run
    have unchanged : a = b := by
      refine BodyExpr.Lexical.loop (p := fun s => s = b) ?_ rfl join
      intro x acc st same val endState step
      split at step <;> cases step <;> exact same
    subst a
    obtain ⟨_,_,start,done⟩ := bindRun post
    cases start
    split at done
    · rename_i on
      obtain ⟨_,_,writes,last⟩ := bindRun done
      cases last
      rw [← Array.forIn_toList] at writes
      have kept : ClosingSlot b u t sites z := by
        refine BodyExpr.Registry.members (P := ClosingSlot b u t sites) ?_
          ⟨rfl,rfl,.inl hit.1⟩ writes
        intro sp mem acc st prior val endState step
        obtain ⟨_,_,read,rest⟩ := bindRun step
        cases read
        repeat' first
          | split at rest
          | simp only [StateT.run_bind,StateT.run_set,StateT.run_pure,pure_bind] at rest
          | cases rest
        all_goals first
          | exact prior
          | exact ClosingSlot.insert (ty := ty) prior mem (by assumption) rfl rfl rfl
      obtain ⟨unit,plain,mem⟩ := kept.2.2.resolve_left hit.2
      exact ⟨unit,on,plain,mem⟩
    · cases done; exact (hit.changed rfl).elim

private theorem inputOfVisit {root last : Expr} {rows : List Conditions.Row} {order : List Part}
    (hit : Written u t b a) (valid : Valid b)
    (chain : Chain root rows (root.sp :: sites.toList) last)
    (perm : (parts rows ++ [Part.expr last]).Perm order)
    (visits : Visits b order a) (closing : Closing sites a z) : InputWrite u t b z root := by
  obtain ⟨ls,p,rs,start,stop,_,_,_,rfl,pre,run,good,write,post⟩ := hit.visits visits
  have frame : PartFrame false b z root start stop p := chain.isolateAt (names := false) perm pre post closing
  obtain ⟨_,_,_,_,closeRun⟩ := closing
  have part : Window b z (.expr root) start stop p := by
    refine ⟨pre.progress,post.progress.during.trans (closePass.progress (b := true) closeRun).during,
      fun off => pre.inactive off,pre.indices valid,?_⟩
    intro y cost
    obtain ⟨whole,protect⟩ := frame (pos := y.sp) cost
    refine ⟨whole,?_,fun n room => (protect n room).2⟩
    intro e eq
    cases eq
    exact fun n room => (protect n room).1 rfl
  cases p with
  | expr => exact write.input part good run
  | block => exact write.scoped part good run

/-- A first write is either within one scheduled input (including the
type of a let) or a final stamp of a nested conditional. An empty
terminal block can be peeled without stamping its wrapper. -/
theorem Written.conditional {alt : Option Expr} (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk (.if_ x q alt) s) w).run b = .ok (v,z)) :
    let root := Expr.mk (.if_ x q alt) s
    InputWrite u t b z root ∨
      (b.cur = u ∧ b.record = true ∧ (b.inMono || b.synthetic) = false ∧
        ∃ rows sites last, Chain root rows (s :: sites) last ∧ t ∈ sites) := by
  obtain _ | e := alt
  · exact (NonValue.if_.bodyImpossible body).elim
  rw [Check.exprBodyAt.eq_def] at body
  simp only [Expr.k] at body
  cases d with
  | zero => rw [Check.ifExprAt] at body; contradiction
  | succ d =>
    obtain ⟨_,_,_,chain,run⟩ := Conditions.checked body
    obtain ⟨_,a,_,pre,perm,visits,closing⟩ := arrange (.nil valid) good run
    cases probesUnchanged pre
    rcases hit.cut a with early | late
    · exact .inl (inputOfVisit early valid chain perm visits closing)
    obtain ⟨unit,on,plain,mem⟩ := late.closing closing
    have owner : PathVisit.owner a = PathVisit.owner b := PathVisit.inactiveOwner visits.inactive
    exact .inr ⟨visits.progress.cur.symm.trans unit,visits.progress.record.symm.trans on,
      (Prod.mk.inj owner).2.symm.trans plain,_,_,_,chain,mem⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
