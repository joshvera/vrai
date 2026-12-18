import Pipeline.Surface.Tr.Whole.Records.BodyStmtSignatures

/-! F0019, #440. Locate the signature test inside each successful
action probe, between receiver setup and the final resolution write. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Calls
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory
open BodyHistory.Pass

/-- The checker probes exactly these three call shapes. -/
inductive CallSite : _root_.Surface.Expr → Span → Option _root_.Surface.Expr → List Arg → Prop where
  | method {x m args s} : CallSite (.mk (.method x m args) s) m.span (some x) args
  | direct {p f args s} : CallSite (.mk (.call (.mk (.path p) f) args) s) p.span none args
  | generic {p f ts y args s} :
      CallSite (.mk (.call (.mk (.genericPath p ts (some y)) f) args) s) p.span none args

private theorem linked {α} {f : Check.M α} {s t value}
    (safe : Pass.Safe f) (run : f.run s = .ok (value,t)) : Link s t :=
  .ofEffect (safe.run run)

variable {e : _root_.Surface.Expr}

/-- Follow the checker through receiver and generic setup to the
signature test, argument check and final write. -/
theorem probeInputs {b z : St} {call : Check.ActionCall} {d : Nat}
    (run : (Check.actionCallAt d e).run b = .ok (some call,z)) :
    ∃ sp recv args, ∃ a m : St, CallSite e sp recv args ∧ Link b a ∧ Link a z ∧
      a.callables.get? call.key = some (.action call.params call.state) ∧
      (Check.noteRes sp (.fn call.key)).run m = .ok ((),z) ∧
      (∀ x, recv = some x → ∃ v u, (Check.exprAt (d-1) x none).run b = .ok (v,u) ∧
        call.params.head? = some v.ty) ∧
      ∃ name vs, (Check.callArgsAt (d-1) args (if recv.isSome then call.params.tail else call.params)
        name e.sp).run a = .ok (vs,m) := by
  cases d with
  | zero => rw [Check.actionCallAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.actionCallAt.eq_def] at run
    dsimp only at run
    split at run
    case' h_4 => cases run
    all_goals
      rename_i shape
      obtain ⟨k,s⟩ := e
      cases shape
    case' h_2 =>
      obtain ⟨key,_,lookup,run⟩ := bindRun run
      have pre := linked (Safe.qualify _) lookup
    case' h_3 =>
      obtain ⟨key,_,lookup,run⟩ := bindRun run
      obtain ⟨_,_,read,run⟩ := bindRun run
      cases read
      split at run <;> try solve | cases run
      obtain ⟨_,_,inst,run⟩ := bindRun run
      split at run <;> try solve | cases run
      obtain ⟨_,_,ensure,run⟩ := bindRun run
      obtain ⟨f,_,row,run⟩ := bindRun run
      have pre := (linked (Safe.qualify _) lookup).trans
        ((linked ((step d).instGenericAt _ _ _) inst).trans
          ((linked ((step d).ensureMonoAt _) ensure).trans (linked (Safe.defOf _) row)))
    case' h_1 =>
      obtain ⟨v,_,recv,run⟩ := bindRun run
      obtain ⟨dn,_,defn,run⟩ := bindRun run
      have pre := (linked ((step d).exprAt _ _) recv).trans (linked ((step d).defKey?At _) defn)
      split at run <;> try solve | cases run
      split at run
      case' h_1 =>
        obtain ⟨_,_,ensure,run⟩ := bindRun run
        replace pre := pre.trans (linked ((step d).ensureMonoAt _) ensure)
      all_goals
        obtain ⟨key,_,lookup,run⟩ := bindRun run
        replace pre := pre.trans (linked (Safe.methodKey _ _ _) lookup)
    all_goals
      obtain ⟨a,_,read,run⟩ := bindRun run
      cases read
      split at run <;> try solve | cases run
      rename_i item
      try
        split at run
        · obtain ⟨_,_,bad,_⟩ := bindRun run
          cases bad
      obtain ⟨_,m,args,run⟩ := bindRun run
      obtain ⟨_,_,note,ret⟩ := bindRun run
      cases ret
      have post := (linked ((step d).callArgsAt _ _ _ _) args).trans (linked (Safe.noteRes _ _) note)
      first
        | refine ⟨_,_,_,_,_,.method,pre,post,item,note,?_,_,_,args⟩
          rintro _ h
          cases h
          exact ⟨_,_,recv,by simp_all only [bne_iff_ne]; exact Classical.byContradiction (by assumption)⟩
        | exact ⟨_,_,_,_,_,.direct,pre,post,item,note,by simp,_,_,args⟩
        | exact ⟨_,_,_,_,_,.generic,pre,post,item,note,by simp,_,_,args⟩

theorem probeWrite {b z : St} {call : Check.ActionCall} {d : Nat}
    (run : (Check.actionCallAt d e).run b = .ok (some call,z)) :
    ∃ sp recv args, ∃ a m : St, CallSite e sp recv args ∧ Link b a ∧ Link a z ∧
      a.callables.get? call.key = some (.action call.params call.state) ∧
      (Check.noteRes sp (.fn call.key)).run m = .ok ((),z) := by
  obtain ⟨sp,r,args,a,m,site,pre,post,item,note,_⟩ := probeInputs run
  exact ⟨sp,r,args,a,m,site,pre,post,item,note⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Calls
