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

/-- The state at the signature test comes from this call's actual
setup. In particular a generic instantiation can add recordings
before the first argument, and a method first checks its receiver. -/
inductive Setup (d : Nat) (b : St) : _root_.Surface.Expr → String → St → Prop where
  | direct {p f args s key a} (lookup : (Check.qualify p).run b = .ok (key,a)) :
      Setup d b (.mk (.call (.mk (.path p) f) args) s) key a
  | generic {p ts mem f args s base u id v t row a}
      (lookup : (Check.qualify p).run b = .ok (base,u))
      (inst : (Check.instGenericAt d base ts f).run u = .ok (.def_ id,v))
      (ensure : (Check.ensureMonoAt d id).run v = .ok ((),t))
      (read : (Check.defOf id).run t = .ok (row,a)) :
      Setup d b (.mk (.call (.mk (.genericPath p ts (some mem)) f) args) s)
        s!"{row.name}::{mem.text}" a
  | method {x m args s v u dn t r key a}
      (recv : (Check.exprAt d x none).run b = .ok (v,u))
      (defn : (Check.defKey?At d v.ty).run u = .ok (some dn,t))
      (ensure : (match v.ty with
        | .def_ id => Check.ensureMonoAt d id
        | _ => pure ()).run t = .ok ((),r))
      (lookup : (Check.methodKey dn m.text v).run r = .ok (key,a)) :
      Setup d b (.mk (.method x m args) s) key a

/-- Follow the checker through receiver and generic setup to the
signature test, argument check and final write. -/
theorem probeTrace {b z : St} {call : Check.ActionCall} {d : Nat}
    (run : (Check.actionCallAt d e).run b = .ok (some call,z)) :
    ∃ sp recv args, ∃ a m : St, CallSite e sp recv args ∧ Setup (d-1) b e call.key a ∧
      Link b a ∧ Link a z ∧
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
        | exact ⟨_,_,_,_,_,.direct,.direct lookup,pre,post,item,note,by simp,_,_,args⟩
        | exact ⟨_,_,_,_,_,.generic,.generic lookup inst ensure row,pre,post,item,note,by simp,_,_,args⟩
        | refine ⟨_,_,_,_,_,.method,?_,pre,post,item,note,?_,_,_,args⟩
          · refine .method recv defn ?_ lookup
            first
            | have ty : ∃ k, v.ty = .def_ k ∧
                (Check.ensureMonoAt d k).run _ = .ok ((),_) := ⟨_,by assumption,ensure⟩
              obtain ⟨k,eq,ok⟩ := ty
              rw [eq]
              exact ok
            | have no : ∀ id, v.ty = .def_ id → False := by assumption
              split
              · exact (no _ (by assumption)).elim
              · rfl
          rintro _ h
          cases h
          exact ⟨_,_,recv,by simp_all only [bne_iff_ne]; exact Classical.byContradiction (by assumption)⟩


theorem probeInputs {b z : St} {call : Check.ActionCall} {d : Nat}
    (run : (Check.actionCallAt d e).run b = .ok (some call,z)) :
    ∃ sp recv args, ∃ a m : St, CallSite e sp recv args ∧ Link b a ∧ Link a z ∧
      a.callables.get? call.key = some (.action call.params call.state) ∧
      (Check.noteRes sp (.fn call.key)).run m = .ok ((),z) ∧
      (∀ x, recv = some x → ∃ v u, (Check.exprAt (d-1) x none).run b = .ok (v,u) ∧
        call.params.head? = some v.ty) ∧
      ∃ name vs, (Check.callArgsAt (d-1) args (if recv.isSome then call.params.tail else call.params)
        name e.sp).run a = .ok (vs,m) := by
  obtain ⟨sp,r,args,a,m,site,_,more⟩ := probeTrace run
  exact ⟨sp,r,args,a,m,site,more⟩

theorem probeWrite {b z : St} {call : Check.ActionCall} {d : Nat}
    (run : (Check.actionCallAt d e).run b = .ok (some call,z)) :
    ∃ sp recv args, ∃ a m : St, CallSite e sp recv args ∧ Link b a ∧ Link a z ∧
      a.callables.get? call.key = some (.action call.params call.state) ∧
      (Check.noteRes sp (.fn call.key)).run m = .ok ((),z) := by
  obtain ⟨sp,r,args,a,m,site,pre,post,item,note,_⟩ := probeInputs run
  exact ⟨sp,r,args,a,m,site,pre,post,item,note⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Calls
