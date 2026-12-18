import Pipeline.Surface.Tr.Whole.Records.BodyRecordNegative
import Pipeline.Surface.Tr.Whole.Records.BodyGenericCall

/-! F0019, #440. Compare value-call resolutions after negative action
probes with the action signature selected by the target. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St M V Res)
open BodyHistory BodyHistory.Pass
open BodyLimits (ScanCx resolved)
open BodyLayout BodyLayout.StatementSlot BodyLayout.PathVisit

namespace ValueDispatch

variable {st : St} {key : String} {sp : Span}

/-- Track the actual note, with the lookup that justified it transported
to the selected table. The caller may extend the table after the note. -/
def Writes (st : St) (key : String) (sp : Span) (f : M V) : Prop :=
  ∀ {b v z}, f.run b = .ok (v,z) → During z st →
    ∃ a r, Progress true b a ∧ r ≠ .fn key ∧ (Check.noteRes sp r).run a = .ok ((),z)

private theorem before {α} {f : M α} {k : α → M V} (safe : Pass.Safe f)
    (rest : ∀ x, Writes st key sp (k x)) : Writes st key sp (f >>= k) := by
  intro b v z run later
  obtain ⟨x,_,left,right⟩ := bindRun run
  obtain ⟨_,_,pre,hit⟩ := rest x right later
  exact ⟨_,_,(safe.progress left).trans pre,hit⟩

private theorem found {r : Res} {v : V} (hit : r ≠ .fn key) :
    Writes st key sp (Check.noteRes sp r >>= fun _ => pure v) := by
  intro b v z run _
  obtain ⟨_,_,note,done⟩ := bindRun run
  cases done
  exact ⟨_,_,.refl _,hit,note⟩

private theorem reading {k : St → M V}
    (rest : ∀ x, CallFrame x st → Writes st key sp (k x))
    (safe : ∀ x, Pass.Safe (k x)) :
    Writes st key sp (get >>= k) := by
  intro b v z run later
  obtain ⟨x,_,read,body⟩ := bindRun run
  cases read
  exact rest _ (((safe _).progress (b := true) body).during.calls.trans later.calls) body later

private theorem distinct {a : St} {ps t qs u k}
    (frame : CallFrame a st) (unique : st.callableOrder.Nodup)
    (action : st.callables.get? key = some (.action ps t))
    (pureCall : a.callables.get? k = some (.fn qs u)) :
    Res.fn k ≠ .fn key := by
  intro eq
  cases eq
  have preserved := frame.read unique pureCall
  rw [action] at preserved
  cases preserved

end ValueDispatch

open ValueDispatch
variable {st : St} {key : String} {s : Span} {d : Nat}
  {p : _root_.Surface.Path} {ts : List _root_.Surface.TypeExpr} {mem : Ident} {args : List _root_.Surface.Arg}

set_option maxHeartbeats 500000 in
theorem ValueDispatch.generic {w loc ps t}
    (unique : st.callableOrder.Nodup)
    (action : st.callables.get? key = some (.action ps t)) :
    Writes st key p.span
      (Check.callExprAt (d+1) (.mk (.genericPath p ts (some mem)) loc) args w s) := by
  rw [Check.callExprAt.eq_def]
  dsimp only [_root_.Surface.Expr.k,_root_.Surface.Expr.sp]
  have _ih := Pass.step d
  repeat' first
    | solve | intro b v z h; contradiction
    | with_reducible apply found
      first | (intro eq; cases eq; done) | (apply distinct _ unique action <;> assumption)
    | with_reducible apply reading
      case safe => intro; checker_effect
      intro x frame
    | with_reducible apply before
      · checker_effect
      intro x
    | split
  done

variable {sc : ScanCx} {pos : Span} {e : SExpr}

private theorem excludeNote {b u z a : St} {w raw r}
    (run : ValueRun d b e w z) (body : (Check.exprBodyAt d e w).run b = .ok (raw,u))
    (unit : b.cur = sc.unit) (later : During z sc.st) (saved : Saved sc z e.sp)
    (clear : BodyStmt.Calls.Clear sc pos) (pre : Progress true b a) (ne : r ≠ Res.fn key)
    (note : (Check.noteRes pos r).run a = .ok ((),u)) :
    sc.resAtRec sc.unit pos ≠ some (.fn key) := by
  obtain ⟨active,stable,free⟩ := saved
  obtain ⟨post,mode⟩ := run.afterBody body
  have ownerEq := Prod.mk.inj (mode.trans (resOwner note))
  have on := ((Pass.Safe.noteRes _ _).progress (b := true) note).record.symm.trans
    (post.record.symm.trans active)
  have recorded : resolved sc pos = some r := by
    refine PathVisit.selected (a := a) ?_
      (atRecordedSite free note on post.during.resolutions ownerEq.2 (pre.cur.trans unit)) clear
    rw [← pre.cur.trans unit]
    split
    · rename_i special
      have within := ownerEq.1.symm.trans (stable.1 (ownerEq.2.trans special)).1
      exact (ResFrame.specialized note on special within).later (post.during.trans later).resolutions
    · exact (ResFrame.ordinary note on (Bool.eq_false_iff.mpr (by assumption))).later
        (post.during.trans later).resolutions
  exact fun hit => ne (Option.some.inj (recorded.symm.trans hit))

/-- Use the post-probe value recording to select a resolution at the
member or path span. The expression's own span may be different. -/
theorem ValueDispatch.exclude
    (input : ProbedValue sc e) (clear : BodyStmt.Calls.Clear sc pos)
    (writes : ∀ i w, Writes sc.st key pos (Check.exprBodyAt (i+1) e w)) :
    sc.resAtRec sc.unit pos ≠ some (.fn key) := by
  obtain ⟨d,b,w,z,run,unit,later,saved⟩ := input.root
  obtain ⟨_,_,body,post⟩ := run.body
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    obtain ⟨a,r,pre,ne,note⟩ := writes d w body (post.trans later)
    exact excludeNote run body unit later saved clear pre ne note

theorem genericAgreement {rs : BodyLimits.RequestRoots sc.st} {loc ps t}
    (selected : BodyLimits.roots sc.st = .ok rs)
    (input : ProbedValue sc (.mk (.call (.mk (.genericPath p ts (some mem)) loc) args) s))
    (clear : BodyStmt.Calls.Clear sc p.span)
    (action : sc.st.callables.get? key = some (.action ps t)) :
    sc.resAtRec sc.unit p.span ≠ some (.fn key) := by
  apply ValueDispatch.exclude input clear
  intro i w
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  cases i with
  | zero =>
    intro b v z run
    rw [Check.callExprAt] at run
    contradiction
  | succ i =>
    exact ValueDispatch.generic (Pass.unique (BodyLimits.roots_distinctDeclarations selected)).order action

open BodyLimits.Failure (visit inherited CallForm)
open BodyStmt.Calls (Clear)

/-- A disagreement requires either an ordinary path or a receiver.
In both cases the action scan has excluded intrinsic dispatch. -/
theorem LocalConflict.remaining {name : String} {g : Graph} {model : String}
    {rs : BodyLimits.RequestRoots st} (bad : LocalConflict rs name)
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    ∃ sc : ScanCx, sc.st = st ∧ ∃ n e pos args key ps t,
      ((∃ p loc s, e = .mk (.call (.mk (.path p) loc) args) s ∧ pos = p.span) ∨
       (∃ x f s, e = .mk (.method x f args) s ∧ pos = f.span)) ∧
      inherited sc e = false ∧ sc.resAtRec sc.unit pos = some (.fn key) ∧
      sc.st.callables.get? key = some (.action ps t) ∧ Clear sc pos ∧
      ProbedValue sc e ∧ visit 1000 sc (n+2) (.action e) = .ok () := by
  obtain ⟨sc,state,n,e,pos,recv,args,key,ps,t,site,hit,sig,clear,input,scan⟩ :=
    bad.dispatch hc selected passed
  subst st
  refine ⟨sc,rfl,n,e,pos,args,key,ps,t,?_,?_,hit,sig,clear,input,scan⟩
  · cases site with
    | method => exact .inr ⟨_,_,_,rfl,rfl⟩
    | direct => exact .inl ⟨_,_,_,rfl,rfl⟩
    | generic => exact False.elim (genericAgreement selected input clear sig hit)
  obtain ⟨loc,form⟩ : ∃ loc, CallForm e loc recv args := by
    cases site <;> exact ⟨_,by constructor⟩
  rcases form.dispatch (c := sc) (d := 999) (n := n+1) with ⟨clean,_⟩ | ⟨_,_,_,fail⟩
  · have read : resolved sc pos = some (.fn key) := hit
    exact Bool.eq_false_iff.mpr fun veto =>
      clean pos ⟨by cases site <;> rfl,.inr ⟨by rw [read]; rfl,veto⟩⟩
  rw [fail] at scan
  contradiction

namespace ValueDispatch
private theorem noted {r : Res} {v : St → V} (hit : r ≠ .fn key) :
    Writes st key pos (Check.noteRes pos r >>= fun _ => get >>= fun a => pure (v a)) := by
  intro b val z run _
  obtain ⟨_,_,note,last⟩ := bindRun run
  obtain ⟨_,_,read,done⟩ := bindRun last
  cases done
  cases read
  exact ⟨_,_,.refl _,hit,note⟩
end ValueDispatch

-- The ordinary and unrestricted call checks share the constructor and
-- function tail after every early return has been excluded.
local macro "direct_writes " uniq:ident act:ident : tactic => `(tactic|
  repeat' first
    | contradiction
    | solve | intro b v z h; contradiction
    | with_reducible apply found
      intro eq; cases eq
    | with_reducible apply noted
      apply ValueDispatch.distinct _ $uniq $act <;> assumption
    | with_reducible apply reading
      case safe => intro; checker_effect
      intro x frame
    | with_reducible apply before
      · checker_effect
      intro x
    | split)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 4096 in
theorem ValueDispatch.direct {w loc ps t}
    (unique : st.callableOrder.Nodup)
    (action : st.callables.get? key = some (.action ps t))
    (maps : Check.pathText p ≠ "maps")
    (enabled : Check.pathText p ≠ "enabled")
    (steps : Check.pathText p ≠ "steps_to")
    (someName : Check.pathText p ≠ "Some") (option : Check.pathText p ≠ "Option::Some")
    (rational : Check.pathText p ≠ "Rational::new")
    (fromInt : Check.pathText p ≠ "Rational::from_int") :
    Writes st key p.span (Check.callExprAt (d+1) (.mk (.path p) loc) args w s) := by
  rw [Check.callExprAt.eq_def]
  simp only [_root_.Surface.Expr.k,beq_eq_false_iff_ne.mpr rational,
    beq_eq_false_iff_ne.mpr fromInt,beq_eq_false_iff_ne.mpr someName,
    beq_eq_false_iff_ne.mpr option,Bool.false_or,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  have _ih := Pass.step d
  direct_writes unique action

theorem directAgreement {rs : BodyLimits.RequestRoots sc.st} {loc ps t}
    (selected : BodyLimits.roots sc.st = .ok rs)
    (input : ProbedValue sc (.mk (.call (.mk (.path p) loc) args) s))
    (clear : Clear sc p.span)
    (action : sc.st.callables.get? key = some (.action ps t))
    (veto : inherited sc (.mk (.call (.mk (.path p) loc) args) s) = false)
    (someName : Check.pathText p ≠ "Some") (option : Check.pathText p ≠ "Option::Some")
    (rational : Check.pathText p ≠ "Rational::new")
    (fromInt : Check.pathText p ≠ "Rational::from_int") :
    sc.resAtRec sc.unit p.span ≠ some (.fn key) := by
  change ["maps","enabled","steps_to"].contains (Check.pathText p) = false at veto
  have maps : Check.pathText p ≠ "maps" := by intro eq; rw [eq] at veto; contradiction
  have enabled : Check.pathText p ≠ "enabled" := by intro eq; rw [eq] at veto; contradiction
  have steps : Check.pathText p ≠ "steps_to" := by intro eq; rw [eq] at veto; contradiction
  apply ValueDispatch.exclude input clear
  intro i w
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  cases i with
  | zero =>
    intro b v z run
    rw [Check.callExprAt] at run
    contradiction
  | succ i =>
    exact ValueDispatch.direct (Pass.unique (BodyLimits.roots_distinctDeclarations selected)).order
      action maps enabled steps someName option rational fromInt

/-- Fallback method selection consults a second key. A successful
self-call reads that key as a function before checking the arguments. -/
theorem ValueDispatch.selfCall {r : V} {f : Ident} {k : String} {ps t}
    (unique : st.callableOrder.Nodup)
    (action : st.callables.get? key = some (.action ps t))
    {b v z} (run : (Check.selfCallAt d r f k args s).run b = .ok (some v,z))
    (later : During z st) :
    ∃ a, Progress true b a ∧ Res.fn k ≠ .fn key ∧
      (Check.noteRes f.span (.fn k)).run a = .ok ((),z) := by
  cases d with
  | zero => rw [Check.selfCallAt] at run; contradiction
  | succ d =>
    have frame := (((Pass.step (d+1)).selfCallAt _ _ _ _ _).progress
      (b := true) run).during.calls.trans later.calls
    rw [Check.selfCallAt.eq_def] at run
    obtain ⟨_,_,start,rest⟩ := bindRun run
    cases start
    split at rest
    case h_2 => cases rest
    rename_i params ret hit
    split at rest
    · cases rest
    obtain ⟨_,_,actuals,post⟩ := bindRun rest
    obtain ⟨_,_,ref,next⟩ := bindRun post
    obtain ⟨_,_,note,done⟩ := bindRun next
    cases done
    have first := ((Pass.step d).callArgsAt _ _ _ _).progress (b := true) actuals
    exact ⟨_,first.trans ((Pass.Safe.addRef _).progress ref),
      distinct frame unique action hit,note⟩

theorem ValueDispatch.viaSelf {r : V} {f : Ident} {k : String} {ps t} {next : Option V → M V}
    (unique : st.callableOrder.Nodup)
    (action : st.callables.get? key = some (.action ps t))
    (missing : ∀ {b z v}, (next none).run b ≠ .ok (v,z))
    (found : ∀ x, next (some x) = pure x) :
    Writes st key f.span (Check.selfCallAt d r f k args s >>= next) := by
  intro b v z run later
  obtain ⟨out,_,test,rest⟩ := bindRun run
  cases out with
  | none => exact (missing rest).elim
  | some x =>
    rw [found] at rest
    cases rest
    obtain ⟨_,pre,ne,note⟩ := ValueDispatch.selfCall unique action test later
    exact ⟨_,_,pre,ne,note⟩

variable {x : SExpr} {f : Ident}

private theorem afterLookup {b u z : St} {v : V} {g : M V}
    (run : g.run u = .ok (v,z)) (pre : Progress true b u) (later : During z st)
    (writes : Writes st key pos g) :
    ∃ a r, Progress true b a ∧ r ≠ .fn key ∧ (Check.noteRes pos r).run a = .ok ((),z) := by
  obtain ⟨_,_,next,found⟩ := writes run later
  exact ⟨_,_,pre.trans next,found⟩

private theorem haltWrite {msg} {g : Unit → M V} :
    Writes st key pos (Check.err s msg >>= g) := by
  intro b v z run
  obtain ⟨_,_,fail,_⟩ := bindRun run
  contradiction

private theorem writeIf {q : Prop} [Decidable q] {a b : M V}
    (yes : Writes st key pos a) (no : Writes st key pos b) :
    Writes st key pos (if q then a else b) := by split <;> assumption

/- A receiver with a definition key takes primary dispatch, possibly
instantiating methods before the lookup. A missing primary entry may
still succeed through a separately registered self method. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem ValueDispatch.primary {ps t b v z}
    (unique : st.callableOrder.Nodup)
    (action : st.callables.get? key = some (.action ps t))
    (run : (Check.methodExprAt (d+1) x f args s).run b = .ok (v,z))
    (later : During z st) :
    (∃ a r, Progress true b a ∧ r ≠ .fn key ∧ (Check.noteRes f.span r).run a = .ok ((),z)) ∨
    ∃ r u a, (Check.exprAt d x none).run b = .ok (r,u) ∧
      (Check.defKey?At d r.ty).run u = .ok (none,a) := by
  rw [Check.methodExprAt.eq_def] at run
  dsimp only at run
  obtain ⟨r,u,receiver,tail⟩ := bindRun run
  obtain ⟨dn,a,lookup,rest⟩ := bindRun tail
  clear tail run
  cases dn with
  | none => exact .inr ⟨r,u,a,receiver,lookup⟩
  | some name =>
    have _ih := Pass.step d
    have pre := ((_ih.exprAt _ _).progress (b := true) receiver).trans
      ((_ih.defKey?At _).progress lookup)
    dsimp only at rest
    left
    refine afterLookup rest pre later ?_
    clear rest
    repeat' first
      | with_reducible apply haltWrite
      | with_reducible apply writeIf
      | solve | intro b v z h; contradiction
      | with_reducible apply noted
        apply distinct _ unique action <;> assumption
      | with_reducible apply viaSelf unique action
        · intro b z v h; dsimp only at h; obtain ⟨_,_,_,bad⟩ := bindRun h
          first | contradiction | (obtain ⟨_,_,fail,_⟩ := bindRun bad; contradiction)
        · intro; rfl
      | with_reducible apply reading
        case safe => intro; checker_effect
        intro x frame
      | with_reducible apply before
        · checker_effect
        intro x
      | split
    done

open BodyHistory.Slots BodyLayout.Operand

/-- Retain the index of the value receiver from the argument trace.
The negative probe and the value call begin at different states. -/
private theorem traceRegion {b u z : St}
    (reg : Region sc b z (.mk (.method x f args) s) false)
    (trace : Arguments.Trace args u z) :
    Region sc b u x true := by
  obtain ⟨_,_,pre,_,order,post⟩ := trace
  apply MethodVisit.receiverRegion reg (pre.progress.trans (order.progress.trans post.progress)).during
  intro k good h
  apply post.safe
  refine order.safe ?_ (pre.safe h)
  intro e mem
  obtain ⟨⟨_,y⟩,hit,rfl⟩ := List.mem_map.mp mem
  exact (good _ hit).takeArg_mk

private theorem probeRoot {b a z : St} {w v}
    (test : (Check.actionCallAt d e).run b = .ok (none,a))
    (expr : (Check.exprAt d e w).run a = .ok (v,z))
    (reg : Region sc b z e true) : Saved sc z e.sp := by
  have first := ((Pass.step d).actionCallAt _).progress (b := true) test
  refine reg.keep (x := e) ⟨.refl _,fun n => costRoot n e,?_⟩ (by simp)
  intro mode n k h active room
  have start := (probe (children room rfl) h test).1
  exact (InsideValue.here expr).protect start (first.record.trans active) room

/-- The remaining branch is indexed by the actual second receiver
visit. Its type, rather than the probe's earlier result, is recorded. -/
theorem methodMissAt {rs : BodyLimits.RequestRoots sc.st} {ps t j b a w v z}
    (selected : BodyLimits.roots sc.st = .ok rs)
    (test : (Check.actionCallAt j (.mk (.method x f args) s)).run b = .ok (none,a))
    (expr : (Check.exprAt j (.mk (.method x f args) s) w).run a = .ok (v,z))
    (reg : Region sc b z (.mk (.method x f args) s) true)
    (clear : Clear sc f.span)
    (action : sc.st.callables.get? key = some (.action ps t))
    (hit : sc.resAtRec sc.unit f.span = some (.fn key))
    (accepted : BodyLimits.site sc x.sp = .ok ()) :
    ∃ i r u m raw out, (Check.exprAt i x none).run a = .ok (r,u) ∧
      (Check.defKey?At i r.ty).run u = .ok (none,m) ∧ Saved sc u x.sp ∧
      BodyLimits.typed sc x.sp = some r.ty ∧
      (Check.methodExprAt (i+1) x f args s).run a = .ok (raw,out) ∧ During out sc.st ∧
      ∀ {p q}, Progress true m p → q ≠ Res.fn key →
        (Check.noteRes f.span q).run p = .ok ((),out) → False := by
  have saved := probeRoot test expr reg
  have home := (((Pass.step j).actionCallAt _).run (b := true) test).cur.trans reg.home
  obtain ⟨i,run⟩ := ValueRun.full expr
  obtain ⟨raw,out,body,post⟩ := run.body
  have method := body
  cases i with
  | zero => rw [Check.exprBodyAt] at method; contradiction
  | succ i =>
    rw [Check.exprBodyAt.eq_def] at method
    dsimp only [_root_.Surface.Expr.k] at method
    cases i with
    | zero => rw [Check.methodExprAt] at method; contradiction
    | succ i =>
      have unique := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
      rcases ValueDispatch.primary unique.order action method (post.trans reg.tables) with
        ⟨_,_,pre,ne,note⟩ | ⟨r,u,m,second,miss⟩
      · exact (excludeNote run body home reg.tables saved clear pre ne note hit).elim
      have valid := ((Index.step j).actionCallAt _ (Index.Extent.refl _) reg.valid test).2.1
      obtain ⟨_,_,check,trace⟩ := Arguments.method method valid
      rw [second] at check
      cases check
      have full : Region sc b out (.mk (.method x f args) s) false :=
        ⟨reg.registry,reg.ready,reg.valid,reg.home,post.trans reg.tables,
          fun site proper => reg.keep
            ⟨site.later.trans post,site.cost,by
              intro mode n k start active room
              obtain ⟨held,snap⟩ := site.protect start active room
              exact ⟨run.finish body held (fun _ => proper rfl n room),snap⟩⟩ (by simp)⟩
      have recv := traceRegion full trace
      obtain ⟨within,flags⟩ := Prod.mk.inj (PathVisit.exprOwner expr)
      have owner := fun active => within.symm.trans (saved.stable.1 (flags.trans active)).1
      have clean : ¬ Clash u x.sp := fun bad =>
        (SiteLimit.instanceClash (bad.survives second home owner recv.tables)).rejects accepted
      obtain ⟨_,_,_,first,bridge⟩ := negativeReceiver test
      have kept := recv.keep (replay first bridge second clean) (by simp)
      have record := (((Pass.step i).exprAt _ _).run (b := true) second).record.symm.trans kept.active
      obtain ⟨_,typed,_,eq⟩ := BodyStmt.TypeWrite.agreement second record kept.stable
      refine ⟨i,r,u,m,raw,out,second,miss,kept,by rw [← eq rfl]; exact typed,
        method,post.trans reg.tables,?_⟩
      intro p q tail ne note
      have step := Pass.step i
      have pre := ((step.exprAt _ _).progress (b := true) second).trans
        (((step.defKey?At _).progress miss).trans tail)
      exact excludeNote run body home reg.tables saved clear pre ne note hit

theorem methodMiss {rs : BodyLimits.RequestRoots sc.st} {ps t}
    (selected : BodyLimits.roots sc.st = .ok rs)
    (input : ProbedValue sc (.mk (.method x f args) s))
    (clear : Clear sc f.span)
    (action : sc.st.callables.get? key = some (.action ps t))
    (hit : sc.resAtRec sc.unit f.span = some (.fn key))
    (accepted : BodyLimits.site sc x.sp = .ok ()) :
    ∃ i a r u m, (Check.exprAt i x none).run a = .ok (r,u) ∧
      (Check.defKey?At i r.ty).run u = .ok (none,m) ∧
      Saved sc u x.sp ∧ BodyLimits.typed sc x.sp = some r.ty := by
  obtain ⟨_,_,_,_,_,_,test,expr,_,reg⟩ := input
  obtain ⟨_,_,_,_,_,_,second,miss,kept,typed,_⟩ :=
    methodMissAt selected test expr reg clear action hit accepted
  exact ⟨_,_,_,_,_,second,miss,kept,typed⟩

/-- A selected action scan visits its receiver. A nominal or option
receiver always supplies a definition key on a successful checker run. -/
theorem primaryAgreement {g : Graph} {model : String}
    {rs : BodyLimits.RequestRoots sc.st} {ps t n}
    (hc : Check.checkModel g model true = .ok sc.st)
    (selected : BodyLimits.roots sc.st = .ok rs)
    (input : ProbedValue sc (.mk (.method x f args) s))
    (clear : Clear sc f.span)
    (action : sc.st.callables.get? key = some (.action ps t))
    (scan : visit (d+2) sc (n+1) (.action (.mk (.method x f args) s)) = .ok ())
    (nominal : (∃ id, BodyLimits.typed sc x.sp = some (.def_ id)) ∨
      ∃ inner, BodyLimits.typed sc x.sp = some (.option inner)) :
    sc.resAtRec sc.unit f.span ≠ some (.fn key) := by
  intro hit
  obtain ⟨_,_,decl,_⟩ := BodyStmt.Calls.declarationAt (k := key) (sig := ⟨ps,true,t⟩)
    ⟨g,model,hc⟩ selected (by rw [action]; rfl)
  have receiver := (actionReceiverVisit scan hit decl action).2
  obtain ⟨i,_,_,_,_,_,miss,_,typed⟩ :=
    methodMiss selected input clear action hit (BodyLimits.Failure.valueSite receiver).1
  cases i with
  | zero => rw [Check.defKey?At] at miss; contradiction
  | succ i =>
    rw [Check.defKey?At.eq_def] at miss
    rcases nominal with ⟨_,read⟩ | ⟨_,read⟩
    all_goals
      rw [Option.some.inj (typed.symm.trans read)] at miss
      dsimp only at miss
      obtain ⟨_,_,_,bad⟩ := bindRun miss
      cases bad

/-- Direct calls that can return without a resolution, or a receiver
whose definition lookup is empty at the value check. -/
theorem LocalConflict.special {name : String} {g : Graph} {model : String}
    {rs : BodyLimits.RequestRoots st} (bad : LocalConflict rs name)
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    ∃ sc : ScanCx, sc.st = st ∧ ∃ n e pos args key ps t,
      ((∃ p loc s, e = .mk (.call (.mk (.path p) loc) args) s ∧ pos = p.span ∧
        Check.pathText p ∈ ["Some","Option::Some","Rational::new","Rational::from_int"]) ∨
       (∃ x f s ty, e = .mk (.method x f args) s ∧ pos = f.span ∧
        BodyLimits.typed sc x.sp = some ty ∧ (∀ id, ty ≠ .def_ id) ∧
        (∀ inner, ty ≠ .option inner))) ∧
      inherited sc e = false ∧ sc.resAtRec sc.unit pos = some (.fn key) ∧
      sc.st.callables.get? key = some (.action ps t) ∧ Clear sc pos ∧
      ProbedValue sc e ∧ visit 1000 sc (n+2) (.action e) = .ok () := by
  obtain ⟨sc,state,n,e,pos,args,key,ps,t,shape,veto,hit,sig,clear,input,scan⟩ :=
    bad.remaining hc selected passed
  subst st
  refine ⟨sc,rfl,n,e,pos,args,key,ps,t,?_,veto,hit,sig,clear,input,scan⟩
  rcases shape with ⟨p,loc,s,rfl,rfl⟩ | ⟨x,f,s,rfl,rfl⟩
  · refine .inl ⟨p,loc,s,rfl,rfl,?_⟩
    apply Classical.byContradiction
    intro other
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
    exact directAgreement selected input clear sig veto other.1 other.2.1 other.2.2.1 other.2.2.2 hit
  · obtain ⟨_,_,decl,_⟩ := BodyStmt.Calls.declarationAt (k := key) (sig := ⟨ps,true,t⟩)
      ⟨g,model,hc⟩ selected (by rw [sig]; rfl)
    have recv := (actionReceiverVisit (d := 999) scan hit decl sig).2
    obtain ⟨_,_,r,_,_,_,_,_,typed⟩ :=
      methodMiss selected input clear sig hit (BodyLimits.Failure.valueSite (d := 998) recv).1
    have absent := primaryAgreement (d := 998) hc selected input clear sig scan
    refine .inr ⟨x,f,s,r.ty,rfl,rfl,typed,?_,?_⟩
    · intro id eq
      exact absent (.inl ⟨id,by rw [typed,eq]⟩) hit
    intro inner eq
    exact absent (.inr ⟨inner,by rw [typed,eq]⟩) hit

/-- The action branch scans a receiver even when it never scans the
method as a value. Recover layout at the receiver's own span. -/
theorem methodReceiverLayout {g : Graph} {model : String}
    {rs : BodyLimits.RequestRoots sc.st} {ps t n ty}
    (hc : Check.checkModel g model true = .ok sc.st)
    (selected : BodyLimits.roots sc.st = .ok rs)
    (hit : sc.resAtRec sc.unit f.span = some (.fn key))
    (action : sc.st.callables.get? key = some (.action ps t))
    (scan : visit (d+2) sc (n+1) (.action (.mk (.method x f args) s)) = .ok ())
    (typed : BodyLimits.typed sc x.sp = some ty) :
    ∃ σ, Front.lay sc.st Front.layDepth ty = some σ := by
  obtain ⟨_,_,decl,_⟩ := BodyStmt.Calls.declarationAt (k := key) (sig := ⟨ps,true,t⟩)
    ⟨g,model,hc⟩ selected (by rw [action]; rfl)
  have receiver := (actionReceiverVisit scan hit decl action).2
  exact BodyExpr.siteLayout (BodyLimits.Failure.valueSite receiver).1 typed

namespace ValueDispatch

private theorem ordinaryScalar {b : St} (off : b.staticOnly = false) :
    (Check.scalarType? "Rational").run b = .ok (none,b) := by
  simp [Check.scalarType?,Check.q,Check.unit,StateT.run_bind,StateT.run_get,off]
  rfl

private theorem viaWrites {g : M V} {b v z} (run : g.run b = .ok (v,z))
    (later : During z st) (h : Writes st key sp g) :
    ∃ a r, Progress true b a ∧ r ≠ .fn key ∧ (Check.noteRes sp r).run a = .ok ((),z) :=
  h run later

end ValueDispatch

set_option maxHeartbeats 650000 in
set_option maxRecDepth 4096 in
theorem ValueDispatch.directOrdinary {b : St} {v z w loc ps t}
    (unique : st.callableOrder.Nodup)
    (action : st.callables.get? key = some (.action ps t))
    (off : b.staticOnly = false)
    (maps : Check.pathText p ≠ "maps") (enabled : Check.pathText p ≠ "enabled")
    (steps : Check.pathText p ≠ "steps_to")
    (run : (Check.callExprAt (d+1) (.mk (.path p) loc) args w s).run b = .ok (v,z))
    (later : During z st) :
    (Check.pathText p ∈ ["Some","Option::Some"] ∧
      (∀ inner, w ≠ some (.option inner)) ∧
      ∃ x y, args = [.mk none x] ∧ (Check.exprAt d x none).run b = .ok (y,z)) ∨
    ∃ a r, Progress true b a ∧ r ≠ .fn key ∧ (Check.noteRes p.span r).run a = .ok ((),z) := by
  rw [Check.callExprAt.eq_def] at run
  dsimp only [_root_.Surface.Expr.k] at run
  obtain ⟨_,_,unit,rest⟩ := bindRun run
  cases unit
  obtain ⟨_,_,scalar,tail⟩ := bindRun rest
  rw [ordinaryScalar off] at scalar
  cases scalar
  clear rest run
  simp only [show ((none : Option Check.Ty) == some .rational) = false from rfl,
    Bool.and_false,Bool.false_eq_true,↓reduceIte] at tail
  split at tail <;> try contradiction
  all_goals try solve | obtain ⟨_,_,bad,_⟩ := bindRun tail; contradiction
  split at tail
  case' h_1 => simp only [Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte] at tail
  case' h_2 =>
    rename_i different
    split at tail
    case isTrue =>
      rename_i cond
      left
      refine ⟨by simpa using cond,different,?_⟩
      obtain ⟨_,_,pos,rest⟩ := bindRun tail
      split at rest
      · rename_i label x
        cases label with
        | some id => contradiction
        | none =>
          cases pos
          obtain ⟨_,_,check,done⟩ := bindRun rest
          cases done
          exact ⟨_,_,rfl,check⟩
      obtain ⟨_,_,bad,_⟩ := bindRun rest
      contradiction
  all_goals
    refine Or.inr (viaWrites tail later ?_)
    clear tail
    have _ih := Pass.step d
    direct_writes unique action

/-- A conflicting action read at a direct path pins down the exact
payload check. Its output is the entry to the enclosing type write. -/
theorem inferredAt {rs : BodyLimits.RequestRoots sc.st} {ps t b a w v z loc}
    (selected : BodyLimits.roots sc.st = .ok rs)
    (test : (Check.actionCallAt d (.mk (.call (.mk (.path p) loc) args) s)).run b = .ok (none,a))
    (expr : (Check.exprAt d (.mk (.call (.mk (.path p) loc) args) s) w).run a = .ok (v,z))
    (off : a.staticOnly = false)
    (reg : Region sc b z (.mk (.call (.mk (.path p) loc) args) s) true)
    (clear : Clear sc p.span) (action : sc.st.callables.get? key = some (.action ps t))
    (hit : sc.resAtRec sc.unit p.span = some (.fn key))
    (names : Check.pathText p ∈ ["Some","Option::Some","Rational::new","Rational::from_int"]) :
    Check.pathText p ∈ ["Some","Option::Some"] ∧ (∀ inner, w ≠ some (.option inner)) ∧
    ∃ i x y raw out, args = [.mk none x] ∧ (Check.exprAt i x none).run a = .ok (y,out) ∧
      ValueRun (i+2) a (.mk (.call (.mk (.path p) loc) args) s) w z ∧
      (Check.exprBodyAt (i+2) (.mk (.call (.mk (.path p) loc) args) s) w).run a = .ok (raw,out) := by
  have other : Check.pathText p ≠ "maps" ∧ Check.pathText p ≠ "enabled" ∧
      Check.pathText p ≠ "steps_to" := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at names
    rcases names with eq | eq | eq | eq <;> rw [eq] <;> decide
  obtain ⟨i,run⟩ := ValueRun.full expr
  obtain ⟨raw,out,body,post⟩ := run.body
  have call := body
  cases i with
  | zero => rw [Check.exprBodyAt] at call; contradiction
  | succ i =>
    rw [Check.exprBodyAt.eq_def] at call
    dsimp only [_root_.Surface.Expr.k] at call
    cases i with
    | zero => rw [Check.callExprAt] at call; contradiction
    | succ i =>
      have unique := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
      rcases ValueDispatch.directOrdinary unique.order action off other.1 other.2.1 other.2.2
          call (post.trans reg.tables) with ⟨name,absent,x,y,argsEq,child⟩ | ⟨_,_,pre,ne,note⟩
      · exact ⟨name,absent,i,x,y,raw,out,argsEq,child,run,body⟩
      have home := (((Pass.step d).actionCallAt _).run (b := true) test).cur.trans reg.home
      exact (excludeNote run body home reg.tables (probeRoot test expr reg) clear pre ne note hit).elim

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
