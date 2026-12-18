import Pipeline.Surface.Tr.Whole.Records.BodyProbeInputs

/-! F0019, #440. A steps_to target runs after the action resolution
write. Follow the same owner through that visit and the final coercion.
A conflicting resolution stops dispatch before any fallback edge. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots

namespace PathVisit

variable {k : Focus}

private theorem inactiveTables (s : St) (off : ∀ u, ¬ (k.home u).live) : Tables k s := by
  have ty {u} (t : TypeExpr) : Good (k.home u) t :=
    AllowedAt.source (fun h => (off u h).elim)
  have expr {u} (e : Expr) : Good (k.home u) e := Or.inr (fun h => (off u h).elim)
  have block {u} (b : _root_.Surface.Block) : Good (k.home u) b := Or.inl (fun h => (off u h).elim)
  have fn {u} (f : FnItem) : Good (k.home u) f :=
    ⟨by rintro ⟨_,_,_⟩ _; exact ty _,ty _,fun _ => block _⟩
  have decl {u} (t : TypeItem) : Good (k.home u) t := by
    change Good (k.home u) t.def_
    cases t.def_ with
    | atoms => exact True.intro
    | alias => exact ty _
    | variant =>
      intro c _
      change Good (k.home u) c.payload
      cases c.payload with
      | positional => exact fun _ _ => ty _
      | named => exact fun _ _ => ty _
      | none => exact True.intro
  have record {u} (t : StructItem) : Good (k.home u) t :=
    ⟨fun _ _ => ty _,fun _ _ => fn _⟩
  have impl {u} (i : ImplItem) : Good (k.home u) i :=
    ⟨fun _ _ => ty _,fun _ _ => fn _⟩
  have entry {u} (e : ModelEntry) : Good (k.home u) e := by
    cases e <;> first | exact True.intro | exact expr _
  have useItem {u} (i : UseItem) : Good (k.home u) i := by
    intro g _
    cases g <;> first | exact ty _ | exact expr _
  constructor
  · intro _ a _
    cases a <;> first | exact True.intro | exact ty _
  · exact fun _ _ _ => ⟨ty _,fun _ _ => expr _⟩
  · exact fun _ _ _ => record _
  · exact fun _ _ _ => decl _
  · exact fun _ _ _ _ _ => impl _
  · exact fun _ _ => impl _
  · exact fun _ _ => entry _
  · exact fun _ _ _ _ _ => entry _
  · intro _ f _
    cases f <;> first | exact True.intro | exact block _
  intro u
  refine ⟨?_,fun _ _ => useItem _⟩
  intro i _
  cases i <;> first
    | exact True.intro
    | exact useItem _
    | exact ⟨ty _,fun _ _ => expr _⟩
    | exact decl _
    | exact record _
    | exact impl _
    | exact fn _
    | exact fun _ _ => entry _

/-- Use the slot theorem only for its mode projection. A specialized
slot above every clashing unit and the caller's unit cannot be live
in the caller or in a declaration's ordinary home scope. -/
private theorem inactive (s : St) : ∃ k : Focus, State k s ∧ ¬ k.live := by
  let us := s.cur :: s.monoClash.toList.map (·.2.1)
  let u := us.max (by simp [us]) + 1
  let key : Address := ⟨u,some "",⟨0,0⟩,s.monoTy.get? ("",u,0,0),none⟩
  have clear : s.monoClash.contains ("",u,0,0) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have mem := Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hit)
    have within : u ∈ us := List.mem_cons_of_mem _ (List.mem_map_of_mem (f := (·.2.1)) mem)
    exact Nat.not_succ_le_self _ (List.le_max_of_mem within)
  exact ⟨⟨key,Mode.ofState s⟩,⟨inactiveTables s (fun _ h => nomatch h.2),rfl,
    ⟨rfl,clear⟩,Outside.free,fun _ h => nomatch h⟩,by
    intro hit
    have le := List.le_max_of_mem (show s.cur ∈ us from List.mem_cons_self)
    exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_of_eq hit.1.symm) le)⟩

theorem inactiveOwner {b z : St}
    (keep : ∀ {k : Focus}, ¬ k.live → State k b → State k z) : owner z = owner b := by
  obtain ⟨k,h,off⟩ := inactive b
  have after := keep off h
  have eq := after.mode.trans h.mode.symm
  exact congrArg (fun m : Mode => (m.within,m.instance_ || m.synthetic)) eq

theorem exprOwner {d e w} : Preserves (Check.exprAt d e w) := by
  intro b v z run
  exact inactiveOwner fun {_} off h =>
    ((Slots.step d).exprAt _ _ (Or.inr (fun l => (off l).elim)) h run).1

end PathVisit

namespace ActionPredicate
open PathVisit BodyHistory.Pass
open BodyLimits (ScanCx resolved)
open BodyLimits.Failure (boundKey keySite resolutionClash)
open BodyStmt.Calls (CallSite)
variable {b a z : St} {c : ScanCx} {d : Nat} {e : Expr} {sp : Span}

private theorem addOwner {k} : Preserves (Check.addRef k) := by
  intro b v z run
  simp only [Check.addRef,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run <;> cases run <;> rfl

private theorem afterProbe {p : _root_.Surface.Path} {s w v id rest}
    (pred : Check.pathText p = "enabled" ∨ Check.pathText p = "steps_to")
    (run : (Check.callExprAt (d+1) (.mk (.path p) sp) (.mk id e :: rest) w s).run b = .ok (v,z)) :
    ∃ call a, (Check.actionCallAt d e).run b = .ok (some call,a) ∧
      Progress true a z ∧ owner z = owner a := by
  rcases pred with en | st
  · obtain ⟨_,_,_,_,eq,probe,last⟩ := enabled en run
    cases eq
    exact ⟨_,_,probe,(Pass.Safe.addRef _).progress last,addOwner last⟩
  obtain ⟨_,_,_,_,_,_,_,_,eq,probe,target,last⟩ := steps st run
  cases eq
  exact ⟨_,_,probe,(((Pass.step d).exprAt _ _).progress target).trans
    ((Pass.Safe.addRef _).progress last),(addOwner last).trans (exprOwner target)⟩

/-- The signature and the resolution belong to the same probe. The
link ends at the return state of the enclosing predicate. -/
theorem Origin.written (h : Origin c e) :
    ∃ sp recv args key ps t, ∃ r a : St, CallSite e sp recv args ∧
      r.callables.get? key = some (.action ps t) ∧ BodyStmt.Calls.Link r a ∧ Pass.During a c.st ∧
      (resolutionClash c sp = false → resolved c sp = some (.fn key)) := by
  obtain ⟨p,loc,id,rest,s,pred,ok⟩ := h
  obtain ⟨d,b,w,z,run,_,_,unit,later,keep⟩ := ok.visit
  obtain ⟨_,_,body,_⟩ := run.body
  obtain ⟨post,mode⟩ := run.afterBody body
  obtain ⟨active,stable,free⟩ := keep (u := z)
    (run.choose_spec.elim (fun h => .here h) (fun h => .intrinsic h))
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    cases d with
    | zero => rw [Check.callExprAt] at body; contradiction
    | succ d =>
      obtain ⟨call,a,probe,suffix,eq⟩ := afterProbe pred body
      obtain ⟨sp,recv,args,r,m,site,_,link,sig,note⟩ := BodyStmt.Calls.probeWrite probe
      have after := suffix.trans post
      have tables := after.during.trans later
      refine ⟨_,_,_,_,_,_,_,_,site,sig,link.trans (.ofEffect after.toEffect),later,?_⟩
      intro clean
      have ownerEq := Prod.mk.inj ((mode.trans eq).trans (resOwner note))
      have noteEff := (Pass.Safe.noteRes _ _).progress (b := true) note
      have on := noteEff.record.symm.trans (after.record.symm.trans active)
      have checked := ((Pass.step d).actionCallAt _).progress (b := true) probe
      have home := noteEff.cur.symm.trans (checked.cur.trans unit)
      refine PathVisit.selected (a := m) ?_
        (atRecordedSite free note on after.during.resolutions ownerEq.2 home) clean
      rw [← home]
      split
      · rename_i special
        have within := ownerEq.1.symm.trans (stable.1 (ownerEq.2.trans special)).1
        exact (ResFrame.specialized note on special within).later tables.resolutions
      · exact (ResFrame.ordinary note on (Bool.eq_false_iff.mpr (by assumption))).later tables.resolutions

/-- The signature read before argument checking is still present after
both job drains. Selection supplies uniqueness only at the final state. -/
theorem Origin.committed {rs} (h : Origin c e) (selected : BodyLimits.roots c.st = .ok rs) :
    ∃ sp recv args key ps t, CallSite e sp recv args ∧
      c.st.callables.get? key = some (.action ps t) ∧
      (resolutionClash c sp = false → resolved c sp = some (.fn key)) := by
  obtain ⟨sp,recv,args,key,ps,t,r,z,site,sig,link,tables,read⟩ := h.written
  have final := (Pass.unique (BodyLimits.roots_distinctDeclarations selected)).order
  have calls := link.toCallFrame.trans tables.calls
  exact ⟨_,_,_,_,_,_,site,calls.read final sig,read⟩

theorem Origin.noFallback {rs} (h : Origin c e) (selected : BodyLimits.roots c.st = .ok rs)
    (miss : boundKey c e = none ∧ ∀ s, ¬ BodyLimits.Failure.Collision c e s) : False := by
  obtain ⟨sp,recv,args,key,ps,t,site,sig,select⟩ := h.committed selected
  have pos : keySite e = some sp := by cases site <;> rfl
  have read := select (Bool.eq_false_iff.mpr (fun clash => miss.2 sp ⟨pos,.inl clash⟩))
  have none := miss.1
  simp only [boundKey,pos,Option.bind_eq_bind,Option.bind,read,sig] at none
  contradiction

end ActionPredicate
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
