import Pipeline.Surface.Tr.Whole.Records.BodyDispatchTarget

/-! F0019, #440. A named call can omit its resolution only on a
built-in branch. The normal lookup tries constructors before functions
when no callable with the qualified key is installed. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Pass
open BodyLimits (ScanCx roots)
open BodyStmt.Guard (Registry)
variable {g : Graph} {m : String} {c : ScanCx} {rs : BodyLimits.RequestRoots c.st}
  {b a z : St} {sp s : Span} {d : Nat} {p : _root_.Surface.Path} {args : List Arg}

namespace NamedDispatch

/-- Retain the actual check of the unrecorded built-in. A qualified
name alone does not decide whether a Rational import or an expected
Option redirected the call to ordinary lookup. -/
inductive Implicit (p : _root_.Surface.Path) (args : List Arg) (w : Option Check.Ty)
    (s : Span) (d : Nat) (b z : St) : Prop where
  | rational {u a t m vs}
      (unit : Check.unit.run b = .ok (u,a))
      (scalar : (Check.scalarType? "Rational").run a = .ok (t,m))
      (used : ((Check.pathText p == "Rational::new" || Check.pathText p == "Rational::from_int") &&
        (u.uses.lookup "Rational").isNone && t == some .rational) = true)
      (checked : (Check.callArgsAt d args
        (if Check.pathText p == "Rational::new" then [.int,.int] else [.int])
        (Check.pathText p) s).run m = .ok (vs,z))
  | inferred {a m t u id x v}
      (scalar : (Check.scalarType? "Rational").run b = .ok (t,a))
      (used : ((Check.pathText p == "Some" || Check.pathText p == "Option::Some") &&
        !(match w with | some (.option _) => true | _ => false)) = true)
      (pos : (Check.positional args).run a = .ok (u,m))
      (single : args = [.mk id x])
      (checked : (Check.exprAt d x none).run m = .ok (v,z))

private theorem branch {test : Bool} {yes no : Check.M V} {v}
    (run : (if test then yes else no).run b = .ok (v,z)) :
    (test = true ∧ yes.run b = .ok (v,z)) ∨ no.run b = .ok (v,z) := by
  split at run
  · exact .inl ⟨by assumption,run⟩
  exact .inr run

set_option maxHeartbeats 1000000 in
theorem classifyAt {w v}
    (run : (Check.callExprAt (d+1) (.mk (.path p) sp) args w s).run b = .ok (v,z))
    (valid : Index.State (Index.extent b) b) (want : Index.Good (Index.extent b) w)
    (plain : ["maps","enabled","steps_to"].contains (Check.pathText p) = false) :
    Implicit p args w s d b z ∨ LocalWrite p.span z := by
  rw [Check.callExprAt.eq_def] at run
  dsimp only [Expr.k] at run
  obtain ⟨_,_,unit,rest⟩ := bindRun run
  clear run
  cases unit
  obtain ⟨_,_,scalar,main⟩ := bindRun rest
  clear rest
  obtain ⟨inc,ok,_⟩ := Index.Safe.scalarType? _ (Index.Extent.refl _) valid scalar
  split at main
  · rename_i used
    obtain ⟨_,_,checked,done⟩ := bindRun main
    cases done
    exact .inl (.rational rfl scalar used checked)
  split at main <;> try contradiction
  all_goals try (rename_i eq; rw [eq] at plain; contradiction)
  rcases branch main with ⟨used,chosen⟩ | ordinary
  · obtain ⟨_,_,pos,rest⟩ := bindRun chosen
    split at rest <;> try contradiction
    obtain ⟨_,_,checked,done⟩ := bindRun rest
    cases done
    exact .inl (.inferred scalar used pos rfl checked)
  right
  obtain ⟨_,_,qual,part⟩ := bindRun ordinary
  clear main
  obtain ⟨grow,state,_⟩ := Index.Safe.qualify _ (Index.Extent.refl _) ok qual
  obtain ⟨_,_,read,more⟩ := bindRun part
  clear part
  cases read
  split at more
  case' isTrue =>
    obtain ⟨_,_,resolve,rest⟩ := bindRun more
    clear more
    split at rest
    case' h_1 =>
      rename_i t i
      have expect := Index.Bound.more (Index.Extent.trans inc grow) want
      have good := ((Index.step d).resolveCtorAt _ _ expect (Index.Extent.refl _) state resolve).2.2
      rw [StateT.run_bind,BodyStmt.Guard.variantRun,okBind] at rest
      obtain ⟨_,_,params,extra⟩ := bindRun rest
      obtain ⟨_,_,note,done⟩ := bindRun extra
      cases done
      have after := ((Pass.step d).callArgsAt _ _ _ _).progress (b := true) params
      have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
      cases d with
      | zero => rw [Check.resolveCtorAt] at resolve; contradiction
      | succ =>
        exact ⟨_,_,note,.tag (RecordVisit.tag resolve) (by checker_index)
          (after.during.trans wrote.during)⟩
  case' isFalse => have rest := more
  all_goals
    obtain ⟨_,_,read,tail⟩ := bindRun rest
    cases read
    split at tail <;> try contradiction
    rename_i sig
    obtain ⟨_,_,params,extra⟩ := bindRun tail
    obtain ⟨_,_,add,endCall⟩ := bindRun extra
    obtain ⟨_,_,note,done⟩ := bindRun endCall
    cases done
    have after := ((Pass.step d).callArgsAt _ _ _ _).progress (b := true) params
    have refs := (Pass.Safe.addRef _).progress (b := true) add
    have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
    exact ⟨_,_,note,.fn sig (after.during.trans
      (refs.during.trans wrote.during))⟩

theorem classify {w v}
    (run : (Check.callExprAt (d+1) (.mk (.path p) sp) args w s).run b = .ok (v,z))
    (valid : Index.State (Index.extent b) b) (want : Index.Good (Index.extent b) w)
    (later : During z c.st) (reg : Registry c.st) (selected : roots c.st = .ok rs)
    (plain : ["maps","enabled","steps_to"].contains (Check.pathText p) = false) :
    Implicit p args w s d b z ∨ DispatchWrite c p.span z :=
  (classifyAt run valid want plain).imp_right fun hit => hit.commit later reg selected

theorem Implicit.names {w} (implicitCall : Implicit p args w s d b z) :
    Check.pathText p ∈ ["Rational::new","Rational::from_int","Some","Option::Some"] := by
  cases implicitCall with
  | rational _ _ used _ =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at used
    rcases used.1.1 with h | h <;> simp [h]
  | inferred _ used _ _ _ =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at used
    rcases used.1 with h | h <;> simp [h]

/-- The checked branch deliberately did not record a callee, yet the
scanner read a declaration at that precise path. Keep the run for
the proof of absence, including the mode and expectation at entry. -/
structure Overlap (c : ScanCx) (p : _root_.Surface.Path) (sp : Span) (args : List Arg)
    (s loc : Span) : Prop where
  clean : BodyLimits.Failure.resolutionClash c p.span = false
  missing : (∃ key, BodyLimits.resolved c p.span = some (.fn key) ∧
      BodyHistory.signature (c.st.callables.get? key) = none ∧ loc = p.span) ∨
    ∃ t i, BodyLimits.resolved c p.span = some (.ctor t i) ∧ (BodyLimits.ctors c t)[i]? = none
  checked : ∃ d b w z v a, ValueRun (d+2) b (.mk (.call (.mk (.path p) sp) args) s) w z ∧
    b.cur = c.unit ∧ During z c.st ∧ Saved c z s ∧
    (Check.callExprAt (d+1) (.mk (.path p) sp) args w s).run b = .ok (v,a) ∧
    Implicit p args w s d b a

end NamedDispatch

theorem CompoundLookup.named {n err x}
    (lookup : CompoundLookup c n (.call x args) s err)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs) :
    ∃ p sp loc, x = .mk (.path p) sp ∧ Located c loc err ∧
      NamedDispatch.Overlap c p sp args s loc := by
  cases ValueRecording.namedOrPredicate lookup.root lookup.notPredicate with
  | specialized => exact (lookup.noSpecialized hc selected).elim
  | @ordinary sp _ p _ _ =>
    obtain ⟨loc,atLoc,issue⟩ := lookup.missing
    obtain ⟨clean,plain,gap⟩ := Requirements.callReady (p := p)
      (x := .mk (.path p) sp) (.inl ⟨_,rfl⟩) issue
    refine ⟨p,sp,loc,rfl,atLoc,clean,gap.unresolved hc selected,?_⟩
    obtain ⟨d,b,w,z,run,valid,want,unit,later,saved⟩ := lookup.root.visit
    obtain ⟨v,a,body,after⟩ := run.body
    have noWrite : ¬ DispatchWrite c p.span a := by
      intro write
      obtain ⟨_,read,target⟩ := run.dispatch body unit later saved clean write
      exact target.excludes read hc selected gap
    cases d with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ d =>
      rw [Check.exprBodyAt.eq_def] at body
      dsimp only [Expr.k] at body
      cases d with
      | zero => rw [Check.callExprAt] at body; contradiction
      | succ d =>
        exact ⟨d,b,w,z,v,a,run,unit,later,saved,body,
          (NamedDispatch.classify body valid want (after.trans later)
            lookup.root.registry selected plain).resolve_right noWrite⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
