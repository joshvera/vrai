import Pipeline.Surface.Tr.Whole.Records.BodyAliasSource

/-! F0019, #440. Trace the first write through ordered type arguments.
The terminal check either visits a range or switches to a declaration.
A generic constructor can write after all its arguments have finished. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory NamedDispatch NamedDispatch.HeaderName
open _root_.Surface.Check (St BoundPayload)
open BodyExpr.Lexical (Keeps)

namespace BoundOrigin
variable {s t a z : St} {d : Nat} {te : TypeExpr} {ty : Check.Ty}
  {args : List TypeExpr} {key : String} {value : BoundPayload} {loc : Span}

private theorem display (ty : Check.Ty) : Keeps (· = s) (Check.showTy ty) := by
  induction ty using Check.showTy.induct <;> rw [Check.showTy]
  all_goals try unfold Check.defOf
  -- Use the local induction hypotheses even when expression imports
  -- also provide Lexical.Safe.showTy, which only preserves scope.
  all_goals run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    BodyExpr.Lexical.preserveProof `BoundOrigin.Display (fun goal => goal.assumption) g
    Lean.Elab.Tactic.replaceMainGoal []

theorem shownTypes {tys : List Check.Ty} {names}
    (run : (tys.mapM Check.showTy).run s = .ok (names,t)) : t = s :=
  BodyExpr.Lexical.listMap (fun a _ => display a) rfl run

theorem resultTables {l r}
    (ok : (Check.resultTy l r).run s = .ok (ty,t)) :
    t.boundExprs = s.boundExprs ∧ t.tyAt = s.tyAt := by
  unfold Check.resultTy at ok
  rw [StateT.run_bind,StateT.run_get,pure_bind] at ok
  split at ok
  · cases ok; exact ⟨rfl,rfl⟩
  obtain ⟨_,_,left,tail⟩ := bindRun ok
  cases display _ rfl left
  obtain ⟨_,_,right,last⟩ := bindRun tail
  cases display _ rfl right
  cases last
  exact ⟨rfl,rfl⟩

/-- Keep the checker intervals on both sides of the child. This also
distinguishes equal bounds in two different arguments. -/
private theorem arguments {tys} (run : (args.mapM (Check.tyAt d)).run s = .ok (tys,t)) :
    Pass.Progress true s t ∧ (Inserted key value s t →
      ∃ x ∈ args, ∃ b z u, Pass.Progress true s b ∧ (Check.tyAt d x).run b = .ok (u,z) ∧
        Inserted key value b z ∧ Pass.Progress true z t) := by
  induction args generalizing s tys with
  | nil =>
    rw [List.mapM_nil] at run
    cases run
    exact ⟨.refl _,fun h => nomatch h.absent.symm.trans h.present⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨u,a,head,tail⟩ := bindRun run
    obtain ⟨_,_,rest,done⟩ := bindRun tail
    cases done
    obtain ⟨after,find⟩ := ih rest
    have before := ((Pass.step d).tyAt x).progress (b := true) head
    refine ⟨before.trans after,fun hit => ?_⟩
    rcases hit.cut after.bounds with first | more
    · exact ⟨x,.head _,_,_,_,.refl _,head,first,after⟩
    obtain ⟨y,mem,b,z,v,pre,child,write,post⟩ := find more
    exact ⟨y,.tail _ mem,b,z,v,before.trans pre,child,write,post⟩

/-- The terminal range is syntax in the visited type. Alias resolution
and instantiation instead continue under a declaration's own scope. -/
inductive Terminal (key : String) (value : BoundPayload) (s t : St) (d : Nat) : TypeExpr → Prop where
  | range {lo hi inc sp} : Terminal key value s t d (.mk (.range lo hi inc) sp)
  | alias {x n u} (smaller : n < d) (write : AliasWrite s n key value u) :
      Terminal key value s t d x
  | inst {x n b name tys sp u} (smaller : n < d) (pre : Pass.Progress true s b)
      (run : (Check.instTysAt n name tys sp).run b = .ok (u,t))
      (write : Inserted key value b t) : Terminal key value s t d x

def TypeOrigin (key : String) (value : BoundPayload) (s t : St) (d : Nat) (te : TypeExpr) : Prop :=
  ∃ x n b z u, Nested x te ∧ n ≤ d ∧ Pass.Progress true s b ∧
    (Check.tyAt n x).run b = .ok (u,z) ∧ Inserted key value b z ∧
    Terminal key value b z n x ∧ Pass.During z t

private theorem ordered (node : Wrapper args te) (seen : Children.Ordered s t d args)
    (run : (Check.tyAt (d+1) te).run s = .ok (ty,t)) (write : Inserted key value s t)
    (ih : ∀ {n b z x u}, n ≤ d → (Check.tyAt n x).run b = .ok (u,z) →
      Inserted key value b z → TypeOrigin key value b z n x) :
    TypeOrigin key value s t (d+1) te := by
  obtain ⟨n,le,tys,a,checks,finish⟩ := seen
  obtain ⟨pre,cut⟩ := arguments (key := key) (value := value) checks
  have after : Pass.During a t := by
    cases finish with
    | done => exact .refl _
    | result done => exact ((Pass.Safe.resultTy _ _).progress (b := true) done).during
    | inst done => exact (((Pass.step _).instTysAt _ _ _).progress (b := true) done).during
  rcases write.cut after.bounds with early | last
  · obtain ⟨x,mem,b,z,u,before,child,hit,rest⟩ := cut early
    obtain ⟨y,m,p,q,v,path,depth,left,check,found,stop,right⟩ := ih le child hit
    exact ⟨y,m,p,q,v,.child node mem path,Nat.le.step (Nat.le_trans depth le),
      before.trans left,check,found,stop,right.trans (rest.during.trans after)⟩
  cases finish with
  | done => exact nomatch last.absent.symm.trans last.present
  | result done =>
    have h := last.present
    rw [(resultTables done).1,last.absent] at h
    contradiction
  | inst done =>
    exact ⟨_,_,_,_,_,.here,Nat.le_refl _,.refl _,run,write,
      .inst (Nat.lt_succ_of_le le) pre done last,.refl _⟩

private theorem viaName {x} (hit : Inserted key value s t)
    (run : (Check.namedTypeAt d x).run s = .ok (ty,t)) : Terminal key value s t (d+1) te := by
  match d with
  | 0 => rw [Check.namedTypeAt] at run; contradiction
  | 1 =>
    rw [Check.namedTypeAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,_,_,tail⟩ := bindRun run
    rw [Check.typeNamedAt] at tail
    contradiction
  | n+2 => exact .alias (n := n) (by omega) (hit.named run)

private theorem viaKey {k x} (hit : Inserted key value s t)
    (run : (Check.typeNamedAt d k x).run s = .ok (ty,t)) : Terminal key value s t (d+1) te := by
  cases d with
  | zero => rw [Check.typeNamedAt] at run; contradiction
  | succ n => exact .alias (n := n) (by omega) (hit.typeNamed run)

private theorem viaGeneric {k} (hit : Inserted key value s t)
    (run : (Check.instGenericAt d k [] loc).run s = .ok (ty,t)) :
    Terminal key value s t (d+1) te := by
  obtain ⟨n,le,_,_,checks,finish⟩ := Children.orderedGeneric run
  rw [List.mapM_nil] at checks
  cases checks
  cases finish with
  | done => exact nomatch hit.absent.symm.trans hit.present
  | result done =>
    have h := hit.present
    rw [(resultTables done).1,hit.absent] at h
    contradiction
  | inst done => exact .inst (Nat.lt_succ_of_le le) (.refl _) done hit

/-- A bare path is handled locally or delegates to one of three checker
calls. The dispatch is shared by bound and type-slot provenance. -/
inductive BareCall (s t : St) (d : Nat) (ty : Check.Ty) : Prop where
  | same (eq : t = s)
  | generic {key : String} {loc : Span} (run : (Check.instGenericAt d key [] loc).run s = .ok (ty,t))
  | qualified {key : String} {x : Ident} (run : (Check.typeNamedAt d key x).run s = .ok (ty,t))
  | named {x : Ident} (run : (Check.namedTypeAt d x).run s = .ok (ty,t))

theorem bareCall {p} (run : (Check.tyAt (d+1) (.mk (.path p []) loc)).run s = .ok (ty,t)) :
    BareCall s t d ty := by
  have scope : (Check.scopedPath p).run s = .ok (Check.scopedPath.go s s.cur p.segments,s) := rfl
  rw [Check.tyAt.eq_def] at run
  simp only [StateT.run_bind,scope,okBind,List.isEmpty_nil,Bool.and_true] at run
  generalize e : Check.scopedPath.go s s.cur p.segments = rest at run
  obtain ⟨j,xs⟩ := rest
  dsimp only at run
  by_cases bad : (xs.length != 1) = true
  · rw [ite_eq_left bad] at run
    obtain ⟨_,_,err,_⟩ := bindRun run
    contradiction
  rw [ite_eq_right bad,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_bind,
    StateT.run_get,pure_bind] at run
  by_cases localUnit : (j == s.cur) = true
  case' pos =>
    rw [ite_eq_left localUnit,StateT.run_bind,StateT.run_get,pure_bind] at run
    cases sub : s.tySubst.lookup xs.head!.text
    case some => rw [sub] at run; cases run; exact .same rfl
    rw [sub] at run
  case' neg => rw [ite_eq_right localUnit] at run
  all_goals
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · exact .generic run
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · simp only [↓reduceIte,StateT.run_bind] at run
      obtain ⟨⟨_,_⟩,read,call⟩ := bindResult run
      have same : Keeps (· = s) (Check.qualify p) := by
        unfold Check.qualify Check.scopedPath
        lexical_effect
      cases same rfl read
      exact .qualified call
    split at run
    · simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
      split at run
      · cases run; exact .same rfl
      · obtain ⟨_,_,err,_⟩ := bindRun run; contradiction
    split at run
    case' h_2 =>
      simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
      split at run
      case' isFalse => split at run
    all_goals try contradiction
    all_goals
      simp only [List.length_nil,beq_self_eq_true,↓reduceIte,StateT.run_pure,pure_bind] at run
      first
      | exact .named run
      | cases run; exact .same rfl
      | obtain ⟨_,_,err,_⟩ := bindResult run; contradiction

private theorem barePath {p} (hit : Inserted key value s t)
    (run : (Check.tyAt (d+1) (.mk (.path p []) loc)).run s = .ok (ty,t)) :
    Terminal key value s t (d+1) (.mk (.path p []) loc) := by
  cases bareCall run with
  | same eq => subst t; exact nomatch hit.absent.symm.trans hit.present
  | generic call => exact viaGeneric hit call
  | qualified call => exact viaKey hit call
  | named call => exact viaName hit call

/-- Search the actual argument visits, including ordered tuple and map
siblings. The retained depth also decreases on a switch to a declaration. -/
theorem Inserted.nested (hit : Inserted key value s t)
    (run : (Check.tyAt d te).run s = .ok (ty,t)) : TypeOrigin key value s t d te := by
  induction d using Nat.strongRecOn generalizing s t te ty with
  | ind d ih =>
    cases d with
    | zero => rw [Check.tyAt] at run; contradiction
    | succ d =>
      have done (stop : Terminal key value s t (d+1) te) : TypeOrigin key value s t (d+1) te :=
        ⟨te,_,s,t,ty,.here,Nat.le_refl _,.refl _,run,hit,stop,.refl _⟩
      have descend {xs} (node : Wrapper xs te) (seen : Children.Ordered s t d xs) :
          TypeOrigin key value s t (d+1) te :=
        ordered node seen run hit fun le child write => ih _ (Nat.lt_succ_of_le le) write child
      obtain ⟨kind,sp⟩ := te
      cases kind with
      | tuple items => exact descend .tuple (Children.orderedTuple run)
      | fnType => rw [Check.tyAt.eq_def] at run; contradiction
      | range => exact done .range
      | anyTrait =>
        rw [Check.tyAt.eq_def] at run
        simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
        split at run
        · rw [StateT.run_bind,StateT.run_get,pure_bind] at run
          split at run
          · exact done (viaName hit run)
          · contradiction
        · contradiction
      | path p xs =>
        cases xs with
        | nil => exact done (barePath hit run)
        | cons x xs => exact descend .path (Children.orderedPath run)

theorem Inserted.record {k b name} (hit : Inserted key value s t)
    (write : Check.recordBound s b name = .ok (k,t)) : key = k ∧ value = b := by
  by_cases same : key = k
  · subst k
    refine ⟨rfl,?_⟩
    unfold Check.recordBound at write
    dsimp only at write
    repeat' first | split at write | contradiction | cases write
    · exact nomatch hit.absent.symm.trans hit.present
    · have present := hit.present
      simp only [Std.HashMap.get?_insert,beq_self_eq_true,↓reduceIte] at present
      exact (Option.some.inj present).symm
  have eq := ((BodyLimits.recordBound_preserves write).2.1 key same).1
  exact nomatch hit.absent.symm.trans (eq.symm.trans hit.present)

/-- An expression can force another type check before it interns its
own endpoint. Only the latter case identifies the stored expression
with this endpoint, after applying the checked exclusive adjustment. -/
theorem Inserted.endpoint {x adj k} (hit : Inserted key value s t)
    (run : (Check.boundConstAt (d+1) x adj).run s = .ok (k,t)) :
    ∃ v a name, (Check.exprAt d x (some .int)).run (boundStart s) = .ok (v,a) ∧
      Check.recordBound {a with body := s.body} (Check.boundPayload x a.cur adj) name = .ok (k,t) ∧
      Pass.During a t ∧
      (Inserted key value (boundStart s) a ∨
        (a.boundExprs.get? key = none ∧ key = k ∧ value = Check.boundPayload x s.cur adj)) := by
  obtain ⟨v,a,expr,⟨name,write⟩,after,_⟩ := boundVisit run
  refine ⟨v,a,name,expr,write,after,?_⟩
  rcases hit.cut after.bounds with early | last
  · exact .inl ⟨early.absent,early.present⟩
  have late : Inserted key value {a with body := s.body} t := ⟨last.absent,last.present⟩
  have home : a.cur = s.cur := (((Pass.step d).exprAt _ _).progress (b := true) expr).cur
  rw [← home]
  exact .inr ⟨last.absent,late.record write⟩

theorem Inserted.range {lo hi inc} (hit : Inserted key value s t)
    (run : (Check.tyAt d (.mk (.range lo hi inc) loc)).run s = .ok (ty,t)) :
    ∃ n mid l r, d = n+2 ∧ ty = .range l r ∧
      (Check.boundConstAt (n+1) lo false).run s = .ok (l,mid) ∧
      (Check.boundConstAt (n+1) hi (!inc)).run mid = .ok (r,t) ∧
      (Inserted key value s mid ∨ Inserted key value mid t) := by
  cases d with
  | zero => rw [Check.tyAt] at run; contradiction
  | succ d =>
    rw [Check.tyAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,mid,left,rest⟩ := bindRun run
    obtain ⟨_,_,right,last⟩ := bindRun rest
    cases last
    cases d with
    | zero => rw [Check.boundConstAt] at left; contradiction
    | succ n =>
      exact ⟨n,mid,_,_,rfl,rfl,left,right,
        hit.cut (((Pass.step _).boundConstAt _ _).progress (b := true) right).bounds⟩

open BodyHistory.Slots

theorem nestedGood {x} {k : FocusAt true} (path : Nested x te) (ok : Good k te) :
    Good k x := by
  induction path with
  | here => exact ok
  | child node mem _ ih =>
    apply ih
    cases node with
    | tuple => exact ok.ttuple _ mem
    | path => exact ok.tpath _ mem

/-- A direct endpoint inherits the name exclusion of its enclosing
declaration, including when the checked predecessor is a new literal. -/
theorem endpointGood {x : Expr} {adj : Bool} {k : FocusAt true} {u : Nat}
    (ok : Good k x) : Good k (Check.boundPayload x u adj).1 := by
  unfold Check.boundPayload
  split
  · split
    · rcases ok with hole | away
      · contradiction
      right
      intro live
      obtain ⟨n,run⟩ := away live
      refine ⟨n,?_⟩
      rw [BodyLimits.Occurrence.visit] at run ⊢
      exact run
    · exact ok
  · exact ok

end BoundOrigin

open BodyHistory.Slots BoundOrigin in
theorem OutsideDispatch.nestedRange {g m st err} {hist : History g m st}
    {te : TypeExpr} {home lo hi inc sp}
    (outside : OutsideDispatch hist err) (decl : DeclarationType st home te)
    (path : Nested (.mk (.range lo hi inc) sp) te) :
    Good ((ordinaryName err.unit err.span).home home) lo ∧
    Good ((ordinaryName err.unit err.span).home home) hi :=
  (nestedGood path (outside.declaration decl)).trange

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
