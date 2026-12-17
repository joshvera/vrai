import Pipeline.Surface.Tr.Whole.Records.BodyStmtCost
import Pipeline.Surface.Tr.Whole.Records.BodyBindings

/-! F0019, #440. Recover the source side of every action let from the
head equation and its own successful suffix scan. No second probe is
run on the state after an unsuccessful action lookup. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open BodyLimits (RequestRoots)

variable {st : St} {rs : RequestRoots st} {b z m : St} {c : Cx} {Γ : TyEnv}
  {n d : Nat} {e tail : SExpr} {p : Pattern} {ann : Ann} {s : Span} {xs : List SStmt}

theorem StmtReached.choiceRead (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true d b (.let_ p ann e s :: xs) tail n Γ c)
    (draw : Draw p e) : c.annNoNat ann = .ok () := by
  obtain ⟨_,one,path,fn,a,arg,sp,rfl,name⟩ := draw
  have seen := here.path.scanned selected here.scan
  have key : Check.pathText ⟨[one],path⟩ = "one_of" := by simp [Check.pathText,name]
  have ok := (seen.oneOf key).2
  cases ann <;> exact ok

/-- The annotation may change the checker state. A failed action
probe may change it again before the RHS check. -/
private def probeLet (d : Nat) (p : Pattern) (e : SExpr) (want : Option Check.Ty) :
    Check.M Unit := do
  if let some call ← Check.actionCallAt d e then
    Check.addStep call.key
    if let .mk (.path name) _ := p then
      Check.bind (Check.pathText name) call.state ((← get).plainReturns.getD call.key .none)
      return
    if (Check.tupleTys? call.state).isNone then Check.err p.sp "a step binds a name"
    Check.bind "(step)" call.state
    Check.letPatternAt d p call.state ((← get).plainReturns.getD call.key .none)
    return
  let v ← Check.exprAt d e want
  Check.letPatternAt d p v.ty v.plain

private theorem probeCases {w u} (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,u))
    (h : (probeLet d p e w).run u = .ok ((),m)) :
    (∃ t, StepRhs d b m p ann e w t) ∨ (∃ call z, Probe d b ann e w (some call) z) := by
  unfold probeLet at h
  obtain ⟨call,z,probe,rest⟩ := bindRun h
  cases call with
  | none =>
    obtain ⟨v,a,expr,pat⟩ := bindRun rest
    exact .inl ⟨v.ty,z,v,a,⟨u,read,probe⟩,expr,rfl,pat⟩
  | some call => exact .inr ⟨call,z,u,read,probe⟩

private theorem ordinaryProbe
    (seen : BodyLimits.BlockScan (scanCx c) true n (.let_ p ann e s :: xs) tail)
    (head : (Check.stepStmtAt (d+1) (.let_ p ann e s)).run b = .ok ((),m))
    (plain : ¬ Draw p e) :
    ∃ w u, (ann.mapM (Check.tyAt d)).run b = .ok (w,u) ∧
      (probeLet d p e w).run u = .ok ((),m) := by
  rw [Check.stepStmtAt] at head
  obtain ⟨w,u,read,h⟩ := bindRun head
  refine ⟨w,u,read,?_⟩
  dsimp only at h
  generalize he : e.k = kind at h
  split at h
  · rename_i path fn args
    split at h
    · rename_i one
      obtain ⟨_,_,_,set⟩ := bindRun h
      split at set
      · have key := eq_of_beq one
        obtain ⟨x,pos,rfl,name⟩ := oneOfPath key
        obtain ⟨_,sp⟩ := e
        cases he
        have simple := (seen.oneOf key).1
        apply False.elim
        refine plain ⟨?_,x,pos,fn,_,_,sp,rfl,name⟩
        unfold BodyLimits.simple at simple
        split at simple
        · exact ⟨_,_,_,rfl⟩
        · contradiction
      · contradiction
    · exact h
  · exact h

/-- A non-path result checks its actual pattern after the step slot.
The origin list alone would forget whether the pattern check succeeded. -/
theorem destructRun {call : Check.ActionCall} {a u w}
    (seen : BodyLimits.BlockScan (scanCx c) true n (.let_ p ann e s :: xs) tail)
    (head : (Check.stepStmtAt (d+1) (.let_ p ann e s)).run b = .ok ((),m))
    (plain : ¬ Draw p e) (miss : ∀ q pos, p ≠ .mk (.path q) pos)
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,a))
    (probe : (Check.actionCallAt d e).run a = .ok (some call,z))
    (edge : (Check.addStep call.key).run z = .ok ((),u)) :
    (Check.letPatternAt d p call.state (u.plainReturns.getD call.key .none)).run
      (BodyBindings.push u ⟨.step,call.state,.none⟩) = .ok ((),m) := by
  obtain ⟨_,_,annot,run⟩ := ordinaryProbe seen head plain
  rw [read] at annot
  cases annot
  unfold probeLet at run
  obtain ⟨_,_,found,next⟩ := bindRun run
  rw [probe] at found
  cases found
  obtain ⟨_,_,add,rest⟩ := bindRun next
  rw [edge] at add
  cases add
  dsimp only at rest
  split at rest
  · exact False.elim (miss _ _ rfl)
  split at rest
  · contradiction
  obtain ⟨_,_,slot,body⟩ := bindRun rest
  cases slot
  rw [StateT.run_bind,StateT.run_get,pure_bind] at body
  obtain ⟨_,_,pat,last⟩ := bindRun body
  cases last
  exact pat

/-- A choice binds the actual element type and only after the set
has been checked. The checker also rejects a named argument here. -/
theorem choiceRun {x one : Ident} {path pat fn pos a arg sp}
    (name : one.text = "one_of")
    (head : (Check.stepStmtAt (d+1) (.let_ (.mk (.path ⟨[x],path⟩) pat) ann
      (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk a arg]) sp) s)).run b = .ok ((),m)) :
    a = none ∧ ∃ w z v u t, (ann.mapM (Check.tyAt d)).run b = .ok (w,z) ∧
      (Check.exprAt d arg (w.map Check.Ty.set)).run z = .ok (v,u) ∧ v.ty = .set t ∧
      (Check.bind x.text t).run u = .ok ((),m) := by
  rw [Check.stepStmtAt] at head
  obtain ⟨w,z,read,h⟩ := bindRun head
  have key : Check.pathText ⟨[one],pos⟩ = "one_of" := by simp [Check.pathText,name]
  simp only [_root_.Surface.Expr.k,key,beq_self_eq_true,↓reduceIte] at h
  obtain ⟨_,_,ok,set⟩ := bindRun h
  cases a with
  | some _ => contradiction
  | none =>
    cases ok
    obtain ⟨v,u,test,result⟩ := bindRun set
    split at result
    · rename_i t ty
      cases result
      exact ⟨rfl,w,z,v,u,t,read,test,ty,by simp [Check.pathText]; rfl⟩
    · obtain ⟨_,_,_,bad⟩ := bindRun result
      contradiction

/-- Induction step for the three constructors of StepChild. Only
the children at the actual source sites remain. The ordinary cases
spend two units including the annotation wrapper. -/
theorem StmtReached.letCases {P : Pattern → SExpr → Nat → Prop}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (head : (Check.stepStmtAt (d+1) (.let_ p ann e s)).run b = .ok ((),m))
    (value : ∀ j w t, n = j+2 → xs.length < j → ¬ Draw p e →
      StepRhs d b m p ann e w t → P p e (j+2))
    (bound : ∀ j w call z, n = j+2 → xs.length < j → ¬ Draw p e →
      Probe d b ann e w (some call) z → P p e (j+2))
    (choice : ∀ j (x one : Ident) path pat pos fn arg sp w z v u t,
      n = j+1 → xs.length < j → one.text = "one_of" →
      p = .mk (.path ⟨[x],path⟩) pat →
      e = .mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk none arg]) sp →
      (ann.mapM (Check.tyAt d)).run b = .ok (w,z) →
      (Check.exprAt d arg (w.map Check.Ty.set)).run z = .ok (v,u) → v.ty = .set t →
      (Check.bind x.text t).run u = .ok ((),m) → P p e (j+1)) : P p e n := by
  by_cases draw : Draw p e
  · obtain ⟨⟨x,path,pat,rfl⟩,one,pos,fn,a,arg,sp,rfl,name⟩ := draw
    obtain ⟨rfl,w,z,v,u,t,read,set,ty,write⟩ := choiceRun name head
    have budget := here.budget
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt budget))
    exact choice j x one path pat pos fn arg sp w z v u t rfl
      (Nat.lt_of_succ_lt_succ budget) name rfl rfl read set ty write
  · obtain ⟨j,rfl,room⟩ := here.letRoom selected draw
    obtain ⟨w,_,read,run⟩ := ordinaryProbe (here.path.scanned selected here.scan) head draw
    rcases probeCases read run with ⟨t,rhs⟩ | ⟨call,z,probe⟩
    · exact value j w t rfl room draw rhs
    · exact bound j w call z rfl room draw probe

/-- Only methods and calls inspect action declarations. -/
def NonCall (e : SExpr) : Prop := match e.k with
  | .method .. | .call .. => False
  | _ => True

theorem NonCall.negative (h : NonCall e) (c : Cx) : calledAction c e = none := by
  obtain ⟨k,_⟩ := e
  cases k <;> first | rfl | exact False.elim h

theorem NonCall.noProbe {w call} (h : NonCall e)
    (probe : Probe d b ann e w (some call) z) : False := by
  obtain ⟨u,_,run⟩ := probe
  cases d with
  | zero => rw [Check.actionCallAt.eq_1] at run; contradiction
  | succ d =>
    rw [Check.actionCallAt.eq_def] at run
    dsimp only at run
    unfold NonCall at h
    split at run <;> first
      | (rename_i eq; rw [eq] at h; exact h)
      | cases run

theorem Rhs.unannotated {w t} (h : Rhs d b m p none e w t) : w = none := by
  obtain ⟨_,_,_,read,_⟩ := h.checked
  cases read
  rfl

theorem StepRhs.unannotated {w t} (h : StepRhs d b m p none e w t) : w = none := by
  obtain ⟨_,_,_,⟨_,read,_⟩,_⟩ := h
  cases read
  rfl

/-- A simple unannotated value binder has no lookup obligations,
regardless of the syntax of its RHS. -/
theorem Rhs.nameReads {w t τ} (h : Rhs d b m p none e w t) (name : Simple p) :
    ValueReads c p none e tail w t τ := by
  rw [h.unannotated]
  exact ⟨rfl,fun complex => False.elim (complex name)⟩

/-- The corresponding action binder only needs the non-call shape.
Neither proof restricts the spelling or freshness of the name. -/
theorem NonCall.nameReads (rhs : NonCall e) (name : Simple p) :
    StepReads d b m c p none e := by
  constructor
  · intro _; rfl
  · intro _ w t h
    exact ⟨rhs.negative c,by rw [h.unannotated]; rfl,fun complex => False.elim (complex name)⟩
  · intro _ _ _ _ probe
    exact False.elim (rhs.noProbe probe)

theorem StmtReached.drawReads (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (draw : Draw p e) : StepReads d b m c p ann e :=
  ⟨here.choiceRead selected,fun h => False.elim (h draw),fun h => False.elim (h draw)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
