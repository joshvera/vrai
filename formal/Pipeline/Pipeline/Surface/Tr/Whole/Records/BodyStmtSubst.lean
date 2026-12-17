import Pipeline.Surface.Tr.Whole.Records.CheckerExpr
import Pipeline.Surface.Tr.Whole.Records.BodyStmtAnnotation
import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogStep

/-! F0019, #440. A local type substitution wins before generic, builtin
and nominal lookup. Sequential tuple components retain that environment. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Annotation
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory

def generic (s : St) (name : String) : Bool :=
  let key := s.units[s.cur]!.pre ++ name
  s.genericStructs.contains key || s.genericTypes.contains key

structure Context where
  subst : List (String × Check.Ty)
  self : Option Check.Ty
  generic : String → Bool
  cur : Nat
  units : Array Check.SrcUnit
  consts : Std.HashMap String Check.ConstDef

def context (s : St) : Context :=
  ⟨s.tySubst,s.selfTy?,generic s,s.cur,s.units,s.consts⟩

theorem contextEq {s t : St}
    (tables : Log.indexes true t = Log.indexes true s)
    (cur : t.cur = s.cur) (sub : t.tySubst = s.tySubst) (self : t.selfTy? = s.selfTy?) :
    context t = context s := by
  simp only [Log.indexes,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at tables
  obtain ⟨units,consts,_,gs,gt,_⟩ := tables
  have eq : generic t = generic s := by
    funext name
    simp only [generic,cur,units,gs,gt]
  rw [context,context,cur,sub,self,units,consts,eq]

theorem contextAfter {d x s a u} (run : (Check.tyAt d x).run s = .ok (a,u)) :
    context u = context s := by
  have log := ((Log.step d).tyAt _).run run
  have eff := ((Pass.step d).tyAt _).progress (b := true) run
  exact contextEq log.tables eff.cur log.subst log.self

theorem boundAfter {d x dec s a u} (run : (Check.boundConstAt d x dec).run s = .ok (a,u)) :
    context u = context s := by
  have log := ((Log.step d).boundConstAt _ _).run run
  have eff := ((Pass.step d).boundConstAt _ _).progress (b := true) run
  exact contextEq log.tables eff.cur log.subst log.self

/-- Bound identity uses the import graph and constant table as well as
the lexical type environment. Cache payloads and spans may differ. -/
theorem boundAgree {d f x dec s t a b u v} (eq : context s = context t)
    (left : (Check.boundConstAt d x dec).run s = .ok (a,u))
    (right : (Check.boundConstAt f x dec).run t = .ok (b,v)) : a = b := by
  have after := (boundAfter left).trans (eq.trans (boundAfter right).symm)
  simp only [context,Context.mk.injEq] at after
  obtain ⟨sub,self,_,cur,units,consts⟩ := after
  rw [endpoint left,endpoint right,cur,boundIdentity _ units consts sub self]

theorem rangeAgree {d f lo hi incl sp s t a b u v} (eq : context s = context t)
    (left : (Check.tyAt d (.mk (.range lo hi incl) sp)).run s = .ok (a,u))
    (right : (Check.tyAt f (.mk (.range lo hi incl) sp)).run t = .ok (b,v)) : a = b := by
  cases d with
  | zero => rw [Check.tyAt.eq_def] at left; contradiction
  | succ d =>
    cases f with
    | zero => rw [Check.tyAt.eq_def] at right; contradiction
    | succ f =>
      rw [Check.tyAt.eq_def] at left right
      obtain ⟨_,_,ll,lr⟩ := bindRun left
      obtain ⟨_,_,rl,rr⟩ := bindRun right
      obtain ⟨_,_,lh,lt⟩ := bindRun lr
      obtain ⟨_,_,rh,rt⟩ := bindRun rr
      cases lt; cases rt
      have next := (boundAfter ll).trans (eq.trans (boundAfter rl).symm)
      rw [boundAgree eq ll rl,boundAgree next lh rh]

inductive Atomic : String → Prop where
  | bool : Atomic "Bool"
  | int : Atomic "Int"
  | nat : Atomic "Nat"
  | self : Atomic "Self"

def primitive (s : Option Check.Ty) : String → Option Check.Ty
  | "Bool" => some .bool
  | "Int" => some .int
  | "Nat" => some .nat
  | "Self" => s
  | _ => none

/-- Check the shared generic index before treating a name
as a builtin. Type parameters take precedence even over Self. -/
inductive Scoped (env : Context) : TypeExpr → Prop where
  | closed {te} (h : ¬ NeedsLookup te) : Scoped env te
  | localName {x : Ident} {sp pos a} (hit : env.subst.lookup x.text = some a) :
      Scoped env (.mk (.path ⟨[x],pos⟩ []) sp)
  | scalar {x : Ident} {sp pos} (name : Atomic x.text)
      (off : env.generic x.text = false) :
      Scoped env (.mk (.path ⟨[x],pos⟩ []) sp)
  | range {lo hi incl sp} : Scoped env (.mk (.range lo hi incl) sp)
  | tuple {xs sp} (children : ∀ x ∈ xs, Scoped env x) :
      Scoped env (.mk (.tuple xs) sp)

theorem localName {s u : St} {x : Ident} {d pos sp a b}
    (hit : s.tySubst.lookup x.text = some a)
    (run : (Check.tyAt d (.mk (.path ⟨[x],pos⟩ []) sp)).run s = .ok (b,u)) : b = a := by
  cases d with
  | zero => rw [Check.tyAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.tyAt.eq_def] at run
    have path : (Check.scopedPath ⟨[x],pos⟩).run s = .ok ((s.cur,[x]),s) := by
      clear run; simp [Check.scopedPath,Check.scopedPath.go]; rfl
    simp only [StateT.run_bind,path,okBind,StateT.run_get,pure_bind,List.length_cons,
      List.length_nil,beq_self_eq_true,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
      List.isEmpty_nil,Bool.and_self,show [x].head! = x from rfl,hit] at run
    cases run
    rfl

theorem scalarName {s u : St} {x : Ident} {d pos sp b}
    (name : Atomic x.text) (off : generic s x.text = false)
    (run : (Check.tyAt d (.mk (.path ⟨[x],pos⟩ []) sp)).run s = .ok (b,u)) :
    some b = (s.tySubst.lookup x.text <|> primitive s.selfTy? x.text) := by
  cases hit : s.tySubst.lookup x.text with
  | some a => rw [localName hit run]; rfl
  | none =>
    cases d with
    | zero => rw [Check.tyAt.eq_def] at run; contradiction
    | succ d =>
      rw [Check.tyAt.eq_def] at run
      have path : (Check.scopedPath ⟨[x],pos⟩).run s = .ok ((s.cur,[x]),s) := by
        clear run; simp [Check.scopedPath,Check.scopedPath.go]; rfl
      unfold generic at off
      dsimp only at off
      simp only [StateT.run_bind,path,okBind,StateT.run_get,pure_bind,List.length_cons,
        List.length_nil,beq_self_eq_true,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
        List.isEmpty_nil,Bool.and_self,show [x].head! = x from rfl,hit,off] at run
      obtain ⟨text,loc⟩ := x
      dsimp only at name
      cases name
      case self =>
        cases eq : s.selfTy? with
        | none => simp [eq] at run; contradiction
        | some t => simp [eq] at run; cases run; rfl
      all_goals
        simp [Check.bvType?] at run
        cases run; rfl

theorem Scoped.agree {env : Context} {te} (h : Scoped env te) {d f} {s t : St} {u v a b}
    (ls : context s = env) (rs : context t = env)
    (left : (Check.tyAt d te).run s = .ok (a,u))
    (right : (Check.tyAt f te).run t = .ok (b,v)) : a = b := by
  induction h generalizing d f s t u v a b with
  | closed no => exact same no left right
  | localName hit =>
    exact (Annotation.localName (by rw [show s.tySubst = _ from congrArg Context.subst ls]; exact hit) left).trans
      (Annotation.localName (by rw [show t.tySubst = _ from congrArg Context.subst rs]; exact hit) right).symm
  | range => exact rangeAgree (ls.trans rs.symm) left right
  | scalar name off =>
    have l := scalarName name (by rw [show generic s = _ from congrArg Context.generic ls]; exact off) left
    have r := scalarName name (by rw [show generic t = _ from congrArg Context.generic rs]; exact off) right
    cases env
    simp only [context,Context.mk.injEq] at ls rs
    rw [ls.1,ls.2.1] at l
    rw [rs.1,rs.2.1] at r
    exact Option.some.inj (l.trans r.symm)
  | @tuple xs sp children ih =>
    cases d with
    | zero => rw [Check.tyAt.eq_def] at left; contradiction
    | succ d =>
      cases f with
      | zero => rw [Check.tyAt.eq_def] at right; contradiction
      | succ f =>
        rw [Check.tyAt.eq_def] at left right
        obtain ⟨as,_,l,lt⟩ := bindRun left
        obtain ⟨bs,_,r,rt⟩ := bindRun right
        cases lt; cases rt
        apply congrArg Check.Ty.tuple
        clear children left right
        induction xs generalizing s t u v as bs with
        | nil => cases l; cases r; rfl
        | cons x xs rest =>
          rw [List.mapM_cons] at l r
          obtain ⟨_,_,a,l⟩ := bindRun l
          obtain ⟨_,_,b,r⟩ := bindRun r
          obtain ⟨_,_,more,lt⟩ := bindRun l
          obtain ⟨_,_,other,rt⟩ := bindRun r
          cases lt; cases rt
          have one := ih x (.head _) ls rs a b
          have next := rest (fun y m => ih y (.tail _ m))
            ((contextAfter a).trans ls)
            ((contextAfter b).trans rs) _ _ more other
          rw [one,next]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Annotation
