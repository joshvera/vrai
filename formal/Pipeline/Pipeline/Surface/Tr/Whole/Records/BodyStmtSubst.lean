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
  genericKey : String → Bool
  cur : Nat
  units : Array Check.SrcUnit
  consts : Std.HashMap String Check.ConstDef
  names : Std.HashMap String Check.TypeName
  resolve : List Ident → Nat × List Ident
  plain : Effects.Subst

def Context.generic (env : Context) (name : String) :=
  env.genericKey (env.units[env.cur]!.pre ++ name)

def genericKey (s : St) (key : String) : Bool :=
  s.genericStructs.contains key || s.genericTypes.contains key

def context (s : St) : Context :=
  ⟨s.tySubst,s.selfTy?,genericKey s,s.cur,s.units,s.consts,s.names,Check.scopedPath.go s s.cur,s.plain⟩

theorem contextEq {s t : St}
    (tables : Log.indexes true t = Log.indexes true s)
    (cur : t.cur = s.cur) (sub : t.tySubst = s.tySubst) (self : t.selfTy? = s.selfTy?) :
    context t = context s := by
  simp only [Log.indexes,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at tables
  obtain ⟨⟨units,consts,names,gs,gt,plain,_,_⟩,_⟩ := tables
  have eq : genericKey t = genericKey s := by
    funext key
    simp only [genericKey,gs,gt]
  have paths : Check.scopedPath.go t s.cur = Check.scopedPath.go s s.cur :=
    funext (Guard.scopeEq units s.cur)
  rw [context,context,cur,sub,self,units,consts,names,eq,paths,plain]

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
  obtain ⟨sub,self,_,cur,units,consts,_,_,_⟩ := after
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

private theorem defined {s : St} {k i} (hit : s.names.get? k = some (.def_ i))
    (x : Ident) (d : Nat) :
    (Check.typeNamedAt (d+1) k x).run s = .ok (.def_ i,s) := by
  rw [Check.typeNamedAt.eq_def]
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range',
    show ([:checkDepth] : Std.Legacy.Range).size = (checkDepth-1)+1 from rfl,List.range'_succ,List.forIn_cons]
  simp only [StateT.run_bind,StateT.run_get,pure_bind,hit]
  simp [StateT.run_modify]
  rw [List.filter_eq_self.mpr (by intros; rfl)]
  rfl

/-- Named lookup can fill the cache before the rest of the annotation
runs. It suffices that this entry survives to the replay state. -/
theorem namedReplay {s u t : St} {k x a d name}
    (decl : s.names.get? k = some name)
    (run : (Check.typeNamedAt d k x).run s = .ok (a,u))
    (later : Pass.Tables u t) (y : Ident) (f : Nat) :
    (Check.typeNamedAt (f+1) k y).run t = .ok (a,t) := by
  cases d with
  | zero => rw [Check.typeNamedAt.eq_def] at run; contradiction
  | succ d =>
    cases name with
    | def_ i =>
      rw [defined decl x d] at run
      cases run
      exact defined (by rw [later.names,decl]) y f
    | alias target home =>
      obtain ⟨effect,_,_,filled⟩ := Pass.aliasRun
        (Pass.step d).bareAliasStepAt (Pass.step d).tyAt run
      have hit := later.cache _ _ (filled target home decl)
      exact Pass.aliasCached (target := target) (i := home)
        (by rw [later.names,(effect.tables rfl).names,decl]) hit y f

inductive Atomic : String → Prop where
  | bool : Atomic "Bool"
  | int : Atomic "Int"
  | nat : Atomic "Nat"
  | self : Atomic "Self"
  | fixed {name t} (hit : Check.bvType? name = some t) : Atomic name

def primitive (s : Option Check.Ty) (name : String) : Option Check.Ty :=
  Check.bvType? name <|> match name with
  | "Bool" => some .bool
  | "Int" => some .int
  | "Nat" => some .nat
  | "Self" => s
  | _ => none

inductive Wrapper : String → (Check.Ty → Check.Ty) → Prop where
  | set : Wrapper "Set" .set
  | seq : Wrapper "Seq" .seq
  | option : Wrapper "Option" .option

/-- A local named lookup runs only after substitution,
generic instantiation and the builtin cases have been ruled out. -/
structure Declared (env : Context) (name : String) : Prop where
  free : env.subst.lookup name = none
  off : env.generic name = false
  ordinary : name ∉ "Self" :: Check.builtinTypes
  width : Check.bvType? name = none

/-- A single remaining identifier after resolving imports takes the
foreign type branch unless the generic registry handles it first. -/
structure Imported (env : Context) (p : _root_.Surface.Path) (home : Nat) (x : Ident) : Prop where
  path : env.resolve p.segments = (home,[x])
  foreignUnit : home ≠ env.cur
  off : env.genericKey (env.units[home]!.pre ++ x.text) = false

structure Instantiates (env : Context) (p : _root_.Surface.Path) (args : List TypeExpr)
    (home : Nat) (x : Ident) : Prop where
  path : env.resolve p.segments = (home,[x])
  free : home = env.cur → args = [] → env.subst.lookup x.text = none
  hit : env.genericKey (env.units[home]!.pre ++ x.text) = true

/-- Check the shared generic index before treating a name
as a builtin. Type parameters take precedence even over Self. -/
inductive Scoped (env : Context) : TypeExpr → Prop where
  | closed {te} (h : ¬ NeedsLookup te) : Scoped env te
  | localName {x : Ident} {sp pos a} (hit : env.subst.lookup x.text = some a) :
      Scoped env (.mk (.path ⟨[x],pos⟩ []) sp)
  | trait {p args sp} : Scoped env (.mk (.anyTrait p args) sp)
  | localPath {a b rest pos sp x args}
      (path : env.resolve (a :: b :: rest) = (env.cur,[x]))
      (child : Scoped env (.mk (.path ⟨[x],pos⟩ args) sp)) :
      Scoped env (.mk (.path ⟨a :: b :: rest,pos⟩ args) sp)
  | inst {p args sp home x} (known : Instantiates env p args home x)
      (children : ∀ y ∈ args, Scoped env y) : Scoped env (.mk (.path p args) sp)
  | imported {a b rest pos sp home x}
      (known : Imported env ⟨a :: b :: rest,pos⟩ home x) :
      Scoped env (.mk (.path ⟨a :: b :: rest,pos⟩ []) sp)
  | declared {x : Ident} {sp pos} (known : Declared env x.text) :
      Scoped env (.mk (.path ⟨[x],pos⟩ []) sp)
  | scalar {x : Ident} {sp pos} (name : Atomic x.text)
      (off : env.generic x.text = false) :
      Scoped env (.mk (.path ⟨[x],pos⟩ []) sp)
  | unary {name loc pos sp wrap x} (kind : Wrapper name wrap)
      (off : env.generic name = false) (child : Scoped env x) :
      Scoped env (.mk (.path ⟨[⟨name,loc⟩],pos⟩ [x]) sp)
  | result {loc pos sp x y} (off : env.generic "Result" = false)
      (builtin : env.names.contains (env.units[env.cur]!.pre ++ "Result") = false)
      (ok : Scoped env x) (failure : Scoped env y) :
      Scoped env (.mk (.path ⟨[⟨"Result",loc⟩],pos⟩ [x,y]) sp)
  | map {loc pos sp x y} (off : env.generic "Map" = false)
      (key : Scoped env x) (value : Scoped env y) :
      Scoped env (.mk (.path ⟨[⟨"Map",loc⟩],pos⟩ [x,y]) sp)
  | range {lo hi incl sp} : Scoped env (.mk (.range lo hi incl) sp)
  | tuple {xs sp} (children : ∀ x ∈ xs, Scoped env x) :
      Scoped env (.mk (.tuple xs) sp)

private theorem single (s : St) (x : Ident) (pos : Span) :
    (Check.scopedPath ⟨[x],pos⟩).run s = .ok ((s.cur,[x]),s) := by
  simp [Check.scopedPath,Check.scopedPath.go]; rfl

private theorem head {α} [Inhabited α] (x : α) (xs : List α) : (x :: xs).head! = x := rfl

theorem localName {s u : St} {x : Ident} {d pos sp a b}
    (hit : s.tySubst.lookup x.text = some a)
    (run : (Check.tyAt d (.mk (.path ⟨[x],pos⟩ []) sp)).run s = .ok (b,u)) : b = a := by
  cases d with
  | zero => rw [Check.tyAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.tyAt.eq_def] at run
    simp only [StateT.run_bind,single,okBind,StateT.run_get,pure_bind,List.length_cons,
      List.length_nil,beq_self_eq_true,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
      List.isEmpty_nil,Bool.and_self,head,hit] at run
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
      unfold generic at off
      dsimp only at off
      simp only [StateT.run_bind,single,okBind,StateT.run_get,pure_bind,List.length_cons,
        List.length_nil,beq_self_eq_true,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
        List.isEmpty_nil,Bool.and_self,head,hit,off] at run
      obtain ⟨text,loc⟩ := x
      dsimp only at name
      cases name
      case fixed t bv =>
        have ne : text ≠ "Self" := by
          rintro rfl
          have miss : Check.bvType? "Self" = none := by simp [Check.bvType?]
          rw [miss] at bv; contradiction
        simp [bv,ne] at run
        cases run
        simp [primitive,bv]
      case self =>
        cases eq : s.selfTy? with
        | none => simp [eq] at run; contradiction
        | some t => simp [eq] at run; cases run; simp [primitive,Check.bvType?]
      all_goals
        simp [Check.bvType?] at run
        cases run; simp [primitive,Check.bvType?]

theorem declaredRun {s u : St} {x : Ident} {pos sp d a}
    (known : Declared (context s) x.text)
    (run : (Check.tyAt d (.mk (.path ⟨[x],pos⟩ []) sp)).run s = .ok (a,u)) :
    (Check.typeNamedAt (d-2) (s.units[s.cur]!.pre ++ x.text) x).run s = .ok (a,u) := by
  obtain ⟨free,off,ordinary,width⟩ := known
  simp only [context,Context.generic,genericKey] at free off
  simp only [Check.builtinTypes,List.mem_cons,List.not_mem_nil,or_false,not_or] at ordinary
  cases d with
  | zero => rw [Check.tyAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.tyAt.eq_def] at run
    simp only [StateT.run_bind,single,okBind,StateT.run_get,pure_bind,List.length_cons,
      List.length_nil,beq_self_eq_true,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
      List.isEmpty_nil,head,free,off,width,beq_eq_false_iff_ne.mpr ordinary.1,
      Bool.and_true] at run
    by_cases result : (x.text == "Result" && !s.names.contains (s.units[s.cur]!.pre ++ x.text)) = true
    · simp only [result,↓reduceIte] at run
      obtain ⟨_,_,arity,_⟩ := bindRun run
      contradiction
    simp only [Bool.eq_false_iff.mpr result,Bool.false_eq_true,↓reduceIte] at run
    split at run <;> try solve | clear run; grind
    all_goals
      cases d with
      | zero => rw [Check.namedTypeAt.eq_def] at run; contradiction
      | succ d =>
        rw [Check.namedTypeAt.eq_def] at run
        exact run

private def fallback (name : String) : Option Check.Ty :=
  match name with
  | "Rational" => some .rational
  | "String" => some .str
  | "Char" => some .char
  | _ => (Check.floatWidth? name).map Check.Ty.float

/-- The static scalar fallback can fail as the mode changes. If it
succeeds, the spelling alone determines the returned type. -/
theorem missingName {s u : St} {d k x a}
    (absent : s.names.get? k = none)
    (run : (Check.typeNamedAt d k x).run s = .ok (a,u)) :
    fallback x.text = some a ∧ u.patternRoles = s.patternRoles := by
  cases d with
  | zero => rw [Check.typeNamedAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.typeNamedAt.eq_def] at run
    dsimp only at run
    rw [Std.Legacy.Range.forIn_eq_forIn_range',
      show ([:checkDepth] : Std.Legacy.Range).size = (checkDepth-1)+1 from rfl,
      List.range'_succ,List.forIn_cons] at run
    obtain ⟨_,_,loop,tail⟩ := bindRun run
    obtain ⟨_,_,step,next⟩ := bindRun loop
    obtain ⟨_,_,read,test⟩ := bindRun step
    cases read
    simp only [absent] at test
    obtain ⟨_,_,key,one⟩ := bindRun test
    cases key
    split at one
    · obtain ⟨opt,_,sr,rest⟩ := bindRun one
      cases opt with
      | none => obtain ⟨_,_,bad,_⟩ := bindRun rest; contradiction
      | some t =>
        cases rest
        cases next; cases tail
        simp only [Check.scalarType?,StateT.run_bind,StateT.run_get,pure_bind,Check.q,Check.unit,
          StateT.run_pure] at sr
        split at sr
        · cases sr
        · obtain ⟨value,state⟩ := Prod.mk.inj (Except.ok.inj sr)
          cases state
          exact ⟨value,rfl⟩
    · obtain ⟨_,_,bad,_⟩ := bindRun one; contradiction

/-- A change to the pattern table during type lookup can only come
from a cache miss on an alias. -/
theorem namedRoleMiss {s u : St} {d k x a}
    (run : (Check.typeNamedAt d k x).run s = .ok (a,u))
    (changed : u.patternRoles ≠ s.patternRoles) :
    ∃ target home, s.names.get? k = some (.alias target home) ∧ s.aliasTys.get? k = none := by
  cases decl : s.names.get? k with
  | none => exact (changed (missingName decl run).2).elim
  | some name =>
    cases d with
    | zero => rw [Check.typeNamedAt.eq_def] at run; contradiction
    | succ d =>
      cases name with
      | def_ i =>
        rw [defined decl x d] at run
        cases run
        exact (changed rfl).elim
      | alias target home =>
        cases hit : s.aliasTys.get? k with
        | none => exact ⟨_,_,rfl,rfl⟩
        | some v =>
          rw [Pass.aliasCached decl hit x d] at run
          cases run
          exact (changed rfl).elim

theorem namedAgree {s t u v : St} {d f k x a b}
    (names : s.names = t.names)
    (left : (Check.typeNamedAt d k x).run s = .ok (a,u))
    (right : (Check.typeNamedAt f k x).run t = .ok (b,v))
    (later : Pass.Tables u t) : a = b := by
  cases decl : s.names.get? k with
  | none =>
    exact Option.some.inj ((missingName decl left).1.symm.trans
      (missingName (by rw [← names,decl]) right).1)
  | some _ =>
    cases f with
    | zero => rw [Check.typeNamedAt.eq_def] at right; contradiction
    | succ f =>
      rw [namedReplay decl left later x f] at right
      exact (Prod.mk.inj (Except.ok.inj right)).1

theorem declaredAgree {s t u v : St} {x : Ident} {pos sp d f a b}
    (known : Declared (context s) x.text) (scope : context s = context t)
    (left : (Check.tyAt d (.mk (.path ⟨[x],pos⟩ []) sp)).run s = .ok (a,u))
    (right : (Check.tyAt f (.mk (.path ⟨[x],pos⟩ []) sp)).run t = .ok (b,v))
    (later : Pass.Tables u t) : a = b := by
  have l := declaredRun known left
  have r := declaredRun (scope ▸ known) right
  have cur : s.cur = t.cur := congrArg Context.cur scope
  have units : s.units = t.units := congrArg Context.units scope
  rw [← cur,← units] at r
  exact namedAgree (congrArg Context.names scope) l r later

/-- A chain of imports can resolve back to the caller's unit. After
resolution this is precisely the unqualified check, including substitution. -/
theorem localPathRun {s : St} {p : _root_.Surface.Path} {args sp d x}
    (resolved : (context s).resolve p.segments = ((context s).cur,[x])) :
    (Check.tyAt d (.mk (.path p args) sp)).run s =
      (Check.tyAt d (.mk (.path ⟨[x],p.span⟩ args) sp)).run s := by
  have path : (Check.scopedPath p).run s = .ok ((s.cur,[x]),s) := by
    change Except.ok (Check.scopedPath.go s s.cur p.segments,s) = _
    rw [show Check.scopedPath.go s s.cur p.segments = (s.cur,[x]) from resolved]
  cases d with
  | zero => rfl
  | succ d =>
    rw [Check.tyAt.eq_def,Check.tyAt.eq_def (d+1)]
    cases h : args.isEmpty <;> cases lookup : s.tySubst.lookup x.text <;>
      cases off : (s.genericStructs.contains (s.units[s.cur]!.pre ++ x.text) ||
        s.genericTypes.contains (s.units[s.cur]!.pre ++ x.text)) <;>
      simp only [StateT.run_bind,path,single,okBind,StateT.run_get,pure_bind,List.length_cons,
        List.length_nil,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,beq_self_eq_true,
        Bool.true_and,h,lookup,off,head]

theorem importedRun {s u : St} {p : _root_.Surface.Path} {sp d a home x}
    (known : Imported (context s) p home x)
    (run : (Check.tyAt d (.mk (.path p []) sp)).run s = .ok (a,u)) :
    (Check.typeNamedAt (d-1) (s.units[home]!.pre ++ x.text) ⟨Check.pathText p,p.span⟩).run s =
      .ok (a,u) := by
  obtain ⟨resolved,away,off⟩ := known
  have path : (Check.scopedPath p).run s = .ok ((home,[x]),s) := by
    change Except.ok (Check.scopedPath.go s s.cur p.segments,s) = _
    rw [show Check.scopedPath.go s s.cur p.segments = _ from resolved]
  have key : (Check.qualify p).run s = .ok (s.units[home]!.pre ++ x.text,s) := by
    unfold Check.qualify
    simp only [StateT.run_bind,path,okBind]
    by_cases h : home = 0 <;> simp [h] <;> rfl
  have ne : home ≠ s.cur := away
  simp only [context,genericKey] at off
  cases d with
  | zero => rw [Check.tyAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.tyAt.eq_def] at run
    simp only [StateT.run_bind,path,okBind,StateT.run_get,pure_bind,List.length_cons,
      List.length_nil,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,head,
      beq_eq_false_iff_ne.mpr ne,Bool.false_and,off,
      show (home != s.cur) = true from bne_iff_ne.mpr ne,List.isEmpty_nil,key] at run
    exact run

theorem importedAgree {s t u v : St} {p : _root_.Surface.Path} {sp d f a b home x}
    (known : Imported (context s) p home x) (scope : context s = context t)
    (left : (Check.tyAt d (.mk (.path p []) sp)).run s = .ok (a,u))
    (right : (Check.tyAt f (.mk (.path p []) sp)).run t = .ok (b,v))
    (later : Pass.Tables u t) : a = b := by
  have l := importedRun known left
  have r := importedRun (scope ▸ known) right
  have units : s.units = t.units := congrArg Context.units scope
  rw [← units] at r
  exact namedAgree (congrArg Context.names scope) l r later

theorem traitRun {s u : St} {p : _root_.Surface.Path} {args sp d a}
    (run : (Check.tyAt d (.mk (.anyTrait p args) sp)).run s = .ok (a,u)) :
    ∃ name, s.plain.lookup (Check.pathText p) = some name ∧
      (Check.typeNamedAt (d-2) (s.units[s.cur]!.pre ++ name) ⟨name,p.span⟩).run s =
        .ok (a,u) := by
  cases d with
  | zero => rw [Check.tyAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.tyAt.eq_def] at run
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
      split at run
      · rename_i name hit
        refine ⟨name,hit,?_⟩
        cases d with
        | zero => rw [Check.namedTypeAt.eq_def] at run; contradiction
        | succ d =>
          rw [Check.namedTypeAt.eq_def] at run
          exact run
      · contradiction
    · contradiction

theorem traitAgree {s t u v : St} {p args sp d f a b}
    (scope : context s = context t)
    (left : (Check.tyAt d (.mk (.anyTrait p args) sp)).run s = .ok (a,u))
    (right : (Check.tyAt f (.mk (.anyTrait p args) sp)).run t = .ok (b,v))
    (later : Pass.Tables u t) : a = b := by
  obtain ⟨x,hit,l⟩ := traitRun left
  obtain ⟨y,found,r⟩ := traitRun right
  have plain : s.plain = t.plain := congrArg Context.plain scope
  rw [plain,found] at hit
  cases hit
  have cur : s.cur = t.cur := congrArg Context.cur scope
  have units : s.units = t.units := congrArg Context.units scope
  rw [← cur,← units] at r
  exact namedAgree (congrArg Context.names scope) l r later

theorem unaryRun {s u : St} {name loc pos sp wrap x d a} (kind : Wrapper name wrap)
    (off : generic s name = false)
    (run : (Check.tyAt d (.mk (.path ⟨[⟨name,loc⟩],pos⟩ [x]) sp)).run s = .ok (a,u)) :
    ∃ t, (Check.tyAt (d-1) x).run s = .ok (t,u) ∧ a = wrap t := by
  cases d with
  | zero => rw [Check.tyAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.tyAt.eq_def] at run
    unfold generic at off
    dsimp only at off
    cases kind <;> simp only [StateT.run_bind,single,okBind,StateT.run_get,
      pure_bind,List.length_cons,List.length_nil,beq_self_eq_true,bne_self_eq_false,
      Bool.false_eq_true,↓reduceIte,List.isEmpty_cons,Bool.and_false,head,off] at run
    all_goals
      simp [Check.bvType?,-bind_pure_comp] at run
      obtain ⟨⟨t,_⟩,child,last⟩ := bindResult run
      cases last
      exact ⟨t,child,rfl⟩

theorem mapRun {s u : St} {loc pos sp x y d a}
    (off : generic s "Map" = false)
    (run : (Check.tyAt d (.mk (.path ⟨[⟨"Map",loc⟩],pos⟩ [x,y]) sp)).run s = .ok (a,u)) :
    ∃ k v m, (Check.tyAt (d-1) x).run s = .ok (k,m) ∧
      (Check.tyAt (d-1) y).run m = .ok (v,u) ∧ a = .map k v := by
  cases d with
  | zero => rw [Check.tyAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.tyAt.eq_def] at run
    unfold generic at off
    dsimp only at off
    simp only [StateT.run_bind,single,okBind,StateT.run_get,
      pure_bind,List.length_cons,List.length_nil,beq_self_eq_true,bne_self_eq_false,
      Bool.false_eq_true,↓reduceIte,List.isEmpty_cons,Bool.and_false,head,off] at run
    simp [Check.bvType?,-bind_pure_comp] at run
    obtain ⟨⟨k,m⟩,key,next⟩ := bindResult run
    obtain ⟨⟨v,_⟩,value,last⟩ := bindResult next
    cases last
    exact ⟨k,v,m,key,value,rfl⟩

/-- The ordinary alias cache and instance cache grow together across
committed suffixes and the earlier components of a replay. -/
structure Caches (s t : St) : Prop where
  tables : Pass.Tables s t
  instances : ∀ k v, s.monoTypes.lookup k = some v → t.monoTypes.lookup k = some v

theorem Caches.trans {s t u : St} (a : Caches s t) (b : Caches t u) : Caches s u :=
  ⟨a.tables.trans b.tables, fun k v h => b.instances k v (a.instances k v h)⟩

theorem Caches.checked {α : Type} {f : Check.M α} {s t a}
    (tables : Pass.Safe f) (log : Log.Safe f) (run : f.run s = .ok (a,t)) : Caches s t :=
  ⟨tables.tables run,(log.run run).instances⟩

theorem Caches.typeRun {d te s t a} (run : (Check.tyAt d te).run s = .ok (a,t)) :
    Caches s t :=
  .checked ((Pass.step d).tyAt _) ((Log.step d).tyAt _) run

theorem Caches.listRun {d s t a} {xs : List TypeExpr}
    (run : (xs.mapM (Check.tyAt d)).run s = .ok (a,t)) : Caches s t :=
  ⟨(Pass.listMap (fun x _ => (Pass.step d).tyAt x true s) (.refl _) run).tables rfl,
   (Log.listMap (fun x _ => (Log.step d).tyAt x true s) (.refl _) run).instances⟩

theorem resultCheck {s u : St} {loc pos sp x y d a}
    (off : generic s "Result" = false)
    (builtin : s.names.contains (s.units[s.cur]!.pre ++ "Result") = false)
    (run : (Check.tyAt d (.mk (.path ⟨[⟨"Result",loc⟩],pos⟩ [x,y]) sp)).run s = .ok (a,u)) :
    ∃ k v m z, (Check.tyAt (d-1) x).run s = .ok (k,m) ∧
      (Check.tyAt (d-1) y).run m = .ok (v,z) ∧ (Check.resultTy k v).run z = .ok (a,u) := by
  cases d with
  | zero => rw [Check.tyAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.tyAt.eq_def] at run
    unfold generic at off
    dsimp only at off
    simp only [StateT.run_bind,single,okBind,StateT.run_get,
      pure_bind,List.length_cons,List.length_nil,beq_self_eq_true,bne_self_eq_false,
      Bool.false_eq_true,↓reduceIte,List.isEmpty_cons,Bool.and_false,head,off] at run
    simp at builtin
    simp [Check.bvType?,builtin,StateT.run_bind,-bind_pure_comp] at run
    obtain ⟨⟨k,m⟩,key,next⟩ := bindResult run
    obtain ⟨⟨v,z⟩,value,last⟩ := bindResult next
    exact ⟨k,v,m,z,key,value,last⟩

theorem resultCached {s : St} {k v a} (hit : s.monoTypes.lookup ("$Result",[k,v]) = some a) :
    (Check.resultTy k v).run s = .ok (a,s) := by
  unfold Check.resultTy
  rw [StateT.run_bind,StateT.run_get,pure_bind,hit]
  rfl

theorem argsAgree {env : Context} {xs : List TypeExpr} {s t u v : St} {d f as bs}
    (ih : ∀ x ∈ xs, ∀ {d f} {s t : St} {u v a b},
      context s = env → context t = env →
      (Check.tyAt d x).run s = .ok (a,u) →
      (Check.tyAt f x).run t = .ok (b,v) → Caches u t → a = b)
    (ls : context s = env) (rs : context t = env)
    (l : (xs.mapM (Check.tyAt d)).run s = .ok (as,u))
    (r : (xs.mapM (Check.tyAt f)).run t = .ok (bs,v))
    (later : Caches u t) : as = bs := by
  induction xs generalizing s t u v as bs with
  | nil => cases l; cases r; rfl
  | cons x xs rest =>
    rw [List.mapM_cons] at l r
    obtain ⟨_,_,a,l⟩ := bindRun l
    obtain ⟨_,_,b,r⟩ := bindRun r
    obtain ⟨_,_,more,lt⟩ := bindRun l
    obtain ⟨_,_,other,rt⟩ := bindRun r
    cases lt; cases rt
    have one := ih x (.head _) ls rs a b ((Caches.listRun more).trans later)
    have next := rest (fun y m => ih y (.tail _ m))
      ((contextAfter a).trans ls) ((contextAfter b).trans rs) more other
      (later.trans (Caches.typeRun b))
    rw [one,next]

theorem genericRun {s u : St} {p : _root_.Surface.Path} {args sp d a home x}
    (known : Instantiates (context s) p args home x)
    (run : (Check.tyAt d (.mk (.path p args) sp)).run s = .ok (a,u)) :
    (Check.instGenericAt (d-1) (s.units[home]!.pre ++ x.text) args sp).run s = .ok (a,u) := by
  obtain ⟨resolved,free,hit⟩ := known
  have path : (Check.scopedPath p).run s = .ok ((home,[x]),s) := by
    change Except.ok (Check.scopedPath.go s s.cur p.segments,s) = _
    rw [show Check.scopedPath.go s s.cur p.segments = _ from resolved]
  simp only [context,genericKey] at free hit
  cases d with
  | zero => rw [Check.tyAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.tyAt.eq_def] at run
    by_cases sub : (home == s.cur && args.isEmpty) = true
    · have both := Bool.and_eq_true_iff.mp sub
      have miss := free (eq_of_beq both.1) (by simpa using both.2)
      simp only [StateT.run_bind,path,okBind,StateT.run_get,pure_bind,List.length_cons,
        List.length_nil,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,head,sub,miss,hit] at run
      exact run
    · simp only [StateT.run_bind,path,okBind,StateT.run_get,pure_bind,List.length_cons,
        List.length_nil,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,head,
        Bool.eq_false_iff.mpr sub,hit] at run
      exact run

theorem instanceArgs {s t : St} {d key args sp v}
    (run : (Check.instGenericAt d key args sp).run s = .ok (v,t)) :
    ∃ tys m, (args.mapM (Check.tyAt (d-1))).run s = .ok (tys,m) ∧
      (Check.instTysAt (d-1) key tys sp).run m = .ok (v,t) := by
  cases d with
  | zero => rw [Check.instGenericAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.instGenericAt.eq_def,StateT.run_bind,StateT.run_get,pure_bind] at run
    dsimp only at run
    split at run <;> obtain ⟨_,_,item,more⟩ := bindRun run
    all_goals try contradiction
    all_goals
      cases item
      split at more
      · obtain ⟨_,_,bad,_⟩ := bindRun more; contradiction
      exact bindRun more

theorem instanceCached {s t : St} {d k xs sp a b}
    (hit : s.monoTypes.lookup (k,xs) = some a)
    (run : (Check.instTysAt d k xs sp).run s = .ok (b,t)) : a = b := by
  cases d with
  | zero => rw [Check.instTysAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.instTysAt.eq_def,StateT.run_bind,StateT.run_get,pure_bind,hit] at run
    cases run; rfl

theorem filledInstance {s t : St} {d k xs sp a}
    (run : (Check.instTysAt d k xs sp).run s = .ok (a,t)) :
    t.monoTypes.lookup (k,xs) = some a := by
  cases d with
  | zero => rw [Check.instTysAt.eq_def] at run; contradiction
  | succ d => exact (Log.instanceRun (locked := true) (Log.step d) run).2

theorem Scoped.agree {env : Context} {te} (h : Scoped env te) {d f} {s t : St} {u v a b}
    (ls : context s = env) (rs : context t = env)
    (left : (Check.tyAt d te).run s = .ok (a,u))
    (right : (Check.tyAt f te).run t = .ok (b,v))
    (later : Caches u t) : a = b := by
  induction h generalizing d f s t u v a b with
  | closed no => exact same no left right
  | localName hit =>
    exact (Annotation.localName (by rw [show s.tySubst = _ from congrArg Context.subst ls]; exact hit) left).trans
      (Annotation.localName (by rw [show t.tySubst = _ from congrArg Context.subst rs]; exact hit) right).symm
  | trait => exact traitAgree (ls.trans rs.symm) left right later.tables
  | @localPath a b rest pos sp x args path _ ih =>
    rw [localPathRun (x := x) (by rw [ls]; exact path)] at left
    rw [localPathRun (x := x) (by rw [rs]; exact path)] at right
    exact ih ls rs left right later
  | @inst p args sp home x known _ ih =>
    have l := genericRun (home := home) (x := x) (by rw [ls]; exact known) left
    have r := genericRun (home := home) (x := x) (by rw [rs]; exact known) right
    have units : s.units = t.units := congrArg Context.units (ls.trans rs.symm)
    rw [← units] at r
    obtain ⟨_,_,as,create⟩ := instanceArgs l
    obtain ⟨_,_,bs,replay⟩ := instanceArgs r
    have progress := Caches.checked ((Pass.step _).instTysAt _ _ _)
      ((Log.step _).instTysAt _ _ _) create
    have eq := argsAgree ih ls rs as bs (progress.trans later)
    have hit := (later.trans (Caches.listRun bs)).instances _ _ (filledInstance create)
    rw [eq] at hit
    exact instanceCached hit replay
  | @imported a b rest pos sp home x known =>
    exact importedAgree (home := home) (x := x) (by rw [ls]; exact known)
      (ls.trans rs.symm) left right later.tables
  | declared known =>
    exact declaredAgree (by rw [ls]; exact known) (ls.trans rs.symm) left right later.tables
  | range => exact rangeAgree (ls.trans rs.symm) left right
  | scalar name off =>
    have l := scalarName name (by rw [show generic s = _ from congrArg Context.generic ls]; exact off) left
    have r := scalarName name (by rw [show generic t = _ from congrArg Context.generic rs]; exact off) right
    cases env
    simp only [context,Context.mk.injEq] at ls rs
    rw [ls.1,ls.2.1] at l
    rw [rs.1,rs.2.1] at r
    exact Option.some.inj (l.trans r.symm)
  | unary kind off _ ih =>
    obtain ⟨_,l,rfl⟩ := unaryRun kind (by rw [show generic s = _ from congrArg Context.generic ls]; exact off) left
    obtain ⟨_,r,rfl⟩ := unaryRun kind (by rw [show generic t = _ from congrArg Context.generic rs]; exact off) right
    rw [ih ls rs l r later]
  | result off builtin _ _ keys values =>
    have known {s : St} (h : context s = env) :
        s.names.contains (s.units[s.cur]!.pre ++ "Result") = false := by
      rw [show s.names = _ from congrArg Context.names h,
        show s.units = _ from congrArg Context.units h,show s.cur = _ from congrArg Context.cur h]
      exact builtin
    obtain ⟨_,_,_,_,kl,vl,rl⟩ := resultCheck
      (by rw [show generic s = _ from congrArg Context.generic ls]; exact off) (known ls) left
    obtain ⟨_,_,_,_,kr,vr,rr⟩ := resultCheck
      (by rw [show generic t = _ from congrArg Context.generic rs]; exact off) (known rs) right
    have post := Caches.checked (Pass.Safe.resultTy _ _) (Log.Safe.resultTy _ _) rl
    have key := keys ls rs kl kr ((Caches.typeRun vl).trans (post.trans later))
    have val := values ((contextAfter kl).trans ls) ((contextAfter kr).trans rs) vl vr
      (post.trans (later.trans (Caches.typeRun kr)))
    have replay := later.trans ((Caches.typeRun kr).trans (Caches.typeRun vr))
    have hit := replay.instances _ _ (Log.resultRun (locked := true) rl).2
    rw [key,val] at hit
    rw [resultCached hit] at rr
    exact (Prod.mk.inj (Except.ok.inj rr)).1
  | map off _ _ keys values =>
    obtain ⟨_,_,_,kl,vl,rfl⟩ := mapRun (by rw [show generic s = _ from congrArg Context.generic ls]; exact off) left
    obtain ⟨_,_,_,kr,vr,rfl⟩ := mapRun (by rw [show generic t = _ from congrArg Context.generic rs]; exact off) right
    have keyPost := Caches.typeRun vl
    have valuePre := Caches.typeRun kr
    rw [keys ls rs kl kr (keyPost.trans later),values ((contextAfter kl).trans ls)
      ((contextAfter kr).trans rs) vl vr (later.trans valuePre)]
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
        exact argsAgree ih ls rs l r later

/-! Coverage uses the checker fuel because the generic path takes two
steps before checking its arguments. Only successful runs need a case. -/
section Coverage
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

private theorem emptyArgs {s u : St} {name loc pos sp a d}
    (off : (context s).generic name = false) (free : s.tySubst.lookup name = none)
    (run : (Check.tyAt (d+1) (.mk (.path ⟨[⟨name,loc⟩],pos⟩ []) sp)).run s = .ok (a,u)) :
    Scoped (context s) (.mk (.path ⟨[⟨name,loc⟩],pos⟩ []) sp) := by
  cases width : Check.bvType? name with
  | some _ => exact .scalar (.fixed width) off
  | none =>
    by_cases ordinary : name ∈ "Self" :: Check.builtinTypes
    case neg => exact .declared ⟨free,off,ordinary,width⟩
    simp only [Check.builtinTypes,List.mem_cons,List.not_mem_nil,or_false] at ordinary
    have miss : generic s name = false := off
    unfold generic at miss
    dsimp only at miss
    rcases ordinary with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .scalar .self off
    · exact .scalar .bool off
    · exact .scalar .int off
    · exact .scalar .nat off
    all_goals
      rw [Check.tyAt.eq_def] at run
      simp only [StateT.run_bind,single,okBind,StateT.run_get,pure_bind,List.length_cons,
        List.length_nil,beq_self_eq_true,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
        List.isEmpty_nil,Bool.and_self,head,free,miss,width] at run
      simp [Check.bad,Check.err,StateT.run_bind] at run
      contradiction

private def Covered (d : Nat) :=
  ∀ {s u : St} {te a}, (Check.tyAt d te).run s = .ok (a,u) → Scoped (context s) te

private theorem moreArgs {s u : St} {name loc pos sp a d x xs} (ih : Covered d)
    (off : (context s).generic name = false)
    (run : (Check.tyAt (d+1) (.mk (.path ⟨[⟨name,loc⟩],pos⟩ (x :: xs)) sp)).run s = .ok (a,u)) :
    Scoped (context s) (.mk (.path ⟨[⟨name,loc⟩],pos⟩ (x :: xs)) sp) := by
  have miss : generic s name = false := off
  unfold generic at miss
  dsimp only at miss
  rw [Check.tyAt.eq_def] at run
  simp only [StateT.run_bind,single,okBind,StateT.run_get,pure_bind,List.length_cons,
    List.length_nil,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    List.isEmpty_cons,Bool.and_false,head,miss] at run
  split at run
  · obtain ⟨_,_,arity,_⟩ := bindRun run
    simp [Check.bad,Check.err] at arity
    contradiction
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  by_cases result : (name == "Result" && !s.names.contains (s.units[s.cur]!.pre ++ name)) = true
  · simp only [result,↓reduceIte] at run
    obtain ⟨_,_,arity,inner⟩ := bindRun run
    split at arity
    · rename_i count
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj (eq_of_beq count))
      cases arity
      obtain ⟨_,_,first,more⟩ := bindRun inner
      obtain ⟨_,_,second,_⟩ := bindRun more
      obtain ⟨same,absent⟩ := Bool.and_eq_true_iff.mp result
      have eq := eq_of_beq same
      subst name
      refine .result off (by simpa [context] using absent) (ih first) ?_
      rw [← contextAfter first]
      exact ih second
    · contradiction
  simp only [Bool.eq_false_iff.mpr result,Bool.false_eq_true,↓reduceIte] at run
  split at run <;> try contradiction
  all_goals
    obtain ⟨_,_,arity,inner⟩ := bindRun run
    split at arity <;> try contradiction
  all_goals
    rename_i count
    cases arity
    obtain ⟨_,_,first,more⟩ := bindRun inner
  · have eq : xs = [] := by simpa using count
    subst xs; exact .unary .set off (ih first)
  · have eq : xs = [] := by simpa using count
    subst xs; exact .unary .seq off (ih first)
  · have eq : xs = [] := by simpa using count
    subst xs; exact .unary .option off (ih first)
  · obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj (eq_of_beq count))
    obtain ⟨_,_,second,_⟩ := bindRun more
    refine .map off (ih first) ?_
    rw [← contextAfter first]
    exact ih second

private theorem resolveOne {s u : St} {p : _root_.Surface.Path} {args sp d a}
    (run : (Check.tyAt (d+1) (.mk (.path p args) sp)).run s = .ok (a,u)) :
    ∃ home x, (context s).resolve p.segments = (home,[x]) := by
  obtain ⟨home,rest,h⟩ : ∃ home rest, (context s).resolve p.segments = (home,rest) :=
    ⟨_,_,rfl⟩
  by_cases len : rest.length = 1
  · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨_,_,h⟩
  have path : (Check.scopedPath p).run s = .ok ((home,rest),s) := by
    change Except.ok (Check.scopedPath.go s s.cur p.segments,s) = _
    rw [show Check.scopedPath.go s s.cur p.segments = _ from h]
  rw [Check.tyAt.eq_def] at run
  simp only [StateT.run_bind,path,okBind,show (rest.length != 1) = true from bne_iff_ne.mpr len,
    ↓reduceIte] at run
  obtain ⟨_,bad,_⟩ := bindResult run
  contradiction

private theorem importedArgs {s u : St} {p : _root_.Surface.Path} {args sp d a home x}
    (known : Imported (context s) p home x)
    (run : (Check.tyAt (d+1) (.mk (.path p args) sp)).run s = .ok (a,u)) : args = [] := by
  obtain ⟨resolved,away,off⟩ := known
  have path : (Check.scopedPath p).run s = .ok ((home,[x]),s) := by
    change Except.ok (Check.scopedPath.go s s.cur p.segments,s) = _
    rw [show Check.scopedPath.go s s.cur p.segments = _ from resolved]
  have ne : home ≠ s.cur := away
  simp only [context,genericKey] at off
  cases args with
  | nil => rfl
  | cons arg args =>
    rw [Check.tyAt.eq_def] at run
    simp only [StateT.run_bind,path,okBind,StateT.run_get,pure_bind,List.length_cons,
      List.length_nil,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,head,
      Bool.and_false,off,show (home != s.cur) = true from bne_iff_ne.mpr ne,List.isEmpty_cons] at run
    obtain ⟨_,bad,_⟩ := bindResult run
    contradiction

private theorem coveredArgs {d xs s ts u} (ih : Covered d)
    (run : (List.mapM (Check.tyAt d) xs).run s = .ok (ts,u)) :
    ∀ x ∈ xs, Scoped (context s) x := by
  induction xs generalizing s ts u with
  | nil => simp
  | cons x xs rest =>
    rw [List.mapM_cons] at run
    obtain ⟨_,_,first,more⟩ := bindRun run
    obtain ⟨_,_,others,_⟩ := bindRun more
    rw [List.forall_mem_cons]
    exact ⟨ih first,by rw [← contextAfter first]; exact rest others⟩

private theorem onPath {s u : St} {p : _root_.Surface.Path} {args sp d a}
    (ih : ∀ j < d+1, Covered j)
    (run : (Check.tyAt (d+1) (.mk (.path p args) sp)).run s = .ok (a,u)) :
    Scoped (context s) (.mk (.path p args) sp) := by
  obtain ⟨home,x,resolved⟩ := resolveOne run
  have liftLocal (path : (context s).resolve p.segments = ((context s).cur,[x]))
      (child : Scoped (context s) (.mk (.path ⟨[x],p.span⟩ args) sp)) :
      Scoped (context s) (.mk (.path p args) sp) := by
    obtain ⟨segments,pos⟩ := p
    match segments with
    | [] => simp [context,Check.scopedPath.go] at path
    | [y] =>
      simp [context,Check.scopedPath.go] at path
      cases path
      exact child
    | _ :: _ :: _ => exact .localPath path child
  by_cases sub : home = s.cur ∧ args = [] ∧ (s.tySubst.lookup x.text).isSome
  · obtain ⟨rfl,rfl,hit⟩ := sub
    obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp hit
    exact liftLocal resolved (.localName found)
  have free : home = s.cur → args = [] → s.tySubst.lookup x.text = none := by
    intro same empty
    cases h : s.tySubst.lookup x.text with
    | none => rfl
    | some _ => exact (sub ⟨same,empty,by rw [h]; rfl⟩).elim
  cases active : (context s).genericKey ((context s).units[home]!.pre ++ x.text) with
  | true =>
    have known : Instantiates (context s) p args home x := ⟨resolved,free,active⟩
    obtain ⟨_,_,checked,_⟩ := instanceArgs (genericRun known run)
    exact .inst known (coveredArgs (ih _ (by omega)) checked)
  | false =>
    by_cases localUnit : home = s.cur
    · subst home
      apply liftLocal resolved
      rw [localPathRun (x := x) resolved] at run
      obtain ⟨name,loc⟩ := x
      cases args with
      | nil => exact emptyArgs active (free rfl rfl) run
      | cons _ _ => exact moreArgs (ih d (by omega)) active run
    · have known : Imported (context s) p home x := ⟨resolved,localUnit,active⟩
      have eq := importedArgs known run
      subst args
      obtain ⟨segments,pos⟩ := p
      match segments with
      | [] => simp [context,Check.scopedPath.go] at resolved
      | [_] =>
        simp [context,Check.scopedPath.go] at resolved
        exact (localUnit resolved.1.symm).elim
      | _ :: _ :: _ => exact .imported known

theorem checked {d s u te a} (run : (Check.tyAt d te).run s = .ok (a,u)) :
    Scoped (context s) te := by
  induction d using Nat.strongRecOn generalizing s u te a with
  | ind d ih =>
    cases d with
    | zero => rw [Check.tyAt.eq_def] at run; contradiction
    | succ d =>
      obtain ⟨kind,sp⟩ := te
      cases kind with
      | path => exact onPath (fun j lt => fun {_ _ _ _} => ih j lt) run
      | anyTrait => exact .trait
      | range => exact .range
      | fnType => rw [Check.tyAt.eq_def] at run; contradiction
      | tuple xs =>
        rw [Check.tyAt.eq_def] at run
        obtain ⟨_,_,args,_⟩ := bindRun run
        exact .tuple (coveredArgs (d := d) (fun {_ _ _ _} => ih d (by omega)) args)

end Coverage

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Annotation
