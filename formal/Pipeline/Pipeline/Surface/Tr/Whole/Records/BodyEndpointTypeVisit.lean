import Pipeline.Surface.Tr.Whole.Records.BodyEndpointFill

/-! F0019, #440. Follow an ordinary type-slot write through the exact
argument visits of a type. A result allocation cannot write a slot.
A generic declaration can, after its arguments have finished. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory NamedDispatch NamedDispatch.HeaderName
open _root_.Surface.Check (St)
open BoundOrigin (resultTables)

variable {s a b z : St} {d u : Nat} {t loc : Span} {te : TypeExpr} {ty : Check.Ty}
  {args : List TypeExpr} {tys : List Check.Ty}

theorem Written.cut (hit : Written u t s z) (mid : St) :
    Written u t s mid ∨ Written u t mid z := by
  by_cases vacant : mid.tyAt.get? (u,t.lo,t.hi) = none
  · exact .inr ⟨vacant,hit.2⟩
  exact .inl ⟨hit.1,vacant⟩

theorem Written.changed (hit : Written u t s z) (same : z.tyAt = s.tyAt) : False :=
  hit.2 (by rw [same]; exact hit.1)

/-- Keep the actual middle states. In particular, an argument to the
right of an allocating type sees the rows allocated on its left. -/
structure Arguments (s z : St) (d : Nat) (args : List TypeExpr) : Prop where
  progress : Pass.Progress true s z
  locate : ∀ {u t}, Written u t s z →
    ∃ x ∈ args, ∃ a b ty, Pass.Progress true s a ∧ Valid a ∧
      (Check.tyAt d x).run a = .ok (ty,b) ∧ Written u t a b ∧ Pass.Progress true b z

theorem arguments (run : (args.mapM (Check.tyAt d)).run s = .ok (tys,z)) (valid : Valid s) :
    Arguments s z d args := by
  induction args generalizing s tys with
  | nil =>
    rw [List.mapM_nil] at run
    cases run
    exact ⟨.refl _,fun h => (h.changed rfl).elim⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨v,a,first,rest⟩ := bindRun run
    obtain ⟨_,_,more,last⟩ := bindRun rest
    cases last
    have hd := ((Pass.step d).tyAt x).progress (b := true) first
    have tl := ih more (((Index.step d).tyAt x (Index.Extent.refl _) valid first).2.1)
    refine ⟨hd.trans tl.progress,?_⟩
    intro u t hit
    rcases hit.cut a with here | later
    · exact ⟨x,.head _,s,a,v,.refl _,valid,first,here,tl.progress⟩
    obtain ⟨y,mem,p,q,w,pre,ok,child,used,post⟩ := tl.locate later
    exact ⟨y,.tail _ mem,p,q,w,hd.trans pre,ok,child,used,post⟩

/-- The two expression runs are ordered, irrespective of whether the
checker interns a fresh bound or reuses an earlier semantic key. -/
def EndpointWrite (u : Nat) (t : Span) (s z : St) (d : Nat) (x : Expr) (adj : Bool) : Prop :=
  ∃ key v b, (Check.boundConstAt (d+1) x adj).run s = .ok (key,z) ∧
    Valid (boundStart s) ∧ (Check.exprAt d x (some .int)).run (boundStart s) = .ok (v,b) ∧
    Written u t (boundStart s) b ∧ Pass.During b z

theorem Written.endpoint {x adj key} (hit : Written u t s z) (valid : Valid s)
    (run : (Check.boundConstAt (d+1) x adj).run s = .ok (key,z)) :
    EndpointWrite u t s z d x adj := by
  obtain ⟨v,b,expr,⟨_,record⟩,post,_⟩ := boundVisit run
  have same : z.tyAt = b.tyAt := by
    unfold Check.recordBound at record
    dsimp only at record
    repeat' first | split at record | contradiction | (cases record; rfl)
  refine ⟨key,v,b,run,?_,expr,⟨hit.1,?_⟩,post⟩
  · cases valid
    constructor <;> first | assumption | exact Index.Good.fresh
  rw [← same]; exact hit.2

inductive Stop (u : Nat) (t : Span) (s z : St) (d : Nat) : TypeExpr → Prop where
  | lower {lo hi inc loc n mid key} (depth : d = n+2)
      (left : EndpointWrite u t s mid n lo false)
      (right : (Check.boundConstAt (n+1) hi (!inc)).run mid = .ok (key,z)) :
      Stop u t s z d (.mk (.range lo hi inc) loc)
  | upper {lo hi inc loc n mid key} (depth : d = n+2)
      (left : (Check.boundConstAt (n+1) lo false).run s = .ok (key,mid))
      (right : EndpointWrite u t mid z n hi (!inc)) :
      Stop u t s z d (.mk (.range lo hi inc) loc)
  | alias {x n} (smaller : n < d) (write : AliasWrite u t n s) : Stop u t s z d x
  | inst {x n a name tys sp result} (smaller : n < d) (pre : Pass.Progress true s a)
      (valid : Valid a) (good : Index.Good (Index.extent a) tys)
      (run : (Check.instTysAt n name tys sp).run a = .ok (result,z))
      (write : Written u t a z) : Stop u t s z d x

def Descent (u : Nat) (t : Span) (s z : St) (d : Nat) (te : TypeExpr) : Prop :=
  ∃ x n a b ty, Nested x te ∧ n ≤ d ∧ Pass.Progress true s a ∧ Valid a ∧
    (Check.tyAt n x).run a = .ok (ty,b) ∧ Written u t a b ∧
    Stop u t a b n x ∧ Pass.During b z

theorem Written.range {lo hi inc} (hit : Written u t s z) (valid : Valid s)
    (run : (Check.tyAt (d+1) (.mk (.range lo hi inc) loc)).run s = .ok (ty,z)) :
    Stop u t s z (d+1) (.mk (.range lo hi inc) loc) := by
  rw [Check.tyAt.eq_def] at run
  dsimp only at run
  obtain ⟨_,mid,left,rest⟩ := bindRun run
  obtain ⟨_,_,right,last⟩ := bindRun rest
  cases last
  cases d with
  | zero => rw [Check.boundConstAt] at left; contradiction
  | succ n =>
    rcases hit.cut mid with first | second
    · exact .lower rfl (first.endpoint valid left) right
    have ok := ((Index.step (n+1)).boundConstAt _ _ (Index.Extent.refl _) valid left).2.1
    exact .upper rfl left (second.endpoint ok right)

private theorem finish {n} (le : n ≤ d) (valid : Valid s)
    (argsRun : (args.mapM (Check.tyAt n)).run s = .ok (tys,a))
    (post : Children.Finish a n tys z) (hit : Written u t a z) :
    Stop u t s z (d+1) te := by
  cases post with
  | done => exact (hit.changed rfl).elim
  | result run => exact (hit.changed (resultTables run).2).elim
  | inst run =>
    have safe : Index.Safe (Index.extent s) (args.mapM (Check.tyAt n)) := by
      have ih := Index.step n
      checker_index
    obtain ⟨_,ok,good⟩ := safe (Index.Extent.refl _) valid argsRun
    exact .inst (Nat.lt_succ_of_le le) (arguments argsRun valid).progress ok good run hit

private theorem viaName {x} (hit : Written u t s z) (valid : Valid s)
    (run : (Check.namedTypeAt d x).run s = .ok (ty,z)) : Stop u t s z (d+1) te := by
  match d with
  | 0 => rw [Check.namedTypeAt] at run; contradiction
  | 1 =>
    rw [Check.namedTypeAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,_,_,tail⟩ := bindRun run
    rw [Check.typeNamedAt] at tail
    contradiction
  | n+2 => exact .alias (n := n) (by omega) (hit.named valid run)

private theorem bare {p} (hit : Written u t s z) (valid : Valid s)
    (run : (Check.tyAt (d+1) (.mk (.path p []) loc)).run s = .ok (ty,z)) :
    Stop u t s z (d+1) (.mk (.path p []) loc) := by
  cases BoundOrigin.bareCall run with
  | same eq => subst z; exact (hit.changed rfl).elim
  | named call => exact viaName hit valid call
  | qualified call =>
    cases d with
    | zero => rw [Check.typeNamedAt] at call; contradiction
    | succ n => exact .alias (n := n) (by omega) (hit.typeNamed valid call)
  | generic call =>
    obtain ⟨_,le,_,_,checks,post⟩ := Children.orderedGeneric call
    have same := checks
    rw [List.mapM_nil] at same
    cases same
    exact finish le valid checks post hit

/-- Locate the first child in checker order. An instantiation belongs
to the parent only if every argument finished with the slot empty. -/
theorem Written.nested (hit : Written u t s z) (valid : Valid s)
    (run : (Check.tyAt d te).run s = .ok (ty,z)) : Descent u t s z d te := by
  induction d using Nat.strongRecOn generalizing s z te ty with
  | ind d ih =>
    cases d with
    | zero => rw [Check.tyAt] at run; contradiction
    | succ d =>
      have done (stop : Stop u t s z (d+1) te) : Descent u t s z (d+1) te :=
        ⟨te,_,s,z,ty,.here,Nat.le_refl _,.refl _,valid,run,hit,stop,.refl _⟩
      have descend {xs} (node : Wrapper xs te) (seen : Children.Ordered s z d xs) :
          Descent u t s z (d+1) te := by
        obtain ⟨n,le,tys,mid,checks,post⟩ := seen
        rcases hit.cut mid with early | late
        · obtain ⟨x,mem,a,b,v,pre,ok,child,used,rest⟩ := (arguments checks valid).locate early
          obtain ⟨y,m,p,q,w,path,depth,left,ready,inner,found,stop,right⟩ :=
            ih n (Nat.lt_succ_of_le le) used ok child
          have after : Pass.During mid z := by
            cases post with
            | done => exact .refl _
            | result call => exact ((Pass.Safe.resultTy _ _).progress (b := true) call).during
            | inst call => exact (((Pass.step _).instTysAt _ _ _).progress (b := true) call).during
          exact ⟨y,m,p,q,w,.child node mem path,Nat.le.step (Nat.le_trans depth le),
            pre.trans left,ready,inner,found,stop,right.trans (rest.during.trans after)⟩
        exact done (finish le valid checks post late)
      obtain ⟨kind,sp⟩ := te
      cases kind with
      | tuple => exact descend .tuple (Children.orderedTuple run)
      | fnType => rw [Check.tyAt.eq_def] at run; contradiction
      | range => exact done (hit.range valid run)
      | anyTrait =>
        rw [Check.tyAt.eq_def] at run
        simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
        split at run
        · rw [StateT.run_bind,StateT.run_get,pure_bind] at run
          split at run
          · exact done (viaName hit valid run)
          · contradiction
        · contradiction
      | path p xs =>
        cases xs with
        | nil => exact done (bare hit valid run)
        | cons => exact descend .path (Children.orderedPath run)

open BodyHistory.Slots
local notation "walk" => BodyLimits.Occurrence.visit

/-- A protected child remains protected on return through its siblings
and the checker work following the explicit arguments. -/
private theorem wrap {x} (node : Wrapper args te) (mem : x ∈ args)
    (valid : Valid s) (run : (Check.tyAt d te).run s = .ok (ty,z))
    (childRun : ∀ {n a b v}, Valid a → (Check.tyAt n x).run a = .ok (v,b) →
      SkippedType x t a b) : SkippedType te t s z := by
  cases d with
  | zero => rw [Check.tyAt] at run; contradiction
  | succ d =>
    have ordered : Children.Ordered s z d args := by
      cases node with
      | tuple => exact Children.orderedTuple run
      | path =>
        cases args with
        | nil => contradiction
        | cons => exact Children.orderedPath run
    obtain ⟨n,_,_,mid,checks,post⟩ := ordered
    obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp mem
    rw [List.mapM_append,List.mapM_cons] at checks
    obtain ⟨_,a,left,rest⟩ := bindRun checks
    obtain ⟨_,_,steps,last⟩ := bindRun rest
    cases last
    obtain ⟨v,b,inner,rest⟩ := bindRun steps
    obtain ⟨_,_,right,last⟩ := bindRun rest
    cases last
    have safe : Index.Safe (Index.extent s) (ls.mapM (Check.tyAt n)) := by
      have ih := Index.step n
      checker_index
    have skip := childRun (safe (Index.Extent.refl _) valid left).2.1 inner
    have pay (j : Nat) := Operand.focusItem (f := fun a => walk j (.ty a))
      (List.perm_middle (a := x) (l₁ := ls) (l₂ := rs)) (fun _ => growsVisit) (skip.cost j)
    constructor
    · rintro (_|j)
      · intro _ _ bad; contradiction
      rw [node.sites]
      exact (pay j).1
    rintro k (_|j) eq room h
    · obtain ⟨_,_,bad,_⟩ := room; contradiction
    rw [node.sites] at room
    obtain ⟨only,others⟩ := (pay j).2 room
    rw [← eq] at others
    have away : Good k (ls ++ rs) := fun a i => child.ty (fun _ => others a i)
    have before : Good k ls := fun a i => away a (List.mem_append_left _ i)
    have after : Good k rs := fun a i => away a (List.mem_append_right _ i)
    have pre := (Slots.listMap before (Slots.step n).tyAt h left).1
    have kept := (Slots.listMap after (Slots.step n).tyAt (skip.keep eq only pre) right).1
    cases post with
    | done => exact kept
    | result check => exact (Slots.Safe.resultTy _ _ kept check).1
    | inst check => exact ((Slots.step n).instTysAt _ _ _ kept check).1

theorem skippedNested {op l r lo hi inc sp} (prefixAt : Accumulator op l t)
    (kind : IntegerOp op) (side : Expr.mk (.binary op l r) sp ∈ [lo,hi])
    (path : Nested (.mk (.range lo hi inc) loc) te)
    (valid : Valid s) (run : (Check.tyAt d te).run s = .ok (ty,z)) : SkippedType te t s z := by
  induction path generalizing d s z ty with
  | here =>
    match d with
    | 0 => rw [Check.tyAt] at run; contradiction
    | n+1 =>
      have copy := run
      rw [Check.tyAt.eq_def] at copy
      dsimp only at copy
      obtain ⟨_,_,first,rest⟩ := bindRun copy
      obtain ⟨_,_,_,last⟩ := bindRun rest
      cases last
      cases n with
      | zero => rw [Check.boundConstAt] at first; contradiction
      | succ n => exact prefixAt.range kind valid side run
  | child node mem _ ih => exact wrap node mem valid run (fun ok child => ih ok child)

/-- Keep the declaration environment when a nested alias changes unit.
The constant table is shared even though the local body is reset. -/
structure Environment (s a : St) : Prop extends BoundOrigin.TypeScope s a where
  constants : s.consts = a.consts
  units : s.units = a.units

theorem Environment.refl (s : St) : Environment s s := ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩

theorem Environment.advance (env : Environment s a) (pre : Pass.Progress true a b) :
    Environment s b :=
  ⟨env.toTypeScope.advance pre,env.constants.trans pre.constants.symm,
    env.units.trans (pre.tables rfl).units.symm⟩

theorem Environment.declaration {home} (env : Environment s a) :
    Environment s (BoundOrigin.declarationStart a home []) :=
  ⟨⟨env.names,env.types,env.structs⟩,env.constants,env.units⟩

/-- Alias descent consumes checker depth. A cache hit cannot be the
source of a write, including an instance with no explicit arguments. -/
inductive Source (u : Nat) (t : Span) (base : St) (d : Nat) : Prop where
  | endpoint {n a b x adj} (smaller : n < d) (env : Environment base a)
      (visit : EndpointWrite u t a b n x adj)
  | instanceOf {n a b key tys loc ty} (smaller : n < d) (env : Environment base a)
      (valid : Valid a) (good : Index.Good (Index.extent a) tys)
      (fresh : a.monoTypes.lookup (key,tys) = none)
      (run : (Check.instTysAt (n+1) key tys loc).run a = .ok (ty,b))
      (write : Written u t a b)

theorem Source.more {n base} (origin : Source u t base n) (le : n ≤ d) : Source u t base d := by
  cases origin with
  | endpoint sub env call => exact .endpoint (Nat.lt_of_lt_of_le sub le) env call
  | instanceOf sub env ok good fresh read used =>
    exact .instanceOf (Nat.lt_of_lt_of_le sub le) env ok good fresh read used

theorem Written.source {base} (hit : Written u t s z) (valid : Valid s)
    (run : (Check.tyAt d te).run s = .ok (ty,z)) (env : Environment base s) :
    Source u t base d := by
  induction d using Nat.strongRecOn generalizing s z te ty with
  | ind d ih =>
    obtain ⟨_,m,_,_,_,_,le,pre,_,_,_,stop,_⟩ := hit.nested valid run
    have current := env.advance pre
    cases stop with
    | lower depth left _ => exact .endpoint (by omega) current left
    | upper depth left right =>
      have before := ((Pass.step _).boundConstAt _ _).progress (b := true) left
      exact .endpoint (by omega) (current.advance before) right
    | @alias x n smaller write =>
      obtain ⟨_,_,_,_,_,_,_,path,_,ok,_,check,wrote⟩ := write
      have lt := Nat.lt_of_lt_of_le smaller le
      exact (ih n lt wrote ok check (current.advance path).declaration).more (Nat.le_of_lt lt)
    | @inst x n a name tys sp result smaller before ok good call write =>
      cases n with
      | zero => rw [Check.instTysAt] at call; contradiction
      | succ n =>
        refine .instanceOf (by omega) (current.advance before) ok good ?_ call write
        rw [Check.instTysAt.eq_def,StateT.run_bind,StateT.run_get,pure_bind] at call
        cases cache : a.monoTypes.lookup (name,tys) with
        | none => rfl
        | some v =>
          rw [cache] at call
          cases call
          exact (write.changed rfl).elim

theorem FillWriter.source (h : FillWriter u t s z) :
    ∃ d te a ty b, (d = checkDepth ∨ d = checkDepth-2) ∧ Valid a ∧
      (Check.tyAt d te).run a = .ok (ty,b) ∧ Written u t a b ∧ Source u t a d := by
  obtain ⟨d,te,a,ty,b,depth,valid,run,hit⟩ := h.visit
  exact ⟨d,te,a,ty,b,depth,valid,run,hit,hit.source valid run (.refl a)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
