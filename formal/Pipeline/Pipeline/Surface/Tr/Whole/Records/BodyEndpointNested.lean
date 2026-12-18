import Pipeline.Surface.Tr.Whole.Records.BodyEndpointReplay

/-! F0019, #440. Follow one range through enclosing type arguments.
The checker visits tuple and generic arguments in order. Builtins
visit the same arguments individually before constructing the type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {s a b z t : St} {d : Nat} {sp loc : Span} {te x y : TypeExpr}
  {args : List TypeExpr} {ty u v : Check.Ty}

/-- Preserve a protected name through the cache or declaration
work done after all explicit arguments have been checked. -/
def Children (s t : St) (args : List TypeExpr) : Prop :=
  ∃ d tys z, (args.mapM (Check.tyAt d)).run s = .ok (tys,z) ∧
    Pass.During z t ∧ ∀ {k : FocusAt true}, State k z → State k t

namespace Children

/-- After the explicit arguments, a builtin can allocate Result
and a generic can visit its declaration. The latter can write a bound
whose source is outside the arguments. -/
inductive Finish (z : St) (n : Nat) (tys : List Check.Ty) : St → Prop where
  | done : Finish z n tys z
  | result {u v ty : Check.Ty} {t : St} (run : (Check.resultTy u v).run z = .ok (ty,t)) : Finish z n tys t
  | inst {key : String} {loc : Span} {ty : Check.Ty} {t : St} (run : (Check.instTysAt n key tys loc).run z = .ok (ty,t)) :
      Finish z n tys t

def Ordered (s t : St) (d : Nat) (args : List TypeExpr) : Prop :=
  ∃ n ≤ d, ∃ tys z, (args.mapM (Check.tyAt n)).run s = .ok (tys,z) ∧ Finish z n tys t

theorem Ordered.children (h : Ordered s t d args) : Children s t args := by
  obtain ⟨n,_,tys,z,all,last⟩ := h
  refine ⟨n,tys,z,all,?_⟩
  cases last with
  | done => exact ⟨.refl _,fun h => h⟩
  | result run => exact ⟨((Pass.Safe.resultTy _ _).progress (b := true) run).during,
      fun h => (Slots.Safe.resultTy _ _ h run).1⟩
  | inst run => exact ⟨(((Pass.step n).instTysAt _ _ _).progress (b := true) run).during,
      fun h => ((Slots.step n).instTysAt _ _ _ h run).1⟩

theorem orderedTuple (run : (Check.tyAt (d+1) (.mk (.tuple args) loc)).run s = .ok (ty,t)) :
    Ordered s t d args := by
  rw [Check.tyAt.eq_def] at run
  dsimp only at run
  obtain ⟨_,_,all,last⟩ := bindRun run
  cases last
  exact ⟨d,Nat.le_refl _,_,_,all,.done⟩

theorem tuple (run : (Check.tyAt (d+1) (.mk (.tuple args) loc)).run s = .ok (ty,t)) :
    Children s t args :=
  (orderedTuple run).children

theorem orderedGeneric {key}
    (run : (Check.instGenericAt d key args loc).run s = .ok (ty,t)) : Ordered s t d args := by
  cases d with
  | zero => rw [Check.instGenericAt] at run; contradiction
  | succ d =>
    rw [Check.instGenericAt.eq_def] at run
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run <;> try contradiction
    all_goals
      split at run
      · contradiction
      obtain ⟨⟨tys,z⟩,all,last⟩ := bindResult run
      exact ⟨d,Nat.le_succ _,tys,z,all,.inst last⟩

theorem generic {key}
    (run : (Check.instGenericAt d key args loc).run s = .ok (ty,t)) : Children s t args :=
  (orderedGeneric run).children

private theorem unary (one : (Check.tyAt d x).run s = .ok (u,t)) : Ordered s t d [x] := by
  refine ⟨d,Nat.le_refl _,[u],t,?_,.done⟩
  simp only [List.mapM_cons,List.mapM_nil,StateT.run_bind,one,okBind,StateT.run_pure,pure_bind]
  rfl

private theorem pair (left : (Check.tyAt d x).run s = .ok (u,a))
    (right : (Check.tyAt d y).run a = .ok (v,z)) :
    ([x,y].mapM (Check.tyAt d)).run s = .ok ([u,v],z) := by
  simp only [List.mapM_cons,List.mapM_nil,StateT.run_bind,left,right,okBind,StateT.run_pure,pure_bind]
  rfl

theorem orderedPath {p : _root_.Surface.Path}
    (run : (Check.tyAt (d+1) (.mk (.path p (x :: args)) loc)).run s = .ok (ty,t)) :
    Ordered s t d (x :: args) := by
  have scope : (Check.scopedPath p).run s = .ok (Check.scopedPath.go s s.cur p.segments,s) := rfl
  rw [Check.tyAt.eq_def] at run
  simp only [StateT.run_bind,scope,okBind,List.isEmpty_cons,
    Bool.and_false,Bool.false_eq_true,↓reduceIte] at run
  generalize e : Check.scopedPath.go s s.cur p.segments = rest at run
  obtain ⟨j,xs⟩ := rest
  dsimp only at run
  split at run
  · contradiction
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · exact orderedGeneric run
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · contradiction
  split at run
  · contradiction
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  case' isFalse => split at run
  all_goals try contradiction
  all_goals
    split at run
    case' isFalse => contradiction
    rename_i len
    simp at len
    try subst args
    try obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp len
    simp only [StateT.run_bind,StateT.run_pure,pure_bind] at run
    obtain ⟨⟨u,a⟩,left,rest⟩ := bindResult run
    first
    | cases rest; exact unary (x := x) left
    | rename_i y
      obtain ⟨⟨v,z⟩,right,last⟩ := bindResult rest
      have both := pair (x := x) (y := y) left right
      first
      | cases last; exact ⟨d,Nat.le_refl _,_,_,both,.done⟩
      | exact ⟨d,Nat.le_refl _,_,_,both,.result last⟩

theorem path {p : _root_.Surface.Path}
    (run : (Check.tyAt (d+1) (.mk (.path p (x :: args)) loc)).run s = .ok (ty,t)) :
    Children s t (x :: args) :=
  (orderedPath run).children

end Children

/-- Explicit type arguments can allocate rows before the selected range. -/
def PreservesIndex (s t : St) : Prop :=
  Index.State (Index.extent s) s → Index.State (Index.extent t) t

private def Batch (s t : St) (ts : List TypeExpr) : Prop :=
  Pass.Progress true s t ∧ PathVisit.owner t = PathVisit.owner s ∧ PreservesIndex s t ∧
    ∀ {k : FocusAt true}, Good k ts → State k s → State k t

private theorem batch {tys} (run : (args.mapM (Check.tyAt d)).run s = .ok (tys,t)) :
    Batch s t args := by
  refine ⟨?_,PathVisit.inactiveOwner (fun {_} off h =>
    (Slots.mapMembers (fun te _ => (Slots.step d).tyAt te
      (.source (fun live => (off live).elim))) h run).1),
    ?_,fun good h => (Slots.listMap good (Slots.step d).tyAt h run).1⟩
  · induction args generalizing s tys with
    | nil => rw [List.mapM_nil] at run; cases run; exact .refl _
    | cons x xs ih =>
      rw [List.mapM_cons] at run
      obtain ⟨_,_,one,rest⟩ := bindRun run
      obtain ⟨_,_,more,last⟩ := bindRun rest
      cases last
      exact (((Pass.step d).tyAt x).progress one).trans (ih more)
  intro valid
  have safe : Index.Safe (Index.extent s) (args.mapM (Check.tyAt d)) := by
    have _ih := Index.step d
    checker_index
  exact (safe (Index.Extent.refl _) valid run).2.1

private theorem cut {ls rs : List TypeExpr} {tys}
    (run : ((ls ++ x :: rs).mapM (Check.tyAt d)).run s = .ok (tys,t)) :
    ∃ a z u, Batch s a ls ∧ (Check.tyAt d x).run a = .ok (u,z) ∧ Batch z t rs := by
  induction ls generalizing s tys with
  | nil =>
    rw [List.nil_append,List.mapM_cons] at run
    obtain ⟨_,_,one,rest⟩ := bindRun run
    obtain ⟨_,_,more,last⟩ := bindRun rest
    cases last
    exact ⟨_,_,_,⟨.refl _,rfl,id,fun _ h => h⟩,one,batch more⟩
  | cons y ys ih =>
    rw [List.cons_append,List.mapM_cons] at run
    obtain ⟨_,_,one,rest⟩ := bindRun run
    obtain ⟨_,_,more,last⟩ := bindRun rest
    cases last
    obtain ⟨a,z,u,⟨pre,eq,valid,keep⟩,inner,post⟩ := ih more
    refine ⟨a,z,u,⟨(((Pass.step d).tyAt y).progress one).trans pre,
      eq.trans (PathVisit.inactiveOwner (fun {_} off h =>
        ((Slots.step d).tyAt y (.source (fun live => (off live).elim)) h one).1)),?_,?_⟩,inner,post⟩
    · exact fun start => valid (((Index.step d).tyAt y (Index.Extent.refl _) start one).2.1)
    intro k good h
    exact keep (fun i mem => good i (.tail _ mem))
      (((Slots.step d).tyAt y (good y (.head _)) h one).1)

/-- Both source forms spend their occurrence budget on the same
list of arguments, even when the checker takes a builtin shortcut. -/
inductive Wrapper (ts : List TypeExpr) : TypeExpr → Prop where
  | tuple {loc : Span} : Wrapper ts (.mk (.tuple ts) loc)
  | path {p} {loc : Span} : Wrapper ts (.mk (.path p ts) loc)

local notation "walk" => BodyLimits.Occurrence.visit

theorem Wrapper.sites (node : Wrapper args te) (n : Nat) :
    walk (n+1) (.ty te) = args.forM (fun t => walk n (.ty t)) := by
  cases node <;> rw [BodyLimits.Occurrence.visit]

theorem Wrapper.children (node : Wrapper args te) (mem : x ∈ args)
    (run : (Check.tyAt d te).run s = .ok (ty,t)) : Children s t args := by
  cases d with
  | zero => rw [Check.tyAt] at run; contradiction
  | succ d =>
    cases node with
    | tuple => exact Children.tuple run
    | path =>
      cases args with
      | nil => contradiction
      | cons => exact Children.path run

theorem Wrapper.focus (node : Wrapper args te) (mem : x ∈ args)
    (run : (Check.tyAt d te).run s = .ok (ty,t)) :
    ∃ n b z u, (Check.tyAt n x).run b = .ok (u,z) ∧
      Pass.Progress true s b ∧ PathVisit.owner b = PathVisit.owner s ∧ Pass.During z t ∧ PreservesIndex s b ∧
      ∀ {pos}, VacantType x pos b z → VacantType te pos s t := by
  obtain ⟨n,tys,q,all,post,keep⟩ := node.children mem run
  obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp mem
  obtain ⟨b,z,u,before,inner,after⟩ := cut all
  refine ⟨n,b,z,u,inner,before.1,before.2.1,after.1.during.trans post,before.2.2.1,?_⟩
  intro pos site
  have pay (j : Nat) := Operand.focusByRole (f := fun t => walk j (.ty t))
    (List.perm_middle (a := x) (l₁ := ls) (l₂ := rs))
    (fun _ => ByRole.growsVisit) (site.cost j)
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
  have away : Good k (ls ++ rs) := fun t i => child.ty (fun _ => others t i)
  have pre := before.2.2.2 (fun i hi => away i (List.mem_append_left _ hi)) h
  exact keep (after.2.2.2 (fun i hi => away i (List.mem_append_right _ hi))
    (site.keep eq only pre))

/-- Paths through types, rather than through their possibly shared
semantic bounds. An empty path identifies the range itself. -/
inductive Nested (inner : TypeExpr) : TypeExpr → Prop where
  | here : Nested inner inner
  | child {ts outer arg} (node : Wrapper ts outer) (mem : arg ∈ ts)
      (inside : Nested inner arg) : Nested inner outer

theorem Nested.visit (path : Nested x te)
    (run : (Check.tyAt d te).run s = .ok (ty,t)) :
    ∃ n b z u, (Check.tyAt n x).run b = .ok (u,z) ∧
      Pass.Progress true s b ∧ PathVisit.owner b = PathVisit.owner s ∧ Pass.During z t ∧ PreservesIndex s b ∧
      ∀ {pos}, VacantType x pos b z → VacantType te pos s t := by
  induction path generalizing d s t ty with
  | here => exact ⟨_,_,_,_,run,.refl _,rfl,.refl _,id,fun h => h⟩
  | child node mem _ ih =>
    obtain ⟨_,_,_,_,child,pre,owner,post,first,lift⟩ := node.focus mem run
    obtain ⟨_,_,_,_,inner,left,eq,right,second,keep⟩ := ih child
    exact ⟨_,_,_,_,inner,pre.trans left,eq.trans owner,right.trans post,fun valid => second (first valid),fun h => lift (keep h)⟩

variable {lo hi : Expr} {inc : Bool} {site : Span}

/-- Recover the usable depth at the range itself. A generic
application consumes a different depth from a tuple. -/
theorem Nested.range (path : Nested (.mk (.range lo hi inc) site) te)
    (run : (Check.tyAt d te).run s = .ok (ty,t)) :
    ∃ n b z u, (Check.tyAt (n+2) (.mk (.range lo hi inc) site)).run b = .ok (u,z) ∧
      Pass.Progress true s b ∧ PathVisit.owner b = PathVisit.owner s ∧ Pass.During z t ∧ PreservesIndex s b ∧
      ∀ {pos}, VacantType (.mk (.range lo hi inc) site) pos b z → VacantType te pos s t := by
  obtain ⟨n,b,z,u,inner,more⟩ := path.visit run
  match n with
  | 0 => rw [Check.tyAt] at inner; contradiction
  | 1 =>
    rw [Check.tyAt.eq_def] at inner
    dsimp only at inner
    obtain ⟨_,_,bad,_⟩ := bindRun inner
    rw [Check.boundConstAt] at bad
    contradiction
  | n+2 => exact ⟨_,_,_,_,inner,more⟩

/-- For a nested parameter or result, the name belongs to the
enclosing signature and cannot come from a specialized body. -/
theorem Nested.header {st : St} {unit o iface f}
    (slot : Pass.Valid st (unit,o,iface,f)) (mem : te ∈ types f)
    (path : Nested (.mk (.range lo hi inc) site) te)
    (run : (Check.tyAt d te).run s = .ok (ty,t)) :
    ∃ n b z u, (Check.tyAt (n+2) (.mk (.range lo hi inc) site)).run b = .ok (u,z) ∧
      ∀ {pos}, VacantType (.mk (.range lo hi inc) site) pos b z →
        Source st unit f pos ∧ VacantType te pos s t := by
  obtain ⟨_,_,_,_,inner,_,_,_,_,lift⟩ := path.range run
  exact ⟨_,_,_,_,inner,fun site => ⟨ofSlot slot mem ((lift site).cost checkDepth),lift site⟩⟩

open BodyLimits (ScanCx)
variable {c : ScanCx} {g : Graph} {m : String} {rs : BodyLimits.RequestRoots c.st}
  {before after : List Stmt} {tail rhs : Expr} {pat : Pattern} {outer : Span}

theorem Nested.letBounds {f act}
    (path : Nested (.mk (.range lo hi inc) site) te)
    (evidence : RecordedSuffix g m c f act (before ++ .let_ pat (some te) rhs loc :: after) tail)
    (selected : BodyLimits.roots c.st = .ok rs)
    (body : f.body = .mk (before ++ .let_ pat (some te) rhs loc :: after) tail outer) :
    ∃ n b z l r low high mid,
      (Check.tyAt (n+2) (.mk (.range lo hi inc) site)).run b = .ok (.range l r,z) ∧
      Index.State (Index.extent b) b ∧
      (Check.boundConstAt (n+1) lo false).run b = .ok (l,mid) ∧
      (Check.boundConstAt (n+1) hi (!inc)).run mid = .ok (r,z) ∧
      ClearEndpoint c l false lo n (boundStart b) low ∧
      ClearEndpoint c r (!inc) hi n (boundStart mid) high := by
  obtain ⟨_,_,_,run,valid,scope,home,later,frame⟩ := annotationVisit evidence selected body
  obtain ⟨_,_,_,_,inner,pre,eq,post,transport,lift⟩ := path.range run
  obtain ⟨_,_,_,_,_,actual,more⟩ := checkedBounds (c := c) inner
    (pre.record.trans scope.active) (fun _ => (Prod.mk.inj eq).1.trans scope.within)
    (pre.cur.trans home) (post.trans later)
    (fun site => absentAt evidence (frame (lift site)))
  exact ⟨_,_,_,_,_,_,_,_,actual,transport valid,more⟩

theorem Nested.assignmentBounds {row : Check.ConstDef} {key block}
    (path : Nested (.mk (.range lo hi inc) site) te)
    (hist : History g m c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (found : c.st.consts.get? key = some row)
    (assigned : row.value = some (.mk (.block (.mk (before ++
      .let_ pat (some te) rhs loc :: after) tail block)) outer)) :
    ∃ n b z l r low high mid,
      (Check.tyAt (n+2) (.mk (.range lo hi inc) site)).run b = .ok (.range l r,z) ∧
      Index.State (Index.extent b) b ∧
      (Check.boundConstAt (n+1) lo false).run b = .ok (l,mid) ∧
      (Check.boundConstAt (n+1) hi (!inc)).run mid = .ok (r,z) ∧
      c.st.boundOwner l = "" ∧ c.st.boundOwner r = "" ∧
      ClearEndpoint {c with key := "", unit := row.valueUnit} l false lo n (boundStart b) low ∧
      ClearEndpoint {c with key := "", unit := row.valueUnit} r (!inc) hi n (boundStart mid) high := by
  obtain ⟨phase⟩ := phases hist
  obtain ⟨visit⟩ := ConstantRows.committed phase found assigned
  obtain ⟨_,_,_,_,run,valid,home,active,off,frame,later,keep⟩ := assignmentAnnotation visit selected assigned
  obtain ⟨_,b,z,_,inner,pre,eq,post,transport,lift⟩ := path.range run
  let context : ScanCx := {c with key := "", unit := row.valueUnit}
  have read {pos} (vacant : VacantType (.mk (.range lo hi inc) site) pos b z) {target : ScanCx}
      (state : target.st = c.st) (unit : target.unit = row.valueUnit)
      (owner : target.key = "" ∨ target.key = "") : BodyLimits.resolved target pos = none := by
    rw [BodyLimits.resolved,Cx.resAtRec,state,unit,or_self_iff.mp owner,
      (Slots.emptyKey hist row.valueUnit pos).2.owner (row.valueUnit,pos.lo,pos.hi)]
    exact keep (lift vacant)
  have inactive := (Prod.mk.inj eq).2.trans off
  obtain ⟨_,_,_,_,_,checked,left,right,ends⟩ := checkedBounds (c := context)
    inner (pre.record.trans active) (fun on => nomatch inactive.symm.trans on)
    (pre.cur.trans home) (post.trans later) read
  obtain ⟨⟨_,_,first⟩,_,_,_,last,_⟩ := intervalPresent checked
  have keepKey := post.bounds.trans frame
  exact ⟨_,_,_,_,_,_,_,_,checked,transport valid,left,right,
    (declarationRead (c := c) phase (keepKey _ _ first).1 site).1,
    (declarationRead (c := c) phase (keepKey _ _ last).1 site).1,ends⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName
