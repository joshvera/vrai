import Pipeline.Surface.Tr.Whole.Records.BodyIfPath
import Pipeline.Surface.Tr.Whole.Records.BodyCallRecorded

/-! F0019, #440. A nested value block runs in a fresh scope. Its
destination may be absent during inference. Carry the checked tail
and each let input through the actual prefix and scope exit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open BodyStmt (values binding valuesCons)
namespace Conditions
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z : St} {c : ScanCx} {d : Nat} {ss : List Stmt} {t : Expr}
    {w : Option Check.Ty} {v : V} {s : Span} {x : Stmt}

private theorem pastScope (reg : Region c b z (.block (.mk ss t s)))
    (enter : Check.enter.run b = .ok ((),a)) (leave : Check.leave.run u = .ok ((),z))
    (dest : Index.Good (Index.extent b) w) :
    Region c a u (.block (.mk ss t s)) ∧ Index.Good (Index.extent a) w := by
  obtain ⟨le,valid,_⟩ := Index.Safe.enter (Index.Extent.refl _) reg.valid enter
  refine ⟨⟨reg.registry,reg.ready,valid,?_,?_,?_⟩,Index.Bound.more le dest⟩
  · exact (Pass.Safe.enter.progress (b := true) enter).cur.trans reg.home
  · exact (Pass.Safe.leave.progress (b := true) leave).during.trans reg.tables
  intro y i site
  apply reg.keep
  refine ⟨site.later.trans (Pass.Safe.leave.progress (b := true) leave).during,site.cost,?_⟩
  intro mode n k h active room
  have flag := (Pass.Safe.enter.progress (b := true) enter).record
  obtain ⟨held,hit⟩ := site.protect (Safe.enter h enter).1 (flag.trans active) room
  exact ⟨(Safe.leave held leave).1,hit⟩

private theorem nextRegion (reg : Region c b z (.block (.mk (x :: ss) t s)))
    (head : (binding d x).run b = .ok ((),a)) (dest : Index.Good (Index.extent b) w) :
    Region c a z (.block (.mk ss t s)) ∧ Index.Good (Index.extent a) w := by
  have _ih := Index.step d
  have safe : Index.Safe (Index.extent b) (binding d x) := by
    cases x <;> simp only [binding] <;> checker_index
  obtain ⟨le,valid,_⟩ := safe (Index.Extent.refl _) reg.valid head
  refine ⟨⟨reg.registry,reg.ready,valid,(BodyStmt.bindingEffect head).cur.trans reg.home,
    reg.tables,?_⟩,Index.Bound.more le dest⟩
  intro y i site
  have cost (n : Nat) : Cost y.sp (suffixSites n ss t) 1 := by
    have h := site.cost (n+1)
    simp only [Part.node,blockSites] at h
    exact h
  apply reg.keep
  refine ⟨site.later,?_,?_⟩
  · intro n
    cases n with
    | zero => intro _ _ h; contradiction
    | succ n =>
      change Cost y.sp (walk (n+1) (.block _)) 1
      rw [blockSites]
      change Cost y.sp (suffixSites n (x :: ss) t) 1
      rw [suffixCons]
      exact Cost.seq growsStmt (cost n)
  intro mode n k h active room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    simp only [Part.node,blockSites] at room
    change Room y.sp (suffixSites n (x :: ss) t) 1 at room
    rw [suffixCons] at room
    obtain ⟨first,rest⟩ := room.split growsStmt (cost n)
    obtain ⟨prior,flag⟩ := afterHead (act := false) (stmt := x) (d := d)
      (child.stmt (k := k) (d := n) fun _ => first.none growsStmt) h head
    apply site.protect (n := n+1) prior (flag.trans active)
    simp only [Part.node,blockSites]
    exact rest

private theorem finalRegion (reg : Region c b z (.block (.mk [] t s))) :
    Region c b z (.expr t) := by
  refine ⟨reg.registry,reg.ready,reg.valid,reg.home,reg.tables,?_⟩
  intro y i site
  apply reg.keep
  refine ⟨site.later,?_,?_⟩
  · intro n
    cases n with
    | zero => intro _ _ h; contradiction
    | succ n =>
      simp only [Part.node,blockSites]
      exact site.cost n
  intro mode n k h active room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    simp only [Part.node,blockSites] at room
    exact site.protect h active room

private theorem later (run : (values d w ss t).run b = .ok (v,z)) : Pass.During b z := by
  induction ss generalizing b with
  | nil =>
    simp only [values,List.forIn_nil,pure_bind] at run
    exact (((Pass.step d).exprAt _ _).progress (b := true) run).during
  | cons x ss ih =>
    obtain ⟨_,head,rest⟩ := valuesCons run
    have _ih := Pass.step d
    have ok : Pass.Safe (binding d x) := by
      cases x <;> simp only [binding] <;> checker_effect
    exact (ok.progress (b := true) head).during.trans (ih rest)

private theorem preserve {k : Focus} {n}
    (run : (values d w ss t).run b = .ok (v,z))
    (apart : Apart k.key.span (suffixSites n ss t)) (h : State k b) : State k z := by
  induction ss generalizing b with
  | nil =>
    simp only [values,List.forIn_nil,pure_bind] at run
    rw [suffixNil] at apart
    exact ((step d).exprAt _ _ (child.expr fun _ => apart) h run).1
  | cons x ss ih =>
    obtain ⟨_,head,rest⟩ := valuesCons run
    rw [suffixCons] at apart
    obtain ⟨front,back⟩ := apart.seq growsStmt growsSuffix
    exact ih rest back (afterHead (act := false) (stmt := x) (d := d)
      (child.stmt fun _ => front) h head).1

variable {p : Pattern} {ann : Option TypeExpr} {rhs : Expr} {pos : Span}

private theorem inputRegion {before after : St} {r : V} {want}
    (reg : Region c b z (.block (.mk (.let_ p ann rhs pos :: ss) t s)))
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (want,before))
    (pat : (Check.letPatternAt d p r.ty r.plain).run after = .ok ((),a))
    (rest : (values d w ss t).run a = .ok (v,z)) :
    Region c before after (.expr rhs) ∧ Index.Good (Index.extent before) want := by
  have _ih := Index.step d
  have safe : Index.Safe (Index.extent b) (ann.mapM (Check.tyAt d)) := by checker_index
  obtain ⟨_,valid,dest⟩ := safe (Index.Extent.refl _) reg.valid read
  have pre := BodyBindings.annotationPass read
  have post := ((Pass.step d).letPatternAt _ _ _).progress (b := true) pat
  refine ⟨⟨reg.registry,reg.ready,valid,pre.cur.trans reg.home,
    post.during.trans ((later rest).trans reg.tables),?_⟩,dest⟩
  intro y i site
  have grows (n : Nat) := growsOpt (sp := y.sp) (o := ann) (f := fun x => walk n (.ty x))
    fun _ => growsVisit
  apply reg.keep
  refine ⟨site.later.trans (post.during.trans (later rest)),?_,?_⟩
  · intro n
    cases n with
    | zero => intro _ _ bad; contradiction
    | succ n =>
      simp only [Part.node,blockSites]
      change Cost y.sp (suffixSites n (.let_ p ann rhs pos :: ss) t) 1
      rw [suffixCons,statements]
      exact Cost.seq (Cost.seq growsVisit (Cost.seq (grows n) (site.cost n))) growsSuffix
  intro mode n k h active room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    simp only [Part.node,blockSites] at room
    change Room y.sp (suffixSites n (.let_ p ann rhs pos :: ss) t) 1 at room
    rw [suffixCons,statements] at room
    have pair := Cost.seq (grows n) (site.cost n)
    obtain ⟨head,back⟩ := room.split (Cost.seq growsVisit pair) growsSuffix
    obtain ⟨annotation,body⟩ := (head.split growsVisit pair).2.split (grows n) (site.cost n)
    have clear : Good k ann := fun _ i => child.ty fun _ => (annotation.none (grows n)).opt _ i
    have prior := (optMap clear (fun a ha => (step d).tyAt a ha) h read).1
    obtain ⟨held,snap⟩ := site.protect prior (pre.record.trans active) body
    have bound := ((step d).letPatternAt _ _ _ held pat).1
    exact ⟨preserve rest (back.none growsSuffix) bound,snap⟩

/-- Only ordinary let statements can occur in a checked value block.
The pattern is known from the check after the RHS, independently of
the type the scanner will recover for that RHS. -/
inductive LetRecording (c : ScanCx) : Stmt → Prop where
  | let_ (checked : BindingKnown q) (input : ValueRecording c e) :
      LetRecording c (.let_ q ty e sp)

theorem valueSequence (reg : Region c b z (.block (.mk ss t s)))
    (run : (values d w ss t).run b = .ok (v,z)) (dest : Index.Good (Index.extent b) w) :
    ValueRecording c t ∧ ∀ stmt ∈ ss, LetRecording c stmt := by
  induction ss generalizing b with
  | nil =>
    simp only [values,List.forIn_nil,pure_bind] at run
    exact ⟨(finalRegion reg).value run dest,by simp⟩
  | cons stmt ss ih =>
    obtain ⟨_,head,rest⟩ := valuesCons run
    obtain ⟨more,dest'⟩ := nextRegion reg head dest
    obtain ⟨tail,others⟩ := ih more rest dest'
    refine ⟨tail,?_⟩
    intro x hit
    rcases List.mem_cons.mp hit with rfl | mem
    · cases x with
      | require | requireLet => contradiction
      | let_ =>
        obtain ⟨_,_,⟨_,r,_,read,expr,_,pat⟩⟩ := BodyStmt.rhsRun head
        obtain ⟨child,good⟩ := inputRegion (r := r) reg read pat rest
        exact .let_ (bindingKnown pat) (child.value expr good)
    exact others _ mem

theorem BlockRecording.children (ok : BlockRecording c (.mk ss t s)) :
    ValueRecording c t ∧ ∀ stmt ∈ ss, LetRecording c stmt := by
  obtain ⟨_,_,d,_,_,reg,run,dest⟩ := ok
  cases d with
  | zero => rw [Check.blockAt] at run; contradiction
  | succ d =>
    rw [BodyStmt.blockRun] at run
    obtain ⟨_,_,enter,body,leave⟩ := scopeRun run
    obtain ⟨_,_,seq,last⟩ := bindRun body
    cases last
    obtain ⟨inside,good⟩ := pastScope reg enter leave dest
    exact valueSequence inside seq good

variable {n i j : Nat} {req : Requirements Unit} {leaf child : Child}
    {err : BodyLimits.Problem}

theorem LetRecording.noIssue (ok : LetRecording c x)
    (plan : Requirements.StatementPlan c n false x req) : ¬ req.issue pos .missingRecord := by
  intro why
  cases ok with
  | let_ known input =>
    cases plan with
    | rejected => exact nomatch why.2
    | let_ _ _ how =>
      cases how
      obtain ⟨_,absent,_⟩ := Requirements.unpackMissing known why
      obtain ⟨_,hit⟩ := input.checkedValue.recorded
      rw [absent] at hit
      contradiction

private theorem fromInput (path : ChildPath i (Requirements.input c n w rhs) j leaf)
    (gap : Frontier err j leaf) :
    ∃ m, ChildPath i (.job c m (.value rhs)) j leaf := by
  unfold Requirements.input at path
  split at path
  · split at path
    · cases path with
      | here => cases gap
      | down edge rest => cases edge; exact Operand.expected rest gap
    exact ⟨_,path⟩
  exact ⟨_,path⟩

theorem assignmentPath (need : (Requirements.assign c n p w rhs).needs child)
    (path : ChildPath i child j leaf) (gap : Frontier err j leaf) :
    ∃ m, ChildPath i (.job c m (.value rhs)) j leaf := by
  rcases need with eq | ⟨_,_,bad⟩
  · cases eq
    exact fromInput path gap
  split at bad
  · unfold Requirements.observed at bad
    split at bad <;> exact False.elim bad
  exact False.elim bad

theorem LetRecording.follow (ok : LetRecording c x)
    (plan : Requirements.StatementPlan c n false x req) (need : req.needs child)
    (path : ChildPath i child j leaf) (gap : Frontier err j leaf) :
    ∃ e m, ValueRecording c e ∧ ChildPath i (.job c m (.value e)) j leaf := by
  cases ok with
  | let_ known input =>
    cases plan with
    | rejected => exact False.elim need
    | let_ _ _ how =>
      cases how
      obtain ⟨_,tail⟩ := assignmentPath need path gap
      exact ⟨_,_,input,tail⟩

/-- Block descent removes a job edge even when an annotated let also
uses an argument and an expected-type edge at the same depth. -/
theorem BlockRecording.descend {block : _root_.Surface.Block} (ok : BlockRecording c block)
    (path : ChildPath i (.job c n (.block false block)) j leaf) (gap : Frontier err j leaf) :
    ∃ k e m, k < i ∧ ValueRecording c e ∧ ChildPath k (.job c m (.value e)) j leaf := by
  obtain ⟨ss,t,s⟩ := block
  obtain ⟨tail,lets⟩ := ok.children
  cases path with
  | here =>
    cases gap with
    | statement _ _ plan why _ _ =>
      exact False.elim ((lets _ (by simp)).noIssue plan why)
  | down edge rest =>
    cases edge with
    | tail => exact ⟨_,_,_,Nat.lt_succ_self _,tail,rest⟩
    | statement plan need _ =>
      obtain ⟨_,_,input,path⟩ := (lets _ (by simp)).follow plan need rest gap
      exact ⟨_,_,_,Nat.lt_succ_self _,input,path⟩

end Conditions
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
