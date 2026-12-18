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

theorem pastScope (initial : Index.State (Index.extent b) b)
    (enter : Check.enter.run b = .ok ((),a)) (leave : Check.leave.run u = .ok ((),z))
    (dest : Index.Good (Index.extent b) w) (t : _root_.Surface.Block) :
    Window b z (.block t) a u (.block t) ∧ Index.Good (Index.extent a) w := by
  obtain ⟨le,valid,_⟩ := Index.Safe.enter (Index.Extent.refl _) initial enter
  refine ⟨⟨Pass.Safe.enter.progress enter,(Pass.Safe.leave.progress (b := true) leave).during,
    fun _ h => (Safe.enter h enter).1,valid,?_⟩,Index.Bound.more le dest⟩
  intro y cost
  exact ⟨cost,(fun _ eq => nomatch eq),fun n room => ⟨⟨n,room⟩,fun _ =>
    ⟨fun h => (Safe.enter h enter).1,fun h => (Safe.leave h leave).1⟩⟩⟩

private theorem nextWindow (initial : Index.State (Index.extent b) b)
    (head : (binding d x).run b = .ok ((),a)) (dest : Index.Good (Index.extent b) w) :
    Window b z (.block (.mk (x :: ss) t s)) a z (.block (.mk ss t s)) ∧
      Index.Good (Index.extent a) w := by
  have _ih := Index.step d
  have safe : Index.Safe (Index.extent b) (binding d x) := by
    cases x <;> simp only [binding] <;> checker_index
  obtain ⟨le,valid,_⟩ := safe (Index.Extent.refl _) initial head
  have progress : Pass.Progress true b a := by
    have _ih := Pass.step d
    have ok : Pass.Safe (binding d x) := by
      cases x <;> simp only [binding] <;> checker_effect
    exact ok.progress head
  refine ⟨⟨progress,.refl _,?_,valid,?_⟩,Index.Bound.more le dest⟩
  · intro k off h
    have good : Good k x := by
      cases x with
      | let_ => exact ⟨fun _ _ => .source (fun on => (off on).elim),.inr (fun on => (off on).elim)⟩
      | require | requireLet => exact Or.inr (fun on => (off on).elim)
    exact (afterHead (act := false) (stmt := x) (d := d) good h head).1
  intro y site
  have cost (n : Nat) : Cost y.sp (suffixSites n ss t) 1 := by
    have h := site (n+1)
    simp only [Part.node,blockSites] at h
    exact h
  refine ⟨?_,(fun _ eq => nomatch eq),?_⟩
  · intro n
    cases n with
    | zero => intro _ _ h; contradiction
    | succ n =>
      change Cost y.sp (walk (n+1) (.block _)) 1
      rw [blockSites]
      change Cost y.sp (suffixSites n (x :: ss) t) 1
      rw [suffixCons]
      exact Cost.seq growsStmt (cost n)
  intro n room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    simp only [Part.node,blockSites] at room
    change Room y.sp (suffixSites n (x :: ss) t) 1 at room
    rw [suffixCons] at room
    obtain ⟨first,rest⟩ := room.split growsStmt (cost n)
    refine ⟨⟨n+1,by simp only [Part.node,blockSites]; exact rest⟩,?_⟩
    intro k same
    rw [← same] at first
    exact ⟨fun h => (afterHead (act := false) (stmt := x) (d := d)
      (child.stmt (k := k) (d := n) fun _ => first.none growsStmt) h head).1,id⟩

private theorem finalWindow (valid : Index.State (Index.extent b) b) :
    Window b z (.block (.mk [] t s)) b z (.expr t) := by
  refine ⟨.refl _,.refl _,fun _ h => h,valid,?_⟩
  intro y site
  refine ⟨?_,(fun _ eq => nomatch eq),?_⟩
  · intro n
    cases n with
    | zero => intro _ _ h; contradiction
    | succ n =>
      simp only [Part.node,blockSites]
      exact site n
  intro n room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    simp only [Part.node,blockSites] at room
    exact ⟨⟨n,room⟩,fun _ => ⟨id,id⟩⟩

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

private theorem inputWindow {before after : St} {r : V} {want}
    (initial : Index.State (Index.extent b) b)
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (want,before))
    (pat : (Check.letPatternAt d p r.ty r.plain).run after = .ok ((),a))
    (rest : (values d w ss t).run a = .ok (v,z)) :
    Window b z (.block (.mk (.let_ p ann rhs pos :: ss) t s)) before after (.expr rhs) ∧ Index.Good (Index.extent before) want := by
  have _ih := Index.step d
  have safe : Index.Safe (Index.extent b) (ann.mapM (Check.tyAt d)) := by checker_index
  obtain ⟨_,valid,dest⟩ := safe (Index.Extent.refl _) initial read
  have pass : Pass.Safe (ann.mapM (Check.tyAt d)) := by
    have _ih := Pass.step d
    checker_effect
  have post := ((Pass.step d).letPatternAt _ _ _).progress (b := true) pat
  refine ⟨⟨pass.progress read,post.during.trans (later rest),?_,valid,?_⟩,dest⟩
  · intro k off h
    have clear : Good k ann := fun _ _ => .source (fun on => (off on).elim)
    exact (optMap clear (fun a ha => (step d).tyAt a ha) h read).1
  intro y site
  have grows (n : Nat) := growsOpt (sp := y.sp) (o := ann) (f := fun x => walk n (.ty x))
    fun _ => growsVisit
  refine ⟨?_,(fun _ eq => nomatch eq),?_⟩
  · intro n
    cases n with
    | zero => intro _ _ bad; contradiction
    | succ n =>
      simp only [Part.node,blockSites]
      change Cost y.sp (suffixSites n (.let_ p ann rhs pos :: ss) t) 1
      rw [suffixCons,statements]
      exact Cost.seq (Cost.seq growsVisit (Cost.seq (grows n) (site n))) growsSuffix
  intro n room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    simp only [Part.node,blockSites] at room
    change Room y.sp (suffixSites n (.let_ p ann rhs pos :: ss) t) 1 at room
    rw [suffixCons,statements] at room
    have pair := Cost.seq (grows n) (site n)
    obtain ⟨head,back⟩ := room.split (Cost.seq growsVisit pair) growsSuffix
    obtain ⟨annotation,body⟩ := (head.split growsVisit pair).2.split (grows n) (site n)
    refine ⟨⟨n,body⟩,?_⟩
    intro k same
    rw [← same] at annotation back grows
    have clear : Good k ann := fun _ i => child.ty fun _ => (annotation.none (grows n)).opt _ i
    exact ⟨fun h => (optMap clear (fun a ha => (step d).tyAt a ha) h read).1,
      fun h => preserve rest (back.none growsSuffix) ((step d).letPatternAt _ _ _ h pat).1⟩

def Entered (b z : St) (src : Part) (e : Expr) : Prop :=
  ∃ a u d w v, Window b z src a u (.expr e) ∧
    (Check.exprAt d e w).run a = .ok (v,u) ∧ Index.Good (Index.extent a) w

theorem Entered.under {src dst e} (inside : Entered a u dst e) (part : Window b z src a u dst) :
    Entered b z src e := by
  obtain ⟨_,_,_,_,_,win,run,good⟩ := inside
  exact ⟨_,_,_,_,_,part.trans win,run,good⟩

def Inputs (b z : St) (src : Part) (ss : List Stmt) (t : Expr) : Prop :=
  Entered b z src t ∧ ∀ stmt ∈ ss, ∃ p ann rhs pos,
    stmt = .let_ p ann rhs pos ∧ BindingKnown p ∧ Entered b z src rhs

theorem Inputs.under {src dst} (inside : Inputs a u dst ss t) (part : Window b z src a u dst) :
    Inputs b z src ss t := by
  refine ⟨inside.1.under part,?_⟩
  intro stmt hit
  obtain ⟨_,_,_,_,shape,known,input⟩ := inside.2 stmt hit
  exact ⟨_,_,_,_,shape,known,input.under part⟩

/-- Retain the prefix and continuation of the very visit that supplies
the type window. The tail and each initializer use the same scope. -/
inductive InputAt (t : Expr) : St → St → List Stmt → St → St → Expr → Prop where
  | tail {b z : St} : InputAt t b z [] b z t
  | head {before after : St} {b z a : St} {ann : Option TypeExpr} {d : Nat}
      {want w : Option Check.Ty} {p : Pattern} {ss : List Stmt} {rhs : Expr} {pos : Span} {v result : V}
      (read : (ann.mapM (Check.tyAt d)).run b = .ok (want,before))
      (pat : (Check.letPatternAt d p v.ty v.plain).run after = .ok ((),a))
      (rest : (values d w ss t).run a = .ok (result,z)) :
      InputAt t b z (.let_ p ann rhs pos :: ss) before after rhs
  | next {before after : St} {b a z : St} {d : Nat} {x : Stmt} {ss : List Stmt} {e : Expr}
      (run : (binding d x).run b = .ok ((),a))
      (sub : InputAt t a z ss before after e) :
      InputAt t b z (x :: ss) before after e

def OrderedInput (b z : St) (ss : List Stmt) (t : Expr) (s : Span) (e : Expr) : Prop :=
  ∃ a u d w v, Window b z (.block (.mk ss t s)) a u (.expr e) ∧
    (Check.exprAt d e w).run a = .ok (v,u) ∧ Index.Good (Index.extent a) w ∧
    InputAt t b z ss a u e

theorem OrderedInput.next {e : Expr} (entry : OrderedInput a z ss t s e)
    (head : (binding d x).run b = .ok ((),a))
    (part : Window b z (.block (.mk (x :: ss) t s)) a z (.block (.mk ss t s))) :
    OrderedInput b z (x :: ss) t s e := by
  obtain ⟨_,_,_,_,_,win,run,good,trace⟩ := entry
  exact ⟨_,_,_,_,_,part.trans win,run,good,.next head trace⟩

theorem OrderedInput.entered {e : Expr} (entry : OrderedInput b z ss t s e) :
    Entered b z (.block (.mk ss t s)) e := by
  obtain ⟨_,_,_,_,_,win,run,good,_⟩ := entry
  exact ⟨_,_,_,_,_,win,run,good⟩

theorem orderedInputs (valid : Index.State (Index.extent b) b)
    (run : (values d w ss t).run b = .ok (v,z)) (dest : Index.Good (Index.extent b) w) :
    OrderedInput b z ss t s t ∧ ∀ stmt ∈ ss, ∃ p ann rhs pos,
      stmt = .let_ p ann rhs pos ∧ BindingKnown p ∧ OrderedInput b z ss t s rhs := by
  induction ss generalizing b with
  | nil =>
    simp only [values,List.forIn_nil,pure_bind] at run
    exact ⟨⟨_,_,_,_,_,finalWindow valid,run,dest,.tail⟩,by simp⟩
  | cons stmt ss ih =>
    obtain ⟨_,head,rest⟩ := valuesCons run
    obtain ⟨more,dest'⟩ := nextWindow (z := z) (ss := ss) (t := t) (s := s) valid head dest
    have others := ih more.valid rest dest'
    refine ⟨others.1.next head more,?_⟩
    intro x hit
    rcases List.mem_cons.mp hit with rfl | mem
    · cases x with
      | require | requireLet => contradiction
      | let_ =>
        obtain ⟨_,_,⟨_,r,_,read,expr,_,pat⟩⟩ := BodyStmt.rhsRun head
        obtain ⟨child,good⟩ := inputWindow (r := r) (s := s) (pos := _) valid read pat rest
        exact ⟨_,_,_,_,rfl,bindingKnown pat,_,_,_,_,_,child,expr,good,.head (v := r) read pat rest⟩
    obtain ⟨_,_,_,_,eq,known,input⟩ := others.2 _ mem
    exact ⟨_,_,_,_,eq,known,input.next head more⟩

theorem sequenceInputs (valid : Index.State (Index.extent b) b)
    (run : (values d w ss t).run b = .ok (v,z)) (dest : Index.Good (Index.extent b) w) :
    Inputs b z (.block (.mk ss t s)) ss t := by
  have entries := orderedInputs (s := s) valid run dest
  refine ⟨entries.1.entered,?_⟩
  intro stmt mem
  obtain ⟨_,_,_,_,eq,known,input⟩ := entries.2 stmt mem
  exact ⟨_,_,_,_,eq,known,input.entered⟩

theorem blockInputs (valid : Index.State (Index.extent b) b)
    (run : (Check.blockAt d (.mk ss t s) w).run b = .ok (v,z)) (dest : Index.Good (Index.extent b) w) :
    Inputs b z (.block (.mk ss t s)) ss t := by
  cases d with
  | zero => rw [Check.blockAt] at run; contradiction
  | succ d =>
    rw [BodyStmt.blockRun] at run
    obtain ⟨_,_,enter,body,leave⟩ := scopeRun run
    obtain ⟨_,_,seq,last⟩ := bindRun body
    cases last
    obtain ⟨inside,good⟩ := pastScope valid enter leave dest (.mk ss t s)
    exact (sequenceInputs inside.valid seq good).under inside

theorem Entered.value {src e} (entry : Entered b z src e) (reg : Region c b z src) :
    ValueRecording c e := by
  obtain ⟨_,_,_,_,_,win,run,good⟩ := entry
  exact (win.region reg).value run good

/-- A child reached inside the body has a proper span even before
the parent has written its own type. -/
theorem Window.operand {root e : Expr} {full}
    (part : Window b z (.expr root) a u (.expr e)) (reg : Operand.Region c b z root full) :
    Operand.Region c a u e true := by
  refine ⟨reg.registry,reg.ready,part.valid,part.pre.cur.trans reg.home,part.post.trans reg.tables,?_⟩
  intro y t site _
  obtain ⟨inside,proper⟩ := part.inside (x := y) (t := t) ⟨site.later,site.cost,site.protect⟩
  exact reg.keep ⟨inside.later,inside.cost,inside.protect⟩ (fun _ => proper _ rfl)

theorem Entered.fromBody {root e : Expr} {full} (entry : Entered b z (.expr root) e)
    (reg : Operand.Region c b z root full) : ValueRecording c e := by
  obtain ⟨_,_,_,_,_,part,body,expected⟩ := entry
  exact (part.operand reg).checked body expected

/-- Only ordinary let statements can occur in a checked value block.
The pattern is known from the check after the RHS, independently of
the type the scanner will recover for that RHS. -/
inductive LetRecording (c : ScanCx) : Stmt → Prop where
  | let_ (checked : BindingKnown q) (input : ValueRecording c e) :
      LetRecording c (.let_ q ty e sp)

theorem Inputs.recorded {src} (all : Inputs b z src ss t) (reg : Region c b z src) :
    ValueRecording c t ∧ ∀ stmt ∈ ss, LetRecording c stmt := by
  refine ⟨all.1.value reg,?_⟩
  intro stmt hit
  obtain ⟨_,_,_,_,rfl,known,input⟩ := all.2 stmt hit
  exact .let_ known (input.value reg)

theorem valueSequence (reg : Region c b z (.block (.mk ss t s)))
    (run : (values d w ss t).run b = .ok (v,z)) (dest : Index.Good (Index.extent b) w) :
    ValueRecording c t ∧ ∀ stmt ∈ ss, LetRecording c stmt :=
  (sequenceInputs reg.valid run dest).recorded reg

theorem BlockRecording.children (ok : BlockRecording c (.mk ss t s)) :
    ValueRecording c t ∧ ∀ stmt ∈ ss, LetRecording c stmt := by
  obtain ⟨_,_,_,_,_,reg,run,dest⟩ := ok
  exact (blockInputs reg.valid run dest).recorded reg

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
