import Pipeline.Surface.Tr.Preservation.PureCrossing
import Pipeline.Surface.Tr.Preservation.ScalarTransport
import Pipeline.Lowering.Check

/-! # Experimental #249, a closed F0019 to F0020 check

The scalar graph uses (c,q,b) = (-1,1,2). Its sibling returns the outer x
after the comparison's inner x goes out of scope. The IR is a hand-built
counterpart with distinct slots for those locals. No parser, exporter,
binary verdict or identity of local names is assumed.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm
open Returns (beyond near)
open ScalarDemo.Export (fixture context state int self)
open Pipeline.Lowering

def inputAt (f : FileSites) := Returns.surroundAt f ScalarDemo.Sites.across (-1) 2

def input := inputAt .wide

/-- Reuse the scalar state, predicate inventory and request. Supply both
actions explicitly. The negative control changes only the comparison. -/
def program (strict : Bool) : SpockIR.Program :=
  let yieldS := ScalarDemo.Export.record
  let x : SpockIR.Expr := .mk (.local_ 1) 1
  let init : SpockIR.Expr := .mk (.binary .add (.mk (.binary .add self (int 1)) 1) (int (-1))) 1
  let operand : SpockIR.Expr := .mk (.let_ 2 (.mk (.binary .add x (int 1)) 1) (.mk (.local_ 2) 1)) 1
  let guardExpr : SpockIR.Expr := .mk (.binary (if strict then .lt else .le) operand (int 2)) 0
  {fixture 0 with actions := ⟨[⟨"S::start",0,[],yieldS (int 0)⟩,
    ⟨"S::step",1,[⟨"self",2⟩,⟨"x",1⟩,⟨"x",1⟩],
      .let_ 1 init (.any [yieldS (int 1),.ite guardExpr (yieldS x) .stop,yieldS x])⟩]⟩}

open _root_.Surface TypedTLA ChoiceList
open ScalarDemo.Sites (across)
open Capture (stepCx)

def run (strict : Bool) := context (program strict)

private abbrev Δ := Γ.extend "step.x" .int
private def localX : Tm .empty Δ .int := varTerm (x := "step.x") rfl
private def guardX : Tm .empty Δ .bool :=
  Tm.lt (Tm.letIn "step.x" (Tm.add localX (Tm.intLit 1))
    (varTerm (x := "step.x") rfl)) (Tm.intLit 2)
private def adjustedTerm (c : Int) : Term .int := Tm.add (Tm.add Capture.selfTerm (Tm.intLit 1)) (Tm.intLit c)
private def adjustedAction (c : Int) : Step :=
  Ta.letAct "step.x" (adjustedTerm c) (Ta.any [Ta.ret (Tm.intLit 1),Ta.req guardX (Ta.ret localX),Ta.ret localX])

private def outer : Term .int := adjustedTerm (-1)
private def action : Step := adjustedAction (-1)

def targetAt (c : Int) := BlockAt.MethodSites.thresholdModel 2 (adjustedAction c)

private abbrev sites := (beyond.writes near).types ++ near.totals

/- The same choice translation works at different locations and after
different source spellings of the initializer. Require the exact typed
initializer and the positive arm hits in each case. -/
set_option maxHeartbeats 1000000 in
theorem translate_adjusted {id st s} {c : Int} (p : ActionSites) (r : Returns) (z : Span) {e}
    (reads : Mixed.Reads id (stepCx st) (r.writes p).types)
    (names : Mixed.Names (stepCx st) (r.writes p).names)
    (l : Layout s id (stepCx st) "n")
    (init : Number id (stepCx st) "n" Γ 16 997 e (adjustedTerm c)) :
    blockTr Γ (stepCx st) 1000 [bindSite p.binder p.stmt e]
      (anyAt z (r.arms p 1 2)) = .ok (adjustedAction c) := by
  have num (sp : Span) (mem : (sp,TypeMark.number) ∈ (r.writes p).types) :
      bvAt (stepCx st) sp = none := by
    have hit := reads _ mem
    change (stepCx st).tyAtRec (stepCx st).unit sp = some .int at hit
    rw [bvAt,hit]
    rfl
  have ext : Layout s id (localCx st) "n" :=
    ⟨l.fields,⟨l.target.plain,l.target.slot⟩,l.self⟩
  have lit : Number id (localCx st) "n" Δ 14 990 (.mk (.int 1) r.literal) (Tm.intLit 1) :=
    .lit 1 (num r.literal (by simp [Returns.writes,LocalTail.Writes.thenWrite,RecordSite.types]))
  have lh : Mixed.Names (localCx st) (r.writes p).names := names
  have read (i : Nat) (hit : (⟨i,i+1⟩,"x") ∈ (r.writes p).names) (k : Nat) :
      Number id (localCx st) "n" Δ 14 (k+2) (Witness.ref "x" i) localX :=
    .read (Witness.ident "x" i) (lh _ hit) rfl rfl
  have test : trAt 993 .empty Δ (localCx st) .bool (p.test.condition 1 2) = .ok guardX := by
    let g := p.test
    have inner : Mixed.Names ((localCx st).bind "x") (r.writes p).names := names
    have plain (sp : Span) (mem : (sp,TypeMark.number) ∈ g.marks.types) : bvAt (localCx st) sp = none :=
      num sp (by simp [Returns.writes,LocalTail.Writes.thenWrite]; exact .inr (.inr (.inl mem)))
    have left : Operand id (localCx st) Δ 13 989
        (blockAt g.operand ([g.bindX 1],Witness.ref "x" g.inner))
        (Tm.letIn "step.x" (Tm.add localX (Tm.intLit 1)) (varTerm (x := "step.x") rfl)) := by
      refine .bind (Witness.ident "x" g.binder) _ _ _ _ _ (by simp [one,Witness.ident,short]; rfl) (by change "x" ≠ "self"; decide)
        (by change "step.x" ≠ "self"; decide)
        (.base (.op _ true (.read (Witness.ident "x" g.old)
          (lh _ (.tail _ (.tail _ (.tail _ (.head _))))) rfl rfl)
          (.lit 1 ?_) ?_ ?_))
        (.base (.read (cx := (localCx st).bind "x") (Witness.ident "x" g.inner)
          (inner _ (.tail _ (.tail _ (.head _)))) rfl rfl))
      all_goals apply plain; simp [GuardSites.marks,Expr.sp,Witness.ref,Witness.ident,
        show "x".utf8ByteSize = 1 from rfl]
    exact (comparison g.cmp left (.base (.lit 2 (plain g.bound (by simp [GuardSites.marks]))))
      (plain g.operand (by simp [GuardSites.marks])) (plain g.bound (by simp [GuardSites.marks])) ext).1
  have first : blockTr Δ (localCx st) 996 [] (r.first.literal p.first r.literal) =
      .ok (Ta.ret (Tm.intLit 1)) :=
    Witness.Action.return_field 990 (Witness.path "S" r.first.owner)
      (field := Witness.ident "n" r.first.label) ext.target rfl
      (reads (⟨p.first,r.first.hi⟩,.state)
        (by simp [Returns.writes,LocalTail.Writes.thenWrite,RecordSite.types,RecordSite.localWrites])) (lit.term ext)
  have last : blockTr Δ (localCx st) 996 [] (r.last.read p.last r.sibling) =
      .ok (Ta.ret localX) :=
    Witness.Action.return_field 990 (Witness.path "S" r.last.owner)
      (field := Witness.ident "n" r.last.label) ext.target rfl
      (reads (⟨p.last,r.last.hi⟩,.state)
        (by simp [Returns.writes,LocalTail.Writes.thenWrite,RecordSite.localWrites,RecordSite.types]))
      ((read r.sibling (.head _) 988).term ext)
  have middle : blockTr Δ (localCx st) 993 [] (r.middle.read p.restored r.restored) =
      .ok (Ta.ret localX) :=
    Witness.Action.return_field 987 (Witness.path "S" r.middle.owner)
      (field := Witness.ident "n" r.middle.label) ext.target rfl
      (reads (⟨p.restored,r.middle.hi⟩,.state)
        (by simp [Returns.writes,LocalTail.Writes.thenWrite,RecordSite.types,RecordSite.localWrites]))
      ((read r.restored (.tail _ (.head _)) 985).term ext)
  have gated : blockTr Δ (localCx st) 996 []
      (blockAt p.arm ([.require (p.test.condition 1 2) p.test.req],
        r.middle.read p.restored r.restored)) = .ok (Ta.req guardX (Ta.ret localX)) := by
    unfold blockTr blockAt
    rw [trBlockA.eq_def]
    simp only [trA.eq_def]
    rw [trBlockA.eq_def]
    unfold blockTr at middle
    simp only [test,middle]
    rfl
  refine Order.translate_bind (x := Witness.ident "x" p.binder) init l
    (a := Ta.any [Ta.ret (Tm.intLit 1),Ta.req guardX (Ta.ret localX),Ta.ret localX]) ?_
  have steps : (r.arms p 1 2).mapM (stepTr Δ (localCx st) 995) =
      .ok [Ta.ret (Tm.intLit 1),Ta.req guardX (Ta.ret localX),Ta.ret localX] := by
    unfold blockTr at first gated last
    simp only [trBlockA.eq_def] at first gated last
    simp only [Returns.arms,stepTr,List.mapM_cons,first,gated,last]
    rfl
  unfold blockTr anyAt
  rw [trBlockA.eq_def]
  simp only [trA.eq_def,trAny.eq_def]
  unfold stepTr at steps
  erw [steps]
  rfl

theorem translate_choice {id st s} (p : ActionSites) (r : Returns) (z : Span) {e}
    (reads : Mixed.Reads id (stepCx st) (r.writes p).types)
    (names : Mixed.Names (stepCx st) (r.writes p).names)
    (l : Layout s id (stepCx st) "n")
    (init : Number id (stepCx st) "n" Γ 16 997 e outer) :
    blockTr Γ (stepCx st) 1000 [bindSite p.binder p.stmt e]
      (anyAt z (r.arms p 1 2)) = .ok action := by
  exact translate_adjusted (c := -1) p r z reads names l init

set_option maxHeartbeats 1000000 in
private theorem translate {id st s}
    (reads : BlockAt.MethodSites.RecordedIn across.extent id st sites)
    (names : Mixed.Names (stepCx st) (beyond.writes near).names)
    (l : Layout s id (stepCx st) "n") :
    blockTr Γ (stepCx st) 1000 [near.binding (-1)]
      (anyAt ⟨140,249⟩ (beyond.arms near 1 2)) = .ok action := by
  have num (p : Span) (mem : (p,TypeMark.number) ∈ sites) : bvAt (stepCx st) p = none := by
    have hit := reads.1 _ mem
    change (stepCx st).tyAtRec (stepCx st).unit p = some .int at hit
    rw [bvAt,hit]
    rfl
  -- The flattened inner sum has no entry. Use the proved miss, while
  -- requiring positive hits at the operands and all three records.
  have absent : bvAt (stepCx st) near.inner = none := by
    rw [bvAt,show (stepCx st).unit = 0 from rfl,reads.2 near.inner (by unfold Syntax.Inside; decide)
      (by
        simp only [sites,Returns.writes,LocalTail.Writes.thenWrite,RecordSite.localWrites,
          RecordSite.types,GuardSites.marks,ActionSites.totals,ActionSites.flat,
          List.cons_append,List.nil_append,List.forall_mem_cons,List.not_mem_nil,false_implies]
        repeat' first | constructor | intro bad; cases bad)]
    rfl
  have init : Number id (stepCx st) "n" Γ 16 997 (near.init (-1)) outer := by
    refine .op _ true (.op _ true (.field (Witness.ident "n" near.field) rfl rfl
      (reads.1 (near.base,.state) ?_)) (.lit 1 ?_) ?_ ?_) (.lit (-1) ?_) absent ?_
    all_goals try apply num
    all_goals simp [sites,ActionSites.totals,ActionSites.flat,Expr.sp]
  exact translate_choice near beyond ⟨140,249⟩
    (fun w mem => reads.1 w (List.mem_append_left _ mem)) names l init

def target := BlockAt.MethodSites.thresholdModel 2 action

theorem valid : ∃ src, Valid input "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

/-- Recover the exact action from the retained translation. The safety
equivalence alone would not identify the action for modelEq. -/
theorem exact_target {f : FileSites} {src} (v : Valid (inputAt f) "demo" src) :
    ∃ t, accept (inputAt f) "demo" = .ok t ∧ t.invNames = ["safe"] ∧
      t.model.M = target ∧ (SourceSafe src ↔ Pipeline.SafeC t.model.M) := by
  change Valid (beyond.atThreshold 2 f.exterior f.owner f.methods across
    ⟨73,250⟩ ⟨140,249⟩ near (-1) 1 2) "demo" src at v
  -- The captured signed fixture fixes the name. Admission of this
  -- single-model graph forces that selection before we reuse the generic proof.
  have key : f.exterior.selection.key = "demo" := by
    by_cases ne : f.exterior.selection.key = "demo"
    · exact ne
    have h := v.1
    simp only [Returns.atThreshold,BlockAt.Outer.graph,BlockAt.Outer.file,read,
      List.filterMap_cons,List.filterMap_nil] at h
    simp [show f.exterior.model.name.text = f.exterior.selection.key from rfl,ne,guard,failure] at h
  rw [← key] at v ⊢
  obtain ⟨t,agree⟩ := Returns.accepted_threshold v
  obtain ⟨last,id,front,_,layout,reads,_,accepted,_,kept,intTy,_⟩ := agree.accepted
  obtain ⟨other,h,names⟩ := agree.names
  obtain rfl := Except.ok.inj (h.symm.trans front)
  obtain ⟨owner,fields,_,_,_,decl⟩ := BlockAt.MethodSites.selection_threshold
    (m := across) (p := f.methods) (o := f.owner) (d := f.exterior) (k := 2)
    (b := ⟨73,250⟩) (ss := [near.binding (-1)]) (e := anyAt ⟨140,249⟩ (beyond.arms near 1 2)) v
  have built : stepActOf other .int src.next.resolved Γ true = .ok action := by
    rw [decl]
    let header := (across.header ⟨73,250⟩ [near.binding (-1)]
      (anyAt ⟨140,249⟩ (beyond.arms near 1 2))).2
    have checkedStep : Cx.checkedState
        {st := other, unit := 0, key := "S::step", fn := "step", stack := ["step"]} header =
        .ok (stepCx other) := by
      rw [Cx.checkedState]
      erw [layout.plain.effects]
      rfl
    unfold stepActOf stepIn Binding.resolved
    change (do
      let cx ← Cx.checkedState
        {st := other, unit := 0, key := "S::step", fn := "step", stack := ["step"]} header
      blockTr Γ cx 1000 [near.binding (-1)] (anyAt ⟨140,249⟩ (beyond.arms near 1 2))) = _
    rw [checkedStep]
    exact translate (s := src.layout) reads names
      ⟨fields,⟨layout.plain,by rw [owner]; exact layout.slot⟩,rfl⟩
  refine ⟨t,accepted,agree.label,?_,agree.safety⟩
  obtain ⟨i,n,c,a,_,step,_,_,model,_⟩ := kept
  generalize t.model.S = S at intTy i n c a step model
  subst S
  obtain rfl := Except.ok.inj (step.symm.trans built)
  obtain ⟨next,eq⟩ := agree.exactModel
  have same := congrArg Pipeline.Model.next (eq.symm.trans model)
  change next.a = action.a at same
  rw [eq]
  unfold target BlockAt.MethodSites.thresholdModel Capture.target
  simp only [same]

theorem compared : checkLowering (run true) target = true := by decide +kernel
theorem refused : checkLowering (run false) target = false := by decide +kernel

open SpockIR (budget stepD sem semAt evalF evalsF maxDepth)

theorem loaded (strict : Bool) : SpockIR.Ctx.load (program strict) = .ok (run strict) := rfl

theorem reset (strict : Bool) : (run strict).initStates = .ok [state 0] := by
  change SpockIR.collect (SpockIR.outs (stepD (sem (run strict) maxDepth)
    (SpockIR.Env.new 0) (ScalarDemo.Export.record (int 0)))) = _
  simp only [ScalarDemo.Export.int,stepD,SpockIR.sem,show budget - 1 = (budget-4)+3 from rfl,semAt,evalF,
    evalsF,List.mapM_cons,List.mapM_nil]
  rfl

private theorem allow (strict : Bool) (x : SpockIR.Val) : (run strict).stateIn x = .ok true := by
  have pass : (run strict).predicate 0 x = .ok true := by
    unfold SpockIR.Ctx.predicate SpockIR.eval
    rw [show budget = (budget-1)+1 from rfl]
    simp [run,context,program,fixture,evalF]
    rfl
  change SpockIR.holdAll _ [0] = _
  rw [SpockIR.holdAll,pass]
  rfl

private theorem holds (n : Int) (ok : n < 2) : IRHolds (run true) (state n) := by
  constructor
  · exact ⟨trivial,trivial⟩
  intro f hf
  obtain rfl := List.mem_singleton.mp (show f ∈ [1] from hf)
  have eq : (run true).predicate 1 (state n) = .ok (decide (n < 2)) := by
    unfold SpockIR.Ctx.predicate SpockIR.eval
    rw [show budget = (budget-3)+3 from rfl]
    simp [run,context,program,fixture,self,ScalarDemo.Export.int,evalF]
    rfl
  simpa [ok] using eq


private theorem result {l : List SpockIR.Val} {m : SpockIR.M (List SpockIR.Val)}
    (eq : m.toOption = some l) : m = .ok l := by
  cases m <;> simp_all [Except.toOption]

theorem enabled : (run true).successors (state 0) = .ok [state 1,state 0,state 0] := by
  apply result
  decide +kernel

theorem disabled : (run true).successors (state 1) = .ok [state 1,state 1] := by
  apply result
  decide +kernel

theorem changed : (run false).successors (state 1) = .ok [state 1,state 1,state 1] := by
  apply result
  decide +kernel

private theorem inside (strict : Bool) (x y : SpockIR.Val) : (run strict).inModel x y = .ok true := by
  rw [SpockIR.Ctx.inModel,allow]
  rfl

/-- The extra duplicate in changed occurs on a path of the mutant itself. -/
theorem mutant_reaches_one : IRReach (run false) (state 1) := by
  have first : (run false).successors (state 0) = .ok [state 1,state 0,state 0] := by
    apply result
    decide +kernel
  exact .step (.init (reset false) (.head _) (allow false _)) first (.head _) (inside false _ _)

theorem reachable (x : SpockIR.Val) : IRReach (run true) x ↔ x = state 0 ∨ x = state 1 := by
  constructor
  · intro r
    induction r with
    | init h mem _ =>
      obtain rfl := Except.ok.inj (h.symm.trans (reset true))
      exact .inl (List.mem_singleton.mp mem)
    | step _ h mem _ ih =>
      rcases ih with rfl | rfl
      · obtain rfl := Except.ok.inj (h.symm.trans enabled)
        simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at mem
        exact mem.symm
      · obtain rfl := Except.ok.inj (h.symm.trans disabled)
        exact .inr (by simpa using mem)
  · have start : IRReach (run true) (state 0) := .init (reset true) (.head _) (allow true _)
    rintro (rfl | rfl)
    · exact start
    · exact .step start enabled (.head _) (inside true _ _)

private theorem local_ok {n : Int} {l : List SpockIR.Val} (ok : n < 2) (live : l ≠ []) :
    IRLocal (run true) (state n) l := by
  refine ⟨holds n ok,fun _ empty => (live empty).elim,fun y _ => ?_⟩
  refine ⟨⟨true,inside true _ _⟩,?_,?_⟩
  · rw [inside]
    intro bad
    cases bad
  · intro _ g mem
    exact False.elim (List.not_mem_nil (a := g) mem)

/-- Close the IR verdict directly on the two admitted states. -/
theorem safe_ir : IRSafe (run true) := by
  constructor
  · intro f mem
    exact False.elim (List.not_mem_nil (a := f) mem)
  · refine ⟨_,reset true,⟨state 0,.head _,allow true _⟩,fun x _ => ⟨⟨true,allow true _⟩,?_⟩⟩
    rw [allow]
    intro bad
    cases bad
  · intro x r
    rcases (reachable x).mp r with rfl | rfl
    · exact ⟨_,enabled,local_ok (by decide) (by simp)⟩
    · exact ⟨_,disabled,local_ok (by decide) (by simp)⟩

/-- The same accepted model passes the actual lift, rejects the changed guard,
and carries the IR verdict to the source via the independent safety agreement. -/
theorem checked_at {f : FileSites} {src : Source}
    (v : Valid (inputAt f) "demo" src) :
    ∃ t, accept (inputAt f) "demo" = .ok t ∧ t.invNames = ["safe"] ∧
      SpockIR.Ctx.load (program true) = .ok (run true) ∧
      checkLowering (run true) t.model.M = true ∧ checkLowering (run false) t.model.M = false ∧
      IRSafe (run true) ∧ Pipeline.SafeC t.model.M ∧ SourceSafe src := by
  obtain ⟨t,a,label,eq,agreement⟩ := exact_target v
  have pass : checkLowering (run true) t.model.M = true := by rw [eq]; exact compared
  have safe := checkLowering_sound pass safe_ir
  exact ⟨t,a,label,loaded true,pass,by rw [eq]; exact refused,safe_ir,safe,agreement.mpr safe⟩

theorem checked :
    ∃ src t, Valid input "demo" src ∧ accept input "demo" = .ok t ∧ t.invNames = ["safe"] ∧
      SpockIR.Ctx.load (program true) = .ok (run true) ∧
      checkLowering (run true) t.model.M = true ∧ checkLowering (run false) t.model.M = false ∧
      IRSafe (run true) ∧ Pipeline.SafeC t.model.M ∧ SourceSafe src := by
  obtain ⟨src,v⟩ := valid
  obtain ⟨t,rest⟩ := checked_at v
  exact ⟨src, t, v, rest⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm
