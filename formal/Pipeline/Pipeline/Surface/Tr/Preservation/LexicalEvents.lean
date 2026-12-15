import Pipeline.Surface.Tr.Preservation.PureReturns
import Pipeline.Surface.Tr.Preservation.LexicalGuard

/-! # Experimental #249, ordered action events after a strict receiver let

The outer initializer must succeed before entering the choice. Every
arm starts from that same binding, including after a failed shadow.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
open _root_.Surface TypedTLA ChoiceList
open ScalarDemo (sourceReach)

variable {src : Source} {s : Schema} {id d k : Nat} {cx : Cx} {Δ : TyEnv}
  {es : List SExpr} {ps : TypeWrites} {xs : LocalWrites}

inductive Paired : List Raw → List (List Val × Bool) → Prop where
  | nil : Paired [] []
  | cons {r a rs as} (head : Same "n" r a) (tail : Paired rs as) : Paired (r::rs) (a::as)

private theorem siblings (forms : ∀ e ∈ es, Preserves s d (k+1) Δ cx "n" [] e) :
    ∃ ts : List (Ta .empty Δ .int), es.mapM (stepTr Δ cx k) = .ok ts ∧
      ∀ {ρ η}, RelatedEnv "n" cx ρ η →
        Paired (es.map (action s true d ρ))
          ((Ta.branches ts).val.map (evalActionM elabCfg η)) := by
  induction es with
  | nil => exact ⟨[],rfl,fun _ => .nil⟩
  | cons e es ih =>
    obtain ⟨a,tr,agree⟩ := forms e (.head _)
    obtain ⟨ts,later,each⟩ := ih (fun b m => forms b (.tail _ m))
    unfold blockTr at tr
    rw [trBlockA.eq_def] at tr
    refine ⟨a::ts,?_,fun env => .cons (agree env) (each env)⟩
    rw [List.mapM_cons,show stepTr Δ cx k e = .ok a from tr,later]; rfl

/-- On an outer initializer failure there is one error before any arm.
An empty arm result and a failed arm remain distinct inside the list. -/
def beforeFrom (v : SExpr) (s : Schema) (es : List SExpr) (n : Int) : List Raw :=
  match value s true 16 (receiver "n" n) none v with
  | some v => es.map (action s true 15 (("x",v)::receiver "n" n))
  | none => [([],true)]

def before (s : Schema) (es : List SExpr) (n : Int) : List Raw :=
  beforeFrom outerSum s es n

def after (cfg : Cfg) (n : Int) : TypedTLA.Action → Option (List (List Val × Bool))
  | .letAct x init (.any as) =>
    match evalM cfg .empty (targetEnv n) init with
    | .ok v => some (as.map (evalActionM cfg ((targetEnv n).extend x v)))
    | .err => some [([],true)]
  | _ => none

def OrderedFrom (v : SExpr) (s : Schema) (es : List SExpr) (cfg : Cfg) (step : TypedTLA.Action) :=
  ∀ n, ∃ events, after cfg n step = some events ∧
    Paired (beforeFrom v s es n) events

def OrderedAt (s : Schema) (es : List SExpr) (cfg : Cfg) (step : TypedTLA.Action) :=
  OrderedFrom outerSum s es cfg step

def bindAt (v : SExpr) : SStmt :=
  .let_ (.mk (.path (Witness.path "x" 122)) ⟨122,123⟩) none v ⟨118,142⟩

abbrev localCx (st : Check.St) := (Capture.stepCx st).bind "x"
abbrev localEnv (st : Check.St) := Γ.extend ((Capture.stepCx st).name "x") .int

/-- Any arm proof yielding the actual translation and evaluation can
participate, including an arm outside the original Body grammar. -/
theorem composeChoice (z : Span) (x : Nat) (stmt : Span) {v : SExpr} {st : Check.St} {t}
    (layout : Layout s id (Capture.stepCx st) "n")
    (init : Number id (Capture.stepCx st) "n" Γ 16 997 v t)
    (arms : ∀ e ∈ es, Preserves s 15 996 (localEnv st) (localCx st) "n" [] e) :
    ∃ a : Step, blockTr Γ (Capture.stepCx st) 1000 [bindSite x stmt v] (anyAt z es) = .ok a ∧
      (∀ n, Same "n" (execute s 16 (receiver "n" n) [bindSite x stmt v] (anyAt z es))
        (evalActionM elabCfg (targetEnv n) a.a)) ∧ OrderedFrom v s es elabCfg a.a := by
  obtain ⟨ts,steps,each⟩ := siblings (k := 995) arms
  obtain ⟨us,also,all⟩ := alternatives (k := 995) es arms
  obtain rfl := Except.ok.inj (steps.symm.trans also)
  have src : (Witness.ident "x" x).text ≠ "self" := by change "x" ≠ "self"; decide
  have dst : (Capture.stepCx st).name (Witness.ident "x" x).text ≠ "self" := by
    change "step.x" ≠ "self"; decide
  refine ⟨_,Order.translate_bind init layout (a := Ta.any ts) ?_,?_,?_⟩
  · unfold blockTr anyAt
    rw [trBlockA.eq_def]
    simp only [trA.eq_def,trAny.eq_def]
    unfold stepTr at steps
    erw [steps]
    rfl
  · intro n
    have env := RelatedEnv.start "n" n st
    exact strictLet env (by simp [one,Witness.ident,short]; rfl) src dst (init.evaluate s env none) (fun _ ext => all ext)
  intro n
  have env := RelatedEnv.start "n" n st
  rcases (init.evaluate s env none).casesOf with ⟨no,err⟩ | ⟨i,yes,ok⟩
  · simp only [after,beforeFrom,Ta.letAct,Ta.any,no,err]
    exact ⟨_,rfl,.cons ⟨[],rfl,rfl,rfl⟩ .nil⟩
  · simp only [after,beforeFrom,Ta.letAct,Ta.any,yes,ok]
    exact ⟨_,rfl,each (env.extend src dst i)⟩

theorem composeAt (x : Nat) (stmt : Span) {v : SExpr} {st : Check.St} {t}
    (layout : Layout s id (Capture.stepCx st) "n")
    (init : Number id (Capture.stepCx st) "n" Γ 16 997 v t)
    (arms : ∀ e ∈ es, Preserves s 15 996 (localEnv st) (localCx st) "n" [] e) :
    ∃ a : Step, blockTr Γ (Capture.stepCx st) 1000 [bindSite x stmt v] (choiceOf es) = .ok a ∧
      (∀ n, Same "n" (execute s 16 (receiver "n" n) [bindSite x stmt v] (choiceOf es))
        (evalActionM elabCfg (targetEnv n) a.a)) ∧ OrderedFrom v s es elabCfg a.a :=
  composeChoice ⟨142,230⟩ x stmt layout init arms

theorem composeFrom {v : SExpr} {st : Check.St} {t}
    (layout : Layout s id (Capture.stepCx st) "n")
    (init : Number id (Capture.stepCx st) "n" Γ 16 997 v t)
    (arms : ∀ e ∈ es, Preserves s 15 996 (localEnv st) (localCx st) "n" [] e) :
    ∃ a : Step, blockTr Γ (Capture.stepCx st) 1000 [bindAt v] (choiceOf es) = .ok a ∧
      (∀ n, Same "n" (execute s 16 (receiver "n" n) [bindAt v] (choiceOf es))
        (evalActionM elabCfg (targetEnv n) a.a)) ∧ OrderedFrom v s es elabCfg a.a :=
  composeAt 122 ⟨118,142⟩ layout init arms

theorem compose {st : Check.St} {t}
    (layout : Layout s id (Capture.stepCx st) "n")
    (init : Number id (Capture.stepCx st) "n" Γ 16 997 outerSum t)
    (arms : ∀ e ∈ es, Preserves s 15 996 (localEnv st) (localCx st) "n" [] e) :
    ∃ a : Step, blockTr Γ (Capture.stepCx st) 1000 [lexicalLet] (choiceOf es) = .ok a ∧
      (∀ n, Same "n" (execute s 16 (receiver "n" n) [lexicalLet] (choiceOf es))
        (evalActionM elabCfg (targetEnv n) a.a)) ∧ OrderedAt s es elabCfg a.a :=
  composeFrom layout init arms

private theorem build {st : Check.St}
    (layout : Layout s id (Capture.stepCx st) "n")
    (form : Body id "n" (Capture.stepCx st) Γ 16 1000 [lexicalLet] (choiceOf es)) :
    ∃ a, blockTr Γ (Capture.stepCx st) 1000 [lexicalLet] (choiceOf es) = .ok a ∧
      OrderedAt s es elabCfg a.a := by
  cases form with
  | bind x p pat stmt name src dst init rest =>
    cases rest with
    | any sp arms forms =>
      have ext : Layout s id ((Capture.stepCx st).bind (Witness.ident "x" 122).text) "n" :=
        ⟨layout.fields,⟨layout.target.plain,layout.target.slot⟩,layout.self⟩
      obtain ⟨a,tr,_,ordered⟩ := compose (es := es) layout init
        (fun e mem => (forms e mem).preserves ext)
      exact ⟨a,tr,ordered⟩

/-- Decompose the very step retained by the request. No hypothesis
about success of the initializer or any branch is needed. -/
theorem retained {req : InputFile} (v : Valid (modelFor req es) req.key src)
    (trace : Trace [lexicalLet] (choiceOf es) ps xs)
    {t : TFull} (c : Corresponds (name := req.key) (modelFor req es) src ps t) :
    OrderedAt src.layout es t.model.M.cfg t.model.M.next := by
  obtain ⟨last,id,front,_,layout,reads,_,_,_,dispatch,locals,_⟩ := trace.front v
  obtain ⟨other,_,run,_,_,_,_,_,_,kept,ty,_⟩ := c
  obtain rfl := Except.ok.inj (front.symm.trans run)
  have sel := Witness.select_methods (i := implementation [lexicalLet] (choiceOf es)) (template v)
  have l : Layout src.layout id (Capture.stepCx last) "n" := by
    refine ⟨sel.fields,⟨layout.plain,?_⟩,rfl⟩
    rw [sel.state]
    exact layout.slot
  obtain ⟨act,tr,parts⟩ := build l (trace.form reads.1 dispatch locals)
  have built : stepActOf last .int src.next.resolved Γ true = .ok act := by
    have decl := next_decl (ss := [lexicalLet]) (e := choiceOf es) v
    rw [selected_block (st := last) (i := implementation [lexicalLet] (choiceOf es))
      (ss := [lexicalLet]) (e := choiceOf es) (sp := ⟨112,233⟩) (template v) (by rw [decl]; rfl)
      (by rw [decl]) layout.plain.effects]
    exact tr
  obtain ⟨a,next,p,r,_,hit,_,_,modelEq,_⟩ := kept
  generalize t.model.S = S at ty a next p r hit modelEq
  subst S
  obtain rfl := Except.ok.inj (hit.symm.trans built)
  rw [modelEq]
  exact parts

structure Agreement (src : Source) (es : List SExpr) (w : LocalTail.Writes) (t : TFull) (req : InputFile := .demo) : Prop where
  names : ∃ last, Front.run (modelFor req es) req.key = .ok last ∧ Mixed.Names (Capture.stepCx last) w.names
  accepted : Corresponds (name := req.key) (modelFor req es) src (w.types ++ sumWrites) t
  ordered : OrderedAt src.layout es t.model.M.cfg t.model.M.next
  global : t.model.M.GlobalC
  paths : ReachTransport src t.model.M
  safety : (∀ r, sourceReach src r → predicate src.layout src.invariant r = some true ∧
    ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ []) ↔ Pipeline.SafeC t.model.M

/-- The scan is syntactic. Validity provides arity, placement, scope and
source typing. Reflection requires clean reachable expansions as before. -/
theorem accepted {req : InputFile} {legacy w room}
    (shape : choiceTrace legacy [("x",.int),("self",.state)] 15 es = some (w,room))
    (v : Valid (modelFor req es) req.key src) :
    ∃ t, Agreement (req := req) src es w t := by
  obtain ⟨_,_,_,_,trace⟩ := (Supported.ofSyntax shape).trace v
  obtain ⟨t,c,global,paths,safety⟩ := trace.scalar_safety v
  exact ⟨t,(trace.resolved v).1,c,retained v trace c,global,paths,safety⟩

def sum (q : Int) : SExpr :=
  .mk (.binary .add (Witness.ref "x" 156) (.mk (.int q) ⟨158,177⟩)) ⟨156,177⟩
def bindX (q : Int) : SStmt :=
  .let_ (.mk (.path (Witness.path "x" 155)) ⟨155,156⟩) none (sum q) ⟨155,177⟩
def test (e : SExpr) (b : Int) : SExpr :=
  .mk (.binary .lt e (.mk (.int b) ⟨182,183⟩)) ⟨154,183⟩
def blockGuard (q b : Int) : SExpr := test
  (blockAt ⟨154,181⟩ ([bindX q], Witness.ref "x" 179)) b
def pureArms (q b : Int) := [result 143 1,
  blockAt ⟨153,197⟩ ([.require (blockGuard q b) ⟨154,184⟩],readX 185),readX 198]
def actionArms (q b : Int) := [result 143 1,
  blockAt ⟨153,197⟩ ([bindX q,.require (.mk (.binary .lt (Witness.ref "x" 179)
    (.mk (.int b) ⟨182,183⟩)) ⟨179,183⟩) ⟨178,184⟩],readX 185),readX 198]

def writes : LocalTail.Writes :=
  ⟨[(⟨198,208⟩,.state),(⟨205,206⟩,.number),(⟨185,195⟩,.state),(⟨192,193⟩,.number),
    (⟨179,183⟩,.flag),(⟨182,183⟩,.number),(⟨179,180⟩,.number),
    (⟨156,177⟩,.number),(⟨158,177⟩,.number),(⟨156,157⟩,.number),
    (⟨143,153⟩,.state),(⟨150,151⟩,.number)],
   [(⟨205,206⟩,"x"),(⟨192,193⟩,"x"),(⟨179,180⟩,"x"),(⟨156,157⟩,"x")]⟩

theorem action_accepted {req : InputFile} {q b : Int} (v : Valid (modelFor req (actionArms q b)) req.key src) :
    ∃ t, Agreement (req := req) src (actionArms q b) writes t :=
  accepted (legacy := false) (room := 195 < 197 ∧ True) rfl v

/-- The pure spelling needs a block as the left operand. The old
evidence language cannot describe it, even at a valid input. -/
theorem outside_trace {req : InputFile} {q b : Int} (v : Valid (modelFor req (pureArms q b)) req.key src) :
    ¬ Trace [lexicalLet] (choiceOf (pureArms q b)) ps xs := by
  intro trace
  obtain ⟨_,_,_,_,_,hits,_,_,_,disp,names,_⟩ := trace.front v
  cases trace.form hits.1 disp names with
  | bind _ _ _ _ _ _ _ _ arms =>
    cases arms with
    | any _ _ each =>
      cases each _ (.tail _ (.head _)) with
      | block _ _ branch =>
        cases branch with
        | require _ guard _ =>
          cases guard with
          | lt _ left _ _ _ => cases left

/-- This is a gap in the proof grammar at an independently valid input.
The block's x is 1. The return following the guard reads the outer 2. -/
theorem block_boundary :
    let es := pureArms (-1) 2
    ∃ src, Valid (model es) "demo" src ∧
      successors src (row "n" 0) = ([row "n" 1,row "n" 2,row "n" 2],false) ∧
      ∀ ps xs, ¬ Trace [lexicalLet] (choiceOf es) ps xs := by
  intro es
  have start : observed (model es) 0 ([row "n" 1,row "n" 2,row "n" 2],false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,out⟩ := start
  exact ⟨src,v,out,fun _ _ => outside_trace v⟩

/-- Isolate the three local resolutions used within this arm. The
initializer at 156 and the return at 192 both read the outer x. Only
the path at 179 reads the local declared inside the comparison. -/
def innerNames : LocalWrites := [(⟨192,193⟩,"x"),(⟨179,180⟩,"x"),(⟨156,157⟩,"x")]

theorem GuardSites.block_read_in {region : Span} (p : GuardSites) (r : RecordSite) (lo pos key : Nat) (q b : Int) {st : Check.St}
    (loc : Syntax.Located ⟨lo,pos⟩ (p.condition q b))
    (inside : Syntax.Inside region ⟨lo,pos⟩)
    (layout : Layout s id (Capture.stepCx st) "n") (disp : BlockAt.MethodSites.DispatchIn region st)
    (names : Mixed.Names (Capture.stepCx st) ([(⟨key,key+1⟩,"x")] ++ p.marks.names))
    (record : (Capture.stepCx st).tyAtRec 0 ⟨pos,r.hi⟩ = some (.def_ id)) :
    Preserves s 14 994 (localEnv st) (localCx st) "n"
      [.require (p.condition q b) p.req] (r.read pos key) := by
  have ext : Layout s id (localCx st) "n" :=
    ⟨layout.fields,⟨layout.target.plain,layout.target.slot⟩,layout.self⟩
  have localHits : Mixed.Names (localCx st) ([(⟨key,key+1⟩,"x")] ++ p.marks.names) := names
  have placed := Sequential.widen (p.fits loc) inside
  have num (sp : Span) (mem : (sp,TypeMark.number) ∈ p.marks.types) :=
    disp sp (placed.1.inside _ mem)
  have init : ∃ t, Operand id (localCx st) (localEnv st) 12 986 (p.sum q) t := by
    refine ⟨_,.base (.op _ true
      (.read (Witness.ident "x" p.old) (localHits _ (.tail _ (.tail _ (.head _)))) rfl ?_)
      (.lit q ?_) ?_ ?_)⟩
    · rfl
    all_goals apply num; simp [GuardSites.marks,Expr.sp,Witness.ref,Witness.ident,
      show "x".utf8ByteSize = 1 from rfl]
  obtain ⟨_,a⟩ := init
  obtain ⟨_,left⟩ := shadow a (Witness.ident "x" p.binder)
    ⟨p.binder,p.binder+1⟩ ⟨p.binder,p.binder+1⟩ p.stmt
    p.operand p.operand ⟨p.inner,p.inner+1⟩ ⟨p.inner,p.inner+1⟩
    (by simp [one,Witness.ident,short]; rfl) (by change "x" ≠ "self"; decide)
    (by change "step.x" ≠ "self"; decide)
    (Witness.ident "x" p.inner) rfl (localHits _ (.tail _ (.head _)))
  refine require_scope p.cmp _ left (.base (.lit b ?_)) ?_ ?_ ext
    (.ret _ _ rfl record (.read (Witness.ident "x" key) (localHits _ (.head _)) rfl rfl))
  all_goals apply num; simp [GuardSites.marks,Expr.sp,blockAt]

theorem GuardSites.block_read (p : GuardSites) (r : RecordSite) (lo pos key : Nat) (q b : Int) {st : Check.St}
    (loc : Syntax.Located ⟨lo,pos⟩ (p.condition q b))
    (inside : Syntax.Inside ⟨89,233⟩ ⟨lo,pos⟩)
    (layout : Layout s id (Capture.stepCx st) "n") (disp : Dispatch st)
    (names : Mixed.Names (Capture.stepCx st) ([(⟨key,key+1⟩,"x")] ++ p.marks.names))
    (record : (Capture.stepCx st).tyAtRec 0 ⟨pos,r.hi⟩ = some (.def_ id)) :
    Preserves s 14 994 (localEnv st) (localCx st) "n"
      [.require (p.condition q b) p.req] (r.read pos key) :=
  p.block_read_in (region := ⟨89,233⟩) r lo pos key q b loc inside layout disp names record

theorem GuardSites.block_at (p : GuardSites) (lo pos : Nat) (q b : Int) {st : Check.St}
    (loc : Syntax.Located ⟨lo,pos⟩ (p.condition q b))
    (inside : Syntax.Inside ⟨89,233⟩ ⟨lo,pos⟩)
    (layout : Layout s id (Capture.stepCx st) "n") (disp : Dispatch st)
    (names : Mixed.Names (Capture.stepCx st) (xNames pos ++ p.marks.names))
    (record : (Capture.stepCx st).tyAtRec 0 ⟨pos,pos+10⟩ = some (.def_ id)) :
    Preserves s 14 994 (localEnv st) (localCx st) "n"
      [.require (p.condition q b) p.req] (readX pos) :=
  p.block_read (.standard pos) lo pos (pos+7) q b loc inside layout disp names record

theorem GuardSites.block_arm (p : GuardSites) (q b : Int) {st : Check.St}
    (loc : Syntax.Located ⟨153,185⟩ (p.condition q b))
    (layout : Layout s id (Capture.stepCx st) "n") (disp : Dispatch st)
    (names : Mixed.Names (Capture.stepCx st) (xNames 185 ++ p.marks.names))
    (record : (Capture.stepCx st).tyAtRec 0 ⟨185,195⟩ = some (.def_ id)) :
    Preserves s 14 994 (localEnv st) (localCx st) "n"
      [.require (p.condition q b) p.req] (readX 185) :=
  p.block_at 153 185 q b loc (by unfold Syntax.Inside; decide) layout disp names record

theorem block_arm (q b : Int) {st : Check.St}
    (layout : Layout s id (Capture.stepCx st) "n") (disp : Dispatch st)
    (names : Mixed.Names (Capture.stepCx st) innerNames)
    (record : (Capture.stepCx st).tyAtRec 0 ⟨185,195⟩ = some (.def_ id)) :
    Preserves s 14 994 (localEnv st) (localCx st) "n"
      [.require (blockGuard q b) ⟨154,184⟩] (readX 185) :=
  GuardSites.standard.block_arm q b (GuardSites.standard_loc q b) layout disp names record

private theorem unique {a b c} (u : Paired a b) (v : Paired a c) : b = c := by
  induction u generalizing c with
  | nil => cases v; rfl
  | cons first _ ih =>
    cases v with
    | cons second tail =>
      obtain ⟨is,h,l,i⟩ := first
      obtain ⟨js,g,r,j⟩ := second
      obtain rfl := (List.map_inj_right (f := row "n") (by simp [row])).mp (h.symm.trans g)
      exact congr (congrArg List.cons (Prod.ext (l.trans r.symm) (i.symm.trans j))) (ih tail)

theorem OrderedFrom.snapshot {v s cfg step n events} (a : OrderedFrom v s es cfg step)
    (expected : Paired (beforeFrom v s es n) events) :
    after cfg n step = some events := by
  obtain ⟨_,eq,h⟩ := a n
  exact eq.trans (congrArg some (unique h expected))

theorem snapshot {req : InputFile} {es w t n events} (a : Agreement (req := req) src es w t)
    (expected : Paired (before src.layout es n) events) :
    after t.model.M.cfg n t.model.M.next = some events :=
  OrderedFrom.snapshot a.ordered expected

private theorem layout {req : InputFile} {q b : Int} (v : Valid (modelFor req (actionArms q b)) req.key src) :
    src.layout.fields = [("n",.int)] :=
  (Witness.select_methods (i := implementation [lexicalLet] (choiceOf (actionArms q b))) (template v)).fields

open SpockIR (i64max)

/-- At reset x is 2. Its shadow reads that 2 and stores 1.
The guard and return see 1, the last arm sees 2. -/
theorem visible :
    let es := actionArms (-1) 2
    ∃ src t, Valid (model es) "demo" src ∧ Agreement src es writes t ∧
      after t.model.M.cfg 0 t.model.M.next =
        some [([.int 1],false),([.int 1],false),([.int 2],false)] ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([],false),([.int 3],false)] := by
  intro es
  have start : observed (model es) 0 ([row "n" 1,row "n" 1,row "n" 2],false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,_⟩ := start
  obtain ⟨t,a⟩ := action_accepted v
  refine ⟨src,t,v,a,snapshot a ?_,snapshot a ?_⟩
  all_goals
    have fields := layout v
    generalize src.layout = s at fields ⊢
    obtain ⟨_,_,f⟩ := s
    change f = _ at fields
    subst f
  · exact .cons ⟨[1],rfl,rfl,rfl⟩ (.cons ⟨[1],rfl,rfl,rfl⟩ (.cons ⟨[2],rfl,rfl,rfl⟩ .nil))
  · exact .cons ⟨[1],rfl,rfl,rfl⟩ (.cons ⟨[],rfl,rfl,rfl⟩ (.cons ⟨[3],rfl,rfl,rfl⟩ .nil))

/-- From reset the first arm reaches 1. The shadow initializer then
overflows between two successes. At MAX the outer binding fails first. -/
theorem failed :
    let es := actionArms (i64max-2) 2
    ∃ src t, Valid (model es) "demo" src ∧ Agreement src es writes t ∧
      sourceReach src (row "n" 1) ∧
      after t.model.M.cfg 1 t.model.M.next =
        some [([.int 1],false),([],true),([.int 3],false)] ∧
      after t.model.M.cfg i64max t.model.M.next = some [([],true)] ∧
      expansion (successors src (row "n" 1)) = none ∧ ¬ Pipeline.SafeC t.model.M := by
  intro es
  have start : observed (model es) 0 ([row "n" 1,row "n" 2],false) := by
    rw [observed_iff]; decide +kernel
  have dirty : observed (model es) 1 ([row "n" 1,row "n" 3],true) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,first⟩ := start
  obtain ⟨other,u,last⟩ := dirty
  obtain rfl := Option.some.inj ((bounded_iff.mpr v).symm.trans (bounded_iff.mpr u))
  obtain ⟨t,a⟩ := action_accepted v
  obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed (ss := [lexicalLet]) (e := choiceOf es) v
  have zero : sourceReach src (row "n" 0) := by
    apply Reachable.init
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(pred 0).1⟩
  have one : sourceReach src (row "n" 1) := by
    refine .step zero (.inl ?_)
    rw [first]
    exact ⟨⟨[row "n" 1,row "n" 2],rfl,.head _⟩,(pred 1).1⟩
  have stop : expansion (successors src (row "n" 1)) = none := by rw [last]; rfl
  refine ⟨src,t,v,a,one,snapshot a ?_,snapshot a ?_,stop,?_⟩
  · have fields := layout v
    generalize src.layout = s at fields ⊢
    obtain ⟨_,_,f⟩ := s
    change f = _ at fields
    subst f
    exact .cons ⟨[1],rfl,rfl,rfl⟩ (.cons ⟨[],rfl,rfl,rfl⟩ (.cons ⟨[3],rfl,rfl,rfl⟩ .nil))
  · exact .cons ⟨[],rfl,rfl,rfl⟩ .nil
  · intro safe
    obtain ⟨_,ok,_⟩ := (a.safety.mpr safe _ one).2
    rw [stop] at ok
    contradiction

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
