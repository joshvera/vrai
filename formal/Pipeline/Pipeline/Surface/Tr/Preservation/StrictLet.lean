import Pipeline.Surface.Tr.Preservation.Chain

/-!
# Experimental #249, strict action lets

Use the same checked sum with and without a subsequent shadowing
declaration. At the return site both programs resolve the local "x".
Its value comes from the most recent successful initializer.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface _root_.Surface.Check
open Mixed (save write)
open IntLet (inScope)

def firstLet : SStmt := .let_ (.mk (.path (Witness.path "x" 122)) ⟨122,123⟩) none outerSum ⟨118,143⟩
def again : SStmt := .let_ (.mk (.path (Witness.path "x" 149)) ⟨149,150⟩) none
  (.mk (.int 2) ⟨153,154⟩) ⟨145,155⟩
def useX := Witness.ret 168 178 (Witness.ref "x" 175)

def bindings (shadow : Bool) := firstLet :: if shadow then [again] else []
def letGraph (shadow : Bool) := graph (bindings shadow) useX

def secondWrites : TypeWrites := [(⟨153,154⟩,.number)]
def letWrites (shadow : Bool) :=
  (returned 168 ++ if shadow then secondWrites else []) ++ sumWrites

def letNames : LocalWrites := [(⟨175,176⟩,"x")]

namespace Recording

variable {s : Schema} {h : Header} {id : Nat} {st : St} {ps : TypeWrites}

/-- One statement in a possibly nonempty action scope. Delegate the
initializer to the ordinary integer checker before pushing the name.
Here the initializer itself makes only type writes. -/
theorem bind_int {e lf n} (x : Ident) (p pat stmt : Span) (sc) (d : Nat)
    (shape : ArithOperand e ps lf [] n) (init : Mixed.IntegerRun s h e ps [] n)
    (a : Slots s h id st ps) (fuel : 6 * n ≤ d) :
    (stepStmtAt (d+4) (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt)).run (inScope sc st) =
      .ok ((),inScope ((x.text,.int)::sc) (save id (headerKey h) st ps)) := by
  obtain ⟨i,j,value,_⟩ := init (d := d) (id := id) (st := inScope sc st)
    ⟨IntLet.under a.ready sc, by simp⟩ fuel (.inl rfl)
  change (exprAt (d+3) e none).run (inScope sc st) =
    .ok (_,save id (headerKey h) (inScope sc st) ps) at value
  rw [save_scope] at value
  generalize ([] : LocalWrites) = xs at shape
  have ordinary : (actionCallAt (d+3) e).run (inScope sc st) =
      .ok (none,inScope sc st) := by
    rw [actionCallAt]
    cases shape <;> rfl
  rw [stepStmtAt]
  have bind : (letPatternAt (d+3) (.mk (.path ⟨[x],p⟩) pat) .int).run
      (inScope sc (save id (headerKey h) st ps)) =
      .ok ((),inScope ((x.text,.int)::sc) (save id (headerKey h) st ps)) := by
    rw [letPatternAt]
    simp [pathText,Check.bind,inScope,StateT.run_modify]
    rfl
  cases shape <;>
    simp only [Expr.k, Option.mapM_none, StateT.run_bind, pure_bind, ordinary, ok_bind, value, bind]
    <;> rfl

private theorem return_x (d : Nat) (sc) (a : Slots s h id st (returned 168)) :
    (stepAt (d+9) useX (.def_ id)).run (inScope (("x",.int)::sc) st) =
      .ok ((),inScope (("x",.int)::sc) (write id (headerKey h) st (returned 168) letNames)) := by
  let r : IntRecord := ⟨Witness.ident "S" 168, ⟨168,169⟩, Witness.ident "n" 172,
    0, ⟨175,176⟩, ⟨168,178⟩⟩
  let t := inScope (("x",.int)::sc) st
  have plain : PlainScope t := ⟨a.plain.cur,a.plain.root,a.plain.subs,a.plain.structs,a.plain.types⟩
  have f := (IntLet.under a.ready (("x",.int)::sc)).fresh
  have run := r.local_expr_ok d (Witness.ident "x" 175) ⟨175,176⟩ (id := id) plain a.owner
    (a.ready.scalar.slot a.fields) (by rfl) (f _ (.tail _ (.head _))) (f _ (.head _)) (by decide)
  change (stepAt (d+9) (r.localTerm (Witness.ident "x" 175) ⟨175,176⟩) (.def_ id)).run t = _
  rw [stepAt]
  simp only [IntRecord.localTerm,Expr.k] at run ⊢
  rw [actionCallAt]
  simp only [Expr.k,StateT.run_bind,StateT.run_pure,pure_bind,run,ok_bind]
  cases syn : st.synthetic <;>
    simp [t,r,IntRecord.written,write,save,Mixed.locals,returned,letNames,saveType,saveLocal,
      inScope,syn] <;> rfl

private theorem start_let (d : Nat) (a : Slots s h id st sumWrites)
    (self : h.2.selfParam.isSome = true) :
    (stepStmtAt (d+28) firstLet).run (inScope [] st) =
      .ok ((),inScope [("x",.int)] (save id (headerKey h) st sumWrites)) := by
  exact bind_int (Witness.ident "x" 122) ⟨122,123⟩ ⟨122,123⟩ ⟨118,143⟩ [] (d+24)
    sum_shape (sum_run self a.fields) a (by omega)

private theorem repeat_let (d : Nat) (a : Slots s h id st secondWrites) :
    (stepStmtAt (d+28) again).run (inScope [("x",.int)] st) =
      .ok ((),inScope [("x",.int),("x",.int)] (save id (headerKey h) st secondWrites)) :=
  bind_int (Witness.ident "x" 149) ⟨149,150⟩ ⟨149,150⟩ ⟨145,155⟩ [("x",.int)] (d+24)
    (.lit 2 ⟨153,154⟩) (Mixed.number 2 _) a (by omega)

theorem let_block (shadow : Bool) (outer : Span) (d : Nat) (a : Slots s h id st (letWrites shadow))
    (self : h.2.selfParam.isSome = true) :
    (stepBlockAt (d+29) (.mk (bindings shadow) useX outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (letWrites shadow) letNames) := by
  obtain ⟨before,after⟩ := a.split
  have first := start_let d before self
  rw [stepBlockAt,arm_scope]
  unfold inScope at first
  unfold letWrites bindings
  cases shadow
  · have tail := return_x (d+19) [] after
    unfold inScope at tail
    simp only [Bool.false_eq_true, ↓reduceIte,List.append_nil,List.forIn_cons,List.forIn_nil,
      StateT.run_bind, StateT.run_pure,pure_bind,first,ok_bind,tail]
    rw [show letNames = letNames ++ [] by rfl,Mixed.write_append]
    rfl
  · obtain ⟨mid,last⟩ := after.split
    have second := repeat_let d mid
    have tail := return_x (d+19) [("x",.int)] last
    simp only [↓reduceIte] at tail
    unfold inScope at second tail
    simp only [↓reduceIte,List.forIn_cons,List.forIn_nil,StateT.run_bind,
      StateT.run_pure,pure_bind,first,ok_bind,second,tail]
    rw [show letNames = (letNames ++ []) ++ [] by rfl,Mixed.write_append,Mixed.write_append]
    rfl

end Recording

theorem let_form {id st} (shadow : Bool) (d k : Nat)
    (hits : Mixed.Reads id (Capture.stepCx st) (letWrites shadow))
    (dispatch : Dispatch st) (names : Mixed.Names (Capture.stepCx st) letNames) :
    Preservation.Body id "n" (Capture.stepCx st) Γ (d+4) (k+16) (bindings shadow) useX := by
  have record := hits (⟨168,178⟩,.state) (by simp [letWrites,returned])
  have base := hits (⟨128,132⟩,.state) (by simp [letWrites,sumWrites,flatWrites])
  have use := names _ (.head _)
  unfold bindings
  obtain ⟨_,sum⟩ := sum_form d (k+4) (id := id) base dispatch
  refine .bind (Witness.ident "x" 122) _ _ _ rfl (by decide)
    (by change "step.x" ≠ "self"; decide) sum ?_
  cases shadow
  · refine .ret _ _ rfl record (.read (Witness.ident "x" 175) ?_ ?_ ?_)
    · exact use
    · rfl
    · rfl
  · refine .bind (Witness.ident "x" 149) _ _ _ rfl (by decide)
      (by change "step.x" ≠ "self"; decide)
      (.lit 2 ?_) (.ret _ _ rfl record (.read (Witness.ident "x" 175) ?_ ?_ ?_))
    · exact dispatch ⟨153,154⟩ (by unfold Syntax.Inside; decide)
    · exact use
    · rfl
    · rfl

theorem let_trace (shadow : Bool) :
    Trace (bindings shadow) useX (letWrites shadow) letNames := by
  constructor
  · cases shadow <;> constructor <;>
      simp [letWrites,secondWrites,returned,sumWrites,flatWrites,Mixed.Distinct,
        List.pairwise_cons,Syntax.Inside,Span.mk.injEq]
  · constructor <;> simp [letNames,Syntax.Inside]
  · exact fun a => Recording.let_block shadow _ 99971 a rfl
  · exact fun hits dispatch names => let_form shadow 12 984 hits dispatch names

variable {src : Source} {shadow : Bool}

theorem let_recordings (v : Valid (letGraph shadow) "demo" src) :
    ∃ last id, Front.run (letGraph shadow) "demo" = .ok last ∧
      last.stateTy = some (.def_ id) ∧ Recorded id last (letWrites shadow) ∧
      (Capture.stepCx last).resAtRec 0 ⟨175,176⟩ = some (.local_ "x") ∧
      (Capture.stepCx last).tyAtRec 0 ⟨128,132⟩ = some (.def_ id) ∧
      (Capture.stepCx last).tyAtRec 0 ⟨128,138⟩ = none ∧
      (Capture.stepCx last).tyAtRec 0 ⟨168,178⟩ = some (.def_ id) := by
  obtain ⟨last,id,front,state,_,reads,_,_,_,_,names,_⟩ := (let_trace shadow).front v
  refine ⟨last,id,front,state,reads,names _ (.head _),reads.1 (⟨128,132⟩,.state) ?_,
    reads.2 _ (by unfold Syntax.Inside; decide) ?_,reads.1 (⟨168,178⟩,.state) ?_⟩
  all_goals cases shadow <;> simp [letWrites,returned,secondWrites,sumWrites,flatWrites,Span.mk.injEq]

theorem let_accepted (v : Valid (letGraph shadow) "demo" src) :
    ∃ t, Corresponds (letGraph shadow) src (letWrites shadow) t :=
  (let_trace shadow).accepted v

/-- Both programs evaluate the first initializer. Shadowing only
changes the successful continuation. -/
def letOutcome (shadow : Bool) (n : Int) : List Int × Bool :=
  if i64 (n+1) && i64 (n+1+1) then ([if shadow then 2 else n+1+1],false)
  else ([],true)

theorem outer_value (s : Schema) (n : Int) (d : Nat) :
    value s true (d+4) (receiver "n" n) none outerSum =
      if i64 (n+1) && i64 (n+1+1) then some (.scalar (.int (n+1+1))) else none := by
  have add : (_root_.Surface.BinaryOp.add == .and) = false := rfl
  simp only [outerSum,firstSum,Witness.field,Witness.ident,value,receiver,row,List.lookup]
  simp only [List.lookup,beq_self_eq_true,Option.bind_eq_bind,Option.bind_some,pure,
    add,Bool.false_and,Bool.false_eq_true,↓reduceIte,applyBinary,
    show checked 1 = some (.scalar (.int 1)) by rfl]
  cases a : i64 (n+1) <;> simp [checked,a]

private theorem return_value {s : Schema} (fields : s.fields = [("n",.int)]) (ρ : Locals) (i : Int) :
    action s true 16 (("x",.scalar (.int i))::ρ) useX = ([row "n" i],false) := by
  unfold useX Witness.ret
  rw [action] <;> try solve | simp
  change (match buildRecord s (value s true 15) (("x",.scalar (.int i))::ρ)
      [(Witness.ident "n" (168+4),some (Witness.ref "x" 175))] with
    | some (.state r) => ([r],false)
    | _ => ([],true)) = _
  unfold buildRecord
  rw [fields]
  rfl

theorem let_source (v : Valid (letGraph shadow) "demo" src) (n : Int) :
    successors src (row "n" n) =
      ((letOutcome shadow n).1.map (row "n"), (letOutcome shadow n).2) := by
  have sel := Witness.select_methods (i := implementation (bindings shadow) useX) v
  have decl := next_decl (ss := bindings shadow) (e := useX) v
  have params : src.next.decl.params = [] := by rw [decl]; rfl
  have body : src.next.decl.body = .mk (bindings shadow) useX ⟨112,233⟩ := by rw [decl]
  simp only [successors, run, sel.roles.next.path, entry, params, body]
  change execute src.layout 16 (receiver "n" n) (bindings shadow) useX = _
  have first := outer_value src.layout n 12
  have name : one (Witness.path "x" 122) = some "x" := rfl
  have next : one (Witness.path "x" 149) = some "x" := rfl
  cases shadow <;>
    simp only [execute,bindings,firstLet,again,statements,bindLocal,name,next,Option.mapM_none,
      Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some,pure,first,letOutcome]
  all_goals cases (i64 (n+1) && i64 (n+1+1)) <;>
    simp [value,show checked 2 = some (.scalar (.int 2)) by rfl,return_value sel.fields]

theorem let_outcomes (v : Valid (letGraph shadow) "demo" src) :
    ∃ t, Corresponds (letGraph shadow) src (letWrites shadow) t ∧ ∀ n,
      t.model.M.evA (targetEnv n) t.model.M.next =
        ((letOutcome shadow n).1.map TypedTLA.Val.int,(letOutcome shadow n).2) := by
  obtain ⟨t,c⟩ := let_accepted v
  exact ⟨t,c,fun n => c.outcome (let_source v n)⟩

theorem let_control (shadow : Bool) :
    ∃ src t, Valid (letGraph shadow) "demo" src ∧
      Corresponds (letGraph shadow) src (letWrites shadow) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int (if shadow then 2 else 9)],false) ∧
      t.model.M.evA (targetEnv 9223372036854775805) t.model.M.next =
        ([.int (if shadow then 2 else 9223372036854775807)],false) ∧
      t.model.M.evA (targetEnv 9223372036854775806) t.model.M.next = ([],true) ∧
      t.model.M.evA (targetEnv 9223372036854775807) t.model.M.next = ([],true) := by
  have valid : ∃ src, Valid (letGraph shadow) "demo" src := by
    simp only [← bounded_iff, ← Option.isSome_iff_exists]
    cases shadow <;> decide +kernel
  obtain ⟨src,v⟩ := valid
  obtain ⟨t,c,out⟩ := let_outcomes v
  refine ⟨src,t,v,c,?_,?_,out _,out _⟩
  all_goals rw [out]; cases shadow <;> rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
