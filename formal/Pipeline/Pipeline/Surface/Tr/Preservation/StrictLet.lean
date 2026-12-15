import Pipeline.Surface.Tr.Preservation.Chain
import Pipeline.Surface.Tr.FragmentTailCheck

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
def letGraphFor (req : InputFile) (shadow : Bool) := graphAt req (bindings shadow) useX
def letGraph (shadow : Bool) := letGraphFor .demo shadow

def secondWrites : TypeWrites := [(⟨153,154⟩,.number)]
def letWrites (shadow : Bool) :=
  (returned 168 ++ if shadow then secondWrites else []) ++ sumWrites

def letNames : LocalWrites := [(⟨175,176⟩,"x")]

def nameEnd (z : String) (lo : Nat) := lo + 9 + z.utf8ByteSize
def readName (z : String) (lo : Nat) := Witness.ret lo (nameEnd z lo) (Witness.ref z (lo+7))
def nameSpan (z : String) (lo : Nat) : Span := ⟨lo+7,lo+7+z.utf8ByteSize⟩
def nameTypes (z : String) (lo : Nat) : TypeWrites :=
  [(⟨lo,nameEnd z lo⟩,.state),(nameSpan z lo,.number)]

namespace Recording

variable {s : Schema} {h : Header} {id : Nat} {st : St} {ps : TypeWrites}

/-- Ordinary value lets evaluate under the previous scope and bind in
the resulting state. Exclude the separate call and one_of paths. -/
theorem bind_value {e : SExpr} {st t : St} {i j} (x : Ident) (p pat stmt : Span) (sc) (d : Nat)
    (plain : ∀ f args, e.k ≠ .call f args)
    (ordinary : (actionCallAt (d+3) e).run (inScope sc st) = .ok (none,inScope sc st))
    (value : (exprAt (d+3) e none).run (inScope sc st) =
      .ok ({ty := .int,lit := i,negLit := j},inScope sc t)) :
    (stepStmtAt (d+4) (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt)).run (inScope sc st) =
      .ok ((),inScope ((x.text,.int,.none)::sc) t) := by
  have bind : (letPatternAt (d+3) (.mk (.path ⟨[x],p⟩) pat) .int .none).run (inScope sc t) =
      .ok ((),inScope ((x.text,.int,.none)::sc) t) := by
    rw [letPatternAt]
    simp [pathText,Check.bind,inScope,StateT.run_modify]
    rfl
  rw [stepStmtAt]
  simp only [Option.mapM_none,pure_bind]
  split
  · rename_i eq
    exact (plain _ _ eq).elim
  · simp only [StateT.run_bind,ordinary,ok_bind,value,bind]

/-- One statement in a possibly nonempty action scope. Delegate the
initializer to the ordinary integer checker before pushing the name.
Here the initializer itself makes only type writes. -/
theorem bind_int {e lf n} (x : Ident) (p pat stmt : Span) (sc) (d : Nat)
    (shape : ArithOperand e ps lf [] n) (init : Mixed.IntegerRun s h e ps [] n)
    (a : Slots s h id st ps) (fuel : 6 * n ≤ d) :
    (stepStmtAt (d+4) (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt)).run (inScope sc st) =
      .ok ((),inScope ((x.text,.int,.none)::sc) (save id (headerKey h) st ps)) := by
  obtain ⟨i,j,value,_⟩ := init (d := d) (id := id) (st := inScope sc st)
    ⟨IntLet.under a.ready sc, by simp⟩ fuel (.inl rfl)
  change (exprAt (d+3) e none).run (inScope sc st) =
    .ok (_,save id (headerKey h) (inScope sc st) ps) at value
  rw [save_scope] at value
  generalize ([] : LocalWrites) = xs at shape
  refine bind_value x p pat stmt sc d ?_ ?_ value
  · intro f args
    cases shape <;> intro eq <;> cases eq
  · rw [actionCallAt]
    cases shape <;> rfl

theorem Slots.withFrame (a : Slots s h id st ps) (frame) :
    Slots s h id (inScope frame st) ps :=
  ⟨IntLet.under a.ready _,⟨a.plain.cur,a.plain.root,a.plain.subs,a.plain.structs,a.plain.types⟩,
    a.owner,a.fields⟩

/-- Record the nearest integer local across all enclosing frames.
Both tables use the full identifier span, including multi-byte names. -/
theorem return_named (d lo : Nat) (z : String)
    (x : (st.body.scopes.findSome? fun sc => sc.lookup z) = some (.int,.none))
    (a : Slots s h id st (nameTypes z lo)) :
    (stepAt (d+9) (readName z lo) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (nameTypes z lo) [(nameSpan z lo,z)]) := by
  let r : IntRecord := ⟨Witness.ident "S" lo, ⟨lo,lo+1⟩, Witness.ident "n" (lo+4),
    0, nameSpan z lo, ⟨lo,nameEnd z lo⟩⟩
  have f := a.ready.fresh
  have run := r.local_expr_ok d (Witness.ident z (lo+7)) (nameSpan z lo)
    (id := id) a.plain a.owner (a.ready.scalar.slot a.fields) x
    (f _ (.tail _ (.head _))) (f _ (.head _)) (by change lo < lo+7; omega)
  change (stepAt (d+9) (r.localTerm (Witness.ident z (lo+7)) (nameSpan z lo)) (.def_ id)).run st = _
  rw [stepAt]
  simp only [IntRecord.localTerm,Expr.k] at run ⊢
  rw [actionCallAt]
  simp only [Expr.k,StateT.run_bind,StateT.run_pure,pure_bind,run,ok_bind]
  cases syn : st.synthetic <;>
    simp [r,IntRecord.written,write,save,Mixed.locals,nameTypes,saveType,saveLocal,syn] <;> rfl

theorem return_local (d lo : Nat)
    (x : (st.body.scopes.findSome? fun sc => sc.lookup "x") = some (.int,.none))
    (a : Slots s h id st (returned lo)) :
    (stepAt (d+9) (Witness.ret lo (lo+10) (Witness.ref "x" (lo+7))) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (returned lo) [(⟨lo+7,lo+8⟩,"x")]) :=
  return_named d lo "x" x a

private theorem start_let (d : Nat) (a : Slots s h id st sumWrites)
    (self : h.2.selfParam.isSome = true) :
    (stepStmtAt (d+28) firstLet).run (inScope [] st) =
      .ok ((),inScope [("x",.int,.none)] (save id (headerKey h) st sumWrites)) := by
  exact bind_int (Witness.ident "x" 122) ⟨122,123⟩ ⟨122,123⟩ ⟨118,143⟩ [] (d+24)
    sum_shape (sum_run self a.fields) a (by omega)

theorem write_scope (id key st sc ps xs) :
    write id key (inScope sc st) ps xs = inScope sc (write id key st ps xs) := by
  have frame : Mixed.locals key (inScope sc st) xs = inScope sc (Mixed.locals key st xs) := by
    induction xs with
    | nil => rfl
    | cons w xs ih =>
      change saveLocal (Mixed.locals key (inScope sc st) xs) key w.1 w.2 =
        inScope sc (saveLocal (Mixed.locals key st xs) key w.1 w.2)
      rw [ih]
      generalize Mixed.locals key st xs = t
      cases syn : t.synthetic <;> simp [saveLocal,inScope,syn]
  simp only [write,frame,save_scope]

theorem Slots.afterNames (a : Slots s h id st ps) (xs : LocalWrites) :
    Slots s h id (Mixed.locals (headerKey h) st xs) ps := by
  induction xs with
  | nil => exact a
  | cons w xs ih =>
    refine ⟨a.ready.locals _,?_,?_,ih.fields⟩
    · change PlainScope (saveLocal _ _ _ _)
      unfold saveLocal
      split <;> exact ⟨ih.plain.cur,ih.plain.root,ih.plain.subs,ih.plain.structs,ih.plain.types⟩
    · change (saveLocal _ _ _ _).names.get? "S" = _
      unfold saveLocal
      split <;> exact ih.owner

/-- Check local arithmetic in the incoming scope. Only after both kinds
of writes have been made does the new name enter that scope. -/
theorem bind_local {e w flat n} (x : Ident) (p pat stmt : Span) (sc) (d : Nat)
    (tree : LocalTail.Operand e w flat n) (a : Slots s h id st w.types)
    (present : LocalTail.Present (inScope sc st) w) (fuel : 6 * n ≤ d) :
    (stepStmtAt (d+4) (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt)).run (inScope sc st) =
      .ok ((),inScope ((x.text,.int,.none)::sc) (write id (headerKey h) st w.types w.names)) := by
  obtain ⟨i,j,value,_⟩ := (tree.runs (s := s) (h := h)).1 (d := d) (id := id)
    ⟨IntLet.under a.ready sc,present⟩ fuel (.inl rfl)
  rw [write_scope] at value
  refine bind_value x p pat stmt sc d ?_ ?_ value
  · intro f args
    cases tree <;> intro eq <;> cases eq
  · rw [actionCallAt]
    cases tree <;> rfl

/-- The checker loop in an open action scope. The returned scope is
discarded by stepBlockAt, but all type and resolution writes survive. -/
def visit (d id : Nat) (ss : List SStmt) : Check.M Unit := do
  for stmt in ss do stepStmtAt (d+28) stmt
  stepAt (d+28) useX (.def_ id)

/-- Each integer initializer here proves a concrete result. Mirror each
binding in the checker with that metadata, in the same lexical order. -/
def concreteScope (sc : List (String × Check.Ty)) :=
  sc.map fun (x,ty) => (x,ty,Check.Opaque.none)

private theorem concrete_lookup {sc : List (String × Check.Ty)} {x : String}
    (hit : sc.lookup x = some .int) : (concreteScope sc).lookup x = some (.int,.none) := by
  induction sc with
  | nil => contradiction
  | cons p sc ih =>
    obtain ⟨y,t⟩ := p
    simp only [concreteScope,List.map_cons,List.lookup_cons] at hit ⊢
    split at hit
    · cases hit; rfl
    · exact ih hit

def Visits (d : Nat) (sc : List (String × Check.Ty)) (ss : List SStmt)
    (ps : TypeWrites) (xs : LocalWrites) : Prop :=
  ∀ {s h id st}, Slots s h id st ps → ∃ finalScope,
    (visit d id ss).run (inScope (concreteScope sc) st) =
      .ok ((),inScope (concreteScope finalScope) (write id (headerKey h) st ps xs))

theorem Visits.finish (d : Nat) (sc : List (String × Check.Ty)) (x : sc.lookup "x" = some .int) :
    Visits d sc [] (returned 168) letNames := by
  intro s h id st a
  refine ⟨sc,?_⟩
  have run := return_local (d+19) 168 (by simp [inScope,concrete_lookup x])
    (a.withFrame (concreteScope sc))
  rw [write_scope] at run
  simp only [visit,List.forIn_nil,pure_bind]
  exact run

theorem Visits.done (d : Nat) (sc) :
    Visits d (("x",.int)::sc) [] (returned 168) letNames :=
  Visits.finish d _ rfl

/-- Prepend an initializer. Each occurrence can read any visible integer
name in the incoming scope, including an older binding of x itself. -/
theorem Visits.cons {d sc ss qs xs e w flat n} (x : Ident) (p pat stmt : Span)
    (tree : LocalTail.Operand e w flat n) (fuel : 6 * n ≤ d+24)
    (visible : ∀ u ∈ w.names, List.lookup u.2 sc = some Check.Ty.int)
    (rest : Visits d ((x.text,.int)::sc) ss qs xs) :
    Visits d sc (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss)
      (qs ++ w.types) (xs ++ w.names) := by
  intro s h id st a
  obtain ⟨before,after⟩ := a.split
  have first := bind_local x p pat stmt (concreteScope sc) (d+24) tree before (by
    intro u mem
    simp [inScope,concrete_lookup (visible u mem)]) fuel
  have next := after.afterNames w.names
  rw [Mixed.commute] at next
  obtain ⟨finalScope,last⟩ := rest next
  refine ⟨finalScope,?_⟩
  rw [Mixed.write_append]
  unfold visit at last ⊢
  simp only [List.forIn_cons,StateT.run_bind,first,ok_bind]
  exact last

theorem Visits.block {d ss qs xs} (outer : Span)
    (rest : Visits d [("x",.int)] ss qs xs)
    (a : Slots s h id st (qs ++ sumWrites)) (self : h.2.selfParam.isSome = true) :
    (stepBlockAt (d+29) (.mk (firstLet :: ss) useX outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (qs ++ sumWrites) xs) := by
  obtain ⟨before,after⟩ := a.split
  have first := start_let d before self
  obtain ⟨finalScope,last⟩ := rest after
  rw [stepBlockAt,arm_scope]
  unfold visit at last
  unfold inScope at first
  simp only [List.forIn_cons,StateT.run_bind,StateT.run_pure,first,ok_bind,pure_bind]
  rw [show xs = xs ++ [] by simp,Mixed.write_append]
  simp only [inScope,concreteScope,List.map_cons,List.map_nil] at last
  simp only [StateT.run_bind] at last
  rw [last]
  rfl

/-- The second initializer may read the first x, including when the
same spelling will be rebound. The return reads the second x. -/
theorem rebind_block {e w flat n} (stmt outer : Span) (d : Nat)
    (tree : LocalTail.Operand e w flat n) (bound : LocalTail.Bound "x" w)
    (fuel : 6 * n ≤ d+24)
    (a : Slots s h id st ((returned 168 ++ w.types) ++ sumWrites))
    (self : h.2.selfParam.isSome = true) :
    (stepBlockAt (d+29) (.mk [firstLet,.let_ (.mk (.path (Witness.path "x" 149))
        ⟨149,150⟩) none e stmt] useX outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st ((returned 168 ++ w.types) ++ sumWrites)
        (letNames ++ w.names)) := by
  exact Visits.block outer
    (Visits.cons (Witness.ident "x" 149) ⟨149,150⟩ ⟨149,150⟩ stmt tree fuel
      (by intro u mem; rw [bound u mem]; rfl) (Visits.done d [("x",.int)])) a self

theorem let_block (shadow : Bool) (outer : Span) (d : Nat) (a : Slots s h id st (letWrites shadow))
    (self : h.2.selfParam.isSome = true) :
    (stepBlockAt (d+29) (.mk (bindings shadow) useX outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (letWrites shadow) letNames) := by
  cases shadow
  · exact Visits.block outer (Visits.done d []) a self
  · exact rebind_block ⟨145,155⟩ outer d (.lit 2 ⟨153,154⟩)
      (by intro u mem; cases mem) (by omega) a self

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

theorem let_recordings {req : InputFile} (v : Valid (letGraphFor req shadow) req.key src) :
    ∃ last id, Front.run (letGraphFor req shadow) req.key = .ok last ∧
      last.stateTy = some (.def_ id) ∧ Recorded id last (letWrites shadow) ∧
      (Capture.stepCx last).resAtRec 0 ⟨175,176⟩ = some (.local_ "x") ∧
      (Capture.stepCx last).tyAtRec 0 ⟨128,132⟩ = some (.def_ id) ∧
      (Capture.stepCx last).tyAtRec 0 ⟨128,138⟩ = none ∧
      (Capture.stepCx last).tyAtRec 0 ⟨168,178⟩ = some (.def_ id) := by
  obtain ⟨last,id,front,state,_,reads,_,_,_,_,names,_⟩ := (let_trace shadow).front v
  refine ⟨last,id,front,state,reads,names _ (.head _),reads.1 (⟨128,132⟩,.state) ?_,
    reads.2 _ (by unfold Syntax.Inside; decide) ?_,reads.1 (⟨168,178⟩,.state) ?_⟩
  all_goals cases shadow <;> simp [letWrites,returned,secondWrites,sumWrites,flatWrites,Span.mk.injEq]

theorem let_accepted {req : InputFile} (v : Valid (letGraphFor req shadow) req.key src) :
    ∃ t, Corresponds (name := req.key) (letGraphFor req shadow) src (letWrites shadow) t :=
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

theorem return_value {s : Schema} (d : Nat) (fields : s.fields = [("n",.int)]) (ρ : Locals) (i : Int) :
    action s true (d+2) (("x",.scalar (.int i))::ρ) useX = ([row "n" i],false) := by
  unfold useX Witness.ret
  rw [action] <;> try solve | simp
  change (match buildRecord s (value s true (d+1)) (("x",.scalar (.int i))::ρ)
      [(Witness.ident "n" (168+4),some (Witness.ref "x" 175))] with
    | some (.state r) => ([r],false)
    | _ => ([],true)) = _
  unfold buildRecord
  rw [fields]
  rfl

theorem selected_execute {req : InputFile} {ss e} (v : Valid (graphAt req ss e) req.key src) (n : Int) :
    successors src (row "n" n) = execute src.layout 16 (receiver "n" n) ss e := by
  have sel := Witness.select_methods (i := implementation ss e) (template v)
  have decl := next_decl v
  have params : src.next.decl.params = [] := by rw [decl]; rfl
  have body : src.next.decl.body = .mk ss e ⟨112,233⟩ := by rw [decl]
  simp only [successors, run, sel.roles.next.path, entry, params, body]
  rfl

theorem let_source {req : InputFile} (v : Valid (letGraphFor req shadow) req.key src) (n : Int) :
    successors src (row "n" n) =
      ((letOutcome shadow n).1.map (row "n"), (letOutcome shadow n).2) := by
  have sel := Witness.select_methods (i := implementation (bindings shadow) useX) (template v)
  rw [selected_execute v]
  have first := outer_value src.layout n 12
  have name : one (Witness.path "x" 122) = some "x" := rfl
  have next : one (Witness.path "x" 149) = some "x" := rfl
  cases shadow <;>
    simp only [execute,bindings,firstLet,again,statements,bindLocal,name,next,Option.mapM_none,
      Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some,pure,first,letOutcome]
  all_goals cases (i64 (n+1) && i64 (n+1+1)) <;>
    simp [value,show checked 2 = some (.scalar (.int 2)) by rfl,return_value 14 sel.fields]

theorem let_outcomes {req : InputFile} (v : Valid (letGraphFor req shadow) req.key src) :
    ∃ t, Corresponds (name := req.key) (letGraphFor req shadow) src (letWrites shadow) t ∧ ∀ n,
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
