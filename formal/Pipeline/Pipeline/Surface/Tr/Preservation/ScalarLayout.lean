import Pipeline.Surface.Tr.Preservation.ScalarSites

/-! # Experimental #249, span-independent scalar translation

Project the literal check from the independent block loop. At translation
use the final tables for this graph, including the relocated local read.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Sites
open _root_.Surface TypedTLA

variable {a : Sites} {q : Int} {src : Source}

theorem fits (v : Valid (a.input q) "demo" src) : i64 q = true := by
  obtain ⟨_,t,run,_⟩ := step_size (ss := a.body q) (e := a.result) v
  simp only [block,body,List.forIn_cons,Option.mapM_none,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,⟨_,⟨_,_,_,rfl,_,_,_,_,rfl⟩,rest⟩,_⟩ := run
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
  obtain ⟨_,⟨_,_,_,rfl,u,hit,_⟩,_⟩ := rest
  rw [expr] at hit
  change (do guard (i64 q); return ⟨.int,leaf⟩ : Option Typed) = some u at hit
  cases hq : i64 q
  · rw [hq] at hit
    contradiction
  · rfl

private theorem size_eq (a : Sites) (q : Int) (fit : i64 q = true) (s : Schema) (r : Requests) :
    functionSize s r true (stepHeader (a.body q) a.result).2 =
      functionSize s r true (stepHeader (stmts 0) useX).2 := by
  have lit (env : Env) (want : Option SortTy) :
      expr s true 16 env false want (.mk (.int q) a.literal) =
      expr s true 16 env false want (.mk (.int 0) a.literal) := by
    rw [expr]
    change (do guard (i64 q); return ⟨.int,leaf⟩ : Option Typed) = _
    rw [fit]
    rfl
  simp only [functionSize,stepHeader,Witness.step,Witness.receiver,block,body,stmts,
    List.forIn_cons,List.forIn_nil,lit]
  rfl

theorem valid_iff (a : Sites) (q : Int) :
    (∃ src, Valid (a.input q) "demo" src) ↔ wellFormed (a.input q) ∧ i64 q = true := by
  constructor
  · rintro ⟨src,v⟩
    exact ⟨v.2.1,fits v⟩
  · rintro ⟨wf,fit⟩
    have wf' : wellFormed (a.input q) = wellFormed (request 0) :=
      Eq.trans wf (by decide +kernel)
    have ok : (bounded (a.input q) "demo").isSome = (bounded (request 0) "demo").isSome := by
      have methods (ss e) : (implementation ss e).items =
          [(Capture.start "val").2,(stepHeader ss e).2,Capture.allowed.2,Capture.safe.2] := rfl
      unfold bounded
      rw [wf']
      unfold input request graph Witness.withMethods read
      simp only [List.filterMap_cons,List.filterMap_nil,Option.bind_eq_bind,
        List.mapM_cons,List.mapM_nil,Option.bind_some,pure,methods,size_eq a q fit,
        Option.isSome_filter,Option.any_bind,Function.comp_def,Option.any_some]
      rfl
    obtain ⟨src,hit⟩ := Option.isSome_iff_exists.mp (ok.trans (by decide +kernel))
    exact ⟨src,bounded_iff.mp hit⟩

private theorem forms (loc : a.Places) (q : Int) {id st}
    (hits : Mixed.Reads id (Capture.stepCx st) a.writes)
    (dispatch : Dispatch st) (names : Mixed.Names (Capture.stepCx st) a.paths) :
    Body id "n" (Capture.stepCx st) Γ 16 1000 (a.body q) a.result ∧
    ∀ {s}, Layout s id (Capture.stepCx st) "n" →
      blockTr Γ (Capture.stepCx st) 1000 (a.body q) a.result = .ok (step q) := by
  let cx := Capture.stepCx st
  let inner := cx.bind "x"
  let last := inner.bind "x"
  let Δ := Γ.extend "step.x" .int
  have first : Number id cx "n" Γ 16 997 a.plus sum := by
    have base := hits (a.base,.state) (by simp [writes,totals,flat])
    obtain ⟨left,right,_⟩ := loc.init.binary
    obtain ⟨field,lit,_⟩ := left.binary
    exact .op _ true (.op _ true (.field (Witness.ident "n" a.field) rfl rfl base)
      (.lit 1 (dispatch _ lit.span)) (dispatch _ field.span) (dispatch _ lit.span))
      (.lit 1 (dispatch _ right.span)) (dispatch _ left.span) (dispatch _ right.span)
  have second : Number id inner "n" Δ 16 995 (.mk (.int q) a.literal) (Tm.intLit q) :=
    .lit q (dispatch _ loc.next)
  have lastRead : Number id last "n" (Δ.extend "step.x" .int) 15 990 (Witness.ref "x" a.useAt)
      (varTerm (x := "step.x") rfl) :=
    .read (cx := last) (Witness.ident "x" a.useAt) (names _ (.head _)) rfl rfl
  have record := hits (a.record,.state) (.head _)
  have shortName (i : Nat) : Fragment.one (Witness.path "x" i) = some "x" := by
    simp [Fragment.one,Witness.path,Witness.ident,show short "x" = true by decide,guard]
  constructor
  · exact .bind (Witness.ident "x" a.binder) _ _ _ (shortName a.binder)
      (by change "x" ≠ "self"; decide)
      (by change "step.x" ≠ "self"; decide) first
      (.bind (Witness.ident "x" a.shadow) _ _ _ (shortName a.shadow)
        (by change "x" ≠ "self"; decide)
        (by change "step.x" ≠ "self"; decide) second (.ret _ _ rfl record lastRead))
  · intro s layout
    have l : Layout s id inner "n" := ⟨layout.fields,⟨layout.target.plain,layout.target.slot⟩,layout.self⟩
    have r : Layout s id last "n" := ⟨l.fields,⟨l.target.plain,l.target.slot⟩,l.self⟩
    exact Order.translate_bind (x := Witness.ident "x" a.binder) first layout
      (Order.translate_bind (x := Witness.ident "x" a.shadow) second l
        (Witness.Action.return_field 990 (Witness.path "S" a.owner) (field := Witness.ident "n" a.label)
          r.target rfl record (lastRead.term r)))

theorem trace (wf : wellFormed (a.input q)) :
    Trace (a.body q) a.result a.writes a.paths := by
  have loc := places wf
  exact ⟨loc.types,loc.names,fun slots => recordings loc 99971 _ slots rfl,
    fun hits dispatch names => (forms loc q hits dispatch names).1⟩

theorem accepted (v : Valid (a.input q) "demo" src) :
    ∃ t, Corresponds (a.input q) src a.writes t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target (step q) ∧
      ∃ last, Front.run (a.input q) "demo" = .ok last ∧
        (Capture.stepCx last).resAtRec 0 a.readSpan = some (.local_ "x") := by
  have proof := trace v.2.1
  obtain ⟨t,built,c,names,model⟩ := proof.replay_model v
  obtain ⟨last,id,front,_,layout,reads,_,_,_,dispatch,locals,_⟩ := proof.front v
  have sel := Witness.select_methods (i := implementation (a.body q) a.result) v
  have l : Layout src.layout id (Capture.stepCx last) "n" := by
    refine ⟨sel.fields,⟨layout.plain,?_⟩,rfl⟩
    rw [sel.state]
    exact layout.slot
  have decl := next_decl (ss := a.body q) (e := a.result) v
  have exactStep := (selected_block (st := last) (i := implementation (a.body q) a.result)
    (ss := a.body q) (e := a.result) (sp := ⟨112,233⟩) v (by rw [decl]; rfl) (by rw [decl])
    layout.plain.effects).trans ((forms (places v.2.1) q reads.1 dispatch locals).2 l)
  refine ⟨t,c,names,?_,last,front,locals _ (.head _)⟩
  obtain ⟨other,_,run,_,_,_,_,_,_,kept,ty,_⟩ := c
  obtain rfl := Except.ok.inj (front.symm.trans run)
  obtain ⟨_,b,_,_,_,next,_,_,body,_⟩ := kept
  have eq : t.model.M.next = b.a := by rw [body]
  clear body
  generalize t.model.S = S at ty b next
  subst S
  obtain rfl := Except.ok.inj (next.symm.trans exactStep)
  rw [model] at eq ⊢
  change built.a = _ at eq
  exact congrArg (fun act => { Capture.target built with next := act }) eq

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Sites
