import Pipeline.Surface.Tr.Preservation.ScalarSites

/-! # Experimental #249, span-independent scalar translation

Project the literal check from the independent block loop. At translation
use the final tables for this graph, including the relocated local read.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Sites
open _root_.Surface TypedTLA
open BlockAt (MethodSites Surround Outer)

variable {d : Outer} {o : Nat} {p : Surround} {m : MethodSites} {b : Span} {a : Sites} {q : Int} {src : Source}

theorem fits_file (v : Valid (a.atFile d o p m b q) d.selection.key src) : i64 q = true := by
  have run : read (m.owned o p b (a.body q) a.result) "demo" = some src := (d.read_eq _).symm.trans v.1
  unfold MethodSites.owned Witness.withMethods read at run
  simp only [List.filterMap_cons,List.filterMap_nil,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,_,s,_,_,_,_,_,_,parts,rfl⟩ := run
  obtain ⟨_,impl,_⟩ := sized_member parts (.impl (m.ownedDecl o p b (a.body q) a.result)) (.tail _ (.tail _ (.head _)))
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at impl
  obtain ⟨_,_,_,methods,rfl⟩ := impl
  obtain ⟨_,step,_⟩ := sized_member methods (m.header b (a.body q) a.result).2 (.tail _ (.head _))
  simp only [functionSize,MethodSites.header,Witness.step,Witness.receiver,Option.bind_eq_bind,Option.bind_eq_some_iff,
    pure,Option.some.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,rfl,_,_,t,loop,_,_,rfl⟩ := step
  simp only [block,body,List.forIn_cons,Option.mapM_none,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at loop
  obtain ⟨_,⟨_,⟨_,_,_,rfl,_,_,_,_,rfl⟩,rest⟩,_⟩ := loop
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
  obtain ⟨_,⟨_,_,_,rfl,u,hit,_⟩,_⟩ := rest
  rw [expr] at hit
  change (do guard (i64 q); return ⟨.int,leaf⟩ : Option Typed) = some u at hit
  cases hq : i64 q
  · rw [hq] at hit
    contradiction
  · rfl

theorem fits_owned (v : Valid (a.atOwner o p m b q) "demo" src) : i64 q = true :=
  fits_file (d := .standard) (o := o) (p := p) (m := m) (a := a) (b := b) (q := q) v

theorem fits_in (v : Valid (a.atSites p m b q) "demo" src) : i64 q = true :=
  fits_owned (o := 42) (p := p) (a := a) (m := m) (b := b) (q := q) v

theorem fits_method (v : Valid (a.atMethod m b q) "demo" src) : i64 q = true :=
  fits_in (p := .standard) (a := a) (m := m) (b := b) (q := q) v

theorem fits_at (v : Valid (a.atBlock b q) "demo" src) : i64 q = true :=
  fits_method (m := .standard) (a := a) (b := b) (q := q) v

theorem fits {req : InputFile} (v : Valid (a.input q req) req.key src) : i64 q = true :=
  fits_file (a := a) (d := { Outer.standard with selection := req }) (o := 42) (p := .standard)
    (m := .standard) (b := ⟨112,233⟩) (q := q) v

private theorem size_eq (m : MethodSites) (b : Span) (a : Sites) (q : Int) (fit : i64 q = true) (s : Schema) (r : Requests) :
    functionSize s r true (m.header b (a.body q) a.result).2 =
      functionSize s r true (stepHeader (stmts 0) useX).2 := by
  have lit (env : Env) (want : Option SortTy) :
      expr s true 16 env false want (.mk (.int q) a.literal) =
      expr s true 16 env false want (.mk (.int 0) a.literal) := by
    rw [expr]
    change (do guard (i64 q); return ⟨.int,leaf⟩ : Option Typed) = _
    rw [fit]
    rfl
  simp only [functionSize,MethodSites.header,stepHeader,Witness.step,Witness.receiver,block,body,stmts,
    List.forIn_cons,List.forIn_nil,lit]
  rfl

theorem valid_file (a : Sites) (d : Outer) (o : Nat) (p : Surround) (m : MethodSites) (b : Span) (q : Int) :
    (∃ src, Valid (a.atFile d o p m b q) d.selection.key src) ↔ wellFormed (a.atFile d o p m b q) ∧ i64 q = true := by
  constructor
  · rintro ⟨src,v⟩
    exact ⟨v.2.1,fits_file v⟩
  · rintro ⟨wf,fit⟩
    have wf' : wellFormed (a.atFile d o p m b q) = wellFormed (request 0) :=
      Eq.trans wf (by decide +kernel)
    have ok : (bounded (a.atFile d o p m b q) d.selection.key).isSome = (bounded (request 0) "demo").isSome := by
      have methods (o : Nat) (p : Surround) (m : MethodSites) (b ss e) : (m.ownedDecl o p b ss e).items =
          [p.start.2,(m.header b ss e).2,p.allowed.2,p.safe.2] := rfl
      change _ = (bounded (MethodSites.standard.owned 42 .standard ⟨112,233⟩ (stmts 0) useX) "demo").isSome
      unfold bounded
      rw [wf']
      unfold atFile
      rw [d.read_eq]
      unfold MethodSites.owned Witness.withMethods read
      simp only [List.filterMap_cons,List.filterMap_nil,Option.bind_eq_bind,
        List.mapM_cons,List.mapM_nil,Option.bind_some,pure,methods,size_eq m b a q fit,
        Option.isSome_filter,Option.any_bind,Function.comp_def,Option.any_some]
      rfl
    obtain ⟨src,hit⟩ := Option.isSome_iff_exists.mp (ok.trans (by decide +kernel))
    exact ⟨src,bounded_iff.mp hit⟩

theorem valid_owned (a : Sites) (o : Nat) (p : Surround) (m : MethodSites) (b : Span) (q : Int) :
    (∃ src, Valid (a.atOwner o p m b q) "demo" src) ↔ wellFormed (a.atOwner o p m b q) ∧ i64 q = true :=
  valid_file a .standard o p m b q

/-- Reuse one successful structural walk for every integer literal and
every enclosing position. The overwritten initializer stays strict. -/
theorem file_window (wf : wellFormed (a.atFile d o p m b 0)) (d' : Outer) (o' : Nat) (t : Span) (q : Int) :
    (∃ src, Valid (a.atFile d' o' {p with extent := t} m b q) d'.selection.key src) ↔
      i64 q = true ∧ MethodSites.FitsFile d' p o' t := by
  rw [valid_file, and_comm]
  have same : wellFormed (a.atFile d o p m b q) := wf
  exact and_congr_right fun _ => MethodSites.file_placement
    (d := d) (o := o) (p := p) (m := m) (b := b) (ss := a.body q) (e := a.result) same d' o' t

/-- Reuse one successful structural walk for every integer literal and
every enclosing position. The overwritten initializer stays strict. -/
theorem owner_window (wf : wellFormed (a.atOwner o p m b 0)) (o' : Nat) (t : Span) (q : Int) :
    (∃ src, Valid (a.atOwner o' {p with extent := t} m b q) "demo" src) ↔
      i64 q = true ∧ MethodSites.Fits p o' t := by
  rw [valid_owned, and_comm]
  have same : wellFormed (a.atOwner o p m b q) := wf
  exact and_congr_right fun _ => MethodSites.owner_placement
    (o := o) (p := p) (m := m) (b := b) (ss := a.body q) (e := a.result) same o' t

theorem valid_in (a : Sites) (p : Surround) (m : MethodSites) (b : Span) (q : Int) :
    (∃ src, Valid (a.atSites p m b q) "demo" src) ↔ wellFormed (a.atSites p m b q) ∧ i64 q = true :=
  valid_owned a 42 p m b q

theorem valid_method (a : Sites) (m : MethodSites) (b : Span) (q : Int) :
    (∃ src, Valid (a.atMethod m b q) "demo" src) ↔ wellFormed (a.atMethod m b q) ∧ i64 q = true :=
  valid_in a .standard m b q

theorem valid_at (a : Sites) (b : Span) (q : Int) :
    (∃ src, Valid (a.atBlock b q) "demo" src) ↔ wellFormed (a.atBlock b q) ∧ i64 q = true :=
  valid_method a .standard b q

theorem valid_iff (a : Sites) (q : Int) (req : InputFile := .demo) :
    (∃ src, Valid (a.input q req) req.key src) ↔ wellFormed (a.input q req) ∧ i64 q = true :=
  valid_file a { Outer.standard with selection := req } 42 .standard .standard ⟨112,233⟩ q

private theorem forms {region : Span} (loc : a.InRegion region) (q : Int) {id st}
    (hits : Mixed.Reads id (Capture.stepCx st) a.writes)
    (dispatch : MethodSites.DispatchIn region st) (names : Mixed.Names (Capture.stepCx st) a.paths) :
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

theorem trace_file (wf : wellFormed (a.atFile d o p m b q)) :
    MethodSites.TraceIn m b (a.body q) a.result a.writes a.paths := by
  have loc := (places_file wf).1
  exact ⟨loc.types,loc.names,fun slots => recordings_in loc 99971 _ slots rfl,
    fun hits dispatch names => (forms loc q hits dispatch names).1⟩

theorem trace_owned (wf : wellFormed (a.atOwner o p m b q)) :
    MethodSites.TraceIn m b (a.body q) a.result a.writes a.paths :=
  trace_file (d := .standard) (o := o) (p := p) (m := m) (a := a) (b := b) (q := q) wf

theorem trace_in (wf : wellFormed (a.atSites p m b q)) :
    MethodSites.TraceIn m b (a.body q) a.result a.writes a.paths :=
  trace_owned (o := 42) (p := p) (a := a) (m := m) (b := b) (q := q) wf

theorem trace_method (wf : wellFormed (a.atMethod m b q)) :
    MethodSites.TraceIn m b (a.body q) a.result a.writes a.paths :=
  trace_in (p := .standard) (a := a) (m := m) (b := b) (q := q) wf

private theorem standard_trace (loc : a.InRegion ⟨89,233⟩) (q : Int) :
    Trace (a.body q) a.result a.writes a.paths :=
  ⟨loc.types,loc.names,fun slots => recordings_in loc 99971 _ slots rfl,
    fun hits dispatch names => (forms loc q hits dispatch names).1⟩

theorem trace_at (wf : wellFormed (a.atBlock b q)) :
    Trace (a.body q) a.result a.writes a.paths :=
  standard_trace (places_method (m := .standard) (b := b) (a := a) (q := q) wf).1 q

theorem trace {req : InputFile} (wf : wellFormed (a.input q req)) :
    Trace (a.body q) a.result a.writes a.paths :=
  standard_trace (places_file (d := { Outer.standard with selection := req }) (o := 42)
    (p := .standard) (m := .standard) (b := ⟨112,233⟩) (a := a) (q := q) wf).1 q

theorem accepted_file (v : Valid (a.atFile d o p m b q) d.selection.key src) :
    ∃ t, MethodSites.CorrespondsIn (name := d.selection.key) m.extent (a.atFile d o p m b q) src a.writes t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target (step q) ∧
      ∃ last, Front.run (a.atFile d o p m b q) d.selection.key = .ok last ∧
        (Capture.stepCx last).resAtRec 0 a.readSpan = some (.local_ "x") := by
  obtain ⟨t,c,names,model,last,front,locals⟩ :=
    MethodSites.accepted_file (trace_file v.2.1) v (next := step q)
      (fun hits dispatch names => (forms (places_file v.2.1).1 q hits dispatch names).2)
  exact ⟨t,c,names,model,last,front,locals _ (.head _)⟩

theorem accepted_owned (v : Valid (a.atOwner o p m b q) "demo" src) :
    ∃ t, MethodSites.CorrespondsIn m.extent (a.atOwner o p m b q) src a.writes t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target (step q) ∧
      ∃ last, Front.run (a.atOwner o p m b q) "demo" = .ok last ∧
        (Capture.stepCx last).resAtRec 0 a.readSpan = some (.local_ "x") :=
  accepted_file (d := .standard) (o := o) (p := p) (m := m) (a := a) (b := b) (q := q) v

theorem accepted_in (v : Valid (a.atSites p m b q) "demo" src) :
    ∃ t, MethodSites.CorrespondsIn m.extent (a.atSites p m b q) src a.writes t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target (step q) ∧
      ∃ last, Front.run (a.atSites p m b q) "demo" = .ok last ∧
        (Capture.stepCx last).resAtRec 0 a.readSpan = some (.local_ "x") :=
  accepted_owned (o := 42) (p := p) (a := a) (m := m) (b := b) (q := q) v

theorem accepted_method (v : Valid (a.atMethod m b q) "demo" src) :
    ∃ t, MethodSites.CorrespondsIn m.extent (a.atMethod m b q) src a.writes t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target (step q) ∧
      ∃ last, Front.run (a.atMethod m b q) "demo" = .ok last ∧
        (Capture.stepCx last).resAtRec 0 a.readSpan = some (.local_ "x") :=
  accepted_in (p := .standard) (a := a) (m := m) (b := b) (q := q) v

theorem accepted_at (v : Valid (a.atBlock b q) "demo" src) :
    ∃ t, Corresponds (a.atBlock b q) src a.writes t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target (step q) ∧
      ∃ last, Front.run (a.atBlock b q) "demo" = .ok last ∧
        (Capture.stepCx last).resAtRec 0 a.readSpan = some (.local_ "x") :=
  accepted_method (m := .standard) (a := a) (b := b) (q := q) v

theorem accepted {req : InputFile} (v : Valid (a.input q req) req.key src) :
    ∃ t, Corresponds (name := req.key) (a.input q req) src a.writes t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target (step q) ∧
      ∃ last, Front.run (a.input q req) req.key = .ok last ∧
        (Capture.stepCx last).resAtRec 0 a.readSpan = some (.local_ "x") :=
  accepted_file (a := a) (q := q) (b := ⟨112,233⟩) (d := { Outer.standard with selection := req })
    (o := 42) (p := .standard) (m := .standard) v

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Sites
