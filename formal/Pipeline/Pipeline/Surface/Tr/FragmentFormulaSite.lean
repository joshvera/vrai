import Pipeline.Surface.Tr.FragmentExtendedTerms

/-! # Experimental F0019 / #248, reading a selected formula at the actual front end -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check CoveredBody

variable {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st : St}
  {e : _root_.Surface.Expr} {ps qs : List Span} {n : Nat} {outer : Span}

/-- Follow one syntactically selected occurrence. The suffix frame from
the general traversal preserves this particular list of writes. -/
private theorem step_visit {post : St → St}
    (runHead : ∀ {u tail}, LoopReady s id (h :: tail) u → Scalar s id u →
      (bodyLoop (h :: tail) []).run u = (bodyLoop tail []).run (post u) ∧
      LoopReady s id tail (post u) ∧ Earlier 0 u (post u) ∧ (post u).synthetic = false)
    (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, Step s k) (mem : h ∈ hs) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧ Earlier h.2.span.hi (post mid) checked := by
  induction hs generalizing st with
  | nil => contradiction
  | cons k hs ih =>
    obtain ⟨form,rest⟩ := List.forall_mem_cons.mp forms
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨step,tail,keep,mode⟩ := runHead ready scalar
      obtain ⟨checked,loop,_,_,_,frame,_⟩ :=
        step_loop tail (scalar.transfer keep.toStable) mode rest []
      exact ⟨checked,st,hs,step.trans loop,ready,frame _ (List.pairwise_cons.mp ready.ordered).1⟩
    · obtain ⟨_,step,tail,_,_,keep,_⟩ := form ready scalar []
      obtain ⟨checked,mid,more,run,visit,frame⟩ :=
        ih tail (scalar.transfer (keep 0 (Nat.zero_le _)).toStable) rest later
      exact ⟨checked,mid,more,step.trans run,visit,frame⟩

private theorem grouped_visit {post : St → St}
    (runHead : ∀ {u tail}, LoopReady s id (h :: tail) u → Scalar s id u →
      (bodyLoop (h :: tail) []).run u = (bodyLoop tail []).run (post u) ∧
      LoopReady s id tail (post u) ∧ Earlier 0 u (post u) ∧ (post u).synthetic = false)
    (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, GroupedFuel s k) (mem : h ∈ hs) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧ Earlier h.2.span.hi (post mid) checked := by
  exact step_visit runHead ready scalar (fun k i => (forms k i).anchored.toStep) mem

private theorem wrapped_visit {post : St → St}
    (runHead : ∀ {u tail}, LoopReady s id (h :: tail) u → Scalar s id u →
      (bodyLoop (h :: tail) []).run u = (bodyLoop tail []).run (post u) ∧
      LoopReady s id tail (post u) ∧ Earlier 0 u (post u) ∧ (post u).synthetic = false)
    (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, WrappedFuel s k) (mem : h ∈ hs) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧ Earlier h.2.span.hi (post mid) checked := by
  exact grouped_visit runHead ready scalar (fun k i => (forms k i).grouped) mem

private theorem joint_visit {post : St → St}
    (runHead : ∀ {u tail}, LoopReady s id (h :: tail) u → Scalar s id u →
      (bodyLoop (h :: tail) []).run u = (bodyLoop tail []).run (post u) ∧
      LoopReady s id tail (post u) ∧ Earlier 0 u (post u) ∧ (post u).synthetic = false)
    (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, JointFuel s k) (mem : h ∈ hs) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧ Earlier h.2.span.hi (post mid) checked := by
  exact wrapped_visit runHead ready scalar (fun k i => (forms k i).wrapped) mem

private theorem operands_visit {post : St → St}
    (runHead : ∀ {u tail}, LoopReady s id (h :: tail) u → Scalar s id u →
      (bodyLoop (h :: tail) []).run u = (bodyLoop tail []).run (post u) ∧
      LoopReady s id tail (post u) ∧ Earlier 0 u (post u) ∧ (post u).synthetic = false)
    (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, OperandsFuel s k) (mem : h ∈ hs) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧ Earlier h.2.span.hi (post mid) checked := by
  exact joint_visit runHead ready scalar (fun k i => (forms k i).joint) mem

private theorem stack_visit {post : St → St}
    (runHead : ∀ {u tail}, LoopReady s id (h :: tail) u → Scalar s id u →
      (bodyLoop (h :: tail) []).run u = (bodyLoop tail []).run (post u) ∧
      LoopReady s id tail (post u) ∧ Earlier 0 u (post u) ∧ (post u).synthetic = false)
    (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, StackFuel s k) (mem : h ∈ hs) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧ Earlier h.2.span.hi (post mid) checked := by
  exact operands_visit runHead ready scalar (fun k i => (forms k i).operands) mem

private theorem demand_visit {post : St → St}
    (runHead : ∀ {u tail}, LoopReady s id (h :: tail) u → Scalar s id u →
      (bodyLoop (h :: tail) []).run u = (bodyLoop tail []).run (post u) ∧
      LoopReady s id tail (post u) ∧ Earlier 0 u (post u) ∧ (post u).synthetic = false)
    (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, DemandFuel s k) (mem : h ∈ hs) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧ Earlier h.2.span.hi (post mid) checked := by
  exact stack_visit runHead ready scalar (fun k i => (forms k i).stack) mem

private theorem copy_visit {post : St → St}
    (runHead : ∀ {u tail}, LoopReady s id (h :: tail) u → Scalar s id u →
      (bodyLoop (h :: tail) []).run u = (bodyLoop tail []).run (post u) ∧
      LoopReady s id tail (post u) ∧ Earlier 0 u (post u) ∧ (post u).synthetic = false)
    (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, CopyFuel s k) (mem : h ∈ hs) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧ Earlier h.2.span.hi (post mid) checked := by
  exact demand_visit runHead ready scalar (fun k i => (forms k i).demand) mem

private theorem entry_visit {post : St → St}
    (runHead : ∀ {u tail}, LoopReady s id (h :: tail) u → Scalar s id u →
      (bodyLoop (h :: tail) []).run u = (bodyLoop tail []).run (post u) ∧
      LoopReady s id tail (post u) ∧ Earlier 0 u (post u) ∧ (post u).synthetic = false)
    (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, EntryFuel s k) (mem : h ∈ hs) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧ Earlier h.2.span.hi (post mid) checked := by
  exact copy_visit runHead ready scalar (fun k i => .inl (forms k i)) mem

private theorem many_visit {post : St → St}
    (runHead : ∀ {u tail}, LoopReady s id (h :: tail) u → Scalar s id u →
      (bodyLoop (h :: tail) []).run u = (bodyLoop tail []).run (post u) ∧
      LoopReady s id tail (post u) ∧ Earlier 0 u (post u) ∧ (post u).synthetic = false)
    (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, ManyFuel s k) (mem : h ∈ hs) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧ Earlier h.2.span.hi (post mid) checked := by
  exact entry_visit runHead ready scalar (fun k i => .inl (forms k i)) mem

private theorem direct_visit {post : St → St}
    (runHead : ∀ {u tail}, LoopReady s id (h :: tail) u → Scalar s id u →
      (bodyLoop (h :: tail) []).run u = (bodyLoop tail []).run (post u) ∧
      LoopReady s id tail (post u) ∧ Earlier 0 u (post u) ∧ (post u).synthetic = false)
    (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, DirectFuel s k) (mem : h ∈ hs) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧ Earlier h.2.span.hi (post mid) checked := by
  exact many_visit runHead ready scalar (fun k i => .inl (forms k i)) mem

private theorem math_visit {post : St → St}
    (runHead : ∀ {u tail}, LoopReady s id (h :: tail) u → Scalar s id u →
      (bodyLoop (h :: tail) []).run u = (bodyLoop tail []).run (post u) ∧
      LoopReady s id tail (post u) ∧ Earlier 0 u (post u) ∧ (post u).synthetic = false)
    (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, MathFuel s k) (mem : h ∈ hs) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧ Earlier h.2.span.hi (post mid) checked := by
  exact direct_visit runHead ready scalar (fun k i => .inl (forms k i)) mem

private theorem first_visit {post : St → St}
    (runHead : ∀ {u tail}, LoopReady s id (h :: tail) u → Scalar s id u →
      (bodyLoop (h :: tail) []).run u = (bodyLoop tail []).run (post u) ∧
      LoopReady s id tail (post u) ∧ Earlier 0 u (post u) ∧ (post u).synthetic = false)
    (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, FirstFuel s k) (mem : h ∈ hs) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧ Earlier h.2.span.hi (post mid) checked := by
  exact math_visit runHead ready scalar (fun k i => (forms k i).math) mem

private theorem visit {post : St → St}
    (runHead : ∀ {u tail}, LoopReady s id (h :: tail) u → Scalar s id u →
      (bodyLoop (h :: tail) []).run u = (bodyLoop tail []).run (post u) ∧
      LoopReady s id tail (post u) ∧ Earlier 0 u (post u) ∧ (post u).synthetic = false)
    (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, NestedFuel s k) (mem : h ∈ hs) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧ Earlier h.2.span.hi (post mid) checked := by
  exact first_visit runHead ready scalar (fun k i => (forms k i).first) mem

theorem formula_visit (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, WithFormulas k) (mem : h ∈ hs)
    (shape : h.2.body = .mk [] e outer) (tree : BoolFormula e ps qs n) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧
      Earlier h.2.span.hi (BoolTree.finish ps id h mid) checked := by
  apply visit (post := BoolTree.finish ps id h) _ ready scalar
    (fun k m => .inl (.inl (.inl (.inl (.inl (forms k m)))))) mem
  intro u tail start _
  obtain ⟨step,rest⟩ := tree.advance shape start []
  exact ⟨step,rest,((Earlier.enter 0 id h u).save_bools
    (fun _ _ => Nat.zero_le _) (headerKey h)).leave,rfl⟩

theorem formula_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithFormulas k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = .mk [] e outer) (tree : BoolFormula e ps qs n) :
    ∃ last, Front.run g m = .ok last ∧
      ∀ p, Syntax.Inside h.2.span p →
        let cx := NamedLt.bound h last
        (p ∈ ps ∧ cx.tyAtRec cx.unit p = some .bool) ∨
        (p ∉ ps ∧ cx.tyAtRec cx.unit p = none) := by
  obtain ⟨file,_,_,_,_,_,_,_,checked,last,r,_⟩ := formula_terms v forms
  have plan := r.prepared
  rw [plan.file] at hf
  obtain rfl : f = file := List.mem_singleton.mp hf
  have cases := forms f (by rw [plan.file]; exact .head _)
  have ready := recording_start v plan.file plan.start
  obtain ⟨label,fields⟩ := plan.plan.targets.formula_fields cases ready
  obtain ⟨_,_,_,loop,visit,frame⟩ :=
    formula_visit ready (plan.scalar label fields) cases mem shape tree
  have bodies := r.bodies
  rw [plan.start.traversal, loop] at bodies
  cases bodies
  exact ⟨last,r.front,fun _ inside =>
    BoolFormula.reads visit (body_at mem frame r.lower.stable r.lower.reads) inside⟩

/-- Recover all three kinds of recorded types and the negative answers
in the same final state, with the actual singleton layout at that ID. -/
theorem group_reads {g : Graph} {m : String} {src : Source} {f : SourceFile} {xs ys : TypeWrites}
    {paths : LocalWrites}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithGroups k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = .mk [] e outer) (tree : GroupedFormula e xs ys paths n) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx xs ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ xs, p ≠ w.1) →
        cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx paths ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ paths, p ≠ w.1) →
        cx.resAtRec cx.unit p = none := by
  obtain ⟨file,_,_,_,_,_,id,_,checked,last,r,_⟩ := group_terms v forms
  have plan := r.prepared
  rw [plan.file] at hf
  obtain rfl : f = file := List.mem_singleton.mp hf
  have cases := forms f (by rw [plan.file]; exact .head _)
  have ready := recording_start v plan.file plan.start
  obtain ⟨label,fields⟩ := plan.plan.targets.group_fields cases ready
  have scalar := plan.scalar label fields
  obtain ⟨_,_,_,loop,atSite,frame⟩ :=
    visit (post := Mixed.finishParams xs paths id h) (fun {u _} start layout => by
      obtain ⟨step,rest⟩ := Mixed.group_advance tree shape start layout []
      exact ⟨step,rest,Mixed.group_keeps tree shape (start.inputs _ (.head _)).1 id u (Nat.zero_le _),rfl⟩)
      ready scalar (fun k m => .inl (.inl (.inl (.inl (cases k m))))) mem
  have bodies := r.bodies
  rw [plan.start.traversal, loop] at bodies
  cases bodies
  exact ⟨last,id,r.front,r.lower.result.state,scalar.transfer r.stable,
    Mixed.group_types tree shape atSite (body_at mem frame r.lower.stable r.lower.reads),
    Mixed.group_names tree shape atSite (body_at mem frame r.lower.stable r.lower.reads)⟩

/-- The initializer and tail occupy the same final recording tables.
The tail's path resolves to the new binder even when it shadows a formal. -/
theorem let_reads {g : Graph} {m : String} {src : Source} {f : SourceFile} {xs ys : TypeWrites}
    {paths : LocalWrites} (a : IntLet)
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithLets k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = a.body) (tree : GroupedOperand a.value xs ys paths n) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx (a.marks ++ xs) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ w ∈ a.marks ++ xs, p ≠ w.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx (a.names ++ paths) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ w ∈ a.names ++ paths, p ≠ w.1) → cx.resAtRec cx.unit p = none := by
  obtain ⟨file,_,_,_,_,_,id,_,checked,last,r,_⟩ := let_terms v forms
  have plan := r.prepared
  rw [plan.file] at hf
  obtain rfl : f = file := List.mem_singleton.mp hf
  have cases := forms f (by rw [plan.file]; exact .head _)
  have ready := recording_start v plan.file plan.start
  obtain ⟨label,fields⟩ := plan.plan.targets.let_fields cases ready
  have scalar := plan.scalar label fields
  obtain ⟨_,_,_,loop,atSite,frame⟩ :=
    visit (post := a.finish xs paths id h) (fun {u _} start layout => by
      obtain ⟨step,rest⟩ := a.advance tree shape start layout []
      obtain ⟨bounds,uses⟩ := a.ranges tree shape (start.inputs _ (.head _)).1
      exact ⟨step,rest,Mixed.written_keeps bounds.inside uses.1 id u (Nat.zero_le _),rfl⟩)
      ready scalar (fun k m => .inl (.inl (.inl (cases k m)))) mem
  have bodies := r.bodies
  rw [plan.start.traversal, loop] at bodies
  cases bodies
  obtain ⟨bounds,uses⟩ := a.ranges tree shape (atSite.inputs _ (.head _)).1
  have kept := body_at mem frame r.lower.stable r.lower.reads
  exact ⟨last,id,r.front,r.lower.result.state,scalar.transfer r.stable,
    Mixed.written_types bounds atSite kept,Mixed.written_names uses atSite kept⟩

theorem tail_reads {g : Graph} {m : String} {src : Source} {f : SourceFile} {xs ys : TypeWrites}
    {paths : LocalWrites} (a : LocalTail.Form)
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithTails k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = a.body) (tree : GroupedOperand a.value xs ys paths n)
    {w d} (test : LocalTail.Test a.binder.text a.test w d) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx (w.types ++ xs) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types ++ xs, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx (w.names ++ paths) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names ++ paths, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  obtain ⟨file,_,_,_,_,_,id,_,checked,last,r,_⟩ := tail_terms v forms
  have plan := r.prepared
  rw [plan.file] at hf
  obtain rfl : f = file := List.mem_singleton.mp hf
  have cases := forms f (by rw [plan.file]; exact .head _)
  have ready := recording_start v plan.file plan.start
  obtain ⟨label,fields⟩ := plan.plan.targets.tail_fields cases ready
  have scalar := plan.scalar label fields
  obtain ⟨_,_,_,loop,atSite,frame⟩ :=
    visit (post := Mixed.finishParams (w.types ++ xs) (w.names ++ paths) id h) (fun {u _} start layout => by
      obtain ⟨step,rest⟩ := a.advance tree test shape start layout []
      obtain ⟨bounds,uses⟩ := a.ranges tree test shape (start.inputs _ (.head _)).1
      exact ⟨step,rest,Mixed.written_keeps bounds.inside uses.1 id u (Nat.zero_le _),rfl⟩)
      ready scalar (fun k m => .inl (.inl (cases k m))) mem
  have bodies := r.bodies
  rw [plan.start.traversal, loop] at bodies
  cases bodies
  obtain ⟨bounds,uses⟩ := a.ranges tree test shape (atSite.inputs _ (.head _)).1
  have kept := body_at mem frame r.lower.stable r.lower.reads
  exact ⟨last,id,r.front,r.lower.result.state,scalar.transfer r.stable,
    Mixed.written_types bounds atSite kept,Mixed.written_names uses atSite kept⟩

theorem seq_reads {g : Graph} {m : String} {src : Source} {f : SourceFile} {xs ys : TypeWrites}
    {paths : LocalWrites} (a : Sequential.Form)
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithSeq k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = a.body) (tree : GroupedOperand a.first.value xs ys paths n)
    {w} (test : Sequential.More [a.first.binder.text] a.rest a.test w) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx (w.types ++ xs) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types ++ xs, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx (w.names ++ paths) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names ++ paths, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  obtain ⟨file,_,_,_,_,_,id,_,checked,last,r,_⟩ := seq_terms v forms
  have plan := r.prepared
  rw [plan.file] at hf
  obtain rfl : f = file := List.mem_singleton.mp hf
  have cases := forms f (by rw [plan.file]; exact .head _)
  have ready := recording_start v plan.file plan.start
  obtain ⟨label,fields⟩ := plan.plan.targets.seq_fields cases ready
  have scalar := plan.scalar label fields
  obtain ⟨_,_,_,loop,atSite,frame⟩ :=
    visit (post := Mixed.finishParams (w.types ++ xs) (w.names ++ paths) id h) (fun {u _} start layout => by
      obtain ⟨step,rest⟩ := a.advance tree test shape start layout []
      obtain ⟨bounds,uses⟩ := a.ranges tree test shape (start.inputs _ (.head _)).1
      exact ⟨step,rest,Mixed.written_keeps bounds.inside uses.1 id u (Nat.zero_le _),rfl⟩)
      ready scalar (fun k m => .inl (seq_fuel v plan.file ready cases k m)) mem
  have bodies := r.bodies
  rw [plan.start.traversal, loop] at bodies
  cases bodies
  obtain ⟨bounds,uses⟩ := a.ranges tree test shape (atSite.inputs _ (.head _)).1
  have kept := body_at mem frame r.lower.stable r.lower.reads
  exact ⟨last,id,r.front,r.lower.result.state,scalar.transfer r.stable,
    Mixed.written_types bounds atSite kept,Mixed.written_names uses atSite kept⟩

theorem direct_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    {ps qs : TypeWrites} {xs : LocalWrites}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithDirect k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = .mk [] e outer) (tree : Direct.Tree e ps qs xs n) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx ps ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ ps, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx xs ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ xs, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  obtain ⟨file,_,_,_,_,_,id,_,checked,last,r,_⟩ := direct_terms v forms
  have plan := r.prepared
  rw [plan.file] at hf
  obtain rfl : f = file := List.mem_singleton.mp hf
  have cases := forms f (by rw [plan.file]; exact .head _)
  have ready := recording_start v plan.file plan.start
  obtain ⟨label,fields⟩ := plan.plan.targets.direct_fields cases ready
  have scalar := plan.scalar label fields
  obtain ⟨_,_,_,loop,atSite,frame⟩ :=
    direct_visit (post := Mixed.finishParams ps xs id h)
      (fun {before _} start layout => by
        obtain ⟨step,rest⟩ := Direct.advance tree
          (Sequential.budgets v plan.file h mem) shape start layout []
        obtain ⟨bounds,uses⟩ := Direct.ranges tree ((start.inputs _ (.head _)).1.tail shape)
        exact ⟨step,rest,Mixed.written_keeps bounds.inside uses.1 id before (Nat.zero_le _),rfl⟩)
      ready scalar (direct_fuel v plan.file ready cases) mem
  have bodies := r.bodies
  rw [plan.start.traversal, loop] at bodies
  cases bodies
  obtain ⟨bounds,uses⟩ := Direct.ranges tree ((atSite.inputs _ (.head _)).1.tail shape)
  have kept := body_at mem frame r.lower.stable r.lower.reads
  exact ⟨last,id,r.front,r.lower.result.state,scalar.transfer r.stable,
    Mixed.written_types bounds atSite kept,Mixed.written_names uses atSite kept⟩

/-- Derive the write trace from source typing, then follow it through
all later bodies and lowering, including the omitted positions. -/
theorem step_reads {g : Graph} {m : String} {src : Source} {f : SourceFile} {label}
    (v : Valid g m src) (hf : g.files = [f]) (fields : src.layout.fields = [(label,.int)])
    (steps : ∀ k ∈ f.ast.items.flatMap headers, Step src.layout k)
    (mem : h ∈ f.ast.items.flatMap headers) {ss w n}
    (shape : h.2.body = .mk ss e outer) (kind : h.2.kind = .fn)
    (tree : Grouped.Checked src.layout h [] ss e w n) (lim : n ≤ 272) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  obtain ⟨file,_,_,_,_,_,id,_,checked,last,r,_⟩ := step_terms v hf fields steps
  have plan := r.prepared
  have eq := List.singleton_inj.mp (hf.symm.trans plan.file)
  subst f
  have ready := recording_start v plan.file plan.start
  have scalar := plan.scalar label fields
  obtain ⟨_,_,_,loop,atSite,frame⟩ :=
    step_visit (post := Mixed.finishParams w.types w.names id h)
      (fun {before _} start layout => by
        obtain ⟨step,rest⟩ := tree.advance shape kind lim start layout []
        obtain ⟨bounds,uses⟩ := tree.bounds shape (start.inputs _ (.head _)).1
        exact ⟨step,rest,Mixed.written_keeps bounds.inside uses.1 id before (Nat.zero_le _),rfl⟩)
      ready scalar steps mem
  have bodies := r.bodies
  rw [plan.start.traversal, loop] at bodies
  cases bodies
  obtain ⟨bounds,uses⟩ := tree.bounds shape (atSite.inputs _ (.head _)).1
  have kept := body_at mem frame r.lower.stable r.lower.reads
  exact ⟨last,id,r.front,r.lower.result.state,scalar.transfer r.stable,
    Mixed.written_types bounds atSite kept,Mixed.written_names uses atSite kept⟩

private theorem reads_of_anchored {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithAnchored src.layout k)
    (mem : h ∈ f.ast.items.flatMap headers) {ss}
    (shape : h.2.body = .mk ss e outer) {ok : LocalTail.Writes → Nat → Prop}
    (provide : BodyInput src.layout h → Syntax.Placed h.2 → Signature src.layout h →
      h.2.kind = .fn ∧ ∀ label, src.layout.fields = [(label,.int)] →
        ∃ w n, ok w n ∧ (Sequential.Budget src.layout h → n ≤ 272))
    (embed : ∀ {w n}, ok w n → Grouped.Checked src.layout h [] ss e w n) :
    ∃ last id w n, ok w n ∧ n ≤ 272 ∧
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  obtain ⟨file,_,one,fields,steps⟩ := anchored_steps v forms
  rw [one] at hf
  obtain rfl : f = file := List.mem_singleton.mp hf
  obtain ⟨kind,provide⟩ := provide (body_inputs v one h mem)
    ((header_ranges v.2.1 one).1 h mem) ((signature_inputs v one).typed h mem)
  obtain ⟨w,n,original,lim⟩ := provide _ fields
  specialize lim (Sequential.budgets v one h mem)
  obtain ⟨last,id,ok⟩ := step_reads v one fields steps mem shape kind (embed original) lim
  exact ⟨last,id,w,n,original,lim,ok⟩

theorem anchored_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithAnchored src.layout k)
    (mem : h ∈ f.ast.items.flatMap headers) {ss}
    (shape : h.2.body = .mk ss e outer) (syntaxOnly : Anchored.Body src.layout h [] ss e) :
    ∃ last id w n, Grouped.Checked src.layout h [] ss e w n ∧ n ≤ 272 ∧
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  exact reads_of_anchored v hf forms mem shape (syntaxOnly.entry shape) (fun tree => tree)

private theorem reads_of_grouped {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithGrouped src.layout k)
    (mem : h ∈ f.ast.items.flatMap headers) {ss}
    (shape : h.2.body = .mk ss e outer) {ok : LocalTail.Writes → Nat → Prop}
    (provide : BodyInput src.layout h → Syntax.Placed h.2 → Signature src.layout h →
      h.2.kind = .fn ∧ ∀ label, src.layout.fields = [(label,.int)] →
        ∃ w n, ok w n ∧ (Sequential.Budget src.layout h → n ≤ 272))
    (embed : ∀ {w n}, ok w n → Grouped.Checked src.layout h [] ss e w n) :
    ∃ last id w n, ok w n ∧ n ≤ 272 ∧
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  exact reads_of_anchored v hf (fun file i k j => (forms file i k j).anchored) mem shape
    provide embed

theorem grouped_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithGrouped src.layout k)
    (mem : h ∈ f.ast.items.flatMap headers) {ss}
    (shape : h.2.body = .mk ss e outer) (syntaxOnly : Grouped.Body src.layout h [] ss e) :
    ∃ last id w n, Grouped.Checked src.layout h [] ss e w n ∧ n ≤ 272 ∧
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  exact reads_of_grouped v hf forms mem shape (syntaxOnly.entry shape) (fun tree => tree)

private theorem reads_of_wrapped {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithWrapped src.layout k)
    (mem : h ∈ f.ast.items.flatMap headers) {ss}
    (shape : h.2.body = .mk ss e outer) {ok : LocalTail.Writes → Nat → Prop}
    (provide : BodyInput src.layout h → Syntax.Placed h.2 → Signature src.layout h →
      h.2.kind = .fn ∧ ∀ label, src.layout.fields = [(label,.int)] →
        ∃ w n, ok w n ∧ (Sequential.Budget src.layout h → n ≤ 272))
    (embed : ∀ {w n}, ok w n → Wrapped.Checked src.layout h [] ss e w n) :
    ∃ last id w n, ok w n ∧ n ≤ 272 ∧
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  exact reads_of_grouped v hf (fun file i k j => (forms file i k j).grouped) mem shape
    provide (fun tree => .old (embed tree))

theorem wrapped_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithWrapped src.layout k)
    (mem : h ∈ f.ast.items.flatMap headers) {ss}
    (shape : h.2.body = .mk ss e outer) (syntaxOnly : Wrapped.Body src.layout h [] ss e) :
    ∃ last id w n, Wrapped.Checked src.layout h [] ss e w n ∧ n ≤ 272 ∧
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  exact reads_of_wrapped v hf forms mem shape (syntaxOnly.entry shape) (fun tree => tree)

private theorem reads_of_joint {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithJoint src.layout k)
    (mem : h ∈ f.ast.items.flatMap headers) {ss}
    (shape : h.2.body = .mk ss e outer) {ok : LocalTail.Writes → Nat → Prop}
    (provide : BodyInput src.layout h → Syntax.Placed h.2 → Signature src.layout h →
      h.2.kind = .fn ∧ ∀ label, src.layout.fields = [(label,.int)] →
        ∃ w n, ok w n ∧ (Sequential.Budget src.layout h → n ≤ 272))
    (embed : ∀ {w n}, ok w n → Joint.Checked src.layout h [] ss e w n) :
    ∃ last id w n, ok w n ∧ n ≤ 272 ∧
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  exact reads_of_wrapped v hf (fun file i k j => (forms file i k j).wrapped) mem shape
    provide (fun tree => .old (embed tree))

theorem joint_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithJoint src.layout k)
    (mem : h ∈ f.ast.items.flatMap headers) {ss}
    (shape : h.2.body = .mk ss e outer) (syntaxOnly : Joint.Body src.layout h [] ss e) :
    ∃ last id w n, Joint.Checked src.layout h [] ss e w n ∧ n ≤ 272 ∧
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  exact reads_of_joint v hf forms mem shape (syntaxOnly.entry shape) (fun tree => tree)

theorem operands_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithOperands src.layout k)
    (mem : h ∈ f.ast.items.flatMap headers) {ss}
    (shape : h.2.body = .mk ss e outer) (syntaxOnly : Operands.Body src.layout h [] ss e) :
    ∃ last id w n, Operands.Checked src.layout h [] ss e w n ∧ n ≤ 272 ∧
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  exact reads_of_joint v hf (fun file i k j => (forms file i k j).joint) mem shape
    (syntaxOnly.entry shape) Joint.Checked.old

theorem stack_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithStack src.layout k)
    (mem : h ∈ f.ast.items.flatMap headers) {ss}
    (shape : h.2.body = .mk ss e outer) (syntaxOnly : Stack.Body src.layout h [] ss e) :
    ∃ last id w n, Stack.Checked src.layout h [] ss e w n ∧ n ≤ 272 ∧
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  exact reads_of_joint v hf (fun file i k j => (forms file i k j).operands.joint) mem shape
    (syntaxOnly.entry shape) (fun tree => .old (.old tree))

theorem demand_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithDemand src.layout k)
    (mem : h ∈ f.ast.items.flatMap headers) {ss}
    (shape : h.2.body = .mk ss e outer) (syntaxOnly : Flow.Body src.layout h [] ss e) :
    ∃ last id w n, Copy.Checked src.layout h [] ss e w n ∧ n ≤ 272 ∧
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  exact reads_of_joint v hf (fun file i k j => (forms file i k j).stack.operands.joint) mem shape
    (syntaxOnly.entry shape) (fun tree => .old (.old (.old tree)))

theorem copy_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithCopy src.layout k)
    (mem : h ∈ f.ast.items.flatMap headers) {ss}
    (shape : h.2.body = .mk ss e outer) (syntaxOnly : Copy.Body src.layout h [] ss e) :
    ∃ last id w n, Copy.Checked src.layout h [] ss e w n ∧ n ≤ 272 ∧
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  exact demand_reads v hf (fun file i k j => (forms file i k j).demand) mem shape (.old syntaxOnly)

/-- A predicate beginning in the empty integer environment leaves exactly
its derived type and name writes, including under shadowing. -/
theorem entry_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithEntry k)
    (mem : h ∈ f.ast.items.flatMap headers) {ss w}
    (shape : h.2.body = .mk ss e outer) (tree : Many.Tree [] ss e w) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  obtain ⟨file,_,_,_,_,_,id,_,checked,last,r,_⟩ := entry_terms v forms
  have plan := r.prepared
  rw [plan.file] at hf
  obtain rfl : f = file := List.mem_singleton.mp hf
  have cases := forms f (by rw [plan.file]; exact .head _)
  have ready := recording_start v plan.file plan.start
  obtain ⟨label,fields⟩ := plan.plan.targets.entry_fields cases ready
  have scalar := plan.scalar label fields
  obtain ⟨_,_,_,loop,atSite,frame⟩ :=
    entry_visit (post := Mixed.finishParams w.types w.names id h)
      (fun {before _} start layout => by
        obtain ⟨step,rest⟩ := tree.advance shape
          (Sequential.budgets v plan.file h mem) start layout []
        obtain ⟨bounds,uses⟩ := tree.bounds shape (start.inputs _ (.head _)).1
        exact ⟨step,rest,Mixed.written_keeps bounds.inside uses.1 id before (Nat.zero_le _),rfl⟩)
      ready scalar (entry_fuel v plan.file ready cases) mem
  have bodies := r.bodies
  rw [plan.start.traversal, loop] at bodies
  cases bodies
  obtain ⟨bounds,uses⟩ := tree.bounds shape (atSite.inputs _ (.head _)).1
  have kept := body_at mem frame r.lower.stable r.lower.reads
  exact ⟨last,id,r.front,r.lower.result.state,scalar.transfer r.stable,
    Mixed.written_types bounds atSite kept,Mixed.written_names uses atSite kept⟩

theorem many_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    {ps qs : TypeWrites} {xs : LocalWrites} (a : Sequential.Form)
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithMany k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = a.body) (tree : BlockMath.Tree a.first.value ps qs xs n)
    {w} (test : Many.Tree [a.first.binder.text] a.rest a.test w) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx (w.types ++ ps) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types ++ ps, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx (w.names ++ xs) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names ++ xs, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  obtain ⟨file,_,_,_,_,_,id,_,checked,last,r,_⟩ := many_terms v forms
  have plan := r.prepared
  rw [plan.file] at hf
  obtain rfl : f = file := List.mem_singleton.mp hf
  have cases := forms f (by rw [plan.file]; exact .head _)
  have ready := recording_start v plan.file plan.start
  obtain ⟨label,fields⟩ := plan.plan.targets.many_fields cases ready
  have scalar := plan.scalar label fields
  obtain ⟨_,_,_,loop,atSite,frame⟩ :=
    many_visit (post := Mixed.finishParams (w.types ++ ps) (w.names ++ xs) id h)
      (fun {before _} start layout => by
        obtain ⟨step,rest⟩ := Many.advance a tree test
          (Sequential.budgets v plan.file h mem) shape start layout []
        obtain ⟨bounds,uses⟩ := Many.ranges a tree test shape (start.inputs _ (.head _)).1
        exact ⟨step,rest,Mixed.written_keeps bounds.inside uses.1 id before (Nat.zero_le _),rfl⟩)
      ready scalar (many_fuel v plan.file ready cases) mem
  have bodies := r.bodies
  rw [plan.start.traversal, loop] at bodies
  cases bodies
  obtain ⟨bounds,uses⟩ := Many.ranges a tree test shape (atSite.inputs _ (.head _)).1
  have kept := body_at mem frame r.lower.stable r.lower.reads
  exact ⟨last,id,r.front,r.lower.result.state,scalar.transfer r.stable,
    Mixed.written_types bounds atSite kept,Mixed.written_names uses atSite kept⟩

theorem inner_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    {ps qs : TypeWrites} {xs : LocalWrites} (a : Sequential.Form)
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithInner k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = a.body) (tree : BlockMath.Tree a.first.value ps qs xs n)
    {w} (test : Inner.Tree [a.first.binder.text] a.rest a.test w) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx (w.types ++ ps) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types ++ ps, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx (w.names ++ xs) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names ++ xs, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  exact many_reads a v hf (fun file i k j => (forms file i k j).many) mem shape tree
    (Many.of_inner test)

theorem scope_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    {ps qs : TypeWrites} {xs : LocalWrites} (a : Sequential.Form)
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithScope k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = a.body) (tree : BlockMath.Tree a.first.value ps qs xs n)
    {w} (test : Scope.Tree [a.first.binder.text] a.rest a.test w) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx (w.types ++ ps) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types ++ ps, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx (w.names ++ xs) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names ++ xs, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  exact inner_reads a v hf (fun file i k j => (forms file i k j).inner) mem shape tree
    (Inner.of_scope test)

theorem math_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    {ps qs : TypeWrites} {xs : LocalWrites} (a : Sequential.Form)
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithMath k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = a.body) (tree : BlockMath.Tree a.first.value ps qs xs n)
    {w c} (test : Nested.Tree true [a.first.binder.text] a.rest a.test w c) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx (w.types ++ ps) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types ++ ps, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx (w.names ++ xs) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names ++ xs, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  obtain ⟨file,_,_,_,_,_,id,_,checked,last,r,_⟩ := math_terms v forms
  have plan := r.prepared
  rw [plan.file] at hf
  obtain rfl : f = file := List.mem_singleton.mp hf
  have cases := forms f (by rw [plan.file]; exact .head _)
  have ready := recording_start v plan.file plan.start
  obtain ⟨label,fields⟩ := plan.plan.targets.math_fields cases ready
  have scalar := plan.scalar label fields
  obtain ⟨_,_,_,loop,atSite,frame⟩ :=
    math_visit (post := Mixed.finishParams (w.types ++ ps) (w.names ++ xs) id h)
      (fun {before _} start layout => by
        obtain ⟨step,rest⟩ := BlockMath.advance a tree test
          (Sequential.budgets v plan.file h mem) shape start layout []
        obtain ⟨bounds,uses⟩ := BlockMath.ranges a tree test shape (start.inputs _ (.head _)).1
        exact ⟨step,rest,Mixed.written_keeps bounds.inside uses.1 id before (Nat.zero_le _),rfl⟩)
      ready scalar (math_fuel v plan.file ready cases) mem
  have bodies := r.bodies
  rw [plan.start.traversal, loop] at bodies
  cases bodies
  obtain ⟨bounds,uses⟩ := BlockMath.ranges a tree test shape (atSite.inputs _ (.head _)).1
  have kept := body_at mem frame r.lower.stable r.lower.reads
  exact ⟨last,id,r.front,r.lower.result.state,scalar.transfer r.stable,
    Mixed.written_types bounds atSite kept,Mixed.written_names uses atSite kept⟩

theorem first_reads {g : Graph} {m : String} {src : Source} {f : SourceFile}
    {u : LocalTail.Writes} (a : Sequential.Form)
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithFirst k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = a.body) (tree : First.Tree a.first.value u n)
    {w c} (test : Nested.Tree true [a.first.binder.text] a.rest a.test w c) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx (w.types ++ u.types) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types ++ u.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx (w.names ++ u.names) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names ++ u.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  obtain ⟨_,_,ok⟩ := BlockMath.of_first tree
  exact math_reads a v hf (fun f m k i => (forms f m k i).math) mem shape ok test

theorem nested_reads {g : Graph} {m : String} {src : Source} {f : SourceFile} {xs ys : TypeWrites}
    {paths : LocalWrites} (a : Sequential.Form)
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithNested k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = a.body) (tree : GroupedOperand a.first.value xs ys paths n)
    {w c} (test : Nested.Tree true [a.first.binder.text] a.rest a.test w c) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx (w.types ++ xs) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types ++ xs, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx (w.names ++ paths) ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names ++ paths, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  exact first_reads a v hf (fun f m k i => (forms f m k i).first) mem shape (.base tree) test

theorem arith_reads {g : Graph} {m : String} {src : Source} {f : SourceFile} {xs ys : TypeWrites}
    {paths : LocalWrites}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithArithmetic k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = .mk [] e outer) (tree : ArithFormula e xs ys paths n) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx xs ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ xs, p ≠ w.1) →
        cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx paths ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ paths, p ≠ w.1) →
        cx.resAtRec cx.unit p = none := by
  exact group_reads v hf (fun file i k j => (forms file i k j).groups) mem shape tree.grouped

theorem numeric_reads {g : Graph} {m : String} {src : Source} {f : SourceFile} {xs ys : TypeWrites}
    {paths : LocalWrites}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithIntegers k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = .mk [] e outer) (tree : NumericFormula e xs ys paths n) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx xs ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ xs, p ≠ w.1) →
        cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx paths ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ paths, p ≠ w.1) →
        cx.resAtRec cx.unit p = none := by
  exact arith_reads v hf (fun file i k j => (forms file i k j).arithmetic) mem shape tree.arith

theorem param_reads {g : Graph} {m : String} {src : Source} {f : SourceFile} {xs ys : TypeWrites}
    {paths : LocalWrites}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithParams k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = .mk [] e outer) (tree : ParamFormula e xs ys paths n) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx xs ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ xs, p ≠ w.1) →
        cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx paths ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ paths, p ≠ w.1) →
        cx.resAtRec cx.unit p = none := by
  exact numeric_reads v hf (fun file i k j => (forms file i k j).integers) mem shape tree.numeric

theorem mixed_reads {g : Graph} {m : String} {src : Source} {f : SourceFile} {xs ys : TypeWrites}
    (v : Valid g m src) (hf : f ∈ g.files)
    (forms : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers, WithMixed k)
    (mem : h ∈ f.ast.items.flatMap headers)
    (shape : h.2.body = .mk [] e outer) (tree : Mixed e xs ys n) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      Mixed.Reads id cx xs ∧ ∀ p, Syntax.Inside h.2.span p → (∀ w ∈ xs, p ≠ w.1) →
        cx.tyAtRec cx.unit p = none := by
  obtain ⟨last,id,run,state,scalar,types,_⟩ :=
    param_reads v hf (fun file i k j => (forms file i k j).params) mem shape tree.params
  exact ⟨last,id,run,state,scalar,types⟩

end Pipeline.Surface.Tr.Fragment.Inventory
