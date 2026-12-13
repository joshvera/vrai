import Pipeline.Surface.Tr.FragmentExtendedTerms

/-! # Experimental F0019 / #248, reading a selected formula at the actual front end -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check CoveredBody

variable {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st : St}
  {e : _root_.Surface.Expr} {ps qs : List Span} {n : Nat} {outer : Span}

/-- Follow one syntactically selected occurrence. The suffix frame from
the general traversal preserves this particular list of writes. -/
theorem formula_visit (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (forms : ∀ k ∈ hs, WithFormulas k) (mem : h ∈ hs)
    (shape : h.2.body = .mk [] e outer) (tree : BoolFormula e ps qs n) :
    ∃ checked mid tail, (bodyLoop hs []).run st = .ok ([], checked) ∧
      LoopReady s id (h :: tail) mid ∧
      Earlier h.2.span.hi (BoolTree.finish ps id h mid) checked := by
  induction hs generalizing st with
  | nil => contradiction
  | cons k hs ih =>
    obtain ⟨form,rest⟩ := List.forall_mem_cons.mp forms
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨step,tail⟩ := tree.advance shape ready []
      have keep : Earlier 0 st (BoolTree.finish ps id h st) :=
        ((Earlier.enter 0 id h st).save_bools (fun _ _ => Nat.zero_le _) (headerKey h)).leave
      obtain ⟨checked,loop,_,_,_,frame,_⟩ :=
        formula_loop tail (scalar.transfer keep.toStable) rfl rest []
      exact ⟨checked,st,hs,step.trans loop,ready,frame _ (List.pairwise_cons.mp ready.ordered).1⟩
    · obtain ⟨_,step,tail,_,_,keep,_⟩ := form.advance ready scalar []
      obtain ⟨checked,mid,more,run,visit,frame⟩ :=
        ih tail (scalar.transfer (keep 0 (Nat.zero_le _)).toStable) rest later
      exact ⟨checked,mid,more,step.trans run,visit,frame⟩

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

end Pipeline.Surface.Tr.Fragment.Inventory
