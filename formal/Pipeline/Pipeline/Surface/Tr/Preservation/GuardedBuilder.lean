import Pipeline.Surface.Tr.Preservation.GuardedScope

/-! Experimental F0019. Build a literal choice at the actual selected header.
Each require consumes one fuel step before its suffix. Its own syntax consumes
expression depth, independently of both the suffix and the number of arms. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Builder
open _root_.Surface LocalTail Reuse Reuse.LiteralChoice

variable {s : Schema} {i : Nat} {key : String} {cx : Cx} {rs : List IntRecord}
  {k fuel : Nat} {ss : List SStmt} {w : Writes} {sp outer p : Span}

private theorem arm_label {r : IntRecord} {ρ m a}
    (fields : s.fields = [(key,.int)])
    (typed : expr s m 15 ρ true (some .state) r.term = some a) : r.field.text = key := by
  rw [IntRecord.term,expr] at typed
  simp only [record,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
    Option.some.injEq] at typed
  obtain ⟨_,_,_,_,_,_,_,⟨_,⟨_,hit,_⟩,_⟩,_⟩ := typed
  rw [fields,List.lookup_cons] at hit
  split at hit
  · simp_all only [beq_iff_eq]
  · contradiction

private theorem literal_arms (names : ∀ r ∈ rs, r.field.text = key)
    (reads : Mixed.Reads i cx (marks rs)) (n : Nat) :
    ∀ a ∈ rs.map IntRecord.term, Body i key cx Γ 15 (n+7) [] a := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨name,rest⟩ := List.forall_mem_cons.mp names
    rw [marks] at reads
    obtain ⟨later,early⟩ := List.forall_mem_append.mp reads
    obtain ⟨root,child⟩ := List.forall_mem_cons.mp early
    have lit : cx.tyAtRec cx.unit r.inner = some .int := child _ (.head _)
    rw [List.map_cons,List.forall_mem_cons]
    exact ⟨.ret _ _ name root (.lit r.value (by rw [bvAt,lit]; rfl)),ih rest later⟩

/-- The #353 schedule specialized to Composed leaves. -/
inductive Requirements (rs : List IntRecord) : List SStmt → Writes → Nat → Prop where
  | done : Requirements rs [] ⟨marks rs,[]⟩ 9
  | guard {c q u flat n tail v b} (head : Composed c u flat n)
      (rest : Requirements rs tail v b) :
      Requirements rs (.require c q :: tail) (u.thenWrite v) (max (3*n+2) (b+1))

theorem Requirements.guards (seq : Requirements rs ss w k) : Guards rs ss w k := by
  induction seq with
  | done => exact .done
  | guard head _ ih => exact .guard head.tree ih

private theorem assemble {method ρ σ cost} (seq : Requirements rs ss w k)
    (line : Prefix s method ρ ss σ cost) (names : ∀ r ∈ rs, r.field.text = key)
    (loc : Syntax.Suffix p ss (choice rs sp)) (layout : Layout s i cx key)
    (scope : PlainScope cx.st) (unit : cx.unit = 0)
    (safe : ∀ q, Syntax.Inside p q → bvAt cx q = none) (seen : Scope.Seen i cx w)
    (room : k ≤ fuel) : Body i key cx Γ 16 fuel ss (choice rs sp) := by
  induction seq generalizing cost p fuel with
  | done =>
    obtain ⟨n,rfl⟩ : ∃ n, fuel = n+9 := ⟨fuel-9,by omega⟩
    exact .any _ _ (literal_arms names seen.1 n)
  | @guard c q u f n tail v b tree next ih =>
    cases c
    cases line with
    | require test _ rest =>
      obtain ⟨here,_,sub,_,later⟩ := Syntax.SuffixAt.require loc
      obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2 := ⟨fuel-2,by omega⟩
      obtain ⟨_,cond⟩ := tree.guard ⟨⟨_,_,_,_,test⟩,loc.visited,here⟩ layout scope unit safe
        (.inl seen.seq.1) (k := d) (by omega)
      exact .require q cond
        (ih rest later (fun _ pos => safe _ (sub.trans pos)) seen.seq.2 (by omega))

theorem guarded_composed {g m src bs} (v : Valid g m src)
    (init : Initialization src.init.decl.body)
    (allow : Comparison.Body src.constraint.decl.body) (inv : Comparison.Body src.invariant.decl.body)
    (has : src.next.decl.selfParam.isSome = true)
    (shape : src.next.decl.body = .mk ss (.mk (.any bs (.arms (rs.map IntRecord.term))) sp) outer)
    (seq : Requirements rs ss w k) :
    (fromValid v).isSome = true ∧ ∃ last t i field cx,
      Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧
      inputs src (.ok last) = some (i,field,cx) ∧ Layout src.layout i cx field ∧
      Preserves src.layout 16 1000 Γ cx field ss (choice rs sp) := by
  obtain ⟨rfl,_,_,_,σ,cost,_,_,line,_,_,children⟩ := prefix_of_valid v shape
  obtain ⟨limit,n,last,t,front,full,ok,typed,kept,_,path,scope,plain,scalar,recorded,_⟩ :=
    complete_guarded_context (ss := ss) (rs := rs) (sp := sp) (outer := outer)
      v init allow inv has shape seq.guards
  obtain ⟨i,st,hs,ready,owner,_,_,body,range,seen,_⟩ := recorded
  let h : Header := (n,src.next.decl)
  let cx := NamedLt.bound h last
  obtain ⟨field,fields,slot⟩ := (scalar i owner).layout
  have frame : cx.st = last ∧ cx.unit = 0 := Witness.Action.context_frame true h last
  have layout : Layout src.layout i cx field := by
    refine ⟨fields,⟨?_,?_⟩,(Scope.origin h last).receiver has⟩
    · rw [frame.1]; exact plain
    · rw [frame.1]; exact slot
  have names : ∀ r ∈ rs, r.field.text = field := by
    intro r mem
    obtain ⟨_,hit,_⟩ := children _ (List.mem_map_of_mem mem)
    exact arm_label fields hit
  obtain ⟨_,sub,loc⟩ := (ready.inputs _ (.head _)).1.suffix shape
  have proof := assemble (sp := sp) (fuel := 1000) seq line names loc layout
    (by rw [frame.1]; exact scope) frame.2
    (fun _ pos => Mixed.written_no_bv range.1 ready body plain (scalar i owner) (sub.trans pos))
    seen (by omega)
  have input : inputs src (.ok last) = some (i,field,cx) := by
    have eq : "::".intercalate src.next.path = headerKey h := by
      rw [← path]
      cases n <;> simp [h,headerKey,headerPath]
    simp only [inputs,fields,owner,eq]
    rfl
  refine ⟨(fromValid_iff v).mpr ?_,last,t,i,field,cx,front,full,ok,typed,kept,input,layout,
    proof.preserves layout⟩
  rw [front,shape]
  exact ⟨i,field,cx,input,proof⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Builder
