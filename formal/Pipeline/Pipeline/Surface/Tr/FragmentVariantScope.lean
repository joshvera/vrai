import Pipeline.Surface.Tr.FragmentVariantTr
import Pipeline.Surface.Tr.FragmentGroupedRun

/-! # Experimental F0019 / #248, restoring a scope with a variant tail -/

namespace Pipeline.Surface.Tr.Fragment.Variant
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential
open IntLet (inScope write_under)

variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt} {st : St}
  {n id d depth : Nat} {w : Writes} {p sp : Span} {owner : String}
  {path : _root_.Surface.Path} {selected : Bool}
  {sc : List (String × Check.Ty × Check.Opaque)}

/-- Integer initializer recordings are kept separate from the final
constructor resolution. No local write encodes a constructor. -/
inductive Tail (s : Schema) (h : Header) (depth : Nat) (owner : String) (selected : Bool)
    (path : _root_.Surface.Path) (sp : Span) : List String → List SStmt → Writes → Nat → Prop where
  | last {ns : List String} (tree : Trace s (Sequential.locals h ns) owner selected path) :
      Tail s h depth owner selected path sp ns [] ⟨[],[]⟩ 1
  | step (b : Sequential.Binding) {ns : List String} {ss : List SStmt} {u v a j}
      (init : Grouped.Trace s h .value ns depth b.value u ⟨[],[]⟩ a)
      (rest : Tail s h depth owner selected path sp (b.binder.text :: ns) ss v j) :
      Tail s h depth owner selected path sp ns (b.stmt :: ss) (u.thenWrite v) (max a j + 1)

/-- Only initializers still require the numeric scan. The path is
resolved from its actual source run, including the lexical environment. -/
theorem of_scan {label sizes t} (placed : Syntax.Placed h.2)
    (sig : Signature s h) (kind : h.2.kind = .fn) (fields : s.fields = [(label,.int)])
    (lim : depth ≤ 16)
    (run : scanAt depth s h.1.isSome (Sequential.locals h ns) false (expect selected (.tag owner))
      sizes ss (.mk (.path path) sp) = some t)
    (ty : t.ty = .tag owner)
    (seen : Inference.walk (Inference.gaps depth) (fun _ _ => []) ns ss (.mk (.path path) sp) = []) :
    ∃ w n, Tail s h depth owner selected path sp ns ss w n ∧
      max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16 := by
  induction ss generalizing ns sizes with
  | nil =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,input,rfl⟩ := run
    exact ⟨_,_,.last (of_expr input ty),by simp [node]; omega⟩
  | cons st ss ih =>
    generalize eq : st :: ss = all at seen
    unfold Inference.walk at seen
    split at seen <;> try contradiction
    rename_i _ x lhs pat val span rest
    cases eq
    let b : Sequential.Binding := ⟨x,lhs,pat,val,span⟩
    obtain ⟨first,later⟩ := List.append_eq_nil_iff.mp seen
    obtain ⟨_,init,tail⟩ := scanAt_step b run
    obtain ⟨num,_,_,_,tree,small⟩ :=
      (Inference.source_traces placed sig kind fields depth lim).1 init first
    rw [num] at tail
    obtain ⟨_,_,ok,bound⟩ := ih (ns := b.binder.text :: ns) tail later
    exact ⟨_,_,.step b (.take tree) ok,Operands.charge small bound⟩

theorem Basis.scope (b : Basis s st) (sc) : Basis s (inScope sc st) :=
  ⟨b.tables.transfer rfl rfl rfl,⟨b.plain.cur,b.plain.root,b.plain.subs,b.plain.structs,
    b.plain.types⟩,b.uses,b.empty⟩

theorem Basis.write (b : Basis s st) (id key ps xs) :
    Basis s (Mixed.write id key st ps xs) := by
  induction ps with
  | nil =>
    induction xs with
    | nil => exact b
    | cons a xs ih =>
      change Basis s (saveLocal (Mixed.write id key st [] xs) key a.1 a.2)
      unfold saveLocal
      split <;> exact ⟨ih.tables.transfer rfl rfl rfl,⟨ih.plain.cur,ih.plain.root,ih.plain.subs,
        ih.plain.structs,ih.plain.types⟩,ih.uses,ih.empty⟩
  | cons a ps ih =>
    change Basis s (saveType (Mixed.write id key st ps xs) key a.1 (a.2.ty id))
    unfold saveType
    split <;> exact ⟨ih.tables.transfer rfl rfl rfl,⟨ih.plain.cur,ih.plain.root,ih.plain.subs,
      ih.plain.structs,ih.plain.types⟩,ih.uses,ih.empty⟩

theorem Agrees.push (a : Agrees (Sequential.locals h ns) (inScope sc st)) (x id key ps xs) :
    Agrees (Sequential.locals h (x :: ns))
      (inScope ((x,.int,.none) :: sc) (write id key st ps xs)) := by
  intro y miss
  change ((x,SortTy.int) :: Sequential.locals h ns).lookup y = none at miss
  simp only [List.lookup_cons] at miss
  split at miss <;> try contradiction
  rename_i ne
  unfold inScope write
  rw [(frame _ _ _ _).2.2.2.2,(local_frame _ _ _).2.2.1]
  simp only [List.findSome?_cons,List.lookup_cons,ne]
  exact a _ miss

private theorem under_scope (st : St) (key p sp id i sc) :
    written (inScope sc st) key p sp id i = inScope sc (written st key p sp id i) := by
  cases syn : st.synthetic <;> simp [written,note,saveType,inScope,syn]

def finish (id : Nat) (h : Header) (st : St) (w : Writes) :=
  write id (headerKey h) st w.types w.names

theorem write_names (id key st ps xs) :
    (Mixed.write id key st ps xs).names = st.names := by
  induction ps with
  | nil =>
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change (saveLocal (Mixed.write id key st [] xs) key a.1 a.2).names = _
      unfold saveLocal
      split <;> exact ih
  | cons a ps ih =>
    change (saveType (Mixed.write id key st ps xs) key a.1 (a.2.ty id)).names = _
    unfold saveType
    split <;> exact ih

theorem Tail.visit (tree : Tail s h depth owner selected path sp ns ss w n)
    (lim : depth ≤ 16) {k} (loc : Syntax.SuffixAt k p ss (.mk (.path path) sp))
    (b : Basis s st) (ctx : st.body.ctx = .fn)
    (live : Scope.Live h id ns sc st) (free : Agrees (Sequential.locals h ns) (inScope sc st))
    (ready : Ready s h id st w.types) (fuel : 6 * n ≤ d)
    (fr : FreshType (finish id h st w) (headerKey h) sp)
    (empty : (finish id h st w).monoRes.get? (headerKey h,0,path.span.lo,path.span.hi) = none) :
    ∃ eid i out, let after := written (finish id h st w) (headerKey h) path.span sp eid i
      (visitAt (d+3) (expect selected (.def_ eid)) ss (.mk (.path path) sp)).run (inScope sc st) =
        .ok ({ty := .def_ eid},inScope out after) ∧ st.names.get? owner = some (.def_ eid) ∧
      Reads after (headerKey h) owner path sp eid i := by
  induction tree generalizing k p sc st with
  | last tree =>
    change FreshType st _ _ at fr
    have slot : FreshType (inScope sc st) (headerKey h) sp :=
      ⟨fr.record,fr.mono,fr.within,fr.span,fr.instanceKey⟩
    obtain ⟨eid,i,entry,run⟩ := tree.runs (b.scope sc) free ctx slot
    have unscoped : Entry st (spelling path) owner eid i := ⟨entry.named,entry.layout⟩
    refine ⟨eid,i,sc,?_,unscoped.named,reads unscoped b.plain.cur fr empty⟩
    obtain ⟨j,eq⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
    rw [eq]
    have last := (run j).1
    rw [under_scope] at last
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,last]
    rfl
  | @step binder ns ss u v a j init _ ih =>
    obtain ⟨l,_,_,_,r⟩ := binding_at (b := binder) loc
    have both : Ready s h id st (v.types ++ u.types) := ready
    have small : 6 * a ≤ d := by omega
    obtain ⟨_,_,check,_⟩ := init.initializer lim l (live.slots both.append.1) small (.inl rfl)
    rw [write_under] at check
    have ctx' : (finish id h st u).body.ctx = .fn := by
      unfold finish write
      rw [(frame _ _ _ _).2.2.2.2,(local_frame _ _ _).2.2.1,ctx]
    simp only [finish,Writes.thenWrite,write_append] at fr empty ⊢
    obtain ⟨eid,i,out,rest,named,hit⟩ := ih r (b.write _ _ _ _) ctx'
      (live.push binder.binder.text _ _ _) (free.push _ _ _ _ _)
      ((both.locals u.names).append.2) (by omega) fr empty
    rw [write_names] at named
    exact ⟨eid,i,out,visitAt_cons binder check rest,named,hit⟩

theorem Tail.bounds (tree : Tail s h depth owner selected path sp ns ss w n)
    {k} (loc : Syntax.SuffixAt k p ss (.mk (.path path) sp)) :
    Fits p w ∧ Syntax.Inside p sp ∧ Syntax.Inside p path.span ∧
      (∀ z ∈ w.types, z.1.hi ≤ sp.lo) ∧ (∀ z ∈ w.names, z.1.hi ≤ path.span.lo) := by
  induction tree generalizing k p with
  | last =>
    exact ⟨⟨⟨by simp,by simp [Distinct]⟩,by simp [LocalRange]⟩,loc.nil.span,
      loc.nil.pathSpan,by simp,by simp⟩
  | step b init _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_at (b := b) loc
    obtain ⟨fit,i,j,t,m⟩ := ih r
    have u := init.ranges l
    exact ⟨u.concat fit (within l) sub sep,sub.trans i,sub.trans j,
      List.forall_mem_append.mpr ⟨t,fun z mem =>
        Nat.le_trans (u.1.inside _ mem).2.2 (Nat.le_trans sep i.1)⟩,
      List.forall_mem_append.mpr ⟨m,fun z mem =>
        Nat.le_trans (u.2.1 _ mem).2.2 (Nat.le_trans sep j.1)⟩⟩

private theorem fresh_after {key ps} (fr : FreshType st key p)
    (ne : ∀ z ∈ (ps : TypeWrites), p ≠ z.1) (id) (xs : LocalWrites) :
    FreshType (write id key st ps xs) key p := by
  apply Mixed.untouched _ ne
  induction xs with
  | nil => exact fr
  | cons z xs ih =>
    change FreshType (saveLocal (Mixed.locals key st xs) key z.1 z.2) key p
    unfold saveLocal
    split <;> exact ⟨ih.record,ih.mono,ih.within,ih.span,ih.instanceKey⟩

private theorem mono_after {key} {xs : LocalWrites}
    (miss : st.monoRes.get? (key,0,p.lo,p.hi) = none)
    (ne : ∀ z ∈ xs, z.1.lo ≠ p.lo) (id) (ps : TypeWrites) :
    (write id key st ps xs).monoRes.get? (key,0,p.lo,p.hi) = none := by
  rw [← Mixed.commute,Std.HashMap.get?_eq_getElem?]
  induction xs with
  | nil =>
    change (save id key st ps).monoRes[(key,0,p.lo,p.hi)]? = none
    induction ps with
    | nil => exact miss
    | cons z ps ih =>
      change (saveType (save id key st ps) key z.1 _).monoRes[_]? = _
      unfold saveType
      split <;> exact ih
  | cons z xs ih =>
    obtain ⟨diff,rest⟩ := List.forall_mem_cons.mp ne
    change (saveLocal (Mixed.locals key (save id key st ps) xs) key z.1 z.2).monoRes[_]? = _
    unfold saveLocal
    split <;> simp only [Std.HashMap.getElem?_insertIfNew,beq_iff_eq,Prod.mk.injEq,diff,
      false_and,and_false,↓reduceIte,ih rest]

theorem preserved (b : Basis s st) (key p sp eid i) :
    let after := written st key p sp eid i
    Basis s after ∧ after.body = st.body := by
  cases syn : st.synthetic <;> simp only [written,note,saveType,syn,Bool.false_eq_true,↓reduceIte] <;>
    exact ⟨⟨b.tables.transfer rfl rfl rfl,⟨b.plain.cur,b.plain.root,b.plain.subs,b.plain.structs,
      b.plain.types⟩,b.uses,b.empty⟩,trivial⟩

/-- The same conclusion covers groups and nonempty blocks. Freshness
and absence of a competing synthetic resolution are needed on entry only.
All outer lookups, even ones shadowed by the prefix, are restored. -/
theorem Tail.block (tree : Tail s h depth owner selected path sp ns ss w n)
    (lim : depth ≤ 16) {k} (loc : Syntax.SuffixAt k p ss (.mk (.path path) sp))
    (b : Basis s st) (ctx : st.body.ctx = .fn)
    (live : Scope.Live h id ns [] st) (free : Agrees (Sequential.locals h ns) st)
    (ready : Ready s h id st w.types) (fuel : 6 * n ≤ d)
    (fr : FreshType st (headerKey h) sp)
    (empty : st.monoRes.get? (headerKey h,0,path.span.lo,path.span.hi) = none)
    (body : Span) :
    ∃ eid i, let after := written (finish id h st w) (headerKey h) path.span sp eid i
      (blockAt (d+4) (.mk ss (.mk (.path path) sp) body) (expect selected (.def_ eid))).run st =
        .ok ({ty := .def_ eid},after) ∧ st.names.get? owner = some (.def_ eid) ∧
      Reads after (headerKey h) owner path sp eid i ∧
      Basis s after ∧ after.body = st.body ∧
      ∀ x, (Check.lookup x).run after =
        .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) := by
  suffices result : ∃ eid i, let after := written (finish id h st w) (headerKey h) path.span sp eid i
      (blockAt (d+4) (.mk ss (.mk (.path path) sp) body) (expect selected (.def_ eid))).run st =
        .ok ({ty := .def_ eid},after) ∧ st.names.get? owner = some (.def_ eid) ∧
      Reads after (headerKey h) owner path sp eid i by
    obtain ⟨eid,i,run,named,hit⟩ := result
    obtain ⟨kept,same⟩ := preserved (b.write id (headerKey h) w.types w.names)
      (headerKey h) path.span sp eid i
    have eq := same.trans ((frame _ _ _ _).2.2.2.2.trans (local_frame _ _ _).2.2.1)
    refine ⟨eid,i,run,named,hit,kept,eq,fun x => ?_⟩
    rw [← eq]
    rfl
  have free' : Agrees (Sequential.locals h ns) (inScope [] st) := free
  cases ss with
  | nil =>
    cases tree with
    | last leaf =>
      obtain ⟨eid,i,entry,run⟩ := leaf.runs (b.scope []) free' ctx
        ⟨fr.record,fr.mono,fr.within,fr.span,fr.instanceKey⟩
      have base : Entry st (spelling path) owner eid i := ⟨entry.named,entry.layout⟩
      refine ⟨eid,i,?_,base.named,reads base b.plain.cur fr empty⟩
      obtain ⟨j,eq⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
      rw [eq]
      have last := (run j).1
      rw [under_scope] at last
      have catch_run {act : Check.M V} {k : Check.Diag → Check.M V} {t : St} :
          (tryCatch act k).run t = tryCatch (act.run t) (fun diag => (k diag).run t) := rfl
      rw [blockAt]
      simp only [scope,Check.enter,leave,StateT.run_bind,StateT.run_modify,pure_bind,catch_run,
        List.forIn_nil,StateT.run_pure]
      unfold inScope at last
      rw [last]
      rfl
  | cons first rest =>
    obtain ⟨fit,i,_,ts,xs⟩ := tree.bounds loc
    have f : FreshType (finish id h st w) (headerKey h) sp := by
      apply fresh_after fr
      intro z mem eq
      have lt := i.2.1
      have le := ts z mem
      rw [← eq] at le
      omega
    have miss : (finish id h st w).monoRes.get? (headerKey h,0,path.span.lo,path.span.hi) = none := by
      apply mono_after empty
      intro z mem
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (fit.2.1 z mem).2.1 (xs z mem))
    obtain ⟨eid,j,_,run,named,hit⟩ := tree.visit lim loc b ctx live free' ready fuel f miss
    exact ⟨eid,j,Nested.pop run,named,hit⟩

theorem outer_fresh {key eid i}
    (tree : Tail s h depth owner selected path sp ns ss w n)
    {k outer} (loc : Syntax.SuffixAt k p ss (.mk (.path path) sp))
    (sep : p.hi < outer.hi) (fr : FreshType st key outer) (id) :
    FreshType (written (write id key st w.types w.names) key path.span sp eid i) key outer := by
  obtain ⟨fit,sub,_⟩ := tree.bounds loc
  have f : FreshType (write id key st w.types w.names) key outer := by
    apply fresh_after fr
    intro z mem eq
    have le := (fit.1.inside z mem).2.2
    rw [← eq] at le
    omega
  have ne := Nat.ne_of_lt (Nat.lt_of_le_of_lt sub.2.2 sep)
  unfold written note saveType
  split <;>
    refine ⟨f.record,f.mono,f.within,?_,?_⟩ <;>
    simp only [Std.HashMap.get?_insert,beq_iff_eq,Prod.mk.injEq,ne,and_false,
      ↓reduceIte,f.span,f.instanceKey]

theorem Reads.enclose {key eid i outer}
    (hit : Reads st key owner path sp eid i) (sep : sp.hi < outer.hi) :
    Reads (saveType st key outer (.def_ eid)) key owner path sp eid i := by
  have ne := Nat.ne_of_gt sep
  unfold saveType
  split <;> refine ⟨hit.layout,hit.res,fun cx same => ?_⟩ <;>
    simp only [Cx.tyAtRec,Std.HashMap.get?_insert,beq_iff_eq,Prod.mk.injEq,ne,and_false,
      ↓reduceIte] <;> exact hit.ty cx same

end Pipeline.Surface.Tr.Fragment.Variant
