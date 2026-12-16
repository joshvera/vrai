import Pipeline.Surface.Tr.FragmentTagLet

/-! # Experimental F0019 / #248, checking repeated reads of a variant local -/

namespace Pipeline.Surface.Tr.Fragment.TagLet
open _root_.Surface _root_.Surface.Check Syntax Variant
open IntLet (inScope)

variable {s : Schema} {h : Header} {ns : List String} {st t : St}
  {r : LocalRef} {p : Span} {id eid d : Nat} {x : String} {c : Copy}

def ReadsLocal (h : Header) (t : St) (eid : Nat) (r : LocalRef) :=
  ∀ cx : Cx, cx.key = headerKey h →
    {cx with st := t}.resAtRec 0 r.path = some (.local_ r.use.text) ∧
    {cx with st := t}.tyAtRec 0 r.ref = some (.def_ eid)

theorem ReadsLocal.move (hit : ReadsLocal h st eid r)
    (path : SameAt st t r.path) (ref : SameAt st t r.ref) : ReadsLocal h t eid r :=
  fun cx k => ⟨(path.resolved cx).trans (hit cx k).1,(ref.typed cx).trans (hit cx k).2⟩

def push (x : String) (eid : Nat) := inScope [(x,.def_ eid,.none)]

theorem probe (name : r.use.text = x) :
    (needsContextAt (d+1) r.name).run (push x eid st) =
      .ok (x == "None",push x eid st) := by
  rw [needsContextAt]
  simp [LocalRef.name,Expr.k,pathText,usedCtorPath,usedCtor,Check.lookup,StateT.run_bind,
    name,push,inScope]
  rfl

def write (h : Header) (eid : Nat) (r : LocalRef) (st : St) :=
  saveType (saveLocal st (headerKey h) r.path r.use.text) (headerKey h) r.ref (.def_ eid)

/-- The lexical lookup wins regardless of the installed constructor table.
The scope is factored out of the returned state to frame subsequent reads. -/
theorem one (name : r.use.text = x) (pos : Located p r.name)
    (a : Input s h ns id r.ref st) (eid d : Nat) (sel : Bool) :
    let t := write h eid r st
    (exprAt (d+7) r.name (expect sel (.def_ eid))).run (push x eid st) =
      .ok ({ty := .def_ eid},push x eid t) ∧
    (exprInnerAt (d+6) r.name (expect sel (.def_ eid))).run (push x eid st) =
      .ok ({ty := .def_ eid},push x eid t) ∧
    Frame r.ref st t ∧ Basis s t ∧ ReadsLocal h t eid r := by
  have own : Inside r.ref r.ref := pos.tight.span
  have path : Inside r.ref r.path := pos.tight.pathSpan
  have fr := a.fresh _ own
  let u := saveLocal st (headerKey h) r.path r.use.text
  have f : Frame r.ref st u := write_frame (ps := []) (xs := r.names)
    (by simp) (by simp [LocalRef.names,path]) st eid (headerKey h)
  have b : Basis s u := a.basis.write eid (headerKey h) [] r.names
  have slot : FreshType u (headerKey h) r.ref := by
    unfold u saveLocal
    split <;> exact ⟨fr.record,fr.mono,fr.within,fr.span,fr.instanceKey⟩
  obtain ⟨basis,ty⟩ := Deep.saved b slot (.def_ eid)
  have run : (exprBodyAt (d+5) r.name (expect sel (.def_ eid))).run (push x eid st) =
      .ok ({ty := .def_ eid},push x eid u) := by
    have found : ((push x eid st).body.scopes.findSome? fun sc => sc.lookup r.use.text) =
        some (.def_ eid,.none) := by simp [push,inScope,name]
    rw [LocalRef.name,exprBodyAt.eq_def]
    simp only [Expr.k]
    rw [pathExprAt]
    simp only [Check.lookup,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind,found]
    cases syn : st.synthetic <;>
      simp only [noteRes,StateT.run_bind,StateT.run_get,pure_bind,push,inScope,fr.record,fr.mono,
        fr.within,syn,u,saveLocal] <;> rfl
  have fresh : FreshType (push x eid u) (headerKey h) r.name.sp :=
    ⟨slot.record,slot.mono,slot.within,slot.span,slot.instanceKey⟩
  have both := Variant.record fresh (fun _ => by simp [LocalRef.name,Expr.k]) run
  rw [show saveType (push x eid u) (headerKey h) r.name.sp (.def_ eid) =
    push x eid (write h eid r st) by
      change saveType (push x eid u) _ r.ref _ = push x eid (saveType u _ r.ref _)
      cases syn : u.synthetic <;> simp [push,inScope,saveType,syn]] at both
  refine ⟨both.1,both.2,f.trans (type_frame u own _ _),basis,fun cx k => ⟨?_,ty cx k⟩⟩
  have empty := a.empty _ path
  rw [Std.HashMap.get?_eq_getElem?] at empty
  have miss : (headerKey h,0,r.path.lo,r.path.hi) ∉ st.monoRes := by
    simp [Std.HashMap.mem_iff_isSome_getElem?,empty]
  cases syn : st.synthetic <;>
    simp only [Cx.resAtRec,write,saveLocal,saveType,syn,k,a.basis.plain.cur,Std.HashMap.get?_eq_getElem?,
      Std.HashMap.getElem?_insertIfNew,miss,empty,not_false_eq_true,beq_self_eq_true,and_self,
      ↓reduceIte,Bool.false_eq_true,Option.orElse_none,Option.orElse_some,Std.HashMap.getElem?_insert]

/-- Both operands probe the same spelling, including the spelling None.
pairAt therefore takes the forward branch with the inner right entry. -/
theorem compare (u : Shape h c) (pos : Located p c.test) (a : Input s h ns id c.sp st)
    (eid d : Nat) :
    ∃ z, (exprAt (d+13) c.test (some .bool)).run (push c.binding.binder.text eid st) =
      .ok ({ty := .bool},push c.binding.binder.text eid z) ∧
      Frame c.sp st z ∧ Basis s z ∧ ReadsLocal h z eid c.left ∧ ReadsLocal h z eid c.right := by
  obtain ⟨l,r,ln,rn⟩ := children pos
  have sep : c.left.ref.hi ≤ c.right.ref.lo := pos.tight.binary.2.2.2.1
  have lr : Variant.Apart c.left.ref c.right.ref := by intro q i j; unfold Inside at *; omega
  have rl : Variant.Apart c.right.ref c.left.ref := fun q j i => lr q i j
  obtain ⟨first,_,f,b,left⟩ := one u.left l (a.restrict l.span) eid d false
  obtain ⟨_,second,g,e,right⟩ := one u.right r ((a.restrict r.span).after f b rl) eid d true
  let y := write h eid c.right (write h eid c.left st)
  have frame : Frame c.sp st y := (f.widen l.span).trans (g.widen r.span)
  have own : Inside c.sp c.sp := pos.tight.span
  have slot := Deep.fresh a own frame e ((f.outside _ (fun i => ln _ i rfl)).trans
    (g.outside _ (fun i => rn _ i rfl)))
  have pair : (pairAt (d+8) c.left.name c.right.name).run (push c.binding.binder.text eid st) =
      .ok (({ty := .def_ eid},{ty := .def_ eid}),push c.binding.binder.text eid y) := by
    have ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
        (Except.ok x >>= k) = k x := rfl
    change (exprAt _ _ none).run _ = _ at first
    rw [pairAt]
    simp only [Check.needsContext,show checkDepth = 99999+1 from rfl,StateT.run_bind,probe (d := 99999) u.left,
      probe (d := 99999) u.right,ok_bind,show untypedLiteral c.left.name = false from rfl,
      Bool.false_and,Bool.false_eq_true,↓reduceIte,Bool.and_not_self,first,pair_def_rhs second]
    rfl
  have fresh : FreshType (push c.binding.binder.text eid y) (headerKey h) c.sp :=
    ⟨slot.record,slot.mono,slot.within,slot.span,slot.instanceKey⟩
  have run := bool_of_pair pair fresh
  have save := type_frame y own (headerKey h) .bool
  refine ⟨_,?_,frame.trans save,(Deep.saved e slot .bool).1,?_,?_⟩
  · rw [show push c.binding.binder.text eid (saveType y (headerKey h) c.sp .bool) =
        saveType (push c.binding.binder.text eid y) (headerKey h) c.sp .bool by
      cases syn : y.synthetic <;> simp [push,inScope,saveType,syn]]
    exact run
  · have keep (q) (i : Inside c.left.ref q) := (g.outside q (lr q i)).trans
      (SameAt.type_other y (ln q i) (headerKey h) .bool)
    exact left.move (keep _ l.tight.pathSpan) (keep _ l.tight.span)
  · exact right.move (SameAt.type_other y (rn _ r.tight.pathSpan) _ _)
      (SameAt.type_other y (rn _ r.tight.span) _ _)

end Pipeline.Surface.Tr.Fragment.TagLet
