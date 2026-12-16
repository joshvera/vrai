import Pipeline.Surface.Tr.FragmentTypedFrame

/-! # Experimental F0019 / #248, exact local and constructor writes -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain
open _root_.Surface _root_.Surface.Check Syntax Variant

variable {base st t : St} {p q : Span} {s : Schema} {h : Header} {ρ : Env}
  {o : String} {d : Nat} {sel : Bool} {e : SExpr} {m : Mark}

/-- Both checker entries produce exactly the same state. In particular
selection does not coerce an already resolved local. -/
def Entries (sel : Bool) (d id : Nat) (e : SExpr) (st t : St) :=
  (exprAt (d+7) e (expect sel (.def_ id))).run st = .ok ({ty := .def_ id},t) ∧
  (exprInnerAt (d+6) e (expect sel (.def_ id))).run st = .ok ({ty := .def_ id},t)

theorem local_run {r : LocalRef} (hit : ρ.lookup r.use.text = some (.tag o))
    (pos : Located p r.name) (a : Context base s h ρ r.ref st) (sel d) :
    let t := TagLet.write h (eid base o) r st
    Entries sel d (eid base o) r.name st t ∧ Owner base o ∧ Output base s h r.ref st t [.use o r] := by
  obtain ⟨own,found⟩ := a.hit _ _ hit
  have sub : Inside r.ref r.ref := pos.tight.span
  have path : Inside r.ref r.path := pos.tight.pathSpan
  have fr := a.fresh _ sub
  let u := saveLocal st (headerKey h) r.path r.use.text
  have f : Frame r.ref st u := write_frame (ps := []) (xs := r.names)
    (by simp) (by simp [LocalRef.names,path]) st (eid base o) (headerKey h)
  have b : Basis s u := a.basis.write (eid base o) (headerKey h) [] r.names
  have slot : FreshType u (headerKey h) r.ref := by
    unfold u saveLocal
    split <;> exact ⟨fr.record,fr.mono,fr.within,fr.span,fr.instanceKey⟩
  obtain ⟨basis,ty⟩ := Deep.saved b slot (.def_ (eid base o))
  have run : (exprBodyAt (d+5) r.name (expect sel (.def_ (eid base o)))).run st =
      .ok ({ty := .def_ (eid base o)},u) := by
    rw [LocalRef.name,exprBodyAt.eq_def]
    simp only [Expr.k]
    rw [pathExprAt]
    simp only [Check.lookup,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind,found]
    cases syn : st.synthetic <;>
      simp only [noteRes,StateT.run_bind,StateT.run_get,pure_bind,fr.record,fr.mono,
        fr.within,syn,u,saveLocal] <;> rfl
  refine ⟨Variant.record (e := r.name) slot (fun _ => by simp [LocalRef.name,Expr.k]) run,own,
    f.trans (type_frame u sub _ _),basis,?_⟩
  intro last l m mem
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨own,fun cx k => ⟨(l.res _ path cx).trans ?_,(l.ty _ sub cx).trans (ty cx k)⟩⟩
  have empty := a.empty _ path
  rw [Std.HashMap.get?_eq_getElem?] at empty
  have miss : (headerKey h,0,r.path.lo,r.path.hi) ∉ st.monoRes := by
    simp [Std.HashMap.mem_iff_isSome_getElem?,empty]
  cases syn : st.synthetic <;>
    simp only [Cx.resAtRec,TagLet.write,saveLocal,saveType,syn,k,a.basis.plain.cur,
      Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew,miss,empty,not_false_eq_true,
      beq_self_eq_true,and_self,↓reduceIte,Bool.false_eq_true,Option.orElse_none,Option.orElse_some,
      Std.HashMap.getElem?_insert]

theorem Atom.run (atom : Atom s ρ sel e o m) (pos : Located p e)
    (a : Context base s h ρ e.sp st) (d : Nat) :
    Entries sel d (eid base o) e st (put base h st m) ∧ Owner base o ∧
      Output base s h e.sp st (put base h st m) [m] := by
  cases atom with
  | use r hit => exact local_run hit pos a sel d
  | @ctor o path sp tree =>
    have sub : Inside sp sp := pos.tight.span
    have pathSub : Inside sp path.span := pos.tight.pathSpan
    have fr := a.fresh _ sub
    obtain ⟨id,i,entry,run⟩ := tree.runs a.basis a.free a.ctx fr
    obtain ⟨ds,layout,slot,_⟩ := entry.layout
    have named := entry.named
    rw [a.names] at named
    rw [a.types] at layout
    have eq : eid base o = id := by rw [eid,named]
    subst id
    have atI : index base o (spelling path) = i := by simp [index,layout,slot]
    subst i
    have hit := reads entry a.basis.plain.cur fr (a.empty _ pathSub)
    have own : Owner base o := ⟨named,ds,layout⟩
    have f : Frame sp st (note st (headerKey h) path.span (eid base o)
        (index base o (spelling path))) := by
      have outside (z) (bad : ¬ Inside sp z) :=
        SameAt.note_other st (show z ≠ path.span by rintro rfl; contradiction)
          (headerKey h) (eid base o) (index base o (spelling path))
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,outside⟩ <;> unfold note <;> split <;> constructor <;> rfl
    refine ⟨run (d+2),own,f.trans (type_frame _ sub _ _),(preserved a.basis _ _ _ _ _).1,?_⟩
    intro last l m mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨own,?_,fun cx k => (l.res _ pathSub cx).trans (hit.res cx k),
      fun cx k => (l.ty _ sub cx).trans (hit.ty cx k)⟩
    rw [l.types]
    exact hit.layout

theorem Atom.probe (atom : Atom s ρ sel e o m) (a : Context base s h ρ p st) (d k : Nat) :
    (needsContextAt (k+1) e).run st = .ok (Fragment.needsContext (d+1) e,st) := by
  cases atom with
  | ctor tree => exact path_probe tree a.basis d k
  | use r hit =>
    have found := (a.hit _ _ hit).2
    rw [needsContextAt]
    simp [LocalRef.name,Expr.k,pathText,usedCtorPath,usedCtor,Check.lookup,StateT.run_bind,
      found,Fragment.needsContext]
    rfl

end Pipeline.Surface.Tr.Fragment.TypedChain
