import Pipeline.Surface.Tr.FragmentInterleave
import Pipeline.Surface.Tr.FragmentTypedVisit

/-! # Experimental F0019 / #248, concrete sorts and lexical lookup at mixed lets -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Branch
open _root_.Surface _root_.Surface.Check Syntax Variant
open IntLet (inScope)

def Integers (copies : Bool) (ρ : Env) (b : Check.Body) :=
  copies = true → ∀ x, ρ.lookup x = some .int →
    (b.scopes.findSome? fun sc => sc.lookup x) = some (.int,.none)

inductive ChecksAs (base : St) : SortTy → Check.Ty → Prop where
  | int : ChecksAs base .int .int
  | tag {o} (own : Owner base o) : ChecksAs base (.tag o) (.def_ (eid base o))

variable {base st t : St} {p q : Span} {s : Schema} {h : Header} {ρ : Env}
  {sc : List (String × Check.Ty × Check.Opaque)} {ps ws : List Mark}
  {n d : Nat} {I : Init} {copies : Bool} {σ : SortTy} {τ : Check.Ty} {e : SExpr}

theorem Integers.enter (h : Header) (b : Check.Body) : Integers copies (Sequential.locals h []) b := by
  intro _ x hit
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  have mem : (x,SortTy.int) ∈ Sequential.locals h [] := by rw [eq]; simp
  simp [Sequential.locals] at mem

theorem after_bind (a : Context base s h ρ p (inScope sc st))
    (ints : Integers copies ρ (inScope sc st).body)
    (out : Output base s h q (inScope sc st) (inScope sc t) ps)
    (sep : Variant.Apart p q) (ty : ChecksAs base σ τ) (x : String) :
    let next := inScope ((x,τ,.none) :: sc) t
    Context base s h ((x,σ) :: ρ) p next ∧ Integers copies ((x,σ) :: ρ) next.body := by
  have old := a.after out sep
  constructor
  · cases ty with
    | tag own => exact old.push x own
    | int =>
      have b := old.basis
      refine ⟨⟨b.tables.transfer rfl rfl rfl,⟨b.plain.cur,b.plain.root,b.plain.subs,b.plain.structs,
        b.plain.types⟩,b.uses,b.empty⟩,old.names,old.types,old.ctx,?_,?_,?_,old.empty⟩
      · intro y miss
        by_cases eq : y = x
        · simp [eq] at miss
        have ne := beq_eq_false_iff_ne.mpr eq
        simp only [List.lookup_cons,ne] at miss
        simpa only [inScope,List.findSome?_cons,List.lookup_cons,ne] using old.free y miss
      · intro y w hit
        by_cases eq : y = x
        · simp [eq] at hit
        have ne := beq_eq_false_iff_ne.mpr eq
        simp only [List.lookup_cons,ne] at hit
        simpa only [inScope,List.findSome?_cons,List.lookup_cons,ne] using old.hit y w hit
      · intro z sub
        obtain ⟨u,v,w,j,k⟩ := old.fresh z sub
        exact ⟨u,v,w,j,k⟩
  · intro enabled y hit
    by_cases eq : y = x
    · subst y
      cases ty <;> simp [inScope] at hit ⊢
    have ne := beq_eq_false_iff_ne.mpr eq
    simp only [List.lookup_cons,ne] at hit
    rw [← out.frame.body] at ints
    simpa only [inScope,List.findSome?_cons,List.lookup_cons,ne] using ints enabled y hit

def Checks (copies : Bool) (base : St) (s : Schema) (h : Header) (I : Init) :=
  ∀ {o e ρ ps ws n p st d}, I o e ρ ps ws n → Located p e →
    Context base s h ρ e.sp st → Integers copies ρ st.body → 6*n ≤ d →
    (exprAt (d+7) e none).run st = .ok ({ty := .def_ (eid base o)},replay base h ws st) ∧
    Owner base o ∧ Output base s h e.sp st (replay base h ws st) ps

theorem Entry.run (v : Entry copies I σ e ρ ps ws n) (pos : Located p e)
    (a : Context base s h ρ e.sp st) (ints : Integers copies ρ st.body) (fuel : 6*n ≤ d)
    (initial : Checks copies base s h I) :
    let t := replay base h ws st
    ∃ ty lit negLit, ChecksAs base σ ty ∧
      (exprAt (d+7) e none).run st = .ok ({ty,lit,negLit},t) ∧ Output base s h e.sp st t ps := by
  cases v with
  | variant value =>
    obtain ⟨run,own,out⟩ := initial value pos a ints fuel
    exact ⟨_,_,_,.tag own,run,out⟩
  | literal v sp =>
    have sub : Inside sp sp := pos.tight.span
    have fr := a.fresh _ sub
    obtain ⟨basis,ty⟩ := Deep.saved a.basis fr .int
    refine ⟨.int,some v,none,.int,?_,type_frame st sub _ _,basis,?_⟩
    · refine (fresh_int_step (d := d+4) (e := .mk (.int v) sp) fr
        (by simp [Expr.k]) (.inl rfl) ?_).1
      rw [exprBodyAt] <;> try simp
      rfl
    intro last l m mem
    obtain rfl := List.mem_singleton.mp mem
    exact fun cx k => (l.ty _ sub cx).trans (ty cx k)
  | copy r enabled hit =>
    have sub : Inside r.ref r.ref := pos.tight.span
    have path : Inside r.ref r.path := pos.tight.pathSpan
    have fr := a.fresh _ sub
    let u := saveLocal st (headerKey h) r.path r.use.text
    have f : Frame r.ref st u := write_frame (ps := []) (xs := r.names)
      (by simp) (by simp [LocalRef.names,path]) st 0 (headerKey h)
    have b : Basis s u := a.basis.write 0 (headerKey h) [] r.names
    obtain ⟨basis,ty⟩ := Deep.saved b (r.after_note fr) .int
    refine ⟨.int,none,none,.int,(r.read_int (d+3) (ints enabled _ hit) fr (.inl rfl)).1,
      f.trans (type_frame u sub _ _),basis,?_⟩
    intro last l m mem
    obtain rfl := List.mem_singleton.mp mem
    refine fun cx k => ⟨(l.res _ path cx).trans ?_,(l.ty _ sub cx).trans (ty cx k)⟩
    have empty := a.empty _ path
    rw [Std.HashMap.get?_eq_getElem?] at empty
    have miss : (headerKey h,0,r.path.lo,r.path.hi) ∉ st.monoRes := by
      simp [Std.HashMap.mem_iff_isSome_getElem?,empty]
    cases syn : st.synthetic <;>
      simp only [replay,List.foldl_cons,List.foldl_nil,put,Cx.resAtRec,saveLocal,saveType,syn,k,
        a.basis.plain.cur,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew,miss,
        empty,not_false_eq_true,beq_self_eq_true,and_self,↓reduceIte,Bool.false_eq_true,
        Option.orElse_none,Option.orElse_some,Std.HashMap.getElem?_insert]

end Pipeline.Surface.Tr.Fragment.TypedChain.Branch
