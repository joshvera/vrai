import Pipeline.Surface.Tr.FragmentInterleave
import Pipeline.Surface.Tr.FragmentTypedVisit

/-! # Experimental F0019 / #248, concrete sorts and lexical lookup at mixed lets -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Branch
open _root_.Surface _root_.Surface.Check Syntax Variant
open IntLet (inScope)
open Sequential (visitAt binding_at)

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

/-- Only literal syntax and empty groups around it retain a literal
flag. The mixed numeric syntax has no unary negation. -/
def literalOf : SExpr → Option Int
  | .mk (.int v) _ => some v
  | .mk (.block (.mk [] e _)) _ => literalOf e
  | _ => none

def flag : SortTy → SExpr → Option Int
  | .int, e => literalOf e
  | _, _ => none

/-- The visit lemma consumes smaller initializers recursively, including
inside an integer-valued block. The sort and both flags are observable. -/
def Executes (copies : Bool) (base : St) (s : Schema) (h : Header) (I : Init) (limit : Nat) :=
  ∀ {σ e ρ ps ws n p st d}, Entry copies I σ e ρ ps ws n → n ≤ limit → Located p e →
    Context base s h ρ e.sp st → Integers copies ρ st.body → 6*n ≤ d →
    let t := replay base h ws st
    ∃ ty, ChecksAs base σ ty ∧
      (exprAt (d+7) e none).run st = .ok ({ty,lit := flag σ e},t) ∧ Output base s h e.sp st t ps

variable {k : Nat} {ss : List SStmt} {K : TraceEnd} {want : Option Check.Ty}
  {result : Check.Ty} {finish : St → St}

theorem replay_append (base h us ws st) :
    replay base h (us ++ ws) st = replay base h ws (replay base h us st) := List.foldl_append

/-- The raw endpoint may be a literal. Only the normalized visit
discards its metadata unconditionally. -/
def Endpoint (copies : Bool) (base : St) (s : Schema) (h : Header) (K : TraceEnd) (e : SExpr)
    (want : Option Check.Ty) (result : Check.Ty) (finish : St → St)
    (limit : Nat) (P : Option Int → Option Int → St → Prop) :=
  ∀ {ρ ps ws n p st d}, K ρ ps ws n → n ≤ limit → Located p e → Context base s h ρ e.sp st →
    Integers copies ρ st.body → 6*n ≤ d →
    let t := finish (replay base h ws st)
    ∃ lit negLit, (exprAt (d+7) e want).run st = .ok ({ty := result,lit,negLit},t) ∧
      P lit negLit t ∧ Output base s h e.sp st t ps

variable {P : Option Int → Option Int → St → Prop} {limit : Nat}

theorem Line.visitFlags (chain : Line copies I K ρ ss ps ws n) (loc : SuffixAt k p ss e)
    (a : Context base s h ρ p (inScope sc st))
    (ints : Integers copies ρ (inScope sc st).body) (fuel : 6*n ≤ d)
    (initial : Executes copies base s h I limit) (small : n ≤ limit)
    (strip : ∀ {u v sc t}, P u v (inScope sc t) → P u v t)
    (laws : Framed (fun _ => finish))
    (tail : Endpoint copies base s h K e want result finish limit P) :
    let t := finish (replay base h ws st)
    ∃ out lit negLit, (visitAt (d+7) want ss e).run (inScope sc st) = .ok ({ty := result},inScope out t) ∧
      (ss = [] → (exprAt (d+7) e want).run (inScope sc st) = .ok ({ty := result,lit,negLit},inScope out t)) ∧
      P lit negLit t ∧ Output base s h p st t ps := by
  unfold Line at chain
  generalize eq : () = z at chain
  clear eq
  induction chain generalizing p sc st with
  | @done _ ρ n ps ws endpoint =>
    have sub := Mixed.within loc.nil
    obtain ⟨_,_,run,keep,ok⟩ := tail endpoint small loc.nil (a.restrict sub) ints fuel
    rw [replay_scope,laws.scope []] at run keep ok
    refine ⟨sc,_,_,?_,fun _ => run,strip keep,(ok.strip ((laws.body [] _).trans
      ((framed base h).body ws st))).widen sub⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b _ ρ n w xs us ps ws ss i name init rest ih =>
    obtain ⟨first,q,sub,sep,later⟩ := binding_at (b := b) loc
    have x := Mixed.within first
    have apart : Variant.Apart b.value.sp q := by intro _ i j; unfold Inside at *; omega
    obtain ⟨_,ty,entry,ok⟩ := initial init (by omega) first (a.restrict x) ints (d := d) (by omega)
    rw [replay_scope] at entry ok
    obtain ⟨next,more⟩ := after_bind (a.restrict sub) ints ok (fun _ i j => apart _ j i) ty b.binder.text
    obtain ⟨out,_,_,run,_,keep,done⟩ := ih later next more (by omega) (by omega)
    have written := ok.strip ((framed base h).body us st)
    rw [replay_append]
    exact ⟨out,_,_,visit_literal_cons b entry run,by simp,keep,written.join done x sub apart⟩

theorem Line.blockFlags (chain : Line copies I K ρ ss ps ws n) (loc : SuffixAt k p ss e)
    (a : Context base s h ρ p st)
    (ints : Integers copies ρ st.body) (fuel : 6*n ≤ d)
    (initial : Executes copies base s h I limit) (small : n ≤ limit)
    (strip : ∀ {u v sc t}, P u v (inScope sc t) → P u v t)
    (laws : Framed (fun _ => finish))
    (tail : Endpoint copies base s h K e want result finish limit P) (outer : Span) :
    let t := finish (replay base h ws st)
    ∃ lit negLit, (blockAt (d+8) (.mk ss e outer) want).run st =
      .ok ({ty := result,lit := if ss.isEmpty then lit else none,
            negLit := if ss.isEmpty then negLit else none},t) ∧
      P lit negLit t ∧ Output base s h p st t ps := by
  obtain ⟨out,_,_,run,empty,keep⟩ := chain.visitFlags loc a.scope (fun yes x hit => ints yes x hit) fuel
    initial small strip laws tail
  refine ⟨_,_,?_,keep⟩
  cases ss with
  | cons => exact Nested.pop run
  | nil =>
    have last := empty rfl
    have catch_run {act : Check.M V} {k : Check.Diag → Check.M V} {z : St} :
        (tryCatch act k).run z = tryCatch (act.run z) (fun diag => (k diag).run z) := rfl
    unfold inScope at last
    rw [blockAt]
    simp only [scope,Check.enter,leave,StateT.run_bind,StateT.run_modify,pure_bind,catch_run,
      List.forIn_nil,StateT.run_pure]
    rw [last]
    rfl

/-- A block costs two units. The checker descends four levels before
the shared visit, within the six-per-unit budget. Only the final type
recording at the enclosing span follows the restored child replay. -/
theorem Entry.checked (v : Entry copies I σ e ρ ps ws n) (pos : Located p e)
    (a : Context base s h ρ e.sp st) (ints : Integers copies ρ st.body) (fuel : 6*n ≤ d)
    (initial : Checks copies base s h I) :
    let t := replay base h ws st
    ∃ ty, ChecksAs base σ ty ∧
      (exprAt (d+7) e none).run st = .ok ({ty,lit := flag σ e},t) ∧ Output base s h e.sp st t ps := by
  induction n using Nat.strongRecOn generalizing σ e ρ ps ws p st d with
  | ind n ih =>
    cases v with
    | variant value =>
      obtain ⟨run,own,out⟩ := initial value pos a ints fuel
      exact ⟨_,.tag own,run,out⟩
    | literal v sp =>
      have sub : Inside sp sp := pos.tight.span
      have fr := a.fresh _ sub
      obtain ⟨basis,ty⟩ := Deep.saved a.basis fr .int
      refine ⟨.int,.int,?_,type_frame st sub _ _,basis,?_⟩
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
      refine ⟨.int,.int,(r.read_int (d+3) (ints enabled _ hit) fr (.inl rfl)).1,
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
    | @block ss e outer sp ρ ps ws n body =>
      have exec : Executes copies base s h I n := by
        intro σ u env xs us i q z j value small
        exact ih i (by omega) value
      have endpoint : Endpoint copies base s h (Entry copies I .int e) e none .int id n
          (fun l r _ => l = literalOf e ∧ r = none) := by
        intro env xs us i q z j value small loc ctx nums lim
        obtain ⟨_,sort,run,out⟩ := exec value small loc ctx nums lim
        cases sort
        exact ⟨_,_,run,⟨rfl,rfl⟩,out⟩
      obtain ⟨j,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
      obtain ⟨_,q,sub,lt,loc⟩ := pos.suffix
      obtain ⟨_,_,run,⟨rfl,rfl⟩,out⟩ := body.line.blockFlags
        (P := fun l r _ => l = literalOf e ∧ r = none) (result := .int) (want := none)
        (finish := id) loc (a.restrict sub) ints
        (d := j) (by omega) exec (by omega) (fun keep => keep)
        ⟨by intros; rfl,by intros; rfl⟩ endpoint outer
      simp only [id_eq] at run out
      have here : Inside sp sp := pos.tight.span
      have slot := a.slot here out.frame (out.frame.outside sp (fun bad => Nat.not_le_of_gt lt bad.2.2))
      obtain ⟨basis,read⟩ := Deep.saved out.basis slot .int
      have f := type_frame (replay base h ws st) here (headerKey h) .int
      simp only [replay,List.foldl_append,List.foldl_cons,List.foldl_nil]
      refine ⟨_,.int,?_,(out.frame.widen sub).trans f,basis,?_⟩
      · refine (fresh_int_step (d := j+8) (e := .mk (.block (.mk ss e outer)) sp)
          slot (by simp [Expr.k]) (.inl rfl) ?_).1
        rw [exprBodyAt] <;> try solve | simp
        cases ss <;> exact run
      intro last l m mem
      rcases List.mem_cons.mp mem with rfl | i
      · exact fun cx k => (l.ty sp here cx).trans (read cx k)
      · apply out.kept _ m i
        exact (l.restrict sub).before f.types (fun z inside =>
          SameAt.type_other _ (by rintro rfl; exact Nat.not_le_of_gt lt inside.2.2) _ _)

theorem Entry.run (v : Entry copies I σ e ρ ps ws n) (pos : Located p e)
    (a : Context base s h ρ e.sp st) (ints : Integers copies ρ st.body) (fuel : 6*n ≤ d)
    (initial : Checks copies base s h I) :
    let t := replay base h ws st
    ∃ ty lit negLit, ChecksAs base σ ty ∧
      (exprAt (d+7) e none).run st = .ok ({ty,lit,negLit},t) ∧ Output base s h e.sp st t ps := by
  obtain ⟨ty,sort,run,out⟩ := v.checked pos a ints fuel initial
  exact ⟨ty,_,_,sort,run,out⟩

end Pipeline.Surface.Tr.Fragment.TypedChain.Branch
