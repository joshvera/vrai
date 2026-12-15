import Pipeline.Surface.Tr.FragmentInference

/-! # Experimental F0019 / #248, from source variant lookup to constructor indices -/

namespace Pipeline.Surface.Tr.Fragment.Variant
open _root_.Surface _root_.Surface.Check

def owners (xs : List (String × List String)) (x : String) :=
  (xs.filter fun e => e.2.contains x).map Prod.fst

/-- Both lookup routes identify the same ordered, payload-free layout. -/
structure Entry (st : St) (x owner : String) (id i : Nat) : Prop where
  named : st.names.get? owner = some (.def_ id)
  layout : ∃ ds, st.types[id]? = some ⟨owner,.variant (tagLayout ds)⟩ ∧
    (tagLayout ds).findIdx? (·.name == x) = some i ∧
    (tagLayout ds)[i]? = some ⟨x,[]⟩

inductive Aligned (st : St) (x : String) : List String → List (Nat × Nat) → Prop where
  | nil : Aligned st x [] []
  | cons {owner id i os hits} (head : Entry st x owner id i) (tail : Aligned st x os hits) :
      Aligned st x (owner :: os) ((id,i) :: hits)

def Tables (s : Schema) (st : St) :=
  ∀ x, Aligned st x (owners s.enums x) ((st.ctors.get? x).getD [])

private abbrev Decl := _root_.Surface.CtorDecl
private abbrev Item := _root_.Surface.Item

private theorem no_hits (id n : Nat) (x : String) (ds : List Decl)
    (miss : x ∉ ds.map (·.name.text)) : tagHits id (ds.zipIdx n) x = [] := by
  induction ds generalizing n with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    simp only [List.zipIdx_cons,tagHits,List.filterMap_cons,beq_eq_false_iff_ne.mpr (Ne.symm miss.1),
      Bool.false_eq_true,↓reduceIte]
    exact ih _ miss.2

private theorem index (id n : Nat) (x : String) (ds : List Decl)
    (nd : (ds.map (·.name.text)).Nodup) (mem : x ∈ ds.map (·.name.text)) :
    ∃ i, tagHits id (ds.zipIdx n) x = [(id,n+i)] ∧
      (tagLayout ds).findIdx? (·.name == x) = some i ∧ (tagLayout ds)[i]? = some ⟨x,[]⟩ := by
  induction ds generalizing n with
  | nil => contradiction
  | cons d ds ih =>
    simp only [List.map_cons,List.mem_cons,List.nodup_cons] at nd mem
    by_cases eq : d.name.text = x
    · subst x
      have empty := no_hits id (n+1) d.name.text ds nd.1
      unfold tagHits at empty
      refine ⟨0,?_,by simp [tagLayout,List.findIdx?_cons],rfl⟩
      simp only [tagHits,List.zipIdx_cons,List.filterMap_cons,beq_self_eq_true,↓reduceIte,Nat.add_zero]
      exact congrArg ((id,n) :: ·) empty
    · obtain ⟨i,hit,pos,slot⟩ := ih (n+1) nd.2 (mem.resolve_left (Ne.symm eq))
      unfold tagHits at hit
      unfold tagLayout at pos slot
      refine ⟨i+1,?_,by simp [tagLayout,List.findIdx?_cons,eq,pos],slot⟩
      simp only [tagHits,List.zipIdx_cons,List.filterMap_cons,beq_eq_false_iff_ne.mpr eq,
        Bool.false_eq_true,↓reduceIte]
      rw [← show n+1+i = n+(i+1) by omega]
      exact hit

private def pick : Item → Option TypeItem
  | .type t => some t
  | _ => none

private theorem align {st : St} (xs : List Item) (x : String)
    (installed : ∀ it ∈ xs, Installed st st it)
    {f : TypeItem → Option (String × List String)}
    (shape : ∀ t cs y, t.def_ = .variant cs → f t = some y →
      y = (t.name.text,cs.map (·.name.text))) {es}
    (run : (xs.filterMap pick).mapM f = some es) :
    Aligned st x (owners es x) (xs.flatMap (itemHits st x)) := by
  induction xs generalizing es with
  | nil =>
    change some [] = some es at run
    cases run
    exact .nil
  | cons it xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp installed
    cases it <;> try exact ih rest run
    rename_i t
    change (t :: xs.filterMap pick).mapM f = some es at run
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨y,hy,_,tail,rfl⟩ := run
    obtain ⟨id,k,named,slot,layout⟩ := first t.name.text rfl
    obtain ⟨ds,defn,rfl,nd,_⟩ := layout
    cases shape t ds y defn hy
    specialize ih rest tail
    simp only [List.flatMap_cons,itemHits,named,defn,List.range_eq_range',
      ← List.zipIdx_eq_zip_range',owners,List.filter_cons]
    by_cases mem : x ∈ ds.map (·.name.text)
    · obtain ⟨i,hit,pos,atI⟩ := index id 0 x ds nd mem
      simp only [List.contains_iff_mem,mem,↓reduceIte,List.map_cons,hit,Nat.zero_add,
        List.singleton_append]
      exact .cons ⟨named,ds,slot,pos,atI⟩ ih
    · simp only [List.contains_iff_mem,mem,↓reduceIte,no_hits id 0 x ds mem,List.nil_append]
      exact ih

theorem tables {g : Graph} {m : String} {src : Source} {f : SourceFile} {base st}
    (v : Valid g m src) (hf : g.files = [f]) (defined : DefinedTypes f.ast.items base st) :
    Tables src.layout st := by
  have input := v.1
  unfold read at input
  rw [hf] at input
  dsimp only at input
  split at input <;> try contradiction
  split at input <;> try contradiction
  split at input <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at input
  obtain ⟨_,_,_,hs,_,_,_,_,_,_,rfl⟩ := input
  unfold schema at hs
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hs
  obtain ⟨_,_,_,_,es,he,_,_,_,_,rfl⟩ := hs
  intro x
  have h := align f.ast.items x defined.installed (es := es) (f := _) (run := he) (by
    intro t cs y defn eq
    rw [defn] at eq
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq
    exact eq.choose_spec.2.symm)
  rw [defined.lookup]
  cases eq : f.ast.items.flatMap (itemHits st x) <;> rw [eq] at h <;> exact h

variable {s : Schema} {st : St} {h : Header} {ns : List String}
  {x : Ident} {p sp : Span} {owner : String} {id i d : Nat}

/-- The flag distinguishes the two actual child contexts of a well-typed
variant equality. It does not permit erasing a selected tag. -/
def expect {α : Type} (selected : Bool) (a : α) : Option α :=
  if selected then some a else none

structure Bare (s : Schema) (env : Env) (x : Ident) (owner : String) (selected : Bool) : Prop where
  absent : env.lookup x.text = none
  member : owner ∈ owners s.enums x.text
  unique : selected = false →
    (x.text ≠ "None" ∧ x.text ≠ "Some") ∧ owners s.enums x.text = [owner]

private theorem fallback {os : List String} {name : String}
    (hit : (do
      guard (name != "None" && name != "Some")
      let [t] := os | none
      pure (SortTy.tag t)) = some (.tag owner)) :
    (name ≠ "None" ∧ name ≠ "Some") ∧ os = [owner] := by
  obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp hit
  simp [guard] at ok
  split at rest <;> try contradiction
  cases rest
  exact ⟨ok,rfl⟩

private theorem of_bare {selected t}
    (run : expr s h.1.isSome d (Sequential.locals h ns) false
      (expect selected (.tag owner)) (.mk (.path ⟨[x],p⟩) sp) = some t)
    (ty : t.ty = .tag owner) :
    Bare s (Sequential.locals h ns) x owner selected := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expr] at run
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨sort,hit,rfl⟩ := run
    change sort = _ at ty
    subst sort
    simp only [resolveValue] at hit
    split at hit
    · rename_i a localHit
      cases hit
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp localHit
      have mem : (x.text,SortTy.tag owner) ∈ Sequential.locals h ns := by rw [eq]; simp
      simp only [Sequential.locals,List.mem_append,List.mem_map] at mem
      rcases mem with ⟨_,_,bad⟩ | ⟨_,_,bad⟩ <;> cases bad
    · rename_i miss
      have absent : (Sequential.locals h ns).lookup x.text = none := by
        cases eq : (Sequential.locals h ns).lookup x.text with
        | none => rfl
        | some => exact (miss _ eq).elim
      cases selected with
      | false =>
        have ok := fallback (os := owners s.enums x.text) (name := x.text) (owner := owner) hit
        exact ⟨absent,by rw [ok.2]; simp,fun _ => ok⟩
      | true =>
        refine ⟨absent,?_,by simp⟩
        simp only [constructor,expect,List.map_cons,List.map_nil,↓reduceIte] at hit
        split at hit
        · exact List.contains_iff_mem.mp (by assumption)
        · have ok := fallback (os := owners s.enums x.text) (name := x.text) (owner := owner) hit
          rw [ok.2]
          simp

theorem Aligned.choose {x os hits} (a : Aligned st x os hits) (mem : owner ∈ os) :
    ∃ id i, Entry st x owner id i := by
  induction a with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨_,_,head⟩
    · exact ih m

theorem Bare.select {env selected} (tree : Bare s env x owner selected) (installed : Tables s st) :
    ∃ id i, Entry st x.text owner id i ∧
      (selected = false → st.ctors.get? x.text = some [(id,i)]) := by
  have a := installed x.text
  cases selected with
  | true =>
    obtain ⟨id,i,ok⟩ := a.choose tree.member
    exact ⟨id,i,ok,by simp⟩
  | false =>
    rw [(tree.unique rfl).2] at a
    cases hit : st.ctors.get? x.text with
    | none => rw [hit] at a; cases a
    | some pairs =>
      rw [hit] at a
      simp only [Option.getD_some] at a
      cases a with
      | cons head tail => cases tail; exact ⟨_,_,head,fun _ => rfl⟩

/-- Qualification bypasses the stack. An unqualified constructor needs
a genuine miss, even with an expected owner. -/
inductive Trace (s : Schema) (env : Env) (owner : String) (selected : Bool) : _root_.Surface.Path → Prop where
  | bare {x : Ident} {p : Span} (hit : Bare s env x owner selected) : Trace s env owner selected ⟨[x],p⟩
  | qualified {a x : Ident} {p : Span} (name : a.text = owner)
      (mem : owner ∈ owners s.enums x.text) : Trace s env owner selected ⟨[a,x],p⟩

theorem of_expr {selected t path}
    (run : expr s h.1.isSome d (Sequential.locals h ns) false
      (expect selected (.tag owner)) (.mk (.path path) sp) = some t)
    (ty : t.ty = .tag owner) :
    Trace s (Sequential.locals h ns) owner selected path := by
  obtain ⟨xs,p⟩ := path
  cases xs with
  | nil => cases d <;> contradiction
  | cons a xs =>
    cases xs with
    | nil => exact .bare (of_bare run ty)
    | cons x xs =>
      cases d with
      | zero => contradiction
      | succ d =>
        cases xs with
        | cons => contradiction
        | nil =>
          rw [expr] at run
          simp only [resolveValue,constructor,List.map_cons,List.map_nil,Option.bind_eq_bind,
            Option.bind_eq_some_iff,pure,Option.some.injEq] at run
          obtain ⟨_,⟨tags,lookup,_,mem,rfl⟩,rfl⟩ := run
          cases ty
          obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp lookup
          simp [guard] at mem
          exact .qualified rfl (List.mem_map.mpr ⟨(a.text,tags),
            List.mem_filter.mpr ⟨by rw [eq]; simp,List.contains_iff_mem.mpr mem⟩,rfl⟩)

def Agrees (env : Env) (st : St) :=
  ∀ x, env.lookup x = none → (st.body.scopes.findSome? fun sc => sc.lookup x) = none

theorem enter (h : Header) (id : Nat) (st : St) :
    Agrees (Sequential.locals h []) (enterBody id h st) := by
  intro x miss
  simp only [Sequential.locals,List.map_nil,List.nil_append,List.lookup_eq_none_iff] at miss
  have free : ((formalNames h.2).map (·,Check.Ty.def_ id,Check.Opaque.none)).lookup x = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p mem
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp mem
    exact miss _ (List.mem_map_of_mem m)
  simp [enterBody,bodyContext,free]

/-- Declarations read by pathExprAt, separate from lexical scope. -/
structure Basis (s : Schema) (st : St) : Prop where
  tables : Tables s st
  plain : PlainScope st
  uses : st.units[0]!.uses = []
  empty : st.consts = {}

theorem Tables.transfer {t : St} (a : Tables s st)
    (types : t.types = st.types) (names : t.names = st.names) (ctors : t.ctors = st.ctors) :
    Tables s t := by
  intro x
  rw [ctors]
  have old := a x
  generalize owners s.enums x = os at old ⊢
  generalize (st.ctors.get? x).getD [] = hits at old ⊢
  induction old with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons ⟨names ▸ head.named,by rw [types]; exact head.layout⟩ ih

private theorem constants (xs : List Item) (st : St) :
    (xs.foldl allocateItem st).consts = st.consts := by
  induction xs generalizing st with
  | nil => rfl
  | cons it xs ih => rw [List.foldl_cons,ih]; cases it <;> rfl

theorem start {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ f mo id st, g.files = [f] ∧ Effects.models f.ast = [mo] ∧
      declarationRun g f mo = .ok ([],st) ∧ BodyStart src.layout f.ast.items id st ∧
      Basis src.layout st := by
  obtain ⟨f,mo,hf,hm,_,_,_,st,id,_,run,defined,calls,specs,_,_,init⟩ := define_consts v
  refine ⟨f,mo,id,st,hf,hm,run,init,(tables v hf defined).transfer
    (specs.types.trans calls.types) (specs.names.trans calls.names)
    (specs.ctors.trans calls.ctors),init.owner.plain,?_,?_⟩
  · rw [specs.written,calls.unchanged,defined.unchanged]
    simp only
    rw [(definition_inputs v hf _).1]
    rfl
  · rw [specs.written,calls.unchanged,defined.unchanged]
    exact constants _ _

end Pipeline.Surface.Tr.Fragment.Variant
