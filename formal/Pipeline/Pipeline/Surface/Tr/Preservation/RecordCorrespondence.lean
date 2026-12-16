import Pipeline.Surface.Tr.Preservation.RecordTranslation

/-! Experimental #249. A successful record observation pairs the source
association list with the evaluation of the actual typed translation.
The field value function only matters on declared labels. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.IntLayout
open _root_.Surface TypedTLA Std.Do

variable {ks : Keys} {cx : Cx} {id d k : Nat} {Δ : TyEnv} {η : ValEnv}
  {s : Schema} {ρ : Locals} {a old : Assignment}

variable {gs : Entries} {sp b : Span} {v : Var} {e : SExpr}

def Corresponds (ks : Keys) (s : Schema) (d k : Nat) (ρ : Locals) (cx : Cx)
    (Δ : TyEnv) (η : ValEnv) (e : SExpr) (a : Assignment) : Prop :=
  source s d ρ e = some (.state (rowOf ks a)) ∧
  ∃ t : Tm .empty Δ (shape ks), tr k .empty Δ cx e = .ok ⟨_,t⟩ ∧
    evalM elabCfg .empty η t.e = .ok (tuple ks a)

def override (gs : Entries) (new old : Assignment) : Assignment :=
  fun x => if x ∈ names gs then new x else old x

private theorem overlay (h : Written ks s d k ρ cx Δ η a gs) (old : Assignment) :
    Written ks s d k ρ cx Δ η (override gs a old) gs := by
  refine ⟨h.types,h.distinct,h.declared,?_⟩
  intro pair mem
  have eq : override gs a old pair.1.text = a pair.1.text :=
    ite_eq_left (List.mem_map.mpr ⟨pair,mem,rfl⟩)
  cases h.ready pair mem with
  | expression x e t src wp run =>
    exact .expression x e t (by rw [eq]; exact src) wp (by rw [eq]; exact run)
  | shorthand x v src localName typed run =>
    exact .shorthand x v (by rw [eq]; exact src) localName typed (by rw [eq]; exact run)

theorem construct (layout : Layout ks cx id) (h : Written ks s d k ρ cx Δ η a gs)
    (full : ∀ x ∈ ks, x ∈ names gs)
    (ty : cx.tyAtRec cx.unit sp = some (.def_ id)) (plain : cx.wantAtRec cx.unit sp = none)
    (p : _root_.Surface.Path) :
    Corresponds ks s d (k+2) ρ cx Δ η (.mk (.struct p [] gs none) sp) a := by
  obtain ⟨t,run,wp⟩ := construct_wp layout h full ty plain p
  exact ⟨construct_source h full p sp,t,okOfWp wp,run⟩

theorem update (layout : Layout ks cx id) (h : Written ks s (d+1) (k+1) ρ cx Δ η a gs)
    (r : Receiver ks cx Δ ρ η old b v)
    (ty : cx.tyAtRec cx.unit sp = some (.def_ id)) (plain : cx.wantAtRec cx.unit sp = none)
    (p : _root_.Surface.Path) :
    Corresponds ks s (d+1) (k+3) ρ cx Δ η
      (.mk (.struct p [] gs (some (.mk .selfValue b))) sp) (override gs a old) := by
  have kept : ∀ x ∈ ks, x ∉ names gs → override gs a old x = old x :=
    fun _ _ miss => ite_eq_right miss
  obtain ⟨t,run,wp⟩ := update_wp layout (overlay h old) r kept ty plain p
  exact ⟨update_source (overlay h old) r.src kept p sp b,t,okOfWp wp,run⟩

theorem receiver (r : Receiver ks cx Δ ρ η old b v) (s : Schema) (d k : Nat) :
    Corresponds ks s d (k+1) ρ cx Δ η (.mk .selfValue b) old :=
  ⟨r.src,_,self_term r k,by simp [evalM,r.run]⟩

/-- The source field rule, also applicable to the new spread observation. -/
def readField (base : Option Value) (x : String) : Option Value := do
  let .state r ← base | none
  return .scalar (← r.lookup x)

def Projects (s : Schema) (d k : Nat) (ρ : Locals) (cx : Cx) (Δ : TyEnv) (η : ValEnv)
    (e : SExpr) (x : Ident) (sp : Span) (n : Int) : Prop :=
  readField (source s d ρ e) x.text = some (.scalar (.int n)) ∧
  ∃ t : Tm .empty Δ .int, tr k .empty Δ cx (.mk (.field e x) sp) = .ok ⟨.int,t⟩ ∧
    evalM elabCfg .empty η t.e = .ok (.int n)

theorem project (layout : Layout ks cx id) (h : Corresponds ks s d k ρ cx Δ η e a)
    {x : Ident} (mem : x.text ∈ ks)
    (ty : cx.tyAtRec cx.unit e.sp = some (.def_ id)) (plain : cx.wantAtRec cx.unit sp = none) :
    Projects s d (k+2) ρ cx Δ η e x sp (a x.text) := by
  obtain ⟨src,t,term,run⟩ := h
  obtain ⟨i,hit,key⟩ := index mem
  obtain ⟨u,field,ev⟩ := field_value key run
  exact ⟨by simp [readField,src,row_lookup mem],u,
    okOfWp (project_wp layout ty plain hit term field),ev⟩

/-- If the base uses the existing evaluator, so does projection. -/
theorem ordinary_projection {x : Ident} {n : Int}
    (h : Projects s d k ρ cx Δ η e x sp n)
    (base : source s d ρ e = value s true (d+1) ρ (some .state) e) :
    value s true (d+2) ρ (some .int) (.mk (.field e x) sp) = some (.scalar (.int n)) := by
  have read := h.1
  rw [base] at read
  exact read

theorem unchanged (layout : Layout ks cx id) (h : Written ks s (d+1) (k+1) ρ cx Δ η a gs)
    (r : Receiver ks cx Δ ρ η old b v)
    (ty : cx.tyAtRec cx.unit sp = some (.def_ id)) (plain : cx.wantAtRec cx.unit sp = none)
    (p : _root_.Surface.Path) {x : Ident} (mem : x.text ∈ ks) (miss : x.text ∉ names gs)
    {out : Span} (clean : cx.wantAtRec cx.unit out = none) :
    Projects s (d+1) (k+5) ρ cx Δ η
      (.mk (.struct p [] gs (some (.mk .selfValue b))) sp) x out (old x.text) := by
  have proj := project layout (update layout h r ty plain p) mem ty clean
  simpa only [override,ite_eq_right miss] using proj

/-- A crossed tuple fails even when checking just the typed side. -/
theorem rejects (h : Corresponds ks s d k ρ cx Δ η e a)
    {bad : Val} (ne : tuple ks a ≠ bad) :
    ¬ ∃ t : Tm .empty Δ (shape ks), tr k .empty Δ cx e = .ok ⟨_,t⟩ ∧
      evalM elabCfg .empty η t.e = .ok bad := by
  obtain ⟨_,t,good,run⟩ := h
  rintro ⟨u,built,wrong⟩
  rw [good] at built
  cases built
  exact ne (EvalRes.ok.inj (run.symm.trans wrong))

end Pipeline.Surface.Tr.Fragment.Preservation.IntLayout
