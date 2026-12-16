import Pipeline.Surface.Tr.Preservation.MixedLayout

/-! Experimental #249. Reuse the source rules from RecordSource, including
its local spread extension. Traverse the writes in source order and the
translator's zipped fields in declaration order. Only the latter uses
positions. Neither traversal inspects the kind of a field. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.MixedLayout
open _root_.Surface TypedTLA Std.Do
open IntLayout (Keys Entries names source collect okOfWp variable_at)

variable {σ : Kinds} {ks : Keys} {cx : Cx} {id d k : Nat} {Δ : TyEnv} {η : ValEnv}
  {s : Schema} {ρ : Locals} {a old : Assignment σ} {gs : Entries}

/-- A child expression supplies the source result, translator WP and
evaluation. Shorthand here covers locals, not implicit constructors. -/
inductive Supplied (s : Schema) (d k : Nat) (ρ : Locals) (cx : Cx) (Δ : TyEnv)
    (η : ValEnv) (a : Assignment σ) : Ident × Option SExpr → Prop
  | expression (x : Ident) (e : SExpr) (t : Tm .empty Δ (σ x.text).target)
      (src : value s true d ρ (some (σ x.text).sort) e =
        some (.scalar ((σ x.text).scalar (a x.text))))
      (wp : ∀ Q : PostCond (Tm .empty Δ (σ x.text).target) (.except String .pure),
        Triple (trDest k .empty Δ cx (σ x.text).check (σ x.text).target e) (Q.1 t) Q)
      (run : evalM elabCfg .empty η t.e = .ok ((σ x.text).encode (a x.text))) :
      Supplied s d k ρ cx Δ η a (x,some e)
  | shorthand (x : Ident) (v : Var)
      (src : ρ.lookup x.text = some (.scalar ((σ x.text).scalar (a x.text))))
      (localName : cx.locals.lookup x.text = some v)
      (typed : Δ v = some (σ x.text).target)
      (run : η v = some ((σ x.text).encode (a x.text))) : Supplied s d k ρ cx Δ η a (x,none)

structure Written (ks : Keys) (s : Schema) (d k : Nat) (ρ : Locals) (cx : Cx)
    (Δ : TyEnv) (η : ValEnv) (a : Assignment σ) (gs : Entries) : Prop where
  distinct : (names gs).Nodup
  declared : ∀ x ∈ names gs, x ∈ ks
  ready : ∀ p ∈ gs, Supplied s d k ρ cx Δ η a p

def override (gs : Entries) (new old : Assignment σ) : Assignment σ :=
  fun x => if x ∈ names gs then new x else old x

theorem Written.overlay (h : Written ks s d k ρ cx Δ η a gs) (old : Assignment σ) :
    Written ks s d k ρ cx Δ η (override gs a old) gs := by
  refine ⟨h.distinct,h.declared,?_⟩
  intro pair mem
  have eq : override gs a old pair.1.text = a pair.1.text :=
    ite_eq_left (List.mem_map.mpr ⟨pair,mem,rfl⟩)
  cases h.ready pair mem with
  | expression x e t src wp run =>
    exact .expression x e t (by rw [eq]; exact src) wp (by rw [eq]; exact run)
  | shorthand x v src localName typed run =>
    exact .shorthand x v (by rw [eq]; exact src) localName typed (by rw [eq]; exact run)

private theorem lookup_map {α : Type} (f : String → α) {x : String} (hit : x ∈ ks) :
    (ks.map fun y => (y,f y)).lookup x = some (f x) := by
  induction ks with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : x = y
    · simp [h]
    · simp [List.lookup_cons,show (x == y) = false by simp [h],ih ((List.mem_cons.mp hit).resolve_left h)]

theorem row_lookup {x : String} (mem : x ∈ ks) (a : Assignment σ) :
    (rowOf ks a).lookup x = some ((σ x).scalar (a x)) :=
  lookup_map (fun y => (σ y).scalar (a y)) mem

private theorem evaluate (l : Layout σ ks s cx id) (h : Written ks s d k ρ cx Δ η a gs) :
    gs.mapM (IntLayout.entry s d ρ) = some (rowOf (names gs) a) := by
  induction gs with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih ⟨(List.nodup_cons.mp h.distinct).2,
      fun x hx => h.declared x (.tail _ hx), fun q hq => h.ready q (.tail _ hq)⟩
    have ty : s.fields.lookup p.1.text = some (σ p.1.text).sort := by
      rw [l.declared]
      exact lookup_map (fun x => (σ x).sort) (h.declared _ (.head _))
    have head : IntLayout.entry s d ρ p = some (p.1.text,(σ p.1.text).scalar (a p.1.text)) := by
      cases h.ready p (.head _) with
      | expression x e t src => simp [IntLayout.entry,ty,src]
      | shorthand x v src => simp [IntLayout.entry,ty,lookup,src]
    rw [List.mapM_cons,head,tail]
    rfl

private theorem collect_eq {r : Record} (ty : s.fields = schema σ ks)
    (hit : ∀ x ∈ ks, r.lookup x = some ((σ x).scalar (a x))) :
    collect s r = some (.state (rowOf ks a)) := by
  unfold collect
  rw [ty]
  suffices fields : (schema σ ks).mapM (fun (x,_) => do return (x, ← r.lookup x)) =
      some (rowOf ks a) by rw [fields]; rfl
  clear ty
  induction ks with
  | nil => rfl
  | cons x xs ih =>
    change ((x,(σ x).sort) :: schema σ xs).mapM _ = _
    rw [List.mapM_cons,ih (fun y hy => hit y (.tail _ hy))]
    simp [hit x (.head _),rowOf]

theorem construct_source (l : Layout σ ks s cx id) (h : Written ks s d k ρ cx Δ η a gs)
    (full : ∀ x ∈ ks, x ∈ names gs) (p : _root_.Surface.Path) (sp : Span) :
    value s true (d+1) ρ (some .state) (.mk (.struct p [] gs none) sp) =
      some (.state (rowOf ks a)) := by
  change (gs.mapM (IntLayout.entry s d ρ) >>= collect s) = _
  rw [evaluate l h]
  exact collect_eq l.declared (fun x hx => row_lookup (full x hx) a)

theorem update_source (l : Layout σ ks s cx id) (h : Written ks s (d+1) k ρ cx Δ η a gs)
    (base : ρ.lookup "self" = some (.state (rowOf ks old)))
    (kept : ∀ x ∈ ks, x ∉ names gs → a x = old x)
    (p : _root_.Surface.Path) (sp b : Span) :
    source s (d+1) ρ (.mk (.struct p [] gs (some (.mk .selfValue b))) sp) =
      some (.state (rowOf ks a)) := by
  rw [source,evaluate l h,value]
  simp only [base,Option.bind_eq_bind,Option.bind_some]
  apply collect_eq l.declared
  intro x hx
  rw [List.lookup_append]
  by_cases hit : x ∈ names gs
  · rw [row_lookup hit]; rfl
  · have miss : (rowOf (names gs) a).lookup x = none := by
      apply List.lookup_eq_none_iff.mpr
      intro pair hp
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
      exact bne_iff_ne.mpr (fun eq => hit (eq ▸ hy))
    rw [miss, row_lookup hx,kept _ hx hit]
    rfl

private theorem ordered
    (f : (Check.Field × Ty) × Nat → E (STm .empty Δ))
    (start : Nat)
    (one : ∀ j x, ks[j]? = some x → ∃ t : Tm .empty Δ (σ x).target,
      f ((⟨x,(σ x).check⟩,(σ x).target),start+j) = .ok ⟨_,t⟩ ∧
      evalM elabCfg .empty η t.e = .ok ((σ x).encode (a x))) :
    ∃ ts, (((fields σ ks).zip (types σ ks)).zipIdx start).mapM f = .ok ts ∧
      ts.map (·.ty) = types σ ks ∧
      Lowering.Evals elabCfg .empty η (ts.map (·.tm.e)) (values ks a) := by
  induction ks generalizing start with
  | nil => exact ⟨[],rfl,rfl,trivial⟩
  | cons x xs ih =>
    obtain ⟨t,run,ev⟩ := one 0 x rfl
    obtain ⟨ts,rest,tys,evals⟩ := ih (start+1) (fun j y h => by
      rw [Nat.add_right_comm]
      exact one (j+1) y h)
    change ∃ ts, (((⟨x,(σ x).check⟩ :: fields σ xs).zip ((σ x).target :: types σ xs)).zipIdx start).mapM f =
        .ok ts ∧ _ ∧ _
    rw [List.zip_cons_cons,List.zipIdx_cons,List.mapM_cons,rest]
    simp only [Nat.add_zero] at run
    rw [run]
    exact ⟨⟨_,t⟩ :: ts,rfl,congrArg (List.cons (σ x).target) tys,ev,evals⟩

def Fallback (ks : Keys) (gs : Entries) (a : Assignment σ) (η : ValEnv)
    (base : Option (Tm .empty Δ (shape σ ks))) : Prop :=
  ∀ x ∈ ks, x ∉ names gs → ∃ b old, base = some b ∧
    evalM elabCfg .empty η b.e = .ok (tuple ks (σ := σ) old) ∧ old x = a x

private theorem plainKind (t : Kind) :
    natNested t.check = false ∧ natDest t.check = .ok false := by
  cases t <;> exact ⟨rfl,rfl⟩

theorem fields_run (h : Written ks s d k ρ cx Δ η a gs)
    {base : Option (Tm .empty Δ (shape σ ks))} (fill : Fallback ks gs a η base) :
    ∃ ts, trFields (k+1) .empty Δ cx (fields σ ks) (types σ ks) gs base = .ok ts ∧
      ts.map (·.ty) = types σ ks ∧
      Lowering.Evals elabCfg .empty η (ts.map (·.tm.e)) (values ks a) := by
  rw [trFields]
  apply ordered
  intro j x key
  simp only [Nat.zero_add]
  cases hit : gs.find? (·.1.text == x) with
  | none =>
    have missing : x ∉ names gs := by
      intro mem
      obtain ⟨pair,hp,eq⟩ := List.mem_map.mp mem
      exact List.find?_eq_none.mp hit pair hp (beq_iff_eq.mpr eq)
    obtain ⟨b,old,rfl,ev,eq⟩ := fill _ (List.mem_of_getElem? key) missing
    rw [← eq]
    exact field_value key ev
  | some pair =>
    have name : pair.1.text = x := by simpa using List.find?_some hit
    have supplied := h.ready pair (List.mem_of_find?_eq_some hit)
    subst x
    cases supplied with
    | expression x e t src wp ev =>
      refine ⟨t,?_,ev⟩
      simp only [okOfWp wp]
      rfl
    | shorthand x v src localName typed run =>
      refine ⟨⟨.var v,.var typed⟩,?_,by simp [evalM,run]⟩
      simp only [localName,(plainKind _).1,(plainKind _).2,Bool.false_eq_true,↓reduceIte,
        Bind.bind,Except.bind,variable_at typed]
      rfl

theorem packaged (h : Written ks s d k ρ cx Δ η a gs)
    {base : Option (Tm .empty Δ (shape σ ks))} (fill : Fallback ks gs a η base) :
    ∃ ts t, trFields (k+1) .empty Δ cx (fields σ ks) (types σ ks) gs base = .ok ts ∧
      tupOf (types σ ks) ts = .ok t ∧ evalM elabCfg .empty η t.e = .ok (tuple ks a) := by
  obtain ⟨ts,run,tys,evals⟩ := fields_run h fill
  refine ⟨ts,Tm.tup _ _ tys,run,?_,?_⟩
  · unfold tupOf
    rw [dite_eq_left tys]
    rfl
  · rw [Tm.tup_e]
    exact Lowering.eval_tup evals

end Pipeline.Surface.Tr.Fragment.Preservation.MixedLayout
