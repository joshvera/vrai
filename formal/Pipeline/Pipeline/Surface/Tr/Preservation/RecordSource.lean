import Pipeline.Surface.Tr.Preservation.RecordLayout

/-! Experimental #249. Evaluate explicit fields and local shorthands in
source order. A spread reads omitted fields from the original receiver.
This extends the source observation locally, without changing Fragment.Valid. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.IntLayout
open _root_.Surface TypedTLA Std.Do

variable {ks : Keys} {cx : Cx} {id d k : Nat} {Δ : TyEnv} {η : ValEnv}
  {s : Schema} {ρ : Locals} {a old : Assignment}

abbrev Entries := List (Ident × Option SExpr)
def names (gs : Entries) := gs.map (·.1.text)
def schema (ks : Keys) : Env := ks.map fun x => (x, .int)

def entry (s : Schema) (d : Nat) (ρ : Locals) (p : Ident × Option SExpr) :
    Option (String × Scalar) := do
  let (x,e) := p
  let t ← s.fields.lookup x.text
  let .scalar v ← (match e with
    | some e => value s true d ρ (some t) e
    | none => lookup s ρ ⟨[x],x.span⟩ (some t)) | none
  return (x.text,v)

def collect (s : Schema) (r : Record) : Option Value := do
  return .state (← s.fields.mapM fun (x,_) => do return (x, ← r.lookup x))

/-- Only extend the unhandled struct-with-self case. Explicit expressions
and the base are evaluated independently in the original environment. -/
def source (s : Schema) (d : Nat) (ρ : Locals) (e : SExpr) : Option Value :=
  match e with
  | .mk (.struct _ [] gs (some (.mk .selfValue sp))) _ => do
    let r ← gs.mapM (entry s d ρ)
    let .state base ← value s true d ρ (some .state) (.mk .selfValue sp) | none
    collect s (r ++ base)
  | _ => value s true (d+1) ρ (some .state) e

/-- Explicit fields compose with any child proving the integer translation
specification and the two evaluations. Shorthand requires a real local. -/
inductive Supplied (s : Schema) (d k : Nat) (ρ : Locals) (cx : Cx) (Δ : TyEnv)
    (η : ValEnv) (a : Assignment) : Ident × Option SExpr → Prop
  | expression (x : Ident) (e : SExpr) (t : Tm .empty Δ .int)
      (src : value s true d ρ (some .int) e = some (.scalar (.int (a x.text))))
      (wp : ∀ Q : PostCond (Tm .empty Δ .int) (.except String .pure),
        Triple (trDest k .empty Δ cx .int .int e) (Q.1 t) Q)
      (run : evalM elabCfg .empty η t.e = .ok (.int (a x.text))) : Supplied s d k ρ cx Δ η a (x,some e)
  | shorthand (x : Ident) (v : Var)
      (src : ρ.lookup x.text = some (.scalar (.int (a x.text))))
      (localName : cx.locals.lookup x.text = some v)
      (typed : Δ v = some .int)
      (run : η v = some (.int (a x.text))) : Supplied s d k ρ cx Δ η a (x,none)

structure Written (ks : Keys) (s : Schema) (d k : Nat) (ρ : Locals) (cx : Cx)
    (Δ : TyEnv) (η : ValEnv) (a : Assignment) (gs : Entries) : Prop where
  types : s.fields = schema ks
  distinct : (names gs).Nodup
  declared : ∀ x ∈ names gs, x ∈ ks
  ready : ∀ p ∈ gs, Supplied s d k ρ cx Δ η a p

variable {gs : Entries}

private theorem field_type (x : String) (hit : x ∈ ks) :
    (schema ks).lookup x = some .int := by
  induction ks with
  | nil => contradiction
  | cons y ys ih =>
    change List.lookup x ((y,SortTy.int) :: schema ys) = _
    by_cases h : x = y
    · simp [h]
    · simp [List.lookup_cons,show (x == y) = false by simp [h],ih ((List.mem_cons.mp hit).resolve_left h)]

private theorem evaluate (h : Written ks s d k ρ cx Δ η a gs) :
    gs.mapM (entry s d ρ) = some (rowOf (names gs) a) := by
  induction gs with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih ⟨h.types,(List.nodup_cons.mp h.distinct).2,
      fun x hx => h.declared x (.tail _ hx), fun q hq => h.ready q (.tail _ hq)⟩
    have ty := field_type p.1.text (h.declared _ (.head _))
    have head : entry s d ρ p = some (p.1.text, .int (a p.1.text)) := by
      cases h.ready p (.head _) with
      | expression x e t src => simp [entry,h.types,ty,src]
      | shorthand x v src => simp [entry,h.types,ty,lookup,src]
    rw [List.mapM_cons,head,tail]
    rfl

private theorem collect_eq {r : Record} (ty : s.fields = schema ks)
    (hit : ∀ x ∈ ks, r.lookup x = some (.int (a x))) :
    collect s r = some (.state (rowOf ks a)) := by
  unfold collect
  rw [ty]
  suffices fields : (schema ks).mapM (fun (x,_) => do return (x, ← r.lookup x)) =
      some (rowOf ks a) by rw [fields]; rfl
  clear ty
  induction ks with
  | nil => rfl
  | cons x xs ih =>
    change ((x,SortTy.int) :: schema xs).mapM _ = _
    rw [List.mapM_cons,ih (fun y hy => hit y (.tail _ hy))]
    simp [hit x (.head _),rowOf]

theorem construct_source (h : Written ks s d k ρ cx Δ η a gs)
    (full : ∀ x ∈ ks, x ∈ names gs) (p : _root_.Surface.Path) (sp : Span) :
    value s true (d+1) ρ (some .state) (.mk (.struct p [] gs none) sp) =
      some (.state (rowOf ks a)) := by
  change (gs.mapM (entry s d ρ) >>= collect s) = _
  rw [evaluate h]
  exact collect_eq h.types (fun x hx => row_lookup (full x hx) a)

theorem update_source (h : Written ks s (d+1) k ρ cx Δ η a gs)
    (base : ρ.lookup "self" = some (.state (rowOf ks old)))
    (kept : ∀ x ∈ ks, x ∉ names gs → a x = old x)
    (p : _root_.Surface.Path) (sp b : Span) :
    source s (d+1) ρ (.mk (.struct p [] gs (some (.mk .selfValue b))) sp) =
      some (.state (rowOf ks a)) := by
  rw [source,evaluate h,value]
  simp only [base,Option.bind_eq_bind,Option.bind_some]
  apply collect_eq h.types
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

end Pipeline.Surface.Tr.Fragment.Preservation.IntLayout
