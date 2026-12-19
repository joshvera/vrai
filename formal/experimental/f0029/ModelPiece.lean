import ModelSource

namespace F0029.Machine
open TypedTLA

abbrev Context := String → Option Shape

def Context.extend (Γ : Context) (x : String) (t : Shape) : Context :=
  fun y => if y = x then some t else Γ y

def Context.receiver (t : Shape) := Context.extend (fun _ => none) "self" t

def Context.core (Γ : Context) : TyEnv := fun x => (Γ x).map Shape.core
def Context.raw (Γ : Context) : Raw.Env := fun x => (Γ x).bind Shape.scalar?

def Site.scope (Γ : Context) : Site → Raw.Env
  | .inline _ | .emptyInts _ => Γ.raw
  | .argument a => a.env
  | .instanceBody d => d.context.env

def Site.result : Site → Raw.Ty → Shape
  | .inline _, t | .emptyInts _, t => ofRaw t
  | .argument a, _ => ofScalar a.dst
  | .instanceBody d, _ => ofScalar d.context.dst

-- Check only the selected formals. The caller can have additional
-- bindings, but they are never available to the expression producer.
def supplied (Γ : Context) (ps : List Surface.Param) := ps.all fun
  | .mk x ty _ => Γ x.text == (Raw.Provider.scalar ty).map ofScalar

def Site.ready (Γ : Context) : Site → Bool
  | .inline _ | .emptyInts _ => true
  | .argument a => supplied Γ a.params
  | .instanceBody d => supplied Γ d.context.body.params

theorem formal_lookup (ps : Raw.Provider.Formals params env) (h : supplied Γ params = true)
    (hit : env x = some k) : Γ x = some (ofScalar k) := by
  induction ps with
  | nil => contradiction
  | cons _ _ _ ih =>
    simp only [supplied, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [put] at hit
    split at hit
    · subst x
      cases Option.some.inj hit
      simp_all [supplied]
    · exact ih h.2 hit

theorem core_scalar (k : Raw.Scalar) : (ofScalar k).core = layout k.kind := by
  cases k <;> rfl

theorem Site.includes (s : Site) (h : s.ready Γ = true) (x : String) (k : Kind)
    (hit : Raw.locals (s.scope Γ) x = some k) : Γ.core x = some (layout k) := by
  obtain ⟨a,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  cases s with
  | inline | emptyInts =>
    obtain ⟨t,ht,eq⟩ := Option.bind_eq_some_iff.mp found
    rw [Context.core,ht]
    cases t <;> try contradiction
    all_goals cases Option.some.inj eq; rfl
  | argument a =>
    rw [Context.core, formal_lookup a.formals h found, Option.map_some, core_scalar]
  | instanceBody d =>
    rw [Context.core, formal_lookup d.origin.parameters h found, Option.map_some, core_scalar]

-- Non-scalar references are the one lexical case outside M1.
def other (Γ : Context) : Site → Option (String × Shape)
  | .inline (.mk (.path ⟨[x],_⟩) _) => do
    let t ← Γ x.text
    guard t.scalar?.isNone
    return (x.text,t)
  | _ => none

/-- The evidence stores the actual checked children, including joins,
scope and conversions. No checker-success premise. -/
inductive Piece (Γ : Context) (s : Site) : Shape → Type where
  | ref (x : String) : other Γ s = some (x,t) → Piece Γ s t
  | raw : other Γ s = none → s.ready Γ = true →
      (c : Raw.Checked (s.scope Γ) s.hint s.raw t) →
      Piece Γ s (s.result t)

def elaboratePiece (Γ : Context) (s : Site) : Option (Σ t, Piece Γ s t) :=
  match hit : other Γ s with
  | some (x,t) => some ⟨t,.ref x hit⟩
  | none =>
    if valid : s.ready Γ = true then
      match Raw.produce (Raw.depth s.raw) (s.scope Γ) s.hint s.raw with
      | some ⟨_,v⟩ => some ⟨_,.raw hit valid v⟩
      | none => none
    else none

theorem Piece.complete (p : Piece Γ s t) : elaboratePiece Γ s = some ⟨t,p⟩ := by
  cases p with
  | ref _ hit =>
    unfold elaboratePiece
    split <;> rename_i eq
    · cases Option.some.inj (eq.symm.trans hit); rfl
    · cases eq.symm.trans hit
  | raw hit valid c =>
    unfold elaboratePiece
    split
    · rename_i eq; cases eq.symm.trans hit
    · rw [dite_eq_left valid, c.reproduce _ (Nat.le_refl _)]

theorem piece_iff (s : Site) :
    (∃ p : Piece Γ s t, elaboratePiece Γ s = some ⟨t,p⟩) ↔
    (∃ x, other Γ s = some (x,t)) ∨
    (other Γ s = none ∧ s.ready Γ = true ∧
      ∃ u i, s.result u = t ∧ Raw.Reads (s.scope Γ) s.hint s.raw u i) := by
  constructor
  · rintro ⟨p,_⟩
    cases p with
    | ref x hit => exact .inl ⟨x,hit⟩
    | raw hn hv c => exact .inr ⟨hn,hv,_,_,rfl,c.origin⟩
  · rintro (⟨x,h⟩ | ⟨hn,hv,u,i,rfl,src⟩)
    · exact ⟨.ref x h,Piece.complete _⟩
    · obtain ⟨c,_⟩ := src.witness
      exact ⟨.raw hn hv c,Piece.complete _⟩

def Piece.emit : Piece Γ s t → Expr
  | .ref x _ => .var x
  | .raw _ _ c => Raw.lower c

/-- The model receives exactly the expression the standalone M2 consumer
would emit at this file, declaration, member and type argument. -/
theorem Piece.provided (p : Piece Γ (.instanceBody d) t) :
    ∃ u, Raw.Provider.provide (Raw.Provider.specialize d.graph) d.key = some (u, p.emit) := by
  cases p with
  | ref _ h => contradiction
  | @raw u _ _ c =>
    have h := c.reproduce _ (Nat.le_refl _)
    refine ⟨u, ?_⟩
    simp only [Site.raw, Site.hint, Site.scope] at h
    simp [Raw.Provider.provide, Raw.Provider.prepare_iff.mpr d.origin, Raw.compile, h, emit]
    rfl

theorem other_origin (h : other Γ s = some (x,t)) :
    Γ x = some t ∧ ∃ i p q, s = .inline (Raw.path i p q) ∧ i.text = x := by
  unfold other at h
  split at h <;> try contradiction
  obtain ⟨_,found,res⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,res⟩ := Option.bind_eq_some_iff.mp res
  cases Option.some.inj res
  exact ⟨found,_,_,_,rfl,rfl⟩

theorem Site.core_result (s : Site) (v : Raw.Checked env s.hint s.raw t) :
    (s.result t).core = Slice.coreType t.shape := by
  cases s with
  | inline | emptyInts => cases t with
    | scalar k => exact core_scalar k
    | seqInt => rfl
  | argument a =>
    rw [Raw.Provider.declared_shape v.origin (show (Site.argument a).hint =
      some (.scalar a.dst) from rfl)]
    exact core_scalar _
  | instanceBody d =>
    rw [Raw.Provider.declared_shape v.origin (show (Site.instanceBody d).hint =
      some (.scalar d.context.dst) from rfl)]
    exact core_scalar _

theorem Piece.typed (p : Piece Γ s t) : HasTypeM Φ Γ.core p.emit t.core := by
  cases p with
  | ref _ h => exact .var (by simp [Context.core, (other_origin h).1])
  | raw _ valid c =>
    rw [s.core_result c]
    exact c.plan.typedM c.scoped (s.includes valid)

theorem Piece.preserves (p : Piece Γ s t) :
    evalM machineCfg δ ρ p.emit = s.eval ρ := by
  cases p with
  | ref _ h =>
    obtain ⟨_,x,_,_,rfl,rfl⟩ := other_origin h
    cases hh : ρ x.text <;> simp [emit,evalM,Site.eval,Raw.observeRaw,Raw.path,hh]
  | raw _ _ c =>
    rw [emit, c.in_model]
    cases s with
    | argument | instanceBody | emptyInts => rfl
    | inline => exact c.unhinted rfl _ _ _

#print axioms piece_iff
#print axioms Piece.provided
#print axioms Piece.typed
#print axioms Piece.preserves
end F0029.Machine
