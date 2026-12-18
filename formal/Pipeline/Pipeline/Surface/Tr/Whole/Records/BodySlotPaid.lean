import Pipeline.Surface.Tr.Whole.Records.BodySlotRoom

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

variable {k : Focus} {a b : Collect} {i j : Nat} {α : Type}

def Paid (k : Focus) (a : Collect) (n : Nat) := k.live → Room k.key.span a n

theorem Paid.split (h : Paid k (a >>= fun _ => b) (i+j)) (p : Cost k.key.span a i)
    (q : Cost k.key.span b j) : Paid k a i ∧ Paid k b j := by
  constructor <;> intro live
  · simpa using ((h live).split p q).1
  · simpa using ((h live).split p q).2

theorem Paid.free (h : Paid k a 0) (p : Grows k.key.span a) : child k a :=
  fun on => (h on).none p

theorem Paid.each {l : List α} {f : α → Collect} {g : α → List FnItem}
    (p : ∀ x, Cost k.key.span (f x) (weight k.key.span (g x)))
    (h : Paid k (l.forM f) (weight k.key.span (l.flatMap g))) :
    ∀ x ∈ l, Paid k (f x) (weight k.key.span (g x)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,weight_append] at h
    have r := Paid.split (a := f x) (b := xs.forM f) h (p x) (Cost.list p)
    exact List.forall_mem_cons.mpr ⟨r.1,ih r.2⟩

theorem child.signature {ρ : Bool} {k : FocusAt ρ} {f : FnItem}
    (sig : child k (BodyLimits.Occurrence.signature f.params f.ret)) :
    Good k f.params ∧ Good k f.ret := by
  unfold BodyLimits.Occurrence.signature at sig
  rw [loop (g := fun p => match p with | .mk _ t _ => typeSites t)
    (by intro p; cases p; rfl)] at sig
  have r := sig.split (ByRole.growsList (by intro p; cases p; exact ByRole.growsVisit)) ByRole.growsVisit
  refine ⟨?_,r.2.ty⟩
  · rintro ⟨name,t,s⟩ mem
    exact child.ty (r.1.each (by intro p; cases p; exact ByRole.growsVisit) _ mem)

theorem Paid.fn {f : FnItem} (h : Paid k (functionSites f) (point k.key.span f)) :
    Good k f := by
  rw [← Nat.zero_add (point _ _)] at h
  obtain ⟨ps,b⟩ := Paid.split (a := BodyLimits.Occurrence.signature f.params f.ret)
    (b := bodySites f) h costSignature costBody
  have sig := ps.free costSignature
  have inputs := sig.signature (f := f)
  refine ⟨inputs.1,inputs.2,?_⟩
  · intro formula
    rw [point,ite_eq_right (fun h => formula h.1)] at b
    exact (b.free growsVisit).block

theorem Paid.many {fs : List FnItem}
    (h : Paid k (fs.forM functionSites) (weight k.key.span fs)) :
    Good k fs := by
  induction fs with
  | nil => exact Good.nil
  | cons f fs ih =>
    rw [weight_cons] at h
    have r := Paid.split (a := functionSites f) (b := fs.forM functionSites) h costFn costFns
    exact Good.cons r.1.fn (ih r.2)

section
variable {ρ : Bool} {k : FocusAt ρ}

theorem child.entries {es : List ModelEntry} (h : child k (es.forM entrySites)) :
    Good k es := by
  have g : ∀ a, ByRole.Grows k.key.span (entrySites a) (role ρ) := by
    intro a; cases a <;> simp only [entrySites,exprSites,typeSites] <;> site_growth
  intro e mem
  have r := h.each g e mem
  cases e <;> first | trivial | exact child.expr r

theorem child.goodFields {es : List FieldDecl}
    (h : child k (es.forM fun f => typeSites f.ty)) : Good k es :=
  fun _ mem => child.ty (h.each (fun _ => ByRole.growsVisit) _ mem)

private theorem goodDecl {t : TypeItem} (h : child k (itemSites (.type t))) :
    Good k t := by
  rw [itemSites] at h
  change Good k t.def_
  cases a : t.def_ <;> rw [a] at h <;> try dsimp only at h
  · trivial
  case alias => exact child.ty h
  · intro c mem
    have r := h.each (by intro c; split <;> first | exact ByRole.growsPure | exact ByRole.growsList (fun _ => ByRole.growsVisit)) c mem
    change Good k c.payload
    cases z : c.payload <;> rw [z] at r <;> try dsimp only at r
    · trivial
    · exact fun _ mem => child.ty (r.each (fun _ => ByRole.growsVisit) _ mem)
    · exact child.goodFields r

theorem child.noFunctions {x} (r : child k (itemSites x)) (none : functions x = []) :
    Good k x := by
  cases x <;> first | trivial | skip
  case use u =>
    rw [itemSites] at r
    intro g mem
    have w := r.each (by intro v; cases v <;> exact ByRole.growsVisit) _ mem
    cases g
    · exact child.ty w
    · trivial
  case const c =>
    rw [itemSites] at r
    have p := r.split ByRole.growsVisit (ByRole.growsOpt fun _ => ByRole.growsVisit)
    exact p.1.ty
  case type t => exact goodDecl (r)
  case spec => exact child.entries (r)
  case model => exact child.entries (r)
  case struct s =>
    rw [itemSites,loop (g := fun f => typeSites f.ty) (by intro; rfl)] at r
    have fields := (r.split (ByRole.growsList fun _ => ByRole.growsVisit)
      (ByRole.growsList fun _ => ByRole.growsFunction)).1
    exact ⟨fields.goodFields,by change Good k s.derived; rw [show s.derived = [] from none]; exact Good.nil⟩
  case impl i =>
    rw [itemSites] at r
    have args := (r.split (by site_growth) (by site_growth)).2.split (by site_growth) (by site_growth)
    exact ⟨fun _ mem => child.ty (args.1.each (fun _ => ByRole.growsVisit) _ mem),
      by change Good k i.items; rw [show i.items = [] from none]; exact Good.nil⟩

end

theorem Paid.item {x} (h : Paid k (itemSites x) (weight k.key.span (functions x))) :
    Good k x := by
  cases x <;> first | exact (h.free growsItem).noFunctions rfl | skip
  case fn =>
    rw [functions,weight_cons,weight_nil,Nat.add_zero] at h
    exact Paid.fn h
  case struct s =>
    rw [itemSites,functions,← Nat.zero_add (weight _ _)] at h
    rw [loop (g := fun f => typeSites f.ty) (by intro; rfl)] at h
    have r := h.split (growsList fun _ => growsVisit) costFns
    exact ⟨child.goodFields (r.1.free (growsList fun _ => growsVisit)),r.2.many⟩
  case impl i =>
    rw [itemSites,functions,← Nat.zero_add (weight _ _),← Nat.zero_add (0 + _)] at h
    have pair := (h.split (growsList fun _ => growsVisit)
      (Cost.seq (growsList fun _ => growsVisit) costFns)).2
    have r := pair.split (growsList fun _ => growsVisit) costFns
    have args := r.1.free (growsList fun _ => growsVisit)
    exact ⟨fun _ mem => child.ty (args.each (fun _ => growsVisit) _ mem),r.2.many⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
