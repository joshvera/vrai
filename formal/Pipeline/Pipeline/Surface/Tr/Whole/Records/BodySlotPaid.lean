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

theorem Paid.fn {f : FnItem} (h : Paid k (functionSites f) (point k.key.span f)) :
    Good k f := by
  rw [← Nat.zero_add (point _ _)] at h
  obtain ⟨ps,b⟩ := Paid.split (a := BodyLimits.Occurrence.signature f.params f.ret)
    (b := bodySites f) h costSignature costBody
  have sig := ps.free costSignature
  unfold BodyLimits.Occurrence.signature at sig
  rw [loop (g := fun p => match p with | .mk _ t _ => typeSites t)
    (by intro p; cases p; rfl)] at sig
  have r := sig.split (growsList (by intro p; cases p; exact growsVisit)) growsVisit
  refine ⟨?_,r.2.ty,?_⟩
  · rintro ⟨name,t,s⟩ mem
    exact child.ty (r.1.each (by intro p; cases p; exact growsVisit) _ mem)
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

theorem child.entries {es : List ModelEntry} (h : child k (es.forM entrySites)) :
    Good k es := by
  have g : ∀ a, Grows k.key.span (entrySites a) := by
    intro a; cases a <;> simp only [entrySites,exprSites,typeSites] <;> site_growth
  intro e mem
  have r := h.each g e mem
  cases e <;> first | trivial | exact child.expr r

private theorem goodFields {es : List FieldDecl}
    (h : child k (es.forM fun f => typeSites f.ty)) : Good k es :=
  fun _ mem => child.ty (h.each (fun _ => growsVisit) _ mem)

private theorem goodDecl {t : TypeItem} (h : child k (itemSites (.type t))) :
    Good k t := by
  rw [itemSites] at h
  change Good k t.def_
  cases a : t.def_ <;> rw [a] at h <;> try dsimp only at h
  · trivial
  case alias => exact child.ty h
  · intro c mem
    have r := h.each (by intro c; split <;> first | exact growsPure | exact growsList (fun _ => growsVisit)) c mem
    change Good k c.payload
    cases z : c.payload <;> rw [z] at r <;> try dsimp only at r
    · trivial
    · exact fun _ mem => child.ty (r.each (fun _ => growsVisit) _ mem)
    · exact goodFields r

theorem Paid.item {x} (h : Paid k (itemSites x) (weight k.key.span (functions x))) :
    Good k x := by
  cases x <;> first | trivial | skip
  case use u =>
    have r := h.free growsItem
    rw [itemSites] at r
    intro g mem
    have w := r.each (by intro v; cases v <;> exact growsVisit) _ mem
    cases g
    · exact child.ty w
    · exact child.expr w
  case const c =>
    have r := h.free growsItem
    rw [itemSites] at r
    have p := r.split growsVisit (growsOpt fun _ => growsVisit)
    exact ⟨p.1.ty,fun _ mem => child.expr (p.2.opt _ mem)⟩
  case type t => exact goodDecl (h.free growsItem)
  case spec => exact child.entries (h.free growsItem)
  case model => exact child.entries (h.free growsItem)
  case fn =>
    rw [functions,weight_cons,weight_nil,Nat.add_zero] at h
    exact Paid.fn h
  case struct s =>
    rw [itemSites,functions,← Nat.zero_add (weight _ _)] at h
    rw [loop (g := fun f => typeSites f.ty) (by intro; rfl)] at h
    have r := h.split (growsList fun _ => growsVisit) costFns
    exact ⟨goodFields (r.1.free (growsList fun _ => growsVisit)),r.2.many⟩
  case impl i =>
    rw [itemSites,functions,← Nat.zero_add (weight _ _),← Nat.zero_add (0 + _)] at h
    have pair := (h.split (growsList fun _ => growsVisit)
      (Cost.seq (growsList fun _ => growsVisit) costFns)).2
    have r := pair.split (growsList fun _ => growsVisit) costFns
    have args := r.1.free (growsList fun _ => growsVisit)
    exact ⟨fun _ mem => child.ty (args.each (fun _ => growsVisit) _ mem),r.2.many⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
