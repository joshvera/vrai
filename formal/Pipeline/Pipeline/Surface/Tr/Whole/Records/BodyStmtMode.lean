import Pipeline.Surface.Tr.Whole.Records.BodySlotStep

/-! F0019, #440. Project the checker mode out of slot preservation.
An address outside the current unit, with a monomorphic owner, is
inactive both here and in every declaration home. Thus the projection
requires no assumptions on source spans or on the caller's caches. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory.Slots

private theorem tables {k : Focus} (off : ∀ u, ¬ (k.home u).live) (s : St) :
    Tables k s := by
  have ty (u) (t : TypeExpr) : Good (k.home u) t :=
    .source fun live => (off u live).elim
  have expr (u) (e : Expr) : Good (k.home u) e :=
    .inr fun live => (off u live).elim
  have value (u) (e : Option Expr) : Good (k.home u) e := fun _ _ => expr _ _
  have fn (u) (f : FnItem) : Good (k.home u) f := by
    refine ⟨?_,ty _ _,fun _ => .inl fun live => (off u live).elim⟩
    rintro ⟨_,_,_⟩ _
    exact ty _ _
  have fields (u) (fs : List FieldDecl) : Good (k.home u) fs :=
    fun _ _ => ty _ _
  have struct (u) (a : StructItem) : Good (k.home u) a :=
    ⟨fields u _,fun _ _ => fn _ _⟩
  have impl (u) (a : ImplItem) : Good (k.home u) a :=
    ⟨fun _ _ => ty _ _,fun _ _ => fn _ _⟩
  have typeItem (u) (a : TypeItem) : Good (k.home u) a := by
    change Good (k.home u) a.def_
    cases a.def_ with
    | alias t => exact ty _ _
    | atoms => trivial
    | variant cs =>
      intro c _
      change Good (k.home u) c.payload
      cases c.payload with
      | positional ts => exact fun _ _ => ty _ _
      | named fs => exact fields _ _
      | none => trivial
  have entries (u) (es : List ModelEntry) : Good (k.home u) es := by
    intro a _
    cases a <;> first | exact expr _ _ | trivial
  have useItem (u) (a : UseItem) : Good (k.home u) a := by
    intro g _
    cases g <;> first | exact ty _ _ | exact expr _ _
  constructor
  · intro _ a _
    cases a <;> first | exact ty _ _ | trivial
  · exact fun _ _ _ => ⟨ty _ _,value _ _⟩
  · exact fun _ _ _ => struct _ _
  · exact fun _ _ _ => typeItem _ _
  · exact fun _ _ _ _ _ => impl _ _
  · exact fun _ _ => impl _ _
  · exact entries _ _
  · exact fun _ _ _ => entries _ _
  · intro _ a _
    cases a <;> first | exact Or.inl fun live => (off _ live).elim | trivial
  · intro u
    refine ⟨?_,fun _ _ => useItem _ _⟩
    intro a _
    cases a <;> first
      | exact useItem _ _
      | exact And.intro (ty _ _) (value _ _)
      | exact typeItem _ _
      | exact struct _ _
      | exact impl _ _
      | exact fn _ _
      | exact entries _ _
      | trivial

private theorem inactive (s : St) : ∃ k, State k s ∧ ¬ k.live := by
  let units := s.cur :: s.monoClash.toList.map (·.2.1)
  let u := units.sum + 1
  have fresh : u ∉ units := by
    have bound (xs : List Nat) (h : u ∈ xs) : u ≤ xs.sum := by
      induction xs with
      | nil => contradiction
      | cons x xs ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp h with rfl | h
        · exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
    intro h
    exact Nat.not_succ_le_self _ (bound units h)
  let a : Address := ⟨u,some "",⟨0,0⟩,s.monoTy.get? ("",u,0,0),none⟩
  let k : Focus := ⟨a,Mode.ofState s⟩
  refine ⟨k,⟨tables (fun _ live => by cases live.2) _,rfl,⟨rfl,?_⟩,Outside.free,
    fun _ eq => by cases eq⟩,
    fun live => fresh (List.mem_cons.mpr (.inl live.1.symm))⟩
  apply Bool.eq_false_iff.mpr
  intro hit
  have mem := Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hit)
  exact fresh (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mem,rfl⟩))

private theorem ownerOf {α : Type} [Support α] {f : Check.M α} {s t : St} {a}
    (h : ∀ {k : Focus}, ¬ k.live → BodyHistory.Slots.Safe k f)
    (run : f.run s = .ok (a,t)) : t.within = s.within := by
  obtain ⟨k,init,off⟩ := inactive s
  exact ((h off init run).1.within).trans init.within.symm

variable {s t : St} {d : Nat} {ann : Option TypeExpr} {e : Expr} {w : Option Check.Ty}

theorem annotationOwner (run : (ann.mapM (Check.tyAt d)).run s = .ok (w,t)) :
    t.within = s.within :=
  ownerOf (fun off => optMap (x := ann) (fun _ _ => .source fun live => (off live).elim)
    (fun a ha => (step d).tyAt a ha)) run

theorem actionCallOwner {call} (run : (Check.actionCallAt d e).run s = .ok (call,t)) :
    t.within = s.within :=
  ownerOf (fun off => (step d).actionCallAt e (.inr fun live => (off live).elim)) run

theorem stepStmtOwner {stmt} (run : (Check.stepStmtAt d stmt).run s = .ok ((),t)) :
    t.within = s.within :=
  ownerOf (fun off => (step d).stepStmtAt stmt
    (child.stmt (d := d) fun live => (off live).elim)) run

theorem exprBodyOwner {v} (run : (Check.exprBodyAt d e w).run s = .ok (v,t)) :
    t.within = s.within :=
  ownerOf (fun off => (step d).exprBodyAt e w (.inr fun live => (off live).elim)) run

theorem exprOwner {v} (run : (Check.exprAt d e w).run s = .ok (v,t)) :
    t.within = s.within :=
  ownerOf (fun off => (step d).exprAt e w (.inr fun live => (off live).elim)) run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
