import Pipeline.Surface.Tr.FragmentTagLetCheck

/-! # Experimental F0019 / #248, translate variant locals at their recorded type -/

namespace Pipeline.Surface.Tr.Fragment.TagLet
open _root_.Surface _root_.Surface.Check Variant TypedTLA

variable {h : Header} {last : St} {c : Copy} {r : LocalRef} {eid : Nat}
  {owner x : String} {ds : List _root_.Surface.CtorDecl} {cx : Cx} {Γ : TyEnv}

theorem ReadsLocal.excludes (hit : ReadsLocal h last eid r) (owner : String) (i : Nat) :
    ¬ Recorded h last owner i r.name := by
  rintro ⟨path,sp,outer,j,eq,ctor,_⟩
  cases eq
  have key := Inventory.context_key true h last
  have bad := (hit _ key).1.symm.trans (ctor.res _ key)
  cases bad

/-- Lookup in the extended environment is independent of the payload type.
It uses the saved local resolution even for a constructor spelling. -/
theorem ReadsLocal.lookup (hit : ReadsLocal h last eid r) (same : r.use.text = x)
    (state : cx.st = last) (unit : cx.unit = 0) (key : cx.key = headerKey h)
    (plain : NamedLt.Plain last) (Γ : TyEnv) (τ : TypedTLA.Ty) (d : Nat) :
    tr (d+2) .empty (Γ.extend (cx.name x) τ) (cx.bind x) r.name =
      .ok ⟨τ,⟨.var (cx.name x),.var (by simp [TyEnv.extend])⟩⟩ := by
  let b := cx.bind x
  have no : NamedLt.Plain b.st := by change NamedLt.Plain cx.st; rw [state]; exact plain
  have res : b.res r.path = .ok (.local_ x) := by
    have atRes : b.resAtRec b.unit r.path = some (.local_ x) := by
      change cx.resAtRec cx.unit r.path = _
      rw [unit,← same]
      have a := (hit cx key).1
      rw [← state] at a
      exact a
    rw [Cx.res,atRes]
    rfl
  have v : Tm.var (Φ := .empty) (Γ := Γ.extend (cx.name x) τ) (cx.name x) =
      .ok ⟨τ,⟨.var (cx.name x),.var (by simp [TyEnv.extend])⟩⟩ := by
    have found : Γ.extend (cx.name x) τ (cx.name x) = some τ := by simp [TyEnv.extend]
    unfold Tm.var
    split <;> rename_i he <;> rw [found] at he
    · cases he; rfl
    · contradiction
  change tr (d+2) .empty _ b r.name = _
  rw [LocalRef.name,tr,no.want]
  simp only [trPath,Bind.bind,Except.bind,res]
  simp only [b,Cx.bind,Cx.bindVar,List.lookup,beq_self_eq_true]
  exact v

theorem ReadsLocal.no_bv (hit : ReadsLocal h last eid r)
    (state : cx.st = last) (unit : cx.unit = 0) (key : cx.key = headerKey h)
    (plain : NamedLt.Plain last) (slot : last.types[eid]? = some ⟨owner,.variant (tagLayout ds)⟩)
    (x : String) : bvAt (cx.bind x) r.name.sp = none := by
  change bvAt cx r.ref = none
  rw [← state] at slot plain
  apply variant_not_bv slot plain.clear
  rw [unit]
  have a := (hit cx key).2
  rw [← state] at a
  exact a

theorem render (u : Shape h c) (l : ReadsLocal h last eid c.left) (r : ReadsLocal h last eid c.right)
    (state : cx.st = last) (unit : cx.unit = 0) (key : cx.key = headerKey h)
    (plain : NamedLt.Plain last) (slot : last.types[eid]? = some ⟨owner,.variant (tagLayout ds)⟩)
    (d : Nat) {i : Tm .empty Γ (Front.sumTy (payloads ds))}
    (init : tr (d+5) .empty Γ cx c.binding.value = .ok ⟨_,i⟩) :
    let x := cx.name c.binding.binder.text
    let tm : Tm .empty (Γ.extend x (Front.sumTy (payloads ds))) (Front.sumTy (payloads ds)) :=
      ⟨.var x,.var (by simp [TyEnv.extend])⟩
    trBlock (d+7) .empty Γ cx [c.binding.stmt] c.test = .ok ⟨.bool,.letIn x i (.eq tm tm)⟩ := by
  let x := c.binding.binder.text
  have left := l.lookup u.left state unit key plain Γ (Front.sumTy (payloads ds)) (d+1)
  have right := r.lookup u.right state unit key plain Γ (Front.sumTy (payloads ds)) d
  have a := l.no_bv state unit key plain slot c.binding.binder.text
  have b := r.no_bv state unit key plain slot c.binding.binder.text
  have no : NamedLt.Plain (cx.bind x).st := by change NamedLt.Plain cx.st; rw [state]; exact plain
  dsimp only
  rw [trBlock.eq_def]
  simp only [Sequential.Binding.stmt,trLetValue,init,Bind.bind,Except.bind,trBlock.eq_def]
  rw [Copy.test,tr,no.want,trBinary]
  simp only [a,b,left,Bind.bind,Except.bind,at_sum right]
  rfl

end Pipeline.Surface.Tr.Fragment.TagLet
