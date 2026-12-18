import Pipeline.Surface.Tr.Whole.Records.BodyBoundRegistration

/-! F0019, #440. Recover the reusable syntax read by the mutual
checker from the declaring file, including implementation signatures
that do not participate in ordinary registration. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open NamedDispatch.HeaderName
open BodyExpr.Registry (Indexed)

variable {st s : St} {g : Graph} {m : String} {hist : History g m st}
  {err : BodyLimits.Problem} {p : Phases hist} {rs : BodyLimits.RequestRoots st}
  {u : Nat}

theorem functionsAway (model : ModelWrite p err) (selected : BodyLimits.roots st = .ok rs)
    {f : FnItem} (lt : u < st.units.size) (mem : f ∈ sourceFns st u) :
    Good ((ordinaryName err.unit err.span).home u) f := by
  apply Away.signature (slot := (u,none,none,f))
  intro eq used
  change u = err.unit at eq
  subst u
  exact model.overlap (.sourceHeader hist selected ⟨lt,mem,used⟩)

theorem implementation (model : ModelWrite p err) (selected : BodyLimits.roots st = .ok rs)
    (outside : OutsideDispatch hist err) {i : ImplItem} (src : Pass.HasImpl st.units u i) :
    Good ((ordinaryName err.unit err.span).home u) i := by
  obtain ⟨lt,mem⟩ := src
  exact ⟨fun _ h => outside.declaration (.implArg lt mem h),
    fun _ h => functionsAway model selected lt (List.mem_flatMap.mpr ⟨.impl i,mem,h⟩)⟩

theorem datatype (outside : OutsideDispatch hist err)
    {a : TypeItem} (lt : u < st.units.size) (mem : Item.type a ∈ st.units[u]!.file.items) :
    Good ((ordinaryName err.unit err.span).home u) a := by
  let k := (ordinaryName err.unit err.span).home u
  change Good k a.def_
  cases decl : a.def_ with
  | alias te => exact outside.declaration (.alias lt mem decl)
  | atoms => trivial
  | variant cs =>
    intro ctor row
    change Good k ctor.payload
    cases args : ctor.payload with
    | none => trivial
    | positional ts => exact fun _ h =>
        outside.declaration (.payload lt mem decl row (.inl ⟨ts,args,h⟩))
    | named fs => exact fun f h =>
        outside.declaration (.payload lt mem decl row (.inr ⟨fs,args,f,h,rfl⟩))

theorem inputs (model : ModelWrite p err) (selected : BodyLimits.roots st = .ok rs)
    (outside : OutsideDispatch hist err) (scope : TypeScope st s)
    (eq : st.consts = s.consts) (linked : s.units = st.units) (idx : Pass.Located s) :
    Inputs (ordinaryName err.unit err.span) s := by
  unfold Pass.Located at idx
  rw [linked] at idx
  obtain ⟨types,structs⟩ := genericRows p
  constructor
  · intro name row hit
    rw [← scope.names] at hit
    cases row <;> first | trivial | exact outside.declaration (aliasTarget p hit).source
  · intro name row hit
    rw [← eq] at hit
    obtain ⟨lt,mem,_⟩ := ConstantRows.declarationItem p hit
    exact outside.declaration (.constant lt mem)
  · rintro name ⟨r,u⟩ hit
    rw [← scope.structs] at hit
    obtain ⟨lt,mem,_⟩ := structs name r u hit
    exact ⟨fun _ h => outside.declaration (.field lt mem h),
      fun _ h => functionsAway model selected lt (List.mem_flatMap.mpr ⟨.struct r,mem,h⟩)⟩
  · rintro name ⟨r,u⟩ hit
    rw [← scope.types] at hit
    obtain ⟨lt,mem,_⟩ := types name r u hit
    exact datatype outside lt mem
  · rintro name rows hit ⟨v,i⟩ mem
    exact implementation model selected outside (idx.1 name rows hit v i mem)
  · rintro ⟨v,i⟩ mem
    exact implementation model selected outside (idx.2.1 v i mem)

private theorem queueStructs {t : St} {vs d}
    (run : (queue d).run s = .ok (vs,t))
    (done : ∀ v ∈ vs, Pass.Effect true v.before v.after) :
    t.genericStructs = s.genericStructs ∧
      ∀ v ∈ vs, v.before.genericStructs = s.genericStructs := by
  let P := fun (z : St) (xs : List Visit) => z.genericStructs = s.genericStructs ∧
    ∀ v ∈ xs, v.before.genericStructs = s.genericStructs
  suffices P t ([] ++ vs) by simpa [P] using this
  refine (drain (P := P) (Q := fun v => Pass.Effect true v.before v.after)
    ?_ run ⟨rfl,by simp⟩ done).2
  intro b prev mb ms a _ pre write
  refine ⟨(write.names rfl).2.trans pre.1,?_⟩
  intro v mem
  rcases List.mem_append.mp mem with old | fresh
  · exact pre.2 _ old
  cases List.mem_singleton.mp fresh
  exact pre.1

/-- Both drains preserve generic struct declarations. This map is
separate from the generic type map in the visit interval. -/
theorem visitScope (p : Phases hist) {v : Visit} (mem : v ∈ hist.visits) :
    TypeScope st v.before ∧ st.consts = v.before.consts := by
  have before := ((Pass.Safe.job v.job).progress (b := true) (hist.completed v mem)).during.trans
    ((Pass.intervals p).cut v mem).2
  refine ⟨⟨before.names,before.generic,?_⟩,before.constants⟩
  have all := Pass.completed hist
  rw [p.visits] at mem all
  obtain ⟨pre,late⟩ := List.forall_mem_append.mp all
  have eq := (Pass.logs p).1.env.generic
  rcases List.mem_append.mp mem with first | second
  · rcases List.mem_append.mp first with direct | early
    · exact eq.trans (((Pass.direct p.calls).steps v direct).2.toEffect.env.generic.trans
        (pre v (List.mem_append_left _ direct)).env.generic)
    exact eq.trans ((queueStructs p.first (List.forall_mem_append.mp pre).2).2 v early).symm
  exact (Pass.logs p).2.1.env.generic.trans ((queueStructs p.second late).2 v second).symm

theorem indexedLocated (idx : Indexed st s) (linked : s.units = st.units) : Pass.Located s := by
  unfold Pass.Located
  rw [linked]
  exact ⟨fun k xs h u i m => (idx.1 k xs h u i m).1,
    fun u i h => (idx.2.1 u i h).1,by
      intro mb listed
      obtain ⟨i,⟨⟨lt,mem⟩,_⟩,item⟩ := idx.2.2.1 mb listed
      exact ⟨lt,i,mem,item⟩⟩

theorem visit {v : Visit} {key value} (model : ModelWrite p err)
    (selected : BodyLimits.roots st = .ok rs) (outside : OutsideDispatch hist err)
    (mem : v ∈ hist.visits) (hit : Inserted key value v.before v.after) :
    OutsideName err value.2.1 value.1 := by
  obtain ⟨scope,eq⟩ := visitScope p mem
  have linked := (Pass.intervals p).total.units.trans ((Pass.intervals p).cut v mem).1.units.symm
  have idx := BodyExpr.Registry.visitIndex p mem
  refine (inputs model selected outside scope eq linked.symm ?_).job mem outside hit
  exact indexedLocated idx linked.symm

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
