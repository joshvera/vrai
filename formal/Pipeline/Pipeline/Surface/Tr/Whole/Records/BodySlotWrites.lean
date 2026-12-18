import Pipeline.Surface.Tr.Whole.Records.BodySlotPieces

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St M)
variable {ρ : SlotRole}
variable {k : FocusFor ρ} {s t : St} {sp : Span}

theorem State.cur (h : State k s) : s.cur = k.mode.cur := congrArg Mode.cur h.mode
theorem State.instance_ (h : State k s) : s.inMono = k.mode.instance_ :=
  congrArg Mode.instance_ h.mode
theorem State.synthetic (h : State k s) : s.synthetic = k.mode.synthetic :=
  congrArg Mode.synthetic h.mode
theorem State.within (h : State k s) : s.within = k.mode.within := congrArg Mode.within h.mode

theorem State.keep (h : State k s)
    (names : t.names = s.names) (consts : t.consts = s.consts)
    (structs : t.genericStructs = s.genericStructs) (types : t.genericTypes = s.genericTypes)
    (impls : t.genericImpls = s.genericImpls) (builtin : t.builtinImpls = s.builtinImpls)
    (model : t.model = s.model) (specs : t.specs = s.specs)
    (calls : Good k t.callables) (mode : Mode.ofState t = Mode.ofState s)
    (value : Protected ρ k.key t) (units : t.units = s.units)
    (res : reservedTables t = reservedTables s) : State k t :=
  ⟨⟨names.symm ▸ h.names,consts.symm ▸ h.consts,structs.symm ▸ h.structs,types.symm ▸ h.types,
    impls.symm ▸ h.impls,builtin.symm ▸ h.builtin,model.symm ▸ h.model,specs.symm ▸ h.specs,calls,units.symm ▸ h.files⟩,
    mode.trans h.mode,value,h.outside,h.vacant.same res⟩

theorem Address.same (h : State k s) (ordinary : t.tyAt = s.tyAt)
    (mono : t.monoTy = s.monoTy) (clash : t.monoClash = s.monoClash)
    (res : reservedTables t = reservedTables s) (ordinaryRes : t.resAt = s.resAt) : Protected ρ k.key t := by
  cases ρ
  · unfold Protected Address.stored; rw [ordinary,mono,clash]; exact h.protectedSite
  · unfold Protected Pass.resolution; rw [(Prod.mk.inj res).1,ordinaryRes]; exact h.protectedSite
  · unfold Protected; rw [(Prod.mk.inj res).2]; exact h.protectedSite

private theorem addr {k : Focus} {u : Nat} {a : Option String} (clear : k.clear sp)
    (cur : u = k.mode.cur) (own : k.mode.owner = a) (same : k.key.owner = a) :
    (u,sp.lo,sp.hi) ≠ (k.key.unit,k.key.span.lo,k.key.span.hi) := by
  rintro e
  obtain ⟨hu,lo,hi⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  have eq : sp = k.key.span := congr (congrArg Span.mk lo) hi
  exact clear ⟨cur.symm.trans hu,own.trans same.symm⟩ eq

theorem Address.ordinary {v u} (h : State k s)
    (write : t.tyAt = s.tyAt.insert (u,sp.lo,sp.hi) v)
    (mono : t.monoTy = s.monoTy) (clash : t.monoClash = s.monoClash)
    (res : reservedTables t = reservedTables s) (ordinaryRes : t.resAt = s.resAt)
    (clear : k.clear sp) (cur : u = k.mode.cur) (own : k.mode.owner = none) :
    Protected ρ k.key t := by
  cases ρ
  case resolution => unfold Protected Pass.resolution; rw [(Prod.mk.inj res).1,ordinaryRes]; exact h.protectedSite
  case pattern => unfold Protected; rw [(Prod.mk.inj res).2]; exact h.protectedSite
  change k.key.stored t
  have prior := h.stored
  unfold Address.stored at *
  rw [write,mono,clash]
  cases e : k.key.owner with
  | none =>
    rw [e] at prior
    rw [Std.HashMap.get?_insert,ite_eq_right (by simpa using addr clear cur own e)]
    exact prior
  | some => rwa [e] at prior

private theorem spec {k : Focus} {u : Nat} {a b : String} (clear : k.clear sp)
    (cur : u = k.mode.cur) (own : k.mode.owner = some a) (same : k.key.owner = some b) :
    (a,u,sp.lo,sp.hi) ≠ (b,k.key.unit,k.key.span.lo,k.key.span.hi) := by
  rintro e
  obtain ⟨rfl,f⟩ := Prod.mk.inj e
  exact addr clear cur own same f

theorem Address.mono {v u a} (h : State k s)
    (write : t.monoTy = s.monoTy.insert (a,u,sp.lo,sp.hi) v)
    (ord : t.tyAt = s.tyAt) (other : t.monoClash = s.monoClash)
    (res : reservedTables t = reservedTables s) (ordinaryRes : t.resAt = s.resAt)
    (clear : k.clear sp) (cur : u = k.mode.cur) (own : k.mode.owner = some a) :
    Protected ρ k.key t := by
  cases ρ
  case resolution => unfold Protected Pass.resolution; rw [(Prod.mk.inj res).1,ordinaryRes]; exact h.protectedSite
  case pattern => unfold Protected; rw [(Prod.mk.inj res).2]; exact h.protectedSite
  change k.key.stored t
  have prior := h.stored
  unfold Address.stored at *
  rw [write,ord,other]
  cases e : k.key.owner with
  | none => rwa [e] at prior
  | some b =>
    rw [e] at prior
    simpa only [Std.HashMap.get?_insert,beq_eq_false_iff_ne.mpr (spec clear cur own e),
      Bool.false_or, Bool.false_eq_true,↓reduceIte] using prior

theorem Address.new {v u a} (h : State k s)
    (write : t.monoTy = s.monoTy.insertIfNew (a,u,sp.lo,sp.hi) v)
    (ord : t.tyAt = s.tyAt) (other : t.monoClash = s.monoClash)
    (res : reservedTables t = reservedTables s) (ordinaryRes : t.resAt = s.resAt)
    (clear : k.clear sp) (cur : u = k.mode.cur) (own : k.mode.owner = some a) :
    Protected ρ k.key t := by
  cases ρ
  case resolution => unfold Protected Pass.resolution; rw [(Prod.mk.inj res).1,ordinaryRes]; exact h.protectedSite
  case pattern => unfold Protected; rw [(Prod.mk.inj res).2]; exact h.protectedSite
  change k.key.stored t
  have prior := h.stored
  unfold Address.stored at *
  rw [write,ord,other]
  cases e : k.key.owner with
  | none => rwa [e] at prior
  | some b =>
    rw [e] at prior
    simpa only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew,false_and,beq_eq_false_iff_ne.mpr (spec clear cur own e),
      Bool.false_or, Bool.false_eq_true,↓reduceIte] using prior

theorem Address.clash {u a} (h : State k s)
    (write : t.monoClash = s.monoClash.insert (a,u,sp.lo,sp.hi))
    (ord : t.tyAt = s.tyAt) (other : t.monoTy = s.monoTy)
    (res : reservedTables t = reservedTables s) (ordinaryRes : t.resAt = s.resAt)
    (clear : k.clear sp) (cur : u = k.mode.cur) (own : k.mode.owner = some a) :
    Protected ρ k.key t := by
  cases ρ
  case resolution => unfold Protected Pass.resolution; rw [(Prod.mk.inj res).1,ordinaryRes]; exact h.protectedSite
  case pattern => unfold Protected; rw [(Prod.mk.inj res).2]; exact h.protectedSite
  change k.key.stored t
  have prior := h.stored
  unfold Address.stored at *
  rw [write,ord,other]
  cases e : k.key.owner with
  | none => rwa [e] at prior
  | some b =>
    rw [e] at prior
    simpa only [Std.HashSet.contains_insert,beq_eq_false_iff_ne.mpr (spec clear cur own e),
      Bool.false_or, Bool.false_eq_true,↓reduceIte] using prior

instance : Support (Array Span) := ⟨fun n xs => ∀ x ∈ xs.toList, n.clear x⟩

theorem eachSpan {β : Type} [Support β] {xs : Array Span} {init : β}
    {step : Span → β → M (ForInStep β)}
    (items : Good k xs) (acc : Good k init)
    (body : ∀ a c, k.clear a → Good k c → Safe k (step a c)) :
    Safe k (forIn xs init step) := by
  rw [← Array.forIn_toList]
  change ∀ x ∈ xs.toList, k.clear x at items
  generalize xs.toList = l at *
  induction l generalizing init with
  | nil => rw [List.forIn_nil]; exact ret acc
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (body x init (items _ (.head _)) acc)
    intro out good
    cases out with
    | done v => exact ret good
    | yield v => exact ih good (fun _ i => items _ (.tail _ i))

theorem emptySpans : Good k (#[] : Array Span) := by intro x i; contradiction

theorem pushSpan {xs : Array Span} {e : Expr}
    (a : Good k xs) (b : Good k e) (ok : e.k ≠ .hole) : Good k (xs.push e.sp) := by
  intro x i
  simp only [Array.toList_push,List.mem_append,List.mem_singleton] at i
  rcases i with h|rfl
  · exact a _ h
  · exact b.span ok

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
