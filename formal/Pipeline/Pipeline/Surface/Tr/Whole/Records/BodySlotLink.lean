import Pipeline.Surface.Tr.Whole.Records.BodySlotResolve

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St SrcUnit Diag)
variable {f : File} {us : Array SrcUnit} {p : Nat}

/-- A use with givens is checked in the importing unit. Preserve the link
to that unit through sharing, appending and import-table edits. -/
structure Linked (f : File) (us : Array SrcUnit) : Prop where
  head : 0 < us.size
  entry : us[0]!.file = f
  origin : ∀ j < us.size, ∀ u i, us[j]!.used = some (u,i) →
    i < us.size ∧ Item.use u ∈ us[i]!.file.items ∧
      (u.givens ≠ [] → us[j]!.pre = us[i]!.pre ++ u.name.text ++ "::")

structure Parent (f file : File) (p : Nat) (us : Array SrcUnit) : Prop extends Linked f us where
  valid : p < us.size
  source : us[p]!.file = file

variable {file : File}

theorem Parent.append (h : Parent f file p us) {u : UseItem} (mem : Item.use u ∈ file.items)
    (child : File) (a b : String)
    (prefixOf : u.givens ≠ [] → b = us[p]!.pre ++ u.name.text ++ "::") :
    Parent f file p (us.push ⟨child,a,b,some (u,p),[]⟩) := by
  have start := h.head
  have hp := h.valid
  have he := h.entry
  have hs := h.source
  simp only [getElem!_pos, start,hp] at he hs
  refine ⟨⟨by simp,?_,?_⟩,by simp; omega,?_⟩
  · simp [getElem!_pos,Array.getElem_push,start,he]
  · intro j bound v i eq
    rw [Array.size_push] at bound
    by_cases small : j < us.size
    · have old := h.origin j small v i (by simpa [getElem!_pos,Array.getElem_push,Nat.lt_succ_of_lt small,small] using eq)
      obtain ⟨lt,m⟩ := old
      refine ⟨by simp; omega,?_⟩
      simpa [getElem!_pos,Array.getElem_push,Nat.lt_succ_of_lt lt,lt,
        Nat.lt_succ_of_lt small,small] using m
    · have : j = us.size := by omega
      subst j
      simp [getElem!_pos] at eq
      obtain ⟨rfl,rfl⟩ := eq
      refine ⟨by simp; omega,?_,?_⟩
      · simpa [getElem!_pos,Array.getElem_push,Nat.lt_succ_of_lt hp,hp,hs] using mem
      · simpa [getElem!_pos,Array.getElem_push,Nat.lt_succ_of_lt hp,hp] using prefixOf
  · rw [getElem!_pos _ _ (by simp; omega)]
    simp [Array.getElem_push,hp,hs]

theorem Parent.link (h : Parent f file p us) (a : String) (b : Nat) :
    Parent f file p (us.modify p fun s => {s with uses := s.uses ++ [(a,b)]}) := by
  have hp := h.valid
  have hs := h.source
  have he := h.entry
  have start := h.head
  simp only [getElem!_pos, hp,start] at hs he
  refine ⟨⟨by simpa,?_,?_⟩,by simpa,?_⟩
  · simp [getElem!_pos,Array.getElem_modify,start] <;> split <;> simpa
  · intro j lt u i eq
    rw [Array.size_modify] at lt
    have old := h.origin j lt u i (by simp [getElem!_pos,Array.getElem_modify,lt] at eq ⊢; split at eq <;> exact eq)
    obtain ⟨l,m⟩ := old
    refine ⟨by simpa,?_⟩
    simp [getElem!_pos,Array.getElem_modify,l,lt] at m ⊢
    split <;> split <;> exact m
  · simp [getElem!_pos,Array.getElem_modify,hp,hs]


theorem linked {g} (run : Check.mkUnits f g = .ok us) : Linked f us := by
  unfold Check.mkUnits at run
  obtain ⟨⟨units,shared,next⟩,steps,last⟩ := bindResult run
  clear run
  dsimp only at last
  split at last <;> try contradiction
  cases last
  refine collectRange steps (fun v => Linked f v.1) ?_ ?_
  · refine ⟨by simp,rfl,?_⟩
    intro j small u p eq
    have : j = 0 := by simpa using small
    subst j; cases eq
  rintro _ ⟨units,cache,p⟩ r prior step
  dsimp only at step
  split at step
  · cases step; exact prior
  rename_i available
  obtain ⟨⟨ys,table⟩,each,fin⟩ := bindResult step
  cases fin
  have kept : Parent f units[p]!.file p ys := by
    refine collectLoop each (fun v => Parent f units[p]!.file p v.1) ⟨prior,Nat.lt_of_not_ge available,rfl⟩ ?_
    rintro u mem ⟨xs,t⟩ res h one
    obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp mem
    cases i <;> cases eq
    dsimp only at one
    split at one <;> try contradiction
    split at one <;> try contradiction
    clear steps each step
    all_goals
      simp only [ite_true, pure_bind] at one
      repeat' first | contradiction | split at one | cases one
    all_goals first | exact h.link _ _ | apply (h.append hi _ _ _ ?_).link
    all_goals intro nonempty; simp_all [List.isEmpty_iff]
  exact kept.toLinked


variable {ρ : Bool} {k : FocusAt ρ}

theorem Linked.files (h : Linked f us)
    (fileOK : ∀ j < us.size, Good (k.home j) us[j]!.file) : Files k us := by
  intro j
  by_cases lt : j < us.size
  · refine ⟨fileOK j lt,?_⟩
    rintro ⟨u,i⟩ eq
    obtain ⟨l,mem,_⟩ := h.origin j lt u i eq
    exact Good.Item_use (fileOK i l _ mem)
  · rw [getElem!_neg us j (by exact lt)]
    exact ⟨Good.nil,Good.none⟩

theorem start {g m s} (src : resolve g m = .ok s)
    (fresh : k.key.expected = none)
    (fileOK : ∀ j < s.units.size, Good (k.home j) s.units[j]!.file) :
    State (k.home 0) s := by
  unfold resolve at src
  split at src <;> try contradiction
  obtain ⟨_,_,a⟩ := bindResult src
  obtain ⟨_,_,b⟩ := bindResult a
  obtain ⟨⟨f,plain⟩,_,c⟩ := bindResult b
  obtain ⟨rm,model,d⟩ := bindResult c
  obtain ⟨us,units,last⟩ := bindResult d
  cases last
  have link := linked units
  have entry : Good (k.home 0) f := link.entry ▸ fileOK 0 link.head
  refine ⟨⟨Good.emptyTable, Good.emptyTable, Good.emptyTable, Good.emptyTable, Good.emptyTable, Good.nil,
    Good.resolveModel entry model, Good.emptyTable,Good.emptyTable,link.files fileOK⟩,rfl,?_,.plain rfl,by intro key _ p _; cases p <;> simp [Watch.empty]⟩
  cases ρ
  case true =>
    simp only [Protected,role,Pass.resolution,↓reduceIte]
    simp only [FocusFor.home]
    cases k.key.owner <;> simp
  change k.key.stored _
  unfold Address.stored
  rw [fresh]
  cases k.key.owner <;> simp [Std.HashMap.get?_eq_getElem?]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
