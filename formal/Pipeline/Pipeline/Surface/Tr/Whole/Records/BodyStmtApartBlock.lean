import Pipeline.Surface.Tr.Whole.Records.BodyStmtApartStmt

/-! F0019, #440. Move through scoped blocks and binder lists using
the occurrence budget for each child of the actual syntax. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyLimits.Occurrence
open BodyHistory.Slots (statements blockSites)
open Sites
variable {r : Slot} {α β : Type} {d n : Nat}

theorem eachStep {xs : List α} {init : β} {f : α → β → M (ForInStep β)}
    (h : ∀ a ∈ xs, ∀ c, Safe r (f a c)) : Safe r (forIn xs init f) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact ret
  | cons a xs ih =>
    rw [List.forIn_cons]
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp h
    apply seq (first _)
    intro next; cases next
    · exact ret
    · exact ih rest

theorem blockParts {xs e pos sp} (room : Clear sp (.block (.mk xs e pos))) :
    (∀ x ∈ xs, ∃ n, AtMost (resolution sp) (statements n x) 0) ∧ Clear sp (.expr e) := by
  obtain ⟨n,h⟩ := room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
  | succ n =>
    rw [blockSites] at h
    obtain ⟨l,t⟩ := h.split (many fun _ => stmt) node
    exact ⟨fun x m => ⟨n,l.each (fun _ => stmt) x m⟩,⟨n,t⟩⟩

theorem valueBlock {b want} (values : Values r d) (room : Clear r.sp (.block b)) :
    Safe r (Check.blockAt d b want) := by
  cases d with
  | zero => rw [Check.blockAt.eq_def]; exact failure
  | succ d =>
    obtain ⟨xs,e,pos⟩ := b
    obtain ⟨items,tail⟩ := blockParts room
    rw [Check.blockAt.eq_def]
    dsimp only
    apply Safe.scope
    apply seq
    · apply eachStep
      intro a mem c
      obtain ⟨n,h⟩ := items _ mem
      cases a with
      | require | requireLet => exact failure
      | let_ pat ann x sp =>
        rw [statements] at h
        have rest := (h.split node (AtLeast.seq (optional fun _ => node) node)).2
        obtain ⟨first,last⟩ := rest.split (optional fun _ => node) node
        apply seq (annotation values.prev first)
        intro w
        apply seq (values.prev.here x w ⟨n,last⟩)
        intro v
        check_apart
    · intro u
      exact seq (values.prev.here e want tail) fun _ => ret

def Steps (r : Slot) (d : Nat) :=
  ∀ e state, Clear r.sp (.expr e) → Safe r (Check.stepAt d e state)

theorem stepBlock {b state} (values : Values r d) (steps : Steps r d)
    (room : Clear r.sp (.block b)) : Safe r (Check.stepBlockAt (d+1) b state) := by
  obtain ⟨xs,e,pos⟩ := b
  obtain ⟨items,tail⟩ := blockParts room
  rw [Check.stepBlockAt.eq_def]
  dsimp only
  apply Safe.scope
  apply seq
  · apply eachStep
    intro a mem c
    obtain ⟨n,h⟩ := items _ mem
    exact seq (statement values h) fun _ => ret
  · exact fun _ => steps _ _ tail

theorem Safe.allM {xs : List α} {f : α → M Bool}
    (h : ∀ x, Safe r (f x)) : Safe r (xs.allM f) := by
  induction xs with
  | nil => exact ret
  | cons a xs ih =>
    rw [List.allM_cons]
    exact seq (h _) fun _ => branch ih ret

theorem Safe.go t xs (n : Nat) : Safe r (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> check_apart

theorem Safe.finite t : Safe r (Check.finite t) := by
  unfold Check.finite
  check_apart

theorem Safe.notePat sp t : Safe r (Check.notePat sp t) := by
  intro s t' a run hit
  unfold Check.notePat at run
  obtain ⟨_,_,get,run⟩ := BodyHistory.bindRun run
  cases get
  repeat' first | split at run | (cases run; exact hit)

theorem Safe.exhaustive t ps sp : Safe r (Check.exhaustive t ps sp) := by
  unfold Check.exhaustive
  check_apart

theorem valueDomain {x w flag} (values : Values r d) (room : Clear r.sp (.expr x)) :
    Safe r (Check.valueDomainAt d x w flag) := by
  cases d with
  | zero => rw [Check.valueDomainAt.eq_def]; exact failure
  | succ d =>
    rw [Check.valueDomainAt.eq_def]
    dsimp only
    apply seq (values.prev.here x _ room)
    intro v
    check_apart

theorem typeDomain {x w} (values : Values r d) (room : Clear r.sp (.ty x)) :
    Safe r (Check.domainWantAt d (.type x) w) := by
  cases d with
  | zero => rw [Check.domainWantAt.eq_def]; exact failure
  | succ d =>
    rw [Check.domainWantAt.eq_def]
    dsimp only
    obtain ⟨n,h⟩ := room
    apply seq (ty values.prev h)
    intro v
    check_apart

theorem binders {bs flag} (values : Values r d)
    (items : ∀ a ∈ bs, Clear r.sp (.binder a)) :
    Safe r (Check.bindersAt d bs flag) := by
  cases d with
  | zero => rw [Check.bindersAt.eq_def]; exact failure
  | succ d =>
    rw [Check.bindersAt.eq_def]
    dsimp only
    apply seq _ (fun _ => ret)
    apply eachStep
    rintro ⟨pat,dom,pos⟩ mem acc
    obtain ⟨n,h⟩ := items _ mem
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
    | succ n =>
      cases dom with
      | in_ x =>
        rw [visit.eq_def] at h
        dsimp only at h ⊢
        apply seq (valueDomain values.prev ⟨n,(h.split node node).2⟩)
        intro t
        check_apart
      | type x =>
        rw [visit.eq_def] at h
        dsimp only at h ⊢
        apply seq (typeDomain values.prev ⟨n,(h.split node node).2⟩)
        intro t
        check_apart

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
