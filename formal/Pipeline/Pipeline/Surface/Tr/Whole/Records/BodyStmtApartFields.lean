import Pipeline.Surface.Tr.Whole.Records.BodyStmtApartDispatch

/-! F0019, #440. Disjoint resolution sites in map comprehensions and
field initializers, including omitted values and structure updates. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyLimits.Occurrence Sites
variable {r : Slot} {d : Nat}

theorem binderDomain {p dom pos w} (values : Values r d)
    (room : Clear r.sp (.binder (.mk p dom pos))) :
    Safe r (Check.domainWantAt d dom w) := by
  obtain ⟨n,h⟩ := room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
  | succ n =>
    cases dom with
    | type t =>
      rw [visit.eq_def] at h
      exact typeDomain values ⟨n,(h.split node node).2⟩
    | in_ x =>
      rw [visit.eq_def] at h
      cases d with
      | zero => rw [Check.domainWantAt.eq_def]; exact failure
      | succ d =>
        rw [Check.domainWantAt.eq_def]
        exact valueDomain values.prev ⟨n,(h.split node node).2⟩

theorem comprehension {x y bs w pos} (values : Values r d)
    (room : Clear r.sp (.expr (.mk (.mapOf x y bs) pos))) :
    Safe r (Check.mapOfAt d x y bs w pos) := by
  obtain ⟨n,h⟩ := room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
  | succ n =>
    rw [visit.eq_def] at h
    dsimp only at h
    obtain ⟨key,rest⟩ := (h.split mark (AtLeast.seq node
      (AtLeast.seq node (many fun _ => node)))).2.split node (AtLeast.seq node (many fun _ => node))
    obtain ⟨value,items⟩ := rest.split node (many fun _ => node)
    cases d with
    | zero => rw [Check.mapOfAt.eq_def]; exact failure
    | succ d =>
      have left := values.prev.here x none ⟨n,key⟩
      have rhs : ∀ w, Safe r (Check.exprAt d y w) := fun _ => values.prev.here y _ ⟨n,value⟩
      have domains : Safe r (Check.bindersAt d bs false) :=
        binders values.prev fun a m => ⟨n,items.each (fun _ => node) a m⟩
      have one : ∀ p dom loc w, bs = [.mk p dom loc] → Safe r (Check.domainWantAt d dom w) := by
        intro p dom loc w eq
        exact binderDomain (p := p) (pos := loc) values.prev
          ⟨n,items.each (fun _ => node) _ (by rw [eq]; exact .head _)⟩
      rw [Check.mapOfAt.eq_def]
      dsimp only
      check_apart

private def fieldSites (n : Nat) : Ident × Option Expr → Collect
  | (_,some e) => visit n (.expr e)
  | (id,none) => do add .resolution id.span; add .expression id.span

set_option maxHeartbeats 1200000 in
theorem fields {p ts fs base w pos} (values : Values r d)
    (room : Clear r.sp (.expr (.mk (.struct p ts fs base) pos))) :
    Safe r (Check.structExprAt d p ts fs base w pos) := by
  obtain ⟨n,h⟩ := room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
  | succ n =>
    rw [visit.eq_def] at h
    dsimp only at h
    rw [BodyHistory.Slots.loop (g := fieldSites n)
      (by rintro ⟨i,_|e⟩ <;> simp only [fieldSites, bind_assoc])] at h
    have pair : ∀ x, Grows (resolution r.sp) (fieldSites n x) := by
      rintro ⟨i,_|e⟩
      · exact AtLeast.seq mark mark
      · exact node
    have tail := (h.split mark (AtLeast.seq mark (AtLeast.seq (many fun _ => node)
      (AtLeast.seq (many pair) (optional fun _ => node))))).2
    have args := (tail.split mark (AtLeast.seq (many fun _ => node)
      (AtLeast.seq (many pair) (optional fun _ => node)))).2
    obtain ⟨types,rest⟩ := args.split (many fun _ => node)
      (AtLeast.seq (many pair) (optional fun _ => node))
    obtain ⟨items,last⟩ := rest.split (many pair) (optional fun _ => node)
    cases d with
    | zero => rw [Check.structExprAt.eq_def]; exact failure
    | succ d =>
      have inst : ∀ key loc, Safe r (Check.instGenericAt d key ts loc) := by
        intro key loc
        apply generic
        exact fun x m _ le => ty (values.prev.down le) (types.each (fun _ => node) x m)
      have child : ∀ f ∈ fs, ∀ x w, f.2 = some x → Safe r (Check.exprAt d x w) := by
        rintro ⟨id,v⟩ mem x w h
        change v = some x at h
        subst v
        exact values.prev.here x w ⟨n,items.each pair (id,some x) mem⟩
      have update : ∀ x w, base = some x → Safe r (Check.exprAt d x w) := by
        rintro x w rfl
        exact values.prev.here x w ⟨n,last⟩
      have ctor : ∀ t i, Safe r (Check.noteRes p.span (.ctor t i)) :=
        fun _ _ => note (.inr (by simp))
      rw [Check.structExprAt.eq_def]
      dsimp only
      check_apart

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
