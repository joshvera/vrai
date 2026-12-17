import Pipeline.Surface.Tr.Whole.Records.BodyStmtApartBlock

/-! F0019, #440. Follow the action tail, including the iterative else-if
walk, down to value checks whose syntax omits the resolution. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyLimits.Occurrence
open BodyHistory (bindRun)
open Sites
variable {r : Slot} {α β : Type} {d n : Nat}

def Blocks (r : Slot) (d : Nat) :=
  ∀ b state, Clear r.sp (.block b) → Safe r (Check.stepBlockAt d b state)

def Branches (r : Slot) (d : Nat) :=
  ∀ e state, Clear r.sp (.expr e) → Safe r (Check.stepBranchAt d e state)

theorem clearBlock {e b sp} (h : Clear sp (.expr e)) (eq : e.k = .block b) :
    Clear sp (.block b) := by
  obtain ⟨k,pos⟩ := e
  cases eq
  obtain ⟨n,h⟩ := h
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
  | succ n =>
    rw [visit.eq_def] at h
    exact ⟨n,(h.split mark node).2⟩

theorem stepBranch (steps : Steps r d) (blocks : Blocks r d) : Branches r (d+1) := by
  intro e state clear
  rw [Check.stepBranchAt.eq_def]
  dsimp only
  split
  · rename_i b eq
    exact blocks _ _ (clearBlock clear eq)
  · exact steps _ _ clear

private theorem loopThen {xs : List α} {init : β} {f : α → β → M (ForInStep β)}
    {k : β → M Unit} (I : β → Prop) (start : I init)
    (body : ∀ x a, I a → ∀ ⦃s out t⦄, (f x a).run s = .ok (out,t) →
      (r.hit t → r.hit s) ∧ (match out with | .yield b | .done b => I b))
    (finish : ∀ b, I b → Safe r (k b)) : Safe r (forIn xs init f >>= k) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil,pure_bind]; exact finish _ start
  | cons a xs ih =>
    rw [List.forIn_cons,bind_assoc]
    intro s t v h hit
    obtain ⟨out,u,run,rest⟩ := bindRun h
    obtain ⟨keep,next⟩ := body a init start run
    apply keep
    cases out with
    | done b => exact finish b next rest hit
    | yield b => exact ih next rest hit

theorem ifParts {e c t o sp} (clear : Clear sp (.expr e)) (eq : e.k = .if_ c t o) :
    Clear sp (.expr c) ∧ Clear sp (.block t) ∧
      ∀ other, o = some other → Clear sp (.expr other) := by
  obtain ⟨kind,pos⟩ := e
  cases eq
  obtain ⟨n,h⟩ := clear
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
  | succ n =>
    rw [visit.eq_def] at h
    dsimp only at h
    have rest := (h.split mark (AtLeast.seq node (AtLeast.seq node (optional fun _ => node)))).2
    obtain ⟨first,tail⟩ := rest.split node (AtLeast.seq node (optional fun _ => node))
    obtain ⟨yes,no⟩ := tail.split node (optional fun _ => node)
    refine ⟨⟨n,first⟩,⟨n,yes⟩,?_⟩
    rintro other rfl
    exact ⟨n,no⟩

private theorem advance (values : Values r d) (blocks : Blocks r d) (arms : Branches r d) :
    Steps r (d+1) := by
  intro e state clear
  rw [Check.stepAt.eq_def]
  dsimp only
  split
  case h_1 name setE outcome eq =>
    obtain ⟨k,pos⟩ := e
    cases eq
    obtain ⟨n,h⟩ := clear
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
    | succ n =>
      rw [visit.eq_def] at h
      obtain ⟨l,u⟩ := (h.split mark (AtLeast.seq node node)).2.split node node
      apply seq (valueDomain values ⟨n,l⟩)
      intro elem
      apply Safe.scope
      exact seq (Safe.bind _ _ _) fun _ => seq (valueBlock values ⟨n,u⟩) fun _ => ret
  case h_2 bs body eq =>
    obtain ⟨k,pos⟩ := e
    cases eq
    obtain ⟨n,h⟩ := clear
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
    | succ n =>
      rw [visit.eq_def] at h
      apply Safe.scope
      cases body <;> dsimp only at h ⊢
      · obtain ⟨ls,rs⟩ := (h.split mark (AtLeast.seq (many fun _ => node)
          (many fun _ => node))).2.split (many fun _ => node) (many fun _ => node)
        apply seq (binders values fun x mem => ⟨n,ls.each (fun _ => node) x mem⟩)
        intro u
        apply seq _ (fun _ => ret)
        apply eachStep
        intro x mem a
        exact seq (arms x state ⟨n,rs.each (fun _ => node) x mem⟩) fun _ => ret
      · obtain ⟨ls,rs⟩ := (h.split mark (AtLeast.seq (many fun _ => node) node)).2.split
          (many fun _ => node) node
        exact seq (binders values fun x mem => ⟨n,ls.each (fun _ => node) x mem⟩) fun _ =>
          blocks _ _ ⟨n,rs⟩
  case h_3 => exact failure
  case h_4 => exact failure
  case h_5 =>
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    apply loopThen (fun a => Clear r.sp (.expr a.1)) clear
    · intro i a room s out t run
      split at run
      · rename_i c b o eq
        obtain ⟨cond,yes,no⟩ := ifParts room eq
        obtain ⟨_,_,expr,run⟩ := bindRun run
        obtain ⟨_,_,block,run⟩ := bindRun run
        split at run
        · cases run
          exact ⟨fun hit => values.here _ _ cond expr (blocks _ _ yes block hit),no _ rfl⟩
        · contradiction
      · cases run; exact ⟨id,room⟩
    · intro b h
      have child := arms b.1 state h
      check_apart
  case h_6 x xs eq =>
    obtain ⟨k,pos⟩ := e
    cases eq
    obtain ⟨n,h⟩ := clear
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
    | succ n =>
      rw [visit.eq_def] at h
      dsimp only at h
      obtain ⟨lhs,items⟩ := (h.split mark (AtLeast.seq node (many fun _ => node))).2.split
        node (many fun _ => node)
      apply seq (values.here _ _ ⟨n,lhs⟩)
      intro v
      apply seq _ (fun _ => Safe.exhaustive _ _ _)
      apply eachStep
      rintro ⟨pat,body,loc⟩ mem acc
      have item := items.each (fun _ => node) _ mem
      cases n with
      | zero => obtain ⟨_,_,bad,_⟩ := item; contradiction
      | succ n =>
        rw [visit.eq_def] at item
        have child := arms body state ⟨n,(item.split node node).2⟩
        dsimp only
        check_apart
  case h_7 b eq => exact blocks _ _ (clearBlock clear eq)
  case h_8 =>
    have probe := action (d := d) values clear
    have expr := values.here e (some state) clear
    check_apart

/-- A step can write at its own action callee, or descend to a value.
The occurrence bound excludes the former on every recursive branch. -/
theorem tail (d : Nat) (values : Values r d) : Steps r d ∧ Blocks r d ∧ Branches r d := by
  induction d with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro e state _; rw [Check.stepAt.eq_def]; exact failure
    · intro b state _; rw [Check.stepBlockAt.eq_def]; exact failure
    · intro e state _; rw [Check.stepBranchAt.eq_def]; exact failure
  | succ d ih =>
    obtain ⟨steps,blocks,arms⟩ := ih values.prev
    exact ⟨advance values.prev blocks arms,fun _ _ => stepBlock values.prev steps,stepBranch steps blocks⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
