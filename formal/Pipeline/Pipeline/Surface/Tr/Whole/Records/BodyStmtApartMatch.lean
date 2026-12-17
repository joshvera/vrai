import Pipeline.Surface.Tr.Whole.Records.BodyStmtApartFields

/-! F0019, #440. The checker can change arm order when inferring
the result type. Each index still selects a source arm. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
open _root_.Surface
open BodyLimits.Occurrence Sites
variable {r : Slot} {d : Nat}

theorem Safe.discard {α : Type} {f : Check.M α} (h : Safe r f) :
    Safe r (discard f) := seq h (fun _ => ret)

private def armSites (n : Nat) (a : Arm × Option Expr) : Collect := do
  visit n (.arm a.1)
  a.2.forM (fun x => visit n (.expr x))

private def ArmClear (sp : Span) (a : Arm × Option Expr) :=
  (∀ p e pos, a.1 = .mk p e pos → Clear sp (.expr e)) ∧
  (∀ g, a.2 = some g → Clear sp (.expr g))

private theorem armBody {sp a} (room : Clear sp (.arm a)) :
    ∀ p e pos, a = .mk p e pos → Clear sp (.expr e) := by
  rintro p e loc rfl
  obtain ⟨n,h⟩ := room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
  | succ n =>
    rw [visit.eq_def] at h
    exact ⟨n,(h.split node node).2⟩

private theorem atIndex {sp} {xs : List (Arm × Option Expr)}
    (items : ∀ x ∈ xs, ArmClear sp x) (i : Nat) : ArmClear sp xs[i]! := by
  rw [getElem!_def]
  cases h : xs[i]? with
  | some x => exact items _ (List.mem_of_getElem? h)
  | none =>
    change ArmClear sp (.mk default default default,none)
    constructor
    · rintro p e s eq
      cases eq
      exact defaultClear _
    · intro g eq; contradiction

theorem guarded {x arms pos w} (values : Values r d)
    (room : Clear r.sp (.expr (.mk (.guardedMatch x arms) pos))) :
    Safe r (Check.exprBodyAt (d+1) (.mk (.guardedMatch x arms) pos) w) := by
  obtain ⟨n,h⟩ := room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
  | succ n =>
    rw [visit.eq_def] at h
    dsimp only at h
    rw [BodyHistory.Slots.loop (g := armSites n)
      (by rintro ⟨a,g⟩; simp only [armSites,bind_assoc])] at h
    have pair : ∀ a, Grows (resolution r.sp) (armSites n a) :=
      fun _ => AtLeast.seq node (optional fun _ => node)
    have last : Grows (resolution r.sp) (pure ()) := by intro _ _ h; cases h; exact Nat.le_refl _
    obtain ⟨scr,rest⟩ := (h.split mark (AtLeast.seq node
      (AtLeast.seq (many pair) last))).2.split node (AtLeast.seq (many pair) last)
    have items : ∀ a ∈ arms, ArmClear r.sp a := by
      intro a m
      have both := (rest.split (many pair) last).1.each pair _ m
      unfold armSites at both
      obtain ⟨one,g⟩ := both.split node (optional fun _ => node)
      refine ⟨armBody ⟨n,one⟩,?_⟩
      intro e eq
      rw [eq] at g
      exact ⟨n,g⟩
    have scrut := values.here x none ⟨n,scr⟩
    have body : ∀ (i : Nat) p e loc g w, arms[i]! = (.mk p e loc,g) →
        Safe r (Check.exprAt d e w) :=
      fun i p e loc _ _ eq => values.here e _ ((atIndex items i).1 p e loc (congrArg Prod.fst eq))
    have guard : ∀ (i : Nat) a g, arms[i]! = (a,some g) → Safe r (Check.exprAt d g (some .bool)) :=
      fun i _ g eq => values.here g _ ((atIndex items i).2 g (congrArg Prod.snd eq))
    rw [Check.exprBodyAt.eq_def]
    dsimp only [Expr.k]
    check_apart

theorem plainMatch {x arms pos w} (values : Values r d)
    (room : Clear r.sp (.expr (.mk (.match_ x arms) pos))) :
    Safe r (Check.exprBodyAt (d+1) (.mk (.match_ x arms) pos) w) := by
  obtain ⟨n,h⟩ := room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
  | succ n =>
    rw [visit.eq_def] at h
    dsimp only at h
    obtain ⟨scr,rest⟩ := (h.split mark (AtLeast.seq node (many fun _ => node))).2.split
      node (many fun _ => node)
    have items : ∀ a ∈ arms.map (·, none), ArmClear r.sp a := by
      intro a m
      obtain ⟨arm,mem,rfl⟩ := List.mem_map.mp m
      exact ⟨armBody ⟨n,rest.each (fun _ => node) arm mem⟩,fun _ eq => by contradiction⟩
    have scrut := values.here x none ⟨n,scr⟩
    have body : ∀ (i : Nat) p e loc g w, (arms.map (·, (none : Option Expr)))[i]! = (.mk p e loc,g) →
        Safe r (Check.exprAt d e w) :=
      fun i p e loc _ _ eq => values.here e _ ((atIndex items i).1 p e loc (congrArg Prod.fst eq))
    have guard : ∀ (i : Nat) a g, (arms.map (·, (none : Option Expr)))[i]! = (a,some g) → Safe r (Check.exprAt d g (some .bool)) :=
      fun i _ g eq => values.here g _ ((atIndex items i).2 g (congrArg Prod.snd eq))
    rw [Check.exprBodyAt.eq_def]
    dsimp only [Expr.k]
    check_apart

def Remaining : ExprKind → Prop
  | .binary .. | .if_ .. => True
  | _ => False

theorem dispatch {x : Expr} {w} (values : Values r d)
    (room : Clear r.sp (.expr x)) (done : ¬ Remaining x.k) :
    Safe r (Check.exprBodyAt (d+1) x w) := by
  obtain ⟨kind,pos⟩ := x
  cases kind
  case mapOf => rw [Check.exprBodyAt.eq_def]; exact comprehension values room
  case struct => rw [Check.exprBodyAt.eq_def]; exact fields values room
  case match_ => exact plainMatch values room
  case guardedMatch => exact guarded values room
  case call => rw [Check.exprBodyAt.eq_def]; exact call values room
  case method => rw [Check.exprBodyAt.eq_def]; exact method values room
  all_goals first | exact False.elim (done trivial) | exact simple values room (fun h => False.elim h)

def BodyWrite (r : Slot) : Prop :=
  ∃ x d w a raw b, Clear r.sp (.expr x) ∧ Values r d ∧ Bodies r (d+1) ∧ Remaining x.k ∧
    (Check.exprBodyAt (d+1) x w).run a = .ok (raw,b) ∧ ¬ r.hit a ∧ r.hit b

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
