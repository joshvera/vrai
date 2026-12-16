import Pipeline.Surface.Tr.Preservation.TraceBudget

/-! # Experimental F0019, recover one width map from the individual returns -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
open _root_.Surface ChoiceList LocalTail

/-- Each shift carries its own number of extra literal bytes. No function
on positions or agreement between separately written occurrences is given. -/
inductive SiteChoices : List SExpr → Prop where
  | nil : SiteChoices []
  | lit {es : List SExpr} (p : Nat) (b : Int) (rest : SiteChoices es) :
      SiteChoices (result p b :: es)
  | shift {es : List SExpr} (p extra : Nat) (q : Int) (rest : SiteChoices es) :
      SiteChoices (shiftSite p extra q :: es)
  | guard {cs es : List SExpr} (p r : Nat) (c : Limit) (child : SiteChoices cs) (rest : SiteChoices es) :
      SiteChoices (guardedAt p r c cs :: es)

variable {es : List SExpr} {src : Source}

/-- Combine local choices into a single map usable by a width-indexed
induction. Each recursive proof works for any change outside its interval.
At a touching boundary the new start belongs to the sibling on the right. -/
theorem SiteChoices.resolve {req : InputFile} {P : (Nat → Nat) → List SExpr → Prop}
    (shape : SiteChoices es) (v : Valid (graphAt req [] (choice es)) req.key src)
    (empty : ∀ w, P w [])
    (leaf : ∀ {w xs} (a : Flat.Arm), P w xs → P w (codeAt w a :: xs))
    (guarded : ∀ {w cs xs} (p r : Nat) (c : Limit), P w cs → P w xs →
      P w (guardedAt p r c cs :: xs)) : ∃ w, P w es := by
  have go : ∀ {xs}, SiteChoices xs → ∀ (outer : Span) (lo : Nat), OrderedIn outer lo xs →
      ∃ w : Nat → Nat, ∀ z : Nat → Nat, (∀ i, lo ≤ i → i < outer.hi → z i = w i) → P z xs := by
    intro xs sites
    induction sites with
    | nil => exact fun _ _ _ => ⟨fun _ => 0,fun z _ => empty z⟩
    | lit p b _ ih =>
      intro outer lo ranges
      obtain ⟨_,site,_,next⟩ := ranges.cons
      obtain ⟨w,tail⟩ := ih _ _ next
      refine ⟨w,?_⟩
      intro z same
      have start := Nat.le_trans site.1 (Nat.le_of_lt site.2.1)
      exact leaf (.lit p b) (tail z (fun i l u => same i (Nat.le_trans start l) u))
    | @shift xs p extra q _ ih =>
      intro outer lo ranges
      obtain ⟨_,site,room,next⟩ := ranges.cons
      have low : lo ≤ p := site.1
      change p+19+extra < outer.hi at room
      obtain ⟨w,tail⟩ := ih _ _ next
      refine ⟨fun i => if i = p then extra else w i,?_⟩
      intro z same
      have hit : z p = extra := by simpa using same p low (by omega)
      have rest : P z xs := by
        apply tail z
        intro i l u
        change p+19+extra ≤ i at l
        simpa only [if_neg (show i ≠ p by omega)] using same i (by omega) u
      have step := leaf (.shift p q) rest
      change P z (shiftSite p (z p) q :: xs) at step
      rw [hit] at step
      exact step
    | @guard cs xs p r c _ _ inner ih =>
      intro outer lo ranges
      obtain ⟨_,site,room,next⟩ := ranges.cons
      have low : lo ≤ p := site.1
      change r+1 < outer.hi at room
      have nested := choice_ranges (es := cs) (p := ⟨p+c.width+1,r⟩)
        (ranges.block (b := ⟨p,r+1⟩) (ss := [.require (c.term p) ⟨p+1,p+c.width⟩])
          (e := anyAt ⟨p+c.width+1,r⟩ cs) (.head _)).1
      obtain ⟨a,child⟩ := inner _ _ nested
      obtain ⟨w,tail⟩ := ih _ _ next
      refine ⟨fun i => if i < r then a i else w i,?_⟩
      intro z same
      refine guarded p r c (child z ?_) (tail z ?_)
      · intro i l u
        change p+c.width+1+1 ≤ i at l
        change i < r at u
        simpa only [if_pos u] using same i (by omega) (by omega)
      · intro i l u
        change r+1 ≤ i at l
        have span : p < r+1 := site.2.1
        simpa only [if_neg (show ¬ i < r by omega)] using same i (by omega) u
  have placed := (header_ranges v.2.1 (f := sourceAt req (implementation [] (choice es))) rfl).1
    (stepHeader [] (choice es)) (.tail _ (.head _))
  have ranges := choice_ranges (p := ⟨114,230⟩) (es := es)
    (placed.tail (stmts := []) (b := ⟨112,233⟩) rfl)
  obtain ⟨w,run⟩ := go shape _ _ ranges
  exact ⟨w,run w (fun _ _ _ => rfl)⟩

/-- Recover the actual guarded checker grammar, including its visit order
and labels, without a caller-supplied map, table or evaluation. -/
theorem SiteChoices.checked {req : InputFile} (shape : SiteChoices es)
    (v : Valid (graphAt req [] (choice es)) req.key src) :
    ∃ w ps f, CheckedBranches w es ps f := by
  refine shape.resolve (P := fun w xs => ∃ ps f, CheckedBranches w xs ps f) v
    (fun _ => ⟨_,_,.nil⟩) ?_ ?_
  · rintro w xs a ⟨ps,f,h⟩
    exact ⟨_,_,CheckedBranches.leaf a h⟩
  · rintro w cs xs p r c ⟨qs,g,child⟩ ⟨ps,f,tail⟩
    exact ⟨_,_,CheckedBranches.guard p r c child tail⟩

/-- Widths, writes, labels, target, depth and fuel are all outputs.
The validity check still covers disabled branches. -/
theorem SiteChoices.allBudgets {req : InputFile} (shape : SiteChoices es)
    (v : Valid (graphAt req [] (choice es)) req.key src) :
    ∃ w ps f t, CheckedBranches w es ps f ∧ BudgetAgreement req [] (choice es) ps [] src t ∧
      ∃ as, t.model.M.next = .any as ∧ ∀ n,
        sourceEvents src.layout n 15 es = (f n).map Order.raw ∧
        targetEvents t.model.M.cfg n 15 as = (f n).map Order.typed := by
  obtain ⟨w,ps,f,h⟩ := shape.checked v
  obtain ⟨t,agree⟩ := (checked_traversal h v).allBudgets v
  obtain ⟨as,eq,events⟩ := checked_retained h v agree.1
  exact ⟨w,ps,f,t,h,agree,as,eq,fun n => ⟨(checked_raw h v n).1,events n⟩⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
