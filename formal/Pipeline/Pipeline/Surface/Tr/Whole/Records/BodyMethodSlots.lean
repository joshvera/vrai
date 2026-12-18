import Pipeline.Surface.Tr.Whole.Records.BodyFieldSlots

/-! F0019, #440. Method receivers precede argument checking. Range length
visits the checked endpoints directly. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V M)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
namespace MethodVisit
variable {b z : St} {c : ScanCx} {x : Expr} {f : Ident} {s : Span}
    {d : Nat} {w : Option Check.Ty} {v : V} {args : List Arg}

private theorem splitRun {p : M V} {g : V → M V}
    (ok : (p >>= g).run b = .ok (v,z))
    (early : ∀ a, Pass.Safe (g a))
    (later : ∀ {k : Focus} a, Good k args → Slots.Safe k (g a)) :
    ∃ a u, p.run b = .ok (a,u) ∧ Pass.During u z ∧
      ∀ {k : Focus}, Good k args → State k u → State k z := by
  obtain ⟨_,_,first,rest⟩ := bindRun ok
  exact ⟨_,_,first,((early _).progress (b := true) rest).during,fun good h => (later _ good h rest).1⟩

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem check (ok : (Check.exprBodyAt (d+1) (.mk (.method x f args) s) w).run b = .ok (v,z)) :
    ∃ j a u, (Check.exprAt j x none).run b = .ok (a,u) ∧ Pass.During u z ∧
      ∀ {k : Focus}, Good k args → State k u → State k z := by
  rw [Check.exprBodyAt.eq_def] at ok
  dsimp only [_root_.Surface.Expr.k] at ok
  cases d with
  | zero => rw [Check.methodExprAt] at ok; contradiction
  | succ d =>
    rw [Check.methodExprAt.eq_def] at ok
    dsimp -zeta only at ok
    refine ⟨d,splitRun (args := args) ok ?_ ?_⟩
    · intro a
      have _ih := Pass.step d
      checker_effect
    intro k a good
    have _ih := Slots.step d
    checker_slots

local notation "walk" => BodyLimits.Occurrence.visit

private theorem growsArgs {p : Span} {m : Nat} :
    Grows p (args.forM fun (.mk _ e) => walk m (.expr e)) :=
  growsList (by rintro ⟨_,_⟩; exact growsVisit)

/-- The receiver is checked before the method arguments for both
value calls and action probes. Keep it through the same suffix. -/
theorem receiverWindow {u : St} (valid : Index.State (Index.extent b) b)
    (later : Pass.During u z)
    (safe : ∀ {k : Focus}, Good k args → State k u → State k z) :
    Conditions.Window b z (.expr (.mk (.method x f args) s)) b u (.expr x) := by
  refine ⟨.refl _,later,fun _ => id,valid,?_⟩
  intro y cost
  refine ⟨?_,?_,?_⟩
  · intro m
    cases m with
    | zero => intro _ _ bad; contradiction
    | succ m =>
      change Cost y.sp (walk (m+1) (.expr (.mk (.method x f args) s))) 1
      rw [BodyLimits.Occurrence.visit]
      exact Cost.seq growsAdd (Cost.seq (cost m) (Cost.seq growsAdd growsArgs))
  · intro root same
    cases same
    intro m room eq
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [BodyLimits.Occurrence.visit] at room
      obtain ⟨before,_,hit,apart⟩ :=
        (room.split growsAdd (Cost.seq (cost m) (Cost.seq growsAdd growsArgs))).1.none growsAdd
      cases hit
      change s = y.sp at eq
      rw [eq] at apart
      change (pin y.sp :: before).count (pin y.sp) = _ at apart
      simp at apart

  intro m room
  cases m with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ m =>
    simp only [Conditions.Part.node] at room
    rw [BodyLimits.Occurrence.visit] at room
    have both := (room.split growsAdd (Cost.seq (cost m) (Cost.seq growsAdd growsArgs))).2
    obtain ⟨focus,after⟩ := both.split (cost m) (Cost.seq growsAdd growsArgs)
    refine ⟨⟨m,focus⟩,?_⟩
    intro k same
    refine ⟨id,safe ?_⟩
    rintro ⟨_,e⟩ mem
    have away := (after.split growsAdd growsArgs).2
    apply child.expr (d := m)
    intro _
    rw [same]
    exact (away.each (by rintro ⟨_,_⟩; exact growsVisit) _ mem).none growsVisit

theorem receiverRegion {u : St} {full : Bool}
    (reg : Operand.Region c b z (.mk (.method x f args) s) full)
    (later : Pass.During u z)
    (safe : ∀ {k : Focus}, Good k args → State k u → State k z) :
    Operand.Region c b u x true := by
  exact (receiverWindow (x := x) (f := f) (s := s) (args := args) reg.valid later
    (fun good => safe good)).operand reg

theorem receiverOfRun {u : St} {full : Bool}
    (reg : Operand.Region c b z (.mk (.method x f args) s) full)
    (first : (Check.exprAt d x none).run b = .ok (v,u))
    (later : Pass.During u z)
    (safe : ∀ {k : Focus}, Good k args → State k u → State k z) :
    ValueRecording c x := by
  exact Operand.Region.checked (receiverRegion reg later (fun good => safe good)) first Index.Good.none

theorem receiver (ok : ValueRecording c (.mk (.method x f args) s)) : ValueRecording c x := by
  obtain ⟨_,_,_,_,_,run,_,reg⟩ := Operand.Region.body ok
  obtain ⟨_,_,_,first,later,safe⟩ := check run
  exact receiverOfRun reg first later (fun good => safe good)

theorem edgeOf {i k n child}
    (edge : ChildEdge i (.job c n (.value (.mk (.method x f args) s))) k child) :
    i = k+1 ∧ (Requirements.method (Requirements.source c) (valueBudget c n s) s x f args).needs child := by
  generalize eq : ExprKind.method x f args = kind at edge
  cases edge with
  | compound _ need _ =>
    cases eq
    exact ⟨rfl,need⟩
  | branch other | operand other | path other => cases other <;> contradiction
  | entry =>
    rename_i lit _
    cases lit with
    | values shape => cases shape <;> contradiction
    | pairs => contradiction
  | member | record => contradiction

inductive Length : ExprKind → Prop where
  | range {f : Ident} {args : List Arg} (len : f.text = "len") :
      Length (.method (.mk (.range lo hi closed) sp) f args)

theorem lengthPath {i n j p leaf lo hi closed sp}
    (len : f.text = "len")
    (path : ChildPath i (.job c n (.value (.mk
      (.method (.mk (.range lo hi closed) sp) f args) s))) j leaf)
    (gap : Frontier p j leaf) :
    ∃ k fuel, k < i ∧ (ChildPath k (.job c fuel (.value lo)) j leaf ∨
      ChildPath k (.job c fuel (.value hi)) j leaf) := by
  have exactRange := Requirements.rangeLength (c := c) (n := valueBudget c n s) (s := s)
    (args := args) (x := .mk (.range lo hi closed) sp) len (lo := lo) (hi := hi) (closed := closed) rfl
  cases path with
  | here =>
    generalize eq : ExprKind.method (.mk (.range lo hi closed) sp) f args = kind at gap
    cases gap with
    | compound _ _ _ issue =>
      cases eq
      exact False.elim (exactRange.1 _ issue)
    | emptyType =>
      rename_i lit _ _ _
      cases lit with
      | values shape => cases shape <;> contradiction
      | pairs => contradiction
    | missing h _ other | path other | nonValue other => cases other <;> contradiction
    | record => contradiction
  | down edge rest =>
    obtain ⟨rfl,need⟩ := edgeOf edge
    rcases exactRange.2 _ need with rfl | rfl
    · obtain ⟨_,tail⟩ := Operand.expected rest gap
      exact ⟨_,_,Nat.lt_succ_self _,.inl tail⟩
    · obtain ⟨_,tail⟩ := Operand.expected rest gap
      exact ⟨_,_,Nat.lt_succ_self _,.inr tail⟩

end MethodVisit

theorem Requirements.Actual.value {c : ScanCx} {args : List Arg} {child leaf i j p}
    (actual : Requirements.Actual c args child)
    (path : ChildPath i child j leaf) (gap : Frontier p j leaf) :
    ∃ name e n, Arg.mk name e ∈ args ∧ ChildPath i (.job c n (.value e)) j leaf := by
  cases actual with
  | expected hit =>
    obtain ⟨_,tail⟩ := Operand.expected path gap
    exact ⟨_,_,_,hit,tail⟩
  | argument hit =>
    cases path with
    | here => cases gap
    | down edge rest =>
      cases edge
      obtain ⟨_,tail⟩ := Operand.expected rest gap
      exact ⟨_,_,_,hit,tail⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
