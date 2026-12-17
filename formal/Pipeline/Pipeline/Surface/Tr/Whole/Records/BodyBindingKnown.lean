import Pipeline.Surface.Tr.Whole.Records.BodyPatternFailure
import Pipeline.Surface.Tr.Whole.Records.BodyProvenance

/-! F0019, #440. A checked let cannot ask the binding scan to look up a
constructor. Tuple components are checked in order. A named pattern
stops at the struct limit before the scanner descends into its fields. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St Opaque)
open BodyHistory (bindRun)

variable {p : Pattern} {b z : St} {d : Nat} {t : Check.Ty} {o : Opaque}
  {s : Span} {e : Expr} {ann : Option TypeExpr}

/-- Independent of the type used for the replay. A recorded RHS can
precede coercion, and an action binding uses the result signature. -/
def BindingKnown (p : Pattern) : Prop :=
  ∀ ⦃a n ty loc⦄, ¬ PatternIssue a true n ty p loc .missingRecord

theorem BindingKnown.path {q} : BindingKnown (.mk (.path q) s) := by
  intro _ _ _ _ why
  cases why with
  | child fs _ _ => cases fs

theorem BindingKnown.tuple {ps} (known : ∀ q ∈ ps, BindingKnown q) :
    BindingKnown (.mk (.tuple ps) s) := by
  intro _ _ _ _ why
  cases why with
  | child fs hit why =>
    cases fs
    have child : ∀ {x : Pattern × Check.Ty} {i ts}, (x,i) ∈ (ps.zip ts).zipIdx → x.1 ∈ ps := by
      intro x i ts h
      rw [(List.mem_zipIdx h).2.2]
      exact (List.of_mem_zip (List.getElem_mem _)).1
    exact known _ (child hit) why

private def elements (d : Nat) (o : Opaque) (xs : List (Pattern × Check.Ty)) (i n : Nat) :
    Check.M Std.Legacy.Range :=
  forIn xs ([i:n] : Std.Legacy.Range) fun x r =>
    match Std.Stream.next? r with
    | none => pure (.done r)
    | some (j,r') => do
      Check.letPatternAt d x.1 x.2 (o.component j)
      return .yield r'

private theorem elementsKnown
    (ih : ∀ {b z : St} {p t o}, (Check.letPatternAt d p t o).run b = .ok ((),z) → BindingKnown p)
    {xs : List (Pattern × Check.Ty)} {i n r}
    (len : i + xs.length ≤ n) (run : (elements d o xs i n).run b = .ok (r,z)) :
    ∀ q ∈ xs.map Prod.fst, BindingKnown q := by
  induction xs generalizing b i with
  | nil => simp
  | cons x xs more =>
    have next : Std.Stream.next? ([i:n] : Std.Legacy.Range) = some (i,[i+1:n]) := by
      have lt : i < n := by simp at len; omega
      simp [Std.Stream.next?,lt]
    unfold elements at run
    rw [List.forIn_cons,next,bind_assoc] at run
    obtain ⟨⟨⟩,a,head,tail⟩ := bindRun run
    simp only [pure_bind] at tail
    intro q hit
    rcases List.mem_cons.mp hit with rfl | mem
    · exact ih head
    exact more (b := a) (i := i+1) (by simp at len; omega) tail q mem

theorem bindingKnown (run : (Check.letPatternAt d p t o).run b = .ok ((),z)) :
    BindingKnown p := by
  induction d generalizing b z p t o with
  | zero => rw [Check.letPatternAt] at run; contradiction
  | succ d ih =>
    obtain ⟨k,sp⟩ := p
    cases k <;> rw [Check.letPatternAt.eq_def] at run <;> dsimp only at run <;> try contradiction
    case path => exact BindingKnown.path
    case wild => intro _ _ _ _ why; cases why with | child fs _ _ => cases fs
    case named =>
      intro _ _ _ _ why
      generalize h : BodyLimits.Kind.missingRecord = kind at why
      cases why <;> try contradiction
    case tuple ps =>
      split at run
      · rename_i ts ty
        split at run
        · contradiction
        rename_i len
        have count : ps.length = ts.length := by symm; simpa using len
        obtain ⟨_,_,_,rest⟩ := bindRun run
        obtain ⟨_,_,checks,_⟩ := bindRun rest
        have known := elementsKnown (i := 0) (n := ps.length) ih (by simp [Nat.min_le_left]) checks
        rw [List.map_fst_zip (Nat.le_of_eq count)] at known
        intro _ _ _ _ why
        exact BindingKnown.tuple known why
      · obtain ⟨_,_,_,bad⟩ := bindRun run
        contradiction

/-- Action bindings first try a draw or an action probe. Only direct
name writes bypass the ordinary pattern check. -/
theorem stepKnown (run : (Check.stepStmtAt (d+1) (.let_ p ann e s)).run b = .ok ((),z)) :
    BindingKnown p := by
  rw [Check.stepStmtAt] at run
  obtain ⟨w,u,_,h⟩ := bindRun run
  dsimp only at h
  generalize he : e.k = kind at h
  split at h
  case' h_1 =>
    split at h
    case isTrue =>
      obtain ⟨_,_,_,set⟩ := bindRun h
      split at set <;> try contradiction
      obtain ⟨_,_,_,result⟩ := bindRun set
      split at result
      · split at result <;> try contradiction
        exact BindingKnown.path
      · obtain ⟨_,_,_,bad⟩ := bindRun result
        contradiction
  all_goals
    obtain ⟨call,_,_,rest⟩ := bindRun h
    cases call with
    | none =>
      obtain ⟨_,_,_,pat⟩ := bindRun rest
      exact bindingKnown pat
    | some call =>
      obtain ⟨_,_,_,body⟩ := bindRun rest
      split at body
      · exact BindingKnown.path
      split at body <;> try contradiction
      obtain ⟨_,_,_,read⟩ := bindRun body
      rw [StateT.run_bind,StateT.run_get,pure_bind] at read
      obtain ⟨⟨⟩,_,pat,_⟩ := bindRun read
      exact bindingKnown pat

theorem suffixKnown {step : Bool} {before after : List Stmt} {v ret tail a}
    (run : BodyStmt.Suffixes (d+1) ret tail a step v b (before ++ .let_ p ann e s :: after)) :
    BindingKnown p := by
  induction before generalizing b with
  | nil =>
    cases run with
    | cons head seen _ =>
      cases seen with
      | value _ _ pat _ _ => exact bindingKnown pat
      | step => exact stepKnown head
  | cons _ _ ih =>
    cases run with
    | cons _ _ rest => exact ih rest

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
