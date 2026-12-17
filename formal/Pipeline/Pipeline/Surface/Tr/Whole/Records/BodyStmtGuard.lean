import Pipeline.Surface.Tr.Whole.Records.BodyVisits
import Pipeline.Surface.Tr.Whole.Records.BodyStmtPattern

/-! F0019, #440. A refutable guard checks coverage after installing the
pattern's bindings. The coverage calculation cannot change that state. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St M)
open BodyHistory

variable {α β : Type}

private def Query (f : M α) : Prop :=
  ∀ {s x t}, f.run s = .ok (x,t) → t = s

private theorem retQuery {a : α} : Query (pure a) := by
  intro s x t h; cases h; rfl

private theorem seqQuery {f : M α} {k : α → M β} (first : Query f)
    (next : ∀ x, Query (k x)) : Query (f >>= k) := by
  intro s x t h
  obtain ⟨a,u,run,last⟩ := bindRun h
  exact (next a last).trans (first run)

private theorem loopQuery {xs : List α} {init : β} {step : α → β → M (ForInStep β)}
    (h : ∀ a c, Query (step a c)) : Query (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; apply retQuery
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply seqQuery (h _ _)
    intro n; cases n
    · apply retQuery
    · apply ih

private theorem headsQuery (t : Check.Ty) : Query (Check.heads t) := by
  intro s v u run
  cases t <;> unfold Check.heads at run <;>
    simp only [Check.structFields,Check.variantCtors,Check.defOf,StateT.run_bind,
      StateT.run_get,pure_bind,StateT.run_pure] at run
  all_goals
    repeat' first
      | (cases run; rfl)
      | split at run
      | simp only [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run

private theorem uncoveredQuery (n : Nat) ts rows : Query (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows with
  | zero =>
    rw [Check.uncoveredAt.eq_def]
    intro s x t h; contradiction
  | succ n ih =>
    rw [Check.uncoveredAt.eq_def]
    dsimp only
    cases ts
    · apply retQuery
    dsimp only
    split
    · exact seqQuery (ih _ _) (fun _ => retQuery)
    apply seqQuery (headsQuery _)
    intro hs; cases hs
    · exact seqQuery (ih _ _) (fun _ => retQuery)
    apply seqQuery
    · apply loopQuery
      intro h acc
      apply seqQuery (ih _ _)
      intro w; cases w <;> apply retQuery
    · rintro ⟨x,_⟩; cases x <;> apply retQuery

theorem missingState {t ps b x m} (ok : (Check.missing t ps).run b = .ok (x,m)) : m = b :=
  seqQuery (uncoveredQuery _ _ _) (fun _ => retQuery) ok

/-- A failed constructor lookup binds precisely the checker's path text.
In particular the empty path and a singleton empty identifier agree. -/
theorem guardName {c : Cx} {p : _root_.Surface.Path} {t : Check.Ty} {s : Span}
    {Φ : FnTyEnv} {τ : Ty} {v : Open Φ τ} {n : Nat}
    (miss : ctorOf c t p = .ok none) (short : p.segments.length ≤ 1) :
    matchPat .testing (n+1) c (.mk (.path p) s) t τ v = .ok
      ⟨trueO,true,[⟨c.name (Check.pathText p),τ,v⟩],c.bind (Check.pathText p)⟩ := by
  rw [matchPat.eq_def]
  simp only [miss,Bind.bind,Except.bind]
  match h : p.segments with
  | [] | [_] => rfl
  | _ :: _ :: _ => simp [h] at short

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
