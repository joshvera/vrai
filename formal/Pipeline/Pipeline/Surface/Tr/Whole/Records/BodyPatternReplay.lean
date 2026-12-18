import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdered

/-! F0019, #440. A later alternative is checked against the names
exported by the first. Dropping this test preserves a successful run,
including its final checker state. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory

namespace PatternReplay

def Keeps {α} (a b : M α) := ∀ ⦃s z : St⦄ ⦃x : α⦄, a.run s = .ok (x,z) → b.run s = .ok (x,z)

variable {α β : Type}

theorem same {a : M α} : Keeps a a := fun _ _ _ h => h

theorem failed {a : M α} {sp msg} : Keeps (Check.err sp msg) a := by
  intro _ _ _ h
  contradiction

theorem seq {a b : M α} {f g : α → M β} (head : Keeps a b)
    (rest : ∀ x, Keeps (f x) (g x)) : Keeps (a >>= f) (b >>= g) := by
  intro s z x run
  obtain ⟨y,u,h,t⟩ := bindRun run
  rw [StateT.run_bind,head h,okBind]
  exact rest y t

theorem items {xs : List α} {f g : α → M β} (item : ∀ x, Keeps (f x) (g x)) :
    Keeps (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact same
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons]
    exact seq (item x) fun _ => seq ih fun _ => same

theorem loop {xs : List α} {v : β} {f g : α → β → M (ForInStep β)}
    (item : ∀ x a, Keeps (f x a) (g x a)) :
    Keeps (forIn xs v f) (forIn xs v g) := by
  induction xs generalizing v with
  | nil => exact same
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply seq (item x v)
    intro next
    cases next
    · exact same
    exact ih
/-- Only the path case inspects the bound list. All other cases pass
it to child checks or install the first branch's own bindings. -/
theorem erase {d : Nat} {q : Pattern} {t : Check.Ty} {names : Option (List (String × Check.Ty))} :
    Keeps (Check.patternAt d q t names) (Check.patternAt d q t none) := by
  induction d generalizing q t names with
  | zero => simp only [Check.patternAt.eq_def]; exact same
  | succ d ih =>
    obtain ⟨kind,sp⟩ := q
    cases kind <;> simp only [Check.patternAt.eq_def (depth := d+1)]
    all_goals
      with_reducible repeat' first
        | exact same
        | exact failed
        | exact ih
        | (refine seq ?_ (fun x => ?_))
        | (refine items (fun x => ?_))
        | (refine loop (fun x a => ?_))
        | split
        | (dsimp only)

theorem known {d : Nat} {q : Pattern} {t : Check.Ty} {a : Cx}
    {names : Option (List (String × Check.Ty))} {b z : St} {pat}
    (reg : BodyStmt.Guard.Registry a.st)
    (state : Index.State (Index.extent b) b) (valid : Index.Good (Index.extent b) t)
    (run : (Check.patternAt d q t names).run b = .ok (pat,z))
    (unit : b.cur = a.unit) (later : Pass.Tables z a.st)
    (ready : a.unit < a.st.units.size ∧ a.st.opaqueTys = []) :
    PatternKnown a q t :=
  (BodyStmt.Guard.orderedFacts reg state valid (erase run) unit later).2 ready

end PatternReplay

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
