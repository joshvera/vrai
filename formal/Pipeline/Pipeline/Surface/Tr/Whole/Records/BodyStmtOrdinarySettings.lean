import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryFormula

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open BodyHistory (bindRun bindResult okBind)
open BodyHistory.Slots (Mode)
open BodyLimits.Occurrence

open _root_.Surface.Check (St M)
variable {k : Focus} {u : Nat}

abbrev Entries := List (String × Expr)

instance : Support (Entries × Nat × SpecItem) :=
  ⟨fun k a => Good (k.home a.2.1) a.1 ∧ Good (k.home a.2.1) a.2.2⟩
theorem Good.unpack {a : Entries} {s : SpecItem}
    (h : Good k (a,u,s)) : Good (k.home u) a ∧ Good (k.home u) s := h
theorem Good.pack {a : Entries} {s : SpecItem}
    (ha : Good (k.home u) a) (hs : Good (k.home u) s) : Good k (a,u,s) := ⟨ha,hs⟩

private def gather (file : Option String) (es : List ModelEntry) (init : Entries) : M Entries :=
  forIn es init fun e out => do
    let .set key v _ := e | return .yield out
    if !["init", "next", "fairness"].contains key.text then
      throw { file, span := key.span, msg := s!"a spec has init, next and fairness; {key.text} is a model's" }
    if (out.lookup key.text).isSome then throw { file, span := key.span, msg := s!"{key.text} is set twice" }
    return .yield (out ++ [(key.text, v)])

private theorem gathered {file es init b z out}
    (input : Good k es) (begin_ : Good k init)
    (run : (gather file es init).run b = .ok (out,z)) : z = b ∧ Good k out := by
  unfold gather at run
  induction es generalizing init with
  | nil => rw [List.forIn_nil] at run; cases run; exact ⟨rfl,begin_⟩
  | cons e es ih =>
    rw [List.forIn_cons] at run
    obtain ⟨eh,es'⟩ := Good.uncons input
    cases e <;> simp only [pure_bind] at run
    all_goals try exact ih es' begin_ run
    repeat' first | split at run | rw [throw_bind] at run | contradiction
    exact ih es' (Good.append begin_ (Good.cons ⟨trivial,eh⟩ Good.nil)) run

theorem seqSpec {β} [Support β] {sp : SpecItem} {f : Entries → M β}
    (h : Good (k.home u) sp) (next : ∀ es, Good (k.home u) es → Safe k (f es)) :
    Safe k (Check.specSettings sp u >>= f) := by
  intro s hs v t run
  obtain ⟨a,b,x,y⟩ := bindRun run
  rw [Check.specSettings,StateT.run_bind,StateT.run_get,pure_bind] at x
  obtain ⟨z,w,p,q⟩ := bindRun x
  cases q
  obtain ⟨rfl,good⟩ := gathered (file := some s.units[u]!.path) h.specEntries
    (Good.nil (α := String × Expr)) p
  exact next _ good hs y

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
