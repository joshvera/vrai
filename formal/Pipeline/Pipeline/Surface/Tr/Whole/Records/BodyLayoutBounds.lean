import Pipeline.Surface.Tr.Whole.Records.BodyKeys
import Pipeline.Surface.Tr.Whole.Records.BodyHistory

/-! F0019, #440. What an actual checked interval commits at the point
of construction, including reused endpoint keys. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)

variable {s t : St} {e : Expr} {d : Nat} {dec : Bool} {key : String}

private def ReadOnly {α : Type} (f : M α) : Prop :=
  ∀ {s t a}, f.run s = .ok (a,t) → t = s

private theorem ReadOnly.bind {α β : Type} {x : M α} {f : α → M β}
    (h : ReadOnly x) (k : ∀ a, ReadOnly (f a)) : ReadOnly (x >>= f) := by
  intro s t a run
  obtain ⟨b,u,r,tail⟩ := bindRun run
  exact (k b tail).trans (h r)

private theorem ReadOnly.get : ReadOnly (get : M St) := by intro s t a h; cases h; rfl
private theorem ReadOnly.ret {α : Type} (a : α) : ReadOnly (pure a) := by intro s t b h; cases h; rfl

private theorem qualify (p : _root_.Surface.Path) : ReadOnly (Check.qualify p) := by
  unfold Check.qualify Check.scopedPath
  repeat' first | apply ReadOnly.get | apply ReadOnly.ret | apply ReadOnly.bind | split | intro

private theorem text (d : Nat) (e : Expr) : ReadOnly (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;> rw [Check.boundText.text]
  all_goals repeat' first | assumption | apply qualify | apply ReadOnly.ret | apply ReadOnly.bind | split | intro

private theorem display (e : Expr) (dec : Bool) : ReadOnly (Check.boundText e dec) := by
  unfold Check.boundText
  repeat' first | apply text | apply ReadOnly.ret | apply ReadOnly.bind | split | intro

/-- The value check runs in a fresh constant body. Rendering the
display name leaves exactly its post-state for recordBound. -/
theorem endpointWrite
    (run : (Check.boundConstAt (d+1) e dec).run s = .ok (key,t)) :
    ∃ v post name,
      (Check.withBody (Check.freshBody (.const false))
        (Check.exprAt d e (some .int))).run s = .ok (v,post) ∧
      Check.recordBound post (Check.boundPayload e post.cur dec) name = .ok (key,t) := by
  rw [Check.boundConstAt.eq_def] at run
  dsimp only at run
  obtain ⟨v,post,checked,rest⟩ := bindRun run
  refine ⟨v,post,?_⟩
  split at rest <;> obtain ⟨name,b,named,rest⟩ := bindRun rest
  all_goals
    have same : b = post := by first | exact display _ _ named | cases named; rfl
    subst b
    rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
    obtain ⟨⟨k,z⟩,y,write,last⟩ := bindRun rest
    cases last
    refine ⟨name,checked,?_⟩
    generalize Check.boundPayload e post.cur _ = b at write ⊢
    cases h : Check.recordBound post b name with
    | error => rw [h] at write; contradiction
    | ok pair => rw [h] at write; cases write; rfl

theorem endpointPresent
    (run : (Check.boundConstAt d e dec).run s = .ok (key,t)) :
    ∃ x u adjust, t.boundExprs.get? key = some (x,u,adjust) ∧ (dec = false → adjust = false) := by
  cases d with
  | zero => rw [Check.boundConstAt.eq_1] at run; contradiction
  | succ d =>
    obtain ⟨v,post,name,_,write⟩ := endpointWrite run
    obtain ⟨⟨x,u,adjust⟩,hit,_,adj⟩ := (BodyLimits.recordBound_preserves write).1
    exact ⟨x,u,adjust,hit,by rintro rfl; simpa [Check.boundPayload] using adj⟩

/-- A shared index keeps the original expression, unit and adjustment.
A different index leaves the lookup untouched. -/
theorem retainedByWrite {old : String} {b previous : Check.BoundPayload} {name : String}
    (write : Check.recordBound s b name = .ok (key,t))
    (hit : s.boundExprs.get? old = some previous) :
    t.boundExprs.get? old = some previous := by
  by_cases same : old = key
  · subst old
    unfold Check.recordBound at write
    dsimp only at write
    repeat' first | split at write | contradiction | cases write
    · exact hit
    · rename_i miss
      rw [miss] at hit
      contradiction
  exact ((BodyLimits.recordBound_preserves write).2.1 old same).1.trans hit

private theorem missingBeforeWrite {old : String} {b : Check.BoundPayload} {name : String}
    (write : Check.recordBound s b name = .ok (key,t))
    (missing : t.boundExprs.get? old = none) : s.boundExprs.get? old = none := by
  cases hit : s.boundExprs.get? old with
  | none => rfl
  | some _ => exact nomatch (missing.symm.trans (retainedByWrite write hit))

theorem intervalWrites {lo hi inclusive sp l h}
    (run : (Check.tyAt (d+1) (.mk (.range lo hi inclusive) sp)).run s = .ok (.range l h,t)) :
    ∃ mid, (Check.boundConstAt d lo false).run s = .ok (l,mid) ∧
      (Check.boundConstAt d hi (!inclusive)).run mid = .ok (h,t) := by
  rw [Check.tyAt.eq_def] at run
  dsimp only at run
  obtain ⟨_,mid,left,rest⟩ := bindRun run
  obtain ⟨_,_,right,last⟩ := bindRun rest
  cases last
  exact ⟨mid,left,right⟩

/-- The upper endpoint is present. For a missing lower endpoint,
localize the loss to the upper expression, before name rendering and
before the second write. -/
theorem intervalMissing {lo hi inclusive sp l h}
    (run : (Check.tyAt (d+1) (.mk (.range lo hi inclusive) sp)).run s = .ok (.range l h,t))
    (side : key ∈ [l,h]) (missing : t.boundExprs.get? key = none) :
    key = l ∧ l ≠ h ∧ ∃ mid x u v post,
      mid.boundExprs.get? l = some (x,u,false) ∧
      (Check.withBody (Check.freshBody (.const false))
        (Check.exprAt (d-1) hi (some .int))).run mid = .ok (v,post) ∧
      post.boundExprs.get? l = none := by
  obtain ⟨mid,left,right⟩ := intervalWrites run
  obtain ⟨_,_,_,upper,_⟩ := endpointPresent right
  have ne : key ≠ h := by rintro rfl; rw [upper] at missing; contradiction
  have eq : key = l := (List.mem_cons.mp side).resolve_right (by simpa using ne)
  subst key
  obtain ⟨x,u,adj,lower,exactLower⟩ := endpointPresent left
  cases exactLower rfl
  cases d with
  | zero => rw [Check.boundConstAt.eq_1] at right; contradiction
  | succ d =>
    obtain ⟨v,post,_,expr,write⟩ := endpointWrite right
    exact ⟨rfl,ne,mid,x,u,v,post,lower,expr,missingBeforeWrite write missing⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
