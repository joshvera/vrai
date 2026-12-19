import EwdInput

namespace F0029.Machine
open TypedTLA Pipeline

def Evidence.get {α : Type} {P : α → Type} :
    {xs : List α} → Evidence P xs → (i : Nat) → (h : i < xs.length) → P xs[i]
  | _ :: _,.cons d _,0,_ => d
  | _ :: _,.cons _ ds,i+1,h => ds.get i (Nat.lt_of_succ_lt_succ h)

-- Lower a resolved method from the stored derivation, including a
-- projection uncalled by the selected safety request.
theorem Checked.method_at (c : Checked g name) (i : Nat)
    (h : i < c.source.plan.methods.length) :
    let f := c.source.plan.methods[i]'h
    let d := c.proof.methods.get i h
    let e := d.emit c.source.size
    HasTypeM .empty (scope (Context.receiver c.source.plan.state) f.params).core e f.result.core ∧
      ∀ ρ, c.model.ev ρ e = f.body.eval c.source.size ρ := by
  let d := c.proof.methods.get i h
  exact ⟨d.typed,fun _ => d.preserves⟩

def Checked.Projects (c : Checked g name) (i : Nat) (key : String) (out : Shape) :=
  ∃ h : i < c.source.plan.methods.length,
    let f := c.source.plan.methods[i]'h
    let e := (c.proof.methods.get i h).emit c.source.size
    f.key = key ∧ f.params = [] ∧ f.result = out ∧
    HasTypeM .empty (Context.receiver c.source.plan.state).core e out.core ∧
    ∀ v, c.model.ev (Model.env v) e = f.body.eval c.source.size (Source.bind v)

theorem Checked.projects (c : Checked g name) (i : Nat) (h : i < c.source.plan.methods.length)
    (spec : let f := c.source.plan.methods[i]'h
            f.key = key ∧ f.params = [] ∧ f.result = out) : c.Projects i key out := by
  obtain ⟨typed,eval⟩ := c.method_at i h
  obtain ⟨name,params,ty⟩ := spec
  rw [congrArg (fun ps => (scope (Context.receiver c.source.plan.state) ps).core) params,
    congrArg Shape.core ty] at typed
  exact ⟨h,name,params,ty,typed,fun v => eval (Model.env v)⟩

end F0029.Machine

namespace F0029.Cohort.Ewd
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

theorem projection_preserved : ring4.Projects 4 "as_td" output :=
  ring4.projects 4 (by decide +kernel) (by decide +kernel)

#print axioms Checked.method_at
#print axioms projection_preserved
end F0029.Cohort.Ewd
