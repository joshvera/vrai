import Pipeline.Surface.Tr.FragmentBranchRun
import Pipeline.Surface.Tr.FragmentTypedAdvance

/-! # Experimental F0019 / #248, carry segmented writes through the predicate body -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Branch
open _root_.Surface _root_.Surface.Check Variant

variable {s : Schema} {h : Header} {base : St} {o : String} {sel : Bool} {e : SExpr}
  {ρ : Env} {ps ws : List Mark} {n : Nat}

theorem Value.prepared (v : Value s 15 sel o e ρ ps ws n) :
    Scoped.Prepared base s h ρ o sel e ps ws n :=
  ⟨fun a => v.probe a (by decide),fun pos a fuel => v.run pos a fuel⟩

def close (h : Header) (sp : Span) (st : St) := saveType st (headerKey h) sp .bool

theorem framed_close (h sp) : Framed (fun _ => close h sp) := by
  constructor
  · intro ps sc st
    unfold close saveType IntLet.inScope
    simp only
    split <;> rfl
  · intro ps st
    unfold close saveType
    split <;> rfl

theorem compared (base s h o l r sp) :
    Ends base s h o (Equal s l r o) (.mk (.binary .eq l r) sp)
      (some .bool) .bool (close h sp) := by
  rintro ρ ps ws n p st d ⟨xs,us,ys,vs,i,j,left,right,rfl,rfl,rfl⟩ pos a fuel
  exact Scoped.compare_ready left.prepared right.prepared pos a fuel

theorem advance (kind : h.2.kind = .fn) (plan : Plan s h ps ws) :
    Advance s h (After h (Final h ps)) := by
  obtain ⟨ss,l,r,sp,outer,o,n,shape,chain,lim⟩ := plan
  apply advance_block kind shape (fun base st => close h sp (replay base h ws st))
  intro base k p st loc a
  have initial : Runs base s h (Value s 16 false) := by
    intro _ _ _ _ _ _ _ _ _ value pos ctx fuel
    obtain ⟨both,own,_,out⟩ := value.run pos ctx fuel
    exact ⟨both.1,own,out⟩
  obtain ⟨run,_,root,out⟩ := chain.block loc a (d := 99992) (by omega)
    initial (framed_close h sp) (compared base s h o l r sp) outer
  exact ⟨run,root,out⟩

end Pipeline.Surface.Tr.Fragment.TypedChain.Branch
