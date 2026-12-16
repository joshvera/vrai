import Pipeline.Surface.Tr.Preservation.Source
import Pipeline.Surface.Tr.Cx

/-! Experimental F0019 / #249. First match is a decision about syntax.
The result of executing a selected body never enters this decision. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.FirstMatch
open _root_.Surface

/-- Nullary paths, qualified or bare, with optional final wildcard. Keep one proof
obligation per written body, even when a name occurs more than once. -/
inductive Arms (s : Schema) (owner : String) (P : SExpr → Prop) : List String → List Arm → Prop
  | done : Arms s owner P [] []
  | wild {tags} {e : SExpr} {sp outer : Span} (body : P e) :
      Arms s owner P tags [.mk (.mk .wild sp) e outer]
  | named {tags : List String} {p : Path} {x : Ident} {e : SExpr} {sp outer : Span} {rest : List Arm}
      (resolved : constructor s p (some (.tag owner)) = some (.tag owner))
      (last : p.segments.getLast? = some x) (body : P e)
      (later : Arms s owner P (tags.filter (· != x.text)) rest) :
      Arms s owner P tags (.mk (.mk (.path p) sp) e outer :: rest)

variable {s : Schema} {owner : String} {P : SExpr → Prop} {tags : List String} {arms : List Arm}

/-- Both searches stop at the same first body, independently of constructor
order in the type declaration and without any distinctness premise on arms. -/
theorem Arms.select (h : Arms s owner P tags arms) (tag : String) (fuel : Nat)
    (mem : tag ∈ tags) :
    ∃ e, selectArm s owner tag arms = some e ∧
      ctorArm tag [] (fuel+1) arms = .ok ([],e) ∧ P e := by
  induction h with
  | done => cases mem
  | wild body => exact ⟨_,rfl,rfl,body⟩
  | @named tags p x e sp outer rest resolved last body later ih =>
    by_cases eq : x.text = tag
    · refine ⟨e,?_,?_,body⟩
      · have same : (SortTy.tag owner == SortTy.tag owner) = true := by
          change (owner == owner) = true
          simp
        simp [selectArm, resolved, last, eq, guard, same]
      · simp [ctorArm, patBinds, last, eq]; rfl
    · obtain ⟨b,src,dst,hb⟩ := ih (by simp [mem,Ne.symm eq])
      refine ⟨b,?_,?_,hb⟩
      · simpa [selectArm, List.findSome?_cons, resolved, last, eq, guard] using src
      · simpa [ctorArm, patBinds, last, eq, Except.pure, pure] using dst

end Pipeline.Surface.Tr.Fragment.Preservation.FirstMatch
