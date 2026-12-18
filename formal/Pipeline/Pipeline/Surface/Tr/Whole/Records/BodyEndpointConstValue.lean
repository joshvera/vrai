import Pipeline.Surface.Tr.Whole.Records.BodyEndpointConstType

/-! F0019, #440. The second constant pass visits each assigned expression
in its supplying unit. Keep the exact visit that filled the slot, including
both sides of the schedule and the restoration of the caller's body. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory
open _root_.Surface.Check (St)
open ConstantRows (checkValue entering Visit)

variable {s z st : St} {u : Nat} {t : Span} {k : String} {row : Check.ConstDef} {x : Expr}
  {g : Graph} {m : String} {hist : History g m st} {p : Phases hist}
  {rs : BodyLimits.RequestRoots st}

theorem Written.checkValue (hit : Written u t s z)
    (run : (checkValue s k).run s = .ok ((),z)) :
    ∃ row x, s.consts.get? k = some row ∧ row.value = some x ∧
      ∃ v b, (Check.expr x (some (s.constTys.get! k))).run (entering s row) = .ok (v,b) ∧
        Written u t (entering s row) b ∧ z = {b with cur := s.cur, body := s.body} := by
  cases val : (s.consts.get! k).value with
  | none =>
    simp only [ConstantRows.checkValue,val] at run
    cases run
    exact (hit.changed rfl).elim
  | some x =>
    rw [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_get!_getElem?,
      ← Std.HashMap.get?_eq_getElem?] at val
    cases found : s.consts.get? k with
    | none => rw [found] at val; contradiction
    | some row =>
      rw [found] at val
      obtain ⟨v,b,inside,rfl⟩ := ConstantRows.expression found val run
      exact ⟨row,x,rfl,val,v,b,inside,⟨hit.1,hit.2⟩,rfl⟩

/-- Locate the visit by the transition at the watched address, not by
looking up the first occurrence of the key in a second traversal. -/
theorem Passes.constantValueWriter (h : Passes st z) (hit : Written u t h.typed z) :
    ∃ k row x, row.value = some x ∧ ∃ v : Visit st z k row x,
      v.start = h.specs ∧ v.middle = h.typed ∧ Written u t (entering v.before row) v.after := by
  obtain ⟨ls,key,rs,a,_,order,pre,run,write,post⟩ := scheduled h.valuePass hit
  obtain ⟨r,e,found,val,out,b,checked,used,rfl⟩ := write.checkValue run
  exact ⟨key,r,e,val,⟨h.specs,h.typed,a,b,ls,rs,out,h.headers,order,h.typePass,pre,
    found,checked,post⟩,rfl,rfl,used⟩

/-- The assignment can be inline, supplied by the selected model or
passed through an import. Only a skip in that same unit protects the
watched address. Nested declaration visits may switch units again. -/
structure AssignmentWrite (p : Phases hist) (u : Nat) (t : Span)
    (v : Visit st p.declared k row x) : Prop where
  found : st.consts.get? k = some row
  assigned : row.value = some x
  source : row.valueUnit < st.units.size ∧ ∃ i ∈ st.units[row.valueUnit]!.file.items,
    ConstantRows.Assignment st.units[row.valueUnit]!.pre x i k
  write : Written u t (entering v.before row) v.after
  visited : row.valueUnit = u → ¬ Skipped x t (entering v.before row) v.after

theorem AssignmentWrite.notSkippedChild {a b e} {v : Visit st p.declared k row x}
    (h : AssignmentWrite p u t v) (unit : row.valueUnit = u)
    (child : StatementSlot.Slice (entering v.before row) v.after x a b e) :
    ¬ Skipped e t a b :=
  fun skip => h.visited unit (skip.under child)

/-- Account for both tables at the end of setup. For an occupied
ordinary slot, separate pre-assignment endpoints from actual RHS visits. -/
theorem declarationWrites (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (u : Nat) (t : Span) :
    PrefixEmpty p.declared u t ∨
    (∃ n a b e adj, n < checkDepth ∧ EndpointWrite u t a b n e adj) ∨
    ∃ k row x, ∃ v : Visit st p.declared k row x, AssignmentWrite p u t v := by
  by_cases empty : p.declared.tyAt.get? (u,t.lo,t.hi) = none
  · exact .inl (.ofPlain p empty)
  obtain ⟨h⟩ := passes p
  by_cases cold : h.typed.tyAt.get? (u,t.lo,t.hi) = none
  · obtain ⟨name,r,e,val,v,_,_,hit⟩ := h.constantValueWriter (u := u) (t := t) ⟨cold,empty⟩
    have final : st.consts.get? name = some r := by
      rw [v.later.constants,(((Pass.step checkDepth).exprAt _ _).progress (b := true) v.run).constants]
      exact v.lookup
    refine .inr (.inr ⟨name,r,e,v,final,val,v.location val,hit,?_⟩)
    rintro rfl skip
    exact empty (v.skipped selected val skip).1.plain
  exact .inr (.inl (h.beforeValues cold))

/-- Both sources now supply a full expression run with valid indices
and the expected type from the actual checker entry. -/
theorem expressionWriter (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (used : p.declared.tyAt.get? (u,t.lo,t.hi) ≠ none) :
    ∃ n a b e want v, n ≤ checkDepth ∧ Valid a ∧ Index.Good (Index.extent a) want ∧
      (Check.exprAt n e want).run a = .ok (v,b) ∧ Written u t a b := by
  rcases declarationWrites p selected u t with empty | ⟨_,_,_,_,_,lt,_,_,_,_,ok,run,hit,_⟩ |
      ⟨_,_,_,v,h⟩
  · exact (used empty.plain).elim
  · exact ⟨_,_,_,_,_,_,Nat.le_of_lt lt,ok,Index.Good.some (Index.Nominal.scalar trivial),run,hit⟩
  exact ⟨checkDepth,_,_,_,_,_,Nat.le_refl _,v.indices.1,v.indices.2,v.run,h.write⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
