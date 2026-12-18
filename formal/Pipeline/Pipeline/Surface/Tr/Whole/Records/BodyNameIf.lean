import Pipeline.Surface.Tr.Whole.Records.BodyNameBlock

/-! F0019, #440. A guard, a branch initializer and a final alternative
can each be checked before their source predecessors. Keep both slots
on the interval chosen by the checker's permutation. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open StatementSlot
open Operand (Single Pair)
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z h t : St} {e x y l r : Expr} {sp s : Span} {kind : ExprKind}
  {w : Option Check.Ty} {v : V} {d : Nat} {c : ScanCx}

open Conditions
open BodyStmt (binding values valuesCons)
variable {ss : List Stmt} {tail root : Expr} {q : _root_.Surface.Block}

variable {p : Part} {i n j : Nat} {leaf : Child} {err : BodyLimits.Problem}

theorem PartSlice.ofFrame (window : Window b z (.expr root) a u p)
    (protect : PartFrame true b z root a u p) : PartSlice b z root a u p := by
  refine ⟨window,?_⟩
  intro pos site
  obtain ⟨whole,cut⟩ := protect (pos := pos) site.cost
  refine ⟨whole,?_⟩
  intro k n eq room start
  obtain ⟨_,⟨m,paid⟩,around⟩ := cut n room
  obtain ⟨pre,post⟩ := around eq
  exact post (site.keep (n := m) eq paid (pre start))

theorem PartSlice.expr (part : PartSlice b z root a u (.expr x))
    (run : (Check.exprAt d x w).run a = .ok (v,u)) (dest : Index.Good (Index.extent a) w) :
    NamePiece b z root x := by
  refine NamePiece.full ⟨part.window.slice,?_⟩ run dest
  intro pos site
  exact part.names ⟨site.cost,site.keep⟩

theorem Quiet.probes (pre : Probes b a) : Quiet b a := by
  refine ⟨pre.frame,?_⟩
  intro k start
  induction pre with
  | nil => exact start
  | more _ run ih => exact (Slots.Safe.needsContext _ ih run).1

theorem conditionalInputs {P : Expr → Prop} {m : Nat}
    (body : (Check.exprBodyAt (m+1) (.mk (.if_ x q (some e)) s) w).run b = .ok (v,z))
    (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w)
    (lift : ∀ {y}, NamePiece b z (.mk (.if_ x q (some e)) s) y → P y) :
    Covered P (BlockInputs P) (.mk (.if_ x q (some e)) s) := by
  rw [Check.exprBodyAt.eq_def] at body
  simp only [Expr.k] at body
  cases m with
  | zero => rw [Check.ifExprAt] at body; contradiction
  | succ =>
    obtain ⟨_,_,_,chain,run⟩ := Conditions.checked body
    obtain ⟨_,_,_,pre,perm,visits,closing⟩ := arrange (.nil valid) good run
    apply chain.coverage
    intro p hit
    obtain ⟨_,_,_,_,_,window,part,dest,protect⟩ := selectFramed chain pre.valid perm visits closing hit
    have frame := PartSlice.ofFrame window protect
    have earlier := Quiet.probes pre
    cases p with
    | expr => exact lift ((frame.expr part dest).after earlier)
    | block => exact frame.inputs part dest (fun piece => lift (piece.after earlier))

theorem Framed.conditional (seen : Framed c (.mk (.if_ x q (some e)) s)) :
    Covered (Framed c) (BlockInputs (Framed c)) (.mk (.if_ x q (some e)) s) := by
  obtain ⟨m,_,_,_,_,body,valid,good,lift⟩ := seen.body
  exact conditionalInputs body valid good lift

theorem Framed.branchPath (seen : Framed c (.mk kind s)) (form : Conditions.Form kind)
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf) (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ Framed c y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  have endpoint : ∃ k, k < i ∧ Endpoint (Framed c) (BlockInputs (Framed c)) c j leaf k := by
    apply form.follow _ _ path gap
    · rintro t rfl; exact seen.block
    · rintro a t y rfl; exact seen.conditional
  obtain ⟨_,lt,hit⟩ := endpoint
  cases hit with
  | value input rest => exact ⟨_,_,_,lt,input,rest⟩
  | block inputs rest =>
    obtain ⟨_,_,_,less,input,more⟩ := inputs.descend rest gap
    exact ⟨_,_,_,Nat.lt_trans less lt,input,more⟩


/-- Reduce through arbitrary alternations of value scopes, conditionals,
operands and collection entries. At a named call the lookup itself
cannot be the terminal missing-record fault. -/
theorem Framed.branches {g : Graph} {m : String} {rs : BodyLimits.RequestRoots c.st}
    (seen : Framed c e) (hc : Check.checkModel g m true = .ok c.st)
    (selected : BodyLimits.roots c.st = .ok rs)
    (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ∃ k f y, k ≤ i ∧ Framed c y ∧ ¬ Conditions.Form y.k ∧ ¬ ValueOperands.Form y.k ∧
      (¬ ∃ l r, y.k = .binary .in_ l r) ∧ (¬ ∃ lit : CollectionLiteral, y.k = lit.kind) ∧
      ChildPath k (.job c f (.value y)) j leaf ∧
      ∀ {fn args loc}, y = .mk (.call fn args) loc →
        CompoundLookup c f (.call fn args) loc err → j < k := by
  induction i using Nat.strongRecOn generalizing e n with
  | ind i ih =>
    obtain ⟨_,_,⟨kind,pos⟩,le,hit,other,member,literal,rest,calls⟩ :=
      seen.collections hc selected path gap bad
    by_cases branch : Conditions.Form kind
    · obtain ⟨_,_,_,lt,child,tail⟩ := hit.branchPath branch rest gap
      have smaller := Nat.lt_of_lt_of_le lt le
      obtain ⟨_,_,_,bound,out⟩ := ih _ smaller child tail
      exact ⟨_,_,_,Nat.le_trans bound (Nat.le_of_lt smaller),out⟩
    exact ⟨_,_,_,le,hit,branch,other,member,literal,rest,calls⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
