import Pipeline.Surface.Tr.Whole.Records.BodyReplayMember

/-! F0019, #440. A repeated conditional can infer its result from
different branches in the two passes. Join the visits by source part,
keeping the two expected types and scope changes independent. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx Problem)
open StatementSlot
variable {b a u z h q : St} {root x e : Expr} {c : ScanCx} {s : Span}
  {d i j n : Nat} {leaf : Child} {err : Problem} {w : Option Check.Ty}
  {rows : List Conditions.Row} {sites : List Span} {last : Expr}

namespace Conditions

theorem Probes.frame (pre : Probes b a) : Arguments.Frame b a := by
  induction pre with
  | nil => exact .refl _
  | more _ run ih => exact ih.trans (Arguments.frame (Pass.Safe.needsContext _)
      (fun {_} => Slots.Safe.needsContext _) run)

theorem Window.slice (part : Window b z (.expr root) a u (.expr x)) :
    Slice b z root a u x := by
  refine ⟨part.pre,part.post,PathVisit.inactiveOwner part.inactive,part.valid,?_⟩
  intro y cost
  obtain ⟨whole,proper,keep⟩ := part.lift (y := y) cost
  exact ⟨whole,proper _ rfl,keep⟩

theorem Entered.piece (entry : Entered b z (.expr root) x) (pre : Arguments.Frame h b)
    (full : ValueRun d h root w q) {v : V}
    (body : (Check.exprBodyAt d root w).run h = .ok (v,z)) : Piece h q root x := by
  obtain ⟨_,_,_,_,_,part,run,good⟩ := entry
  exact Piece.full ((part.slice.after pre).finish full body) run good

/-- The cursor is determined by syntax, independently of which
branch seeds type inference. -/
theorem Chain.unique {rs ss y} (one : Chain root rows sites last)
    (two : Chain root rs ss y) : rows = rs ∧ sites = ss ∧ last = y := by
  induction one generalizing rs ss y with
  | last final =>
    cases two with
    | last => exact ⟨rfl,rfl,rfl⟩
    | more => exact False.elim (final _ _ _ rfl)
  | more tail ih =>
    cases two with
    | last final => exact False.elim (final _ _ _ rfl)
    | more rest =>
      obtain ⟨rfl,rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl,rfl⟩

/-- For a block, select the tail and each let input while the
scope is still available. -/
def Contents (b z : St) (root : Expr) : Part → Prop
  | .expr y => Piece b z root y
  | .block (.mk ss t _) => Piece b z root t ∧ ∀ stmt ∈ ss,
      ∃ p ann y pos, stmt = .let_ p ann y pos ∧ BindingKnown p ∧ Piece b z root y

theorem Window.contents {p : Part} {m : Nat} {r : V} {v : V} {dest}
    (part : Window b z (.expr root) a u p)
    (run : (Part.run m dest p).run a = .ok (r,u)) (good : Index.Good (Index.extent a) dest)
    (pre : Arguments.Frame h b) (full : ValueRun d h root w q)
    (body : (Check.exprBodyAt d root w).run h = .ok (v,z)) : Contents h q root p := by
  cases p with
  | expr => exact Entered.piece ⟨_,_,_,_,_,part,run,good⟩ pre full body
  | block t =>
    obtain ⟨ss,x,s⟩ := t
    have all := (blockInputs (ss := ss) (t := x) (s := s) part.valid run good).under part
    refine ⟨all.1.piece pre full body,?_⟩
    intro stmt hit
    obtain ⟨_,_,_,_,eq,known,input⟩ := all.2 stmt hit
    exact ⟨_,_,_,_,eq,known,input.piece pre full body⟩

theorem branchContents {t} (valid : Index.State (Index.extent b) b)
    (good : Index.Good (Index.extent b) w)
    (run : ValueRun d b (.mk (.if_ x t (some e)) s) w z) :
    let root := Expr.mk (.if_ x t (some e)) s
    ∃ rows sites last, Chain root rows sites last ∧
      ∀ p ∈ parts rows ++ [Part.expr last], Contents b z root p := by
  obtain ⟨m,_,_,full,body,_⟩ := checkedBody run
  have check := body
  rw [Check.exprBodyAt.eq_def] at check
  simp only [Expr.k] at check
  cases m with
  | zero => rw [Check.ifExprAt] at check; contradiction
  | succ m =>
    obtain ⟨_,_,_,chain,run⟩ := checked check
    obtain ⟨_,_,_,pre,perm,visits,closing⟩ := arrange (.nil valid) good run
    refine ⟨_,_,_,chain,?_⟩
    intro p hit
    obtain ⟨_,_,_,_,_,part,seen,dest⟩ := selectVisit chain pre.valid perm visits closing hit
    exact part.contents seen dest pre.frame full body

theorem blockContents {t} (valid : Index.State (Index.extent b) b)
    (good : Index.Good (Index.extent b) w) (run : ValueRun d b (.mk (.block t) s) w z) :
    Contents b z (.mk (.block t) s) (.block t) := by
  obtain ⟨m,_,_,full,body,_⟩ := checkedBody run
  have check := body
  rw [Check.exprBodyAt.eq_def] at check
  simp only [Expr.k] at check
  exact (blockWindow (s := s) valid).contents (m := m) check good (.refl _) full body

end Conditions

namespace StatementSlot
open Conditions

def ReplayedBlock (c : ScanCx) : _root_.Surface.Block → Prop
  | .mk ss t _ => Replayed c t ∧ ∀ stmt ∈ ss,
      ∃ p ann y pos, stmt = .let_ p ann y pos ∧ BindingKnown p ∧ Replayed c y

theorem ReplayRegion.contents {p : Part} (reg : ReplayRegion c b u a z root)
    (one : Contents b u root p) (two : Contents a z root p) :
    match p with | .expr y => Replayed c y | .block t => ReplayedBlock c t := by
  cases p with
  | expr => exact reg.piece one two
  | block t =>
    obtain ⟨ss,t,s⟩ := t
    refine ⟨reg.piece one.1 two.1,?_⟩
    intro stmt hit
    obtain ⟨_,_,_,_,eq,known,left⟩ := one.2 stmt hit
    obtain ⟨_,_,_,_,other,_,right⟩ := two.2 stmt hit
    cases eq.symm.trans other
    exact ⟨_,_,_,_,eq,known,reg.piece left right⟩

theorem Replayed.conditional {t} (twice : Replayed c (.mk (.if_ x t (some e)) s)) :
    Conditions.Covered (Replayed c) (ReplayedBlock c) (.mk (.if_ x t (some e)) s) := by
  obtain ⟨_,_,_,_,_,_,_,_,first,second,good,dest,reg⟩ := twice
  obtain ⟨_,_,_,chain,left⟩ := branchContents reg.priorValid good first
  obtain ⟨_,_,_,other,right⟩ := branchContents reg.valid dest second
  obtain ⟨rfl,rfl,rfl⟩ := chain.unique other
  apply chain.coverage
  intro p hit
  cases p <;> exact reg.contents (left _ hit) (right _ hit)

theorem Replayed.block {t} (twice : Replayed c (.mk (.block t) s)) : ReplayedBlock c t := by
  obtain ⟨_,_,_,_,_,_,_,_,first,second,good,dest,reg⟩ := twice
  exact reg.contents (p := .block t) (blockContents reg.priorValid good first)
    (blockContents reg.valid dest second)

end StatementSlot
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
