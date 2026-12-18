import Pipeline.Surface.Tr.Whole.Records.BodyStmtIfSchedule

/-! F0019, #440. Index a condition and its then-block by row number.
The final slot ties the block result to the input of the sibling join. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLayout.Conditions
open BodyHistory (bindRun)

variable {b u z : St} {Γ : TyEnv} {c : Cx} {d i : Nat} {v : V}
  {w : Option Check.Ty} {last : SExpr} {rows : Array Row} {sites : Array Span}
  {a out : Acc} {prior : Option V} {is : List Nat}

inductive Arm (d : Nat) (b : St) (rows : Array Row) (w : Option Check.Ty)
    (i : Nat) (a : Acc) (m : St) : St → Option Check.Ty → V → St → Prop where
  | usual {y t} (empty : a.2.2[i]!.isNone = true)
      (run : (Check.blockAt d rows[i]!.2 a.1).run m = .ok (y,t)) :
      Arm d b rows w i a m m a.1 y t
  | early {y t} (seek : Seek b rows w (some i)) (hit : a.2.2[i]! = some y)
      (run : (Check.blockAt d rows[i]!.2 none).run b = .ok (y,t)) :
      Arm d b rows w i a m b none y t

structure RowAt (d : Nat) (b : St) (rows : Array Row) (last : SExpr) (w : Option Check.Ty)
    (i : Nat) (y : V) where
  prior : Option V
  rest : List Nat
  acc : Acc
  before : St
  pre : Prefix d b rows last w prior (i::rest) acc before
  x : V
  m : St
  test : (Check.exprAt d rows[i]!.1 (some .bool)).run before = .ok (x,m)
  start : St
  hint : Option Check.Ty
  after : St
  arm : Arm d b rows w i acc m start hint y after

theorem RowAt.body (r : RowAt d b rows last w i v) :
    (Check.blockAt d rows[i]!.2 r.hint).run r.start = .ok (v,r.after) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,arm⟩ := r
  cases arm <;> assumption

theorem RowAt.frame (r : RowAt d b rows last w i v)
    (base : BodyExpr.Frame c.st b Γ c) : BodyExpr.Frame c.st r.start Γ c := by
  obtain ⟨_,_,_,_,pre,_,_,test,_,_,_,arm⟩ := r
  cases arm with
  | early => exact base
  | usual => exact (pre.frame base).transport (BodyExpr.exprPreserves test)

theorem Prefix.past (pre : Prefix d b rows last w prior is a u) (lt : i < rows.size)
    (past : i ∉ is) : ∃ y, a.2.2[i]! = some y ∧ Nonempty (RowAt d b rows last w i y) := by
  induction pre with
  | first => exact (past (List.mem_range.mpr lt)).elim
  | @next j js acc before x m next z pre test step ih =>
    obtain ⟨_,size,each⟩ := pre.pending
    have bound : i < acc.2.2.size := size.symm ▸ lt
    by_cases eq : j = i
    · subst j
      cases step with
      | block absent run =>
        refine ⟨_,?_,⟨⟨_,_,_,_,pre,_,_,test,_,_,_,.usual absent run⟩⟩⟩
        unfold save
        split <;> simp [bound]
      | skip hit =>
        obtain ⟨seek,y,t,run,slot⟩ := (each i List.mem_cons_self).2 hit
        exact ⟨y,slot,⟨⟨_,_,_,_,pre,_,_,test,_,_,_,.early seek slot run⟩⟩⟩
    obtain ⟨y,slot,atRow⟩ := ih (by simp [Ne.symm eq,past])
    refine ⟨y,?_,atRow⟩
    cases step with
    | skip => exact slot
    | block =>
      have same : ∀ v, (save acc j v).2.2[i]! = acc.2.2[i]! := by
        intro v
        unfold save
        split <;> simp [bound,eq]
      exact (same _).trans slot

theorem Prefix.earlyElse (pre : Prefix d b rows last w prior is a u)
    (hit : prior = some v) :
    Seek b rows w none ∧ (Check.needsContext last).run b = .ok (false,b) ∧
      ∃ t, (Check.exprAt d last none).run b = .ok (v,t) := by
  induction pre with
  | first init =>
    subst prior
    cases init with
    | final seek probe run => exact ⟨seek,probe,_,run⟩
  | next _ _ _ ih => exact ih

inductive LastAt (d : Nat) (b : St) (rows : Array Row) (last : SExpr) (w : Option Check.Ty)
    (out : Acc) (u : St) : Option V → St → Option Check.Ty → V → St → St → Prop where
  | usual {y t} (run : (Check.exprAt d last out.1).run u = .ok (y,t)) :
      LastAt d b rows last w out u none u out.1 y t t
  | early {y t} (seek : Seek b rows w none) (read : (Check.needsContext last).run b = .ok (false,b))
      (run : (Check.exprAt d last none).run b = .ok (y,t)) :
      LastAt d b rows last w out u (some y) b none y t u

structure Schedule (d : Nat) (b : St) (rows : Array Row) (sites : Array Span)
    (last : SExpr) (w : Option Check.Ty) (v : V) (z : St) where
  prior : Option V
  out : Acc
  loopEnd : St
  pre : Prefix d b rows last w prior [] out loopEnd
  before : St
  hint : Option Check.Ty
  final : V
  after : St
  joinStart : St
  alt : LastAt d b rows last w out loopEnd prior before hint final after joinStart
  join : (close sites out.2.1 out.2.2 final).run joinStart = .ok (v,z)

theorem schedule (run : (check d rows sites last w).run b = .ok (v,z)) :
    Nonempty (Schedule d b rows sites last w v z) := by
  obtain ⟨_,_,prior,init,done⟩ := start run
  unfold BodyLayout.Conditions.complete at done
  obtain ⟨_,_,loopRun,rest⟩ := bindRun done
  have pre := (Prefix.first init).finish loopRun
  cases prior with
  | none =>
    obtain ⟨_,_,lastRun,join⟩ := bindRun rest
    exact ⟨⟨_,_,_,pre,_,_,_,_,_,.usual lastRun,join⟩⟩
  | some val =>
    obtain ⟨_,_,skip,join⟩ := bindRun rest
    cases skip
    obtain ⟨seek,read,_,run⟩ := pre.earlyElse rfl
    exact ⟨⟨_,_,_,pre,_,_,_,_,_,.early seek read run,join⟩⟩

namespace Schedule

variable (h : Schedule d b rows sites last w v z)
include h

theorem atRow (lt : i < rows.size) :
    ∃ y, h.out.2.2[i]! = some y ∧ Nonempty (RowAt d b rows last w i y) :=
  h.pre.past lt (by simp)

theorem frame (base : BodyExpr.Frame c.st b Γ c) : BodyExpr.Frame c.st h.before Γ c := by
  obtain ⟨_,_,_,pre,_,_,_,_,_,alt,_⟩ := h
  cases alt with
  | usual => exact pre.frame base
  | early => exact base

theorem lastRun : (Check.exprAt d last h.hint).run h.before = .ok (h.final,h.after) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,alt,_⟩ := h
  cases alt <;> assumption

end Schedule

theorem fromBody {test yes no s}
    (run : (Check.exprBodyAt (d+2) (.mk (.if_ test yes (some no)) s) w).run b = .ok (v,z)) :
    ∃ rows sites last, Chain (.mk (.if_ test yes (some no)) s) rows.toList (s::sites.toList) last ∧
      Nonempty (Schedule d b rows sites last w v z) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨rows,sites,last,chain,checks⟩ :=
    checked (d := d) (c := test) (t := yes) (e := no) (sp := s) (w := w) run
  exact ⟨_,_,_,chain,schedule checks⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional