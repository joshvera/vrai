import Pipeline.Surface.Tr.Whole.Records.BodyArgumentSlots

/-! F0019, #440. A specialized call records either a constructor or a
function. Its type name alone never selects an action predicate. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St M Res V)
open BodyLimits (ScanCx resolved)
open BodyHistory BodyHistory.Pass PathVisit

namespace Specialized
variable {b a z : St} {s sp : Span} {d : Nat} {p : _root_.Surface.Path}
  {ts : List TypeExpr} {mem : Ident} {args : List Arg} {c : ScanCx}

inductive Target : Res → Prop where
  | fn {key : String} : Target (.fn key)
  | ctor : Target (.ctor t i)

def Writes (sp : Span) (f : M V) : Prop :=
  ∀ {b v z}, f.run b = .ok (v,z) →
    ∃ a r, Progress true b a ∧ Target r ∧ (Check.noteRes sp r).run a = .ok ((),z)

private theorem before {α} {f : M α} {k : α → M V} (safe : Pass.Safe f)
    (rest : ∀ x, Writes sp (k x)) : Writes sp (f >>= k) := by
  intro b v z run
  obtain ⟨x,_,left,right⟩ := bindRun run
  obtain ⟨_,_,pre,hit⟩ := rest x right
  exact ⟨_,_,(safe.progress left).trans pre,hit⟩

private theorem found {r : Res} {v : V} (hit : Target r) :
    Writes sp (Check.noteRes sp r >>= fun _ => pure v) := by
  intro b v z run
  obtain ⟨_,_,note,done⟩ := bindRun run
  cases done
  exact ⟨_,_,.refl _,hit,note⟩

set_option maxHeartbeats 900000 in
theorem writes {w} :
    Writes p.span (Check.callExprAt (d+1) (.mk (.genericPath p ts (some mem)) sp) args w s) := by
  rw [Check.callExprAt.eq_def]
  dsimp only [Expr.k,Expr.sp]
  have _ih := Pass.step d
  repeat' first
    | solve | intro b v z h; contradiction
    | refine found (by constructor)
    | apply before
      · checker_effect
      intro x
    | split
  done

end Specialized

/-- After the body, both the intrinsic and the full value check retain
the resolution owner through the final type and coercion writes. -/
theorem ValueRun.afterBody {b a z : St} {d : Nat} {e w v}
    (run : ValueRun d b e w z)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,a)) :
    Progress true a z ∧ owner z = owner a := by
  have inner : ∀ {u r}, (Check.exprInnerAt (d+1) e w).run b = .ok (r,u) →
      Progress true a u ∧ owner u = owner a := by
    intro u r visit
    obtain ⟨_,raw⟩ := BodyExpr.innerRun visit
    rw [body] at raw
    cases raw
    have same := visit
    rw [Check.exprInnerAt.eq_def] at visit
    dsimp -zeta only at visit
    obtain ⟨_,_,hit,last⟩ := bindRun visit
    rw [body] at hit
    cases hit
    have eq := innerOwner body same
    exact ⟨Pass.Safe.progress (by checker_effect) last,eq⟩
  obtain ⟨_,full | raw⟩ := run
  · rw [Check.exprAt] at full
    obtain ⟨_,_,first,last⟩ := bindRun full
    obtain ⟨pre,eq⟩ := inner first
    exact ⟨pre.trans ((Pass.Safe.expectedV _ _ _).progress last),(expectedOwner last).trans eq⟩
  exact inner raw

/-- Recover dispatch from the resolution table even when the two
type observations disagree. No type lookup is justified by this fact. -/
def ResolutionRoot (c : ScanCx) (e : Expr) : Prop :=
  ∃ d b w z, ValueRun d b e w z ∧ b.cur = c.unit ∧ During z c.st ∧ z.record = true ∧
    ((z.inMono || z.synthetic) = true → z.within = some c.key) ∧
    ((z.inMono || z.synthetic) = false → NoOverlap c z)

theorem RootRecording.resolution {c e} (ok : RootRecording c e) : ResolutionRoot c e := by
  obtain ⟨_,_,_,_,run,_,_,unit,later,active,stable,free,_⟩ := ok.visit
  exact ⟨_,_,_,_,run,unit,later,active,fun special => (stable.1 special).1,free⟩

namespace Specialized
variable {s sp : Span} {p : _root_.Surface.Path}
  {ts : List TypeExpr} {mem : Ident} {args : List Arg} {c : ScanCx}

/-- A computed bound can precede later declarations. Recover dispatch
from the resolution history alone, without requiring a fixed registry. -/
theorem targetAfter {w}
    (run : ValueRun d b (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s) w z)
    (unit : b.cur = c.unit) (later : ResFrame z c.st) (active : z.record = true)
    (withinKey : (z.inMono || z.synthetic) = true → z.within = some c.key)
    (free : (z.inMono || z.synthetic) = false → NoOverlap c z)
    (clean : BodyLimits.Failure.resolutionClash c p.span = false) :
    ∃ r, resolved c p.span = some r ∧ Target r := by
  obtain ⟨_,_,body,_⟩ := run.body
  obtain ⟨post,mode⟩ := run.afterBody body
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    cases d with
    | zero => rw [Check.callExprAt] at body; contradiction
    | succ d =>
      obtain ⟨a,r,pre,form,note⟩ := writes body
      have ownerEq := Prod.mk.inj (mode.trans (resOwner note))
      have on := ((Pass.Safe.noteRes _ _).progress (b := true) note).record.symm.trans
        (post.record.symm.trans active)
      refine ⟨r,PathVisit.selected (a := a) ?_
        (atRecordedSite free note on post.during.resolutions ownerEq.2 (pre.cur.trans unit)) clean,form⟩
      rw [← pre.cur.trans unit]
      split
      · rename_i special
        have within := ownerEq.1.symm.trans (withinKey (ownerEq.2.trans special))
        exact (ResFrame.specialized note on special within).later (post.resolutions.trans later)
      · exact (ResFrame.ordinary note on (Bool.eq_false_iff.mpr (by assumption))).later
          (post.resolutions.trans later)

theorem resolvedTarget
    (ok : ResolutionRoot c (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s))
    (clean : BodyLimits.Failure.resolutionClash c p.span = false) :
    ∃ r, resolved c p.span = some r ∧ Target r := by
  obtain ⟨d,b,w,z,run,unit,later,active,withinKey,free⟩ := ok
  exact targetAfter run unit later.resolutions active withinKey free clean

theorem committed
    (ok : RootRecording c (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s))
    (clean : BodyLimits.Failure.resolutionClash c p.span = false) :
    ∃ r, resolved c p.span = some r ∧ Target r :=
  resolvedTarget ok.resolution clean

theorem entered {name : Option Ident} {e : Expr} {w v}
    (body : (Check.exprBodyAt (d+1) (.mk (.call (.mk (.genericPath p ts (some mem)) sp)
      args) s) w).run b = .ok (v,z))
    (valid : Index.State (Index.extent b) b) (hit : Arg.mk name e ∈ args) :
    Conditions.Entered b z (.expr (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s)) e := by
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  cases d with
  | zero => rw [Check.callExprAt] at body; contradiction
  | succ d =>
    obtain ⟨_,pre,protect,trace⟩ := Arguments.generic body valid
    refine Arguments.entered (head := fun m => BodyLimits.Occurrence.visit m
      (.expr (.mk (.genericPath p ts (some mem)) sp))) ?_
      (fun _ => Slots.growsVisit) pre ?_ trace hit
    · intro m
      rw [BodyLimits.Occurrence.visit]
      dsimp only
      rw [← Arguments.walks]
      rfl
    intro k m away
    exact protect away.expr.ofExpr.2

theorem argument {name : Option Ident} {e : Expr}
    (ok : ValueRecording c (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s))
    (hit : Arg.mk name e ∈ args) : ValueRecording c e := by
  obtain ⟨_,_,_,_,_,body,_,reg⟩ := Operand.Region.body ok
  exact (entered body reg.valid hit).fromBody reg

theorem targetEdge {i k n child}
    (target : BodyLimits.Failure.resolutionClash c p.span = false →
      ∃ r, resolved c p.span = some r ∧ Target r)
    (edge : ChildEdge i (.job c n (.value (.mk (.call (.mk (.genericPath p ts (some mem)) sp)
      args) s))) k child) : i = k+1 ∧ Requirements.NamedChild c p args child := by
  generalize eq : ExprKind.call (.mk (.genericPath p ts (some mem)) sp) args = kind at edge
  cases edge with
  | compound _ need _ =>
    cases eq
    refine ⟨rfl,Requirements.genericChildren (n := valueBudget c n s) (s := s) (sp := sp)
      (ts := ts) (mem := mem) ?_ need⟩
    intro clean
    obtain ⟨_,hit,form⟩ := target clean
    cases form with
    | fn => exact .inl ⟨_,hit⟩
    | ctor => exact .inr ⟨_,_,hit⟩
  | branch other | operand other | path other => cases other <;> contradiction
  | entry =>
    rename_i lit _
    cases lit with
    | values shape => cases shape <;> contradiction
    | pairs => contradiction
  | member | record => contradiction

theorem resolvedEdge {i k n child}
    (ok : ResolutionRoot c (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s))
    (edge : ChildEdge i (.job c n (.value (.mk (.call (.mk (.genericPath p ts (some mem)) sp)
      args) s))) k child) : i = k+1 ∧ Requirements.NamedChild c p args child :=
  targetEdge (resolvedTarget ok) edge

theorem edgeOf {i k n child}
    (ok : RootRecording c (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s))
    (edge : ChildEdge i (.job c n (.value (.mk (.call (.mk (.genericPath p ts (some mem)) sp)
      args) s))) k child) : i = k+1 ∧ Requirements.NamedChild c p args child :=
  resolvedEdge ok.resolution edge

end Specialized
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
