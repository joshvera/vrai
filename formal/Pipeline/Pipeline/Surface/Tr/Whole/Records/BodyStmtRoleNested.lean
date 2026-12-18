import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleArms

/-! F0019, #440. Nested alias endpoints can themselves match on values.
Decrease checker depth through both the arms and recursive resolver calls. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
open _root_.Surface
open BodyHistory.RecordingFrame BodyHistory.Slots
open BodyLimits.Occurrence
open BodyExpr (armBody)

variable {c : Cx} {sp loc : Span} {k : Focus} {d u : Nat} {x e : SExpr}
  {arms : List _root_.Surface.Arm} {w : Option Check.Ty}

def Other (c : Cx) (sp : Span) (k : Focus) (d : Nat) : Prop :=
  ∀ i, i+4 < d → ∀ u (e : SExpr) w, Good (quiet k.key u) e →
    Good ((site c sp).home u) e → (∀ x arms, e.k ≠ .match_ x arms) →
    Intrinsic c sp (quiet k.key u) i e w

private theorem matchSites
    (away : Good ((site c sp).home u) (_root_.Surface.Expr.mk (.match_ x arms) loc)) :
    ∃ n, u = c.unit →
      ByRole.Apart sp (visit (n+2) (.expr (.mk (.match_ x arms) loc))) .pattern := by
  by_cases unit : u = c.unit
  · rcases away with bad | apart
    · contradiction
    obtain ⟨n,sep⟩ := apart ⟨unit,rfl⟩
    cases n with
    | zero =>
      rw [visit.eq_def] at sep
      dsimp only at sep
      have rows : ByRole.Grows sp (arms.forM fun a => visit 0 (.arm a)) .pattern :=
        ByRole.growsList fun _ => ByRole.growsVisit
      have rest := (sep.seq ByRole.growsAdd (ByRole.Grows.seq ByRole.growsVisit rows)).2
      obtain ⟨_,_,run,_⟩ := (rest.seq ByRole.growsVisit rows).1
      rw [visit] at run
      contradiction
    | succ n => exact ⟨n,fun _ => sep⟩
  · exact ⟨0,fun eq => (unit eq).elim⟩

theorem Other.intrinsic (calls : Other c sp k d) (support : Tables (site c sp) c.st)
    (limit : d ≤ checkDepth) {i} (lt : i+4 < d)
    (src : Good (quiet k.key u) e) (away : Good ((site c sp).home u) e) :
    Intrinsic c sp (quiet k.key u) i e w := by
  induction i using Nat.strongRecOn generalizing e w u with
  | ind i ih =>
    by_cases matched : ∃ x arms, e.k = .match_ x arms
    case neg => exact calls i lt u e w src away (fun x arms eq => matched ⟨x,arms,eq⟩)
    obtain ⟨x,arms,eq⟩ := matched
    obtain ⟨kind,loc⟩ := e
    change kind = _ at eq
    subst kind
    intro _ j depth
    cases j with
    | zero => intro _ _ _ run; rw [Check.exprBodyAt.eq_def] at run; contradiction
    | succ j =>
      obtain ⟨n,separate⟩ := matchSites away
      obtain ⟨subject,rows⟩ := src.ofExpr.takeExprKind_match_
      obtain ⟨input,sites⟩ := away.ofExpr.takeExprKind_match_
      have children : ArmCalls c sp (quiet k.key u) j n arms := by
        refine ⟨⟨support,?_⟩,by omega,?_⟩
        · rintro ⟨p,body,pos⟩ mem _ hint
          exact ih j (by omega) (by omega) (rows _ mem) (sites _ mem)
        · intro h smaller home term good disjoint
          exact ih h (by omega) (by omega) good disjoint
      exact children.whole (ih j (by omega) (by omega) subject input) separate

theorem Other.bounds (calls : Other c sp k d) (support : Tables (site c sp) c.st)
    (limit : d ≤ checkDepth) : Bounds c sp k d :=
  fun _ lt _ _ src away => calls.intrinsic support limit lt src away

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
