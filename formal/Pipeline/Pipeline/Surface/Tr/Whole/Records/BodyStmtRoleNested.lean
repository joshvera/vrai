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

/-- Only ask the caller about recursive expressions outside the match
tree. At depth two or below no intrinsic body can succeed. -/
def Branches (c : Cx) (sp : Span) (k : Focus) : Nat → SExpr → Option Check.Ty → Prop
  | d+3,e,w =>
    match e.k with
    | .match_ x arms =>
      Branches c sp k d x none ∧ ∀ row ∈ arms, ∀ hint, Branches c sp k d (armBody row) hint
    | _ => Intrinsic c sp k (d+3) e w
  | _,_,_ => True

theorem Branches.intrinsic (calls : Branches c sp k d e w)
    (support : Tables (site c sp) c.st) (limit : d ≤ checkDepth)
    (bounds : ∀ i, i < d → Bounds c sp k i) (away : Good ((site c sp).home k.mode.cur) e) :
    Intrinsic c sp k d e w := by
  induction d using Nat.strongRecOn generalizing e w with
  | ind d ih =>
    intro recurs j depth
    cases j with
    | zero => intro _ _ _ run; rw [Check.exprBodyAt.eq_def] at run; contradiction
    | succ j =>
      subst d
      rw [Branches] at calls
      split at calls
      case _ x arms eq =>
        obtain ⟨kind,loc⟩ := e
        change kind = _ at eq
        subst kind
        obtain ⟨n,separate⟩ := matchSites away
        obtain ⟨input,sites⟩ := away.ofExpr.takeExprKind_match_
        have smaller : ∀ i, i < j → Bounds c sp k i := fun i lt => bounds i (by omega)
        have children : ArmCalls c sp k j n arms := by
          refine ⟨⟨support,?_⟩,by omega,bounds j (by omega)⟩
          rintro ⟨p,body,pos⟩ mem _ hint
          exact ih j (by omega) (calls.2 _ mem hint) (by omega) smaller (sites _ mem)
        exact children.whole (ih j (by omega) calls.1 (by omega) smaller input) separate
      exact calls recurs _ rfl

theorem Other.branches (calls : Other c sp k d) {i} (lt : i+4 < d)
    (src : Good (quiet k.key u) e) (away : Good ((site c sp).home u) e) :
    Branches c sp (quiet k.key u) i e w := by
  induction i using Nat.strongRecOn generalizing e w with
  | ind i ih =>
    match i with
    | 0 | 1 | 2 => exact True.intro
    | j+3 =>
      rw [Branches]
      split
      case _ x arms eq =>
        obtain ⟨kind,loc⟩ := e
        change kind = _ at eq
        subst kind
        obtain ⟨subject,rows⟩ := src.ofExpr.takeExprKind_match_
        obtain ⟨input,sites⟩ := away.ofExpr.takeExprKind_match_
        refine ⟨ih j (by omega) (by omega) subject input,?_⟩
        rintro ⟨p,body,pos⟩ mem hint
        exact ih j (by omega) (by omega) (rows _ mem) (sites _ mem)
      exact calls _ lt u e w src away (by assumption)

theorem Other.intrinsic (calls : Other c sp k d) (support : Tables (site c sp) c.st)
    (limit : d ≤ checkDepth) {i} (lt : i+4 < d)
    (src : Good (quiet k.key u) e) (away : Good ((site c sp).home u) e) :
    Intrinsic c sp (quiet k.key u) i e w := by
  induction i using Nat.strongRecOn generalizing e w u with
  | ind i ih =>
    refine (calls.branches lt src away).intrinsic support (by omega) ?_ away
    intro j smaller h child home term good disjoint
    exact ih h (by omega) (by omega) good disjoint

theorem Other.bounds (calls : Other c sp k d) (support : Tables (site c sp) c.st)
    (limit : d ≤ checkDepth) : Bounds c sp k d :=
  fun _ lt _ _ src away => calls.intrinsic support limit lt src away

/-- The bodies still needed from the enclosing initializer are local
to its own scrutinee and arms. Only declarations can change units. -/
structure Sources (c : Cx) (sp : Span) (k : Focus) (d : Nat) (x : SExpr)
    (arms : List _root_.Surface.Arm) : Prop where
  supported : Tables (site c sp) c.st
  other : Other c sp k d
  subject : Good ((site c sp).home k.mode.cur) x → Branches c sp k d x none
  body : ∀ row ∈ arms, Good ((site c sp).home k.mode.cur) (armBody row) →
    ∀ hint, Branches c sp k d (armBody row) hint

theorem Sources.calls {n : Nat} (src : Sources c sp k d x arms) (limit : d ≤ checkDepth) :
    ArmCalls c sp k d (n+1) arms ∧
      (ByRole.Apart sp (visit ((n+1)+1) (.expr x)) .pattern → Intrinsic c sp k d x none) := by
  have bounds := src.other.bounds src.supported limit
  have smaller : ∀ i, i < d → Bounds c sp k i :=
    fun i lt h child => bounds h (by omega)
  refine ⟨⟨⟨src.supported,?_⟩,limit,bounds⟩,?_⟩
  · intro row mem away hint
    have good : Good ((site c sp).home k.mode.cur) (armBody row) :=
      .inr fun live => ⟨n,away live.1⟩
    exact (src.body row mem good hint).intrinsic src.supported limit smaller good
  · intro away
    have good : Good ((site c sp).home k.mode.cur) x := .inr fun _ => ⟨n+1,away⟩
    exact (src.subject good).intrinsic src.supported limit smaller good

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
