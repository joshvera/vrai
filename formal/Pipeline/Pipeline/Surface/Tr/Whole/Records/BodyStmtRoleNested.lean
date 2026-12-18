import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleArms
import Pipeline.Surface.Tr.Whole.Records.BodyStmtWindow

/-! F0019, #440. Nested alias endpoints can themselves match on values.
Decrease checker depth through both the arms and recursive resolver calls. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
open _root_.Surface
open BodyHistory.RecordingFrame BodyHistory.Slots
open BodyLimits.Occurrence
open BodyExpr (armBody)

variable {c : Cx} {sp loc : Span} {k : Focus} {d u : Nat} {x e : SExpr}
  {arms : List _root_.Surface.Arm} {w : Option Check.Ty}

def Remaining : _root_.Surface.ExprKind → Prop
  | .match_ .. | .tuple .. | .range .. | .component .. | .index .. | .unary .. | .field .. => False
  | .map .. | .set .. | .seq .. | .binary .. | .block (.mk ..) => False
  | _ => True

def Other (c : Cx) (sp : Span) (k : Focus) (d : Nat) : Prop :=
  ∀ i, i+4 < d → ∀ u (e : SExpr) w, Good (quiet k.key u) e →
    Good ((site c sp).home u) e → Remaining e.k →
    Intrinsic c sp (quiet k.key u) i e w

/-- letPatternAt installs local names directly. Even a path spelled
like a constructor has no pattern-role observation on this route. -/
theorem letNames (d : Nat) (p t plain) : SiteWalk c sp k (Check.letPatternAt d p t plain) := by
  apply atSite
  induction d generalizing p t plain with
  | zero => rw [Check.letPatternAt.eq_def]; exact Walks.failure _
  | succ d ih =>
    rw [Check.letPatternAt.eq_def]
    dsimp only
    apply Walks.fromEmpty
    intro b
    let P := BodyHistory.RecordingFrame.Prefix (scopedRole c sp) k b
    have name : ∀ n a o, BodyExpr.Lexical.Keeps P (Check.bind n a o) :=
      fun n a o => (RolePassive.bindName rolePassive n a o).extend
    have child : ∀ q a o, BodyExpr.Lexical.Keeps P (Check.letPatternAt d q a o) :=
      fun q a o => (ih q a o).extend
    have fields : ∀ a, BodyExpr.Lexical.Keeps P (Check.structFields a) :=
      fun a => (Walks.structFields a).extend
    have pat : ∀ id fs path xs rest loc, BodyExpr.Lexical.Keeps P
        (Check.structPattern id fs path xs rest loc) :=
      fun id fs path xs rest loc => (Walks.structPattern id fs path xs rest loc).extend
    recording_pattern

theorem scope {α : Type} {f : Check.M α} (body : SiteWalk c sp k f) :
    SiteWalk c sp k (Check.scope f) := by
  intro b x z run
  obtain ⟨a,m,enter,inner,leave⟩ := BodyHistory.scopeRun run
  exact (enterScope enter).trans ((body inner).trans (leaveScope leave))

/-- The block checks an optional type before each initializer. Its
let pattern cannot write a match observation. Preserve the interval
through the final expression and both scope changes. -/
theorem valueBlock {ss tail loc}
    (lines : ∀ p ann rhs pos, _root_.Surface.Stmt.let_ p ann rhs pos ∈ ss →
      (∀ t, ann = some t → SiteWalk c sp k (Check.tyAt d t)) ∧
      ∀ hint, SiteWalk c sp k (Check.exprAt d rhs hint))
    (last : SiteWalk c sp k (Check.exprAt d tail w)) :
    SiteWalk c sp k (Check.blockAt (d+1) (.mk ss tail loc) w) := by
  rw [BodyStmt.blockRun]
  apply scope
  apply SiteWalk.bind _ (fun _ => SiteWalk.ret _)
  unfold BodyStmt.values
  apply SiteWalk.bind _ (fun _ => last)
  apply SiteWalk.loop
  intro stmt mem _
  apply SiteWalk.bind _ (fun _ => SiteWalk.ret _)
  cases stmt with
  | let_ p ann rhs pos =>
    obtain ⟨ty,value⟩ := lines p ann rhs pos mem
    unfold BodyStmt.binding
    apply SiteWalk.bind
    · cases ann with
      | none => exact SiteWalk.ret _
      | some t => exact (ty t rfl).bind fun _ => SiteWalk.ret _
    intro hint
    exact (value hint).bind fun _ => letNames d p _ _
  | _ => exact atSite (Walks.failure _)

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

theorem membership {l r : SExpr}
    (left : ∀ hint, Intrinsic c sp k (d-1) l hint)
    (right : ∀ hint, Intrinsic c sp k (d-1) r hint)
    (probe : Intrinsic c sp k d l (some (Check.probeTy .int))) :
    SiteWalk c sp k (Check.exprBodyAt (d+1) (.mk (.binary .in_ l r) loc) w) := by
  rw [Check.exprBodyAt.eq_def]
  change SiteWalk c sp k (Check.binaryAt d .in_ l r w loc)
  cases d with
  | zero => rw [Check.binaryAt]; exact atSite (Walks.failure _)
  | succ i =>
    intro b v z run
    exact Want.membershipSteps run
      (fun {hint _ _ _} h => (left hint).walk h)
      (fun {hint _ _ _} h => (right hint).walk h)
      (fun {_ _ _} h => probe.inner h)
      (fun {_ _ _ _} h => atSite Walks.expectedInt h)

theorem comparison {l r : SExpr} {op} (kind : (Binary.Equality op ∨ op = .le) ∨ BodyExpr.Paired op l)
    (left : ∀ hint, Intrinsic c sp k (d-3) l hint)
    (right : ∀ hint, Intrinsic c sp k (d-3) r hint) :
    SiteWalk c sp k (Check.exprBodyAt (d+1) (.mk (.binary op l r) loc) w) := by
  intro b v z run
  have pair : ∃ i p q, d = i+3 ∧ (Check.pairAt (i+1) l r).run b = .ok ((p,q),z) := by
    rcases kind with (eq | rfl) | paired
    · obtain ⟨i,p,q,rfl,_,pair⟩ := Binary.equalityRun eq run
      exact ⟨i,p,q,rfl,pair⟩
    · obtain ⟨i,p,q,rfl,_,pair,_⟩ := Binary.orderRun run
      exact ⟨i,p,q,rfl,pair⟩
    · exact Want.pairedRun paired run
  obtain ⟨i,_,_,rfl,checked⟩ := pair
  apply Want.pairSteps checked
  · exact fun {hint _ _ _} h => (left hint).walk h
  · exact fun {hint _ _ _} h => (right hint).walk h
  · cases i with
    | zero => intro _ _ _ _ h; rw [Check.exprInnerAt] at h; contradiction
    | succ i => exact fun {hint _ _ _} h => (right hint).inner h

/-- Only ask the caller about recursive expressions outside the match
tree. At depth two or below no intrinsic body can succeed. -/
def Branches (c : Cx) (sp : Span) (k : Focus) : Nat → SExpr → Option Check.Ty → Prop
  | d+3,e,w =>
    match e.k with
    | .match_ x arms =>
      Branches c sp k d x none ∧ ∀ row ∈ arms, ∀ hint, Branches c sp k d (armBody row) hint
    | .tuple items => ∀ item ∈ items, ∀ hint, Branches c sp k d item hint
    | .range lo hi _ => Branches c sp k d lo (some .int) ∧ Branches c sp k d hi (some .int)
    | .component base .. => Branches c sp k d base none
    | .index base key => Branches c sp k d base none ∧ ∀ t, Branches c sp k d key (some t)
    | .unary _ arg | .field arg _ => Branches c sp k d arg none
    | .map pairs => ∀ pair ∈ pairs, (∀ hint, Branches c sp k d pair.1 hint) ∧
        (∀ hint, Branches c sp k d pair.2 hint)
    | .set items | .seq items => ∀ item ∈ items, ∀ hint, Branches c sp k (d-1) item hint
    | .block (.mk ss tail _) =>
        (∀ p ann rhs pos, _root_.Surface.Stmt.let_ p ann rhs pos ∈ ss →
          (∀ t, ann = some t → SiteWalk c sp k (Check.tyAt (d-1) t)) ∧
          ∀ hint, Branches c sp k (d-1) rhs hint) ∧ Branches c sp k (d-1) tail w
    | .binary op l r =>
      match Want.binaryOrder op l with
      | .member _ => (∀ hint, Branches c sp k (d-1) l hint) ∧
          (∀ hint, Branches c sp k (d-1) r hint) ∧ Branches c sp k d l (some (Check.probeTy .int))
      | .comparison _ | .pair _ =>
          (∀ hint, Branches c sp k (d-3) l hint) ∧ (∀ hint, Branches c sp k (d-3) r hint)
      | .chain .. =>
          (∀ x, Want.ChainLeaf op l x → ∀ hint, Branches c sp k (d-1) x hint) ∧
          (∀ hint, Branches c sp k (d-1) r hint)
      | .typed _ => ∀ x cost, Want.TypedLeaf op w e x cost →
          ∀ hint, Branches c sp k (d-cost) x hint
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
      have below {i item hint} (le : i ≤ j) (work : Branches c sp k i item hint)
          (good : Good ((site c sp).home k.mode.cur) item) : Intrinsic c sp k i item hint :=
        ih i (by omega) work (by omega) (fun n lt => bounds n (by omega)) good
      have child {item hint} (work : Branches c sp k j item hint)
          (good : Good ((site c sp).home k.mode.cur) item) : Intrinsic c sp k j item hint :=
        below (Nat.le_refl j) work good
      have element {item} (work : ∀ hint, Branches c sp k (j-1) item hint)
          (good : Good ((site c sp).home k.mode.cur) item) :
          Want.ElementWalk (policy c sp) (Ready c k) (j-1) item := by
        intro hint b y z run
        exact (below (Nat.sub_le _ _) (work hint) good).walk run
      obtain ⟨kind,loc⟩ := e
      rw [Branches] at calls
      dsimp only [_root_.Surface.Expr.k] at calls
      split at calls <;> try subst kind
      case _ x arms =>
        obtain ⟨n,separate⟩ := matchSites away
        obtain ⟨input,sites⟩ := away.ofExpr.takeExprKind_match_
        have children : ArmCalls c sp k j n arms := by
          refine ⟨⟨support,?_⟩,by omega,bounds j (by omega)⟩
          rintro ⟨p,body,pos⟩ mem _ hint
          exact child (calls.2 _ mem hint) (sites _ mem)
        exact children.whole (child calls.1 input) separate
      case _ items =>
        rw [Check.exprBodyAt.eq_def]
        dsimp only [_root_.Surface.Expr.k]
        apply SiteWalk.bind
        · apply SiteWalk.list
          rintro ⟨item,hint⟩ mem
          have source := (List.of_mem_zip mem).1
          exact (child (calls item source hint) (away.ofExpr.takeExprKind_tuple item source)).walk
        intro _
        exact SiteWalk.ret _
      case _ lo hi inc =>
        obtain ⟨left,right⟩ := away.ofExpr.takeExprKind_range
        rw [Check.exprBodyAt.eq_def]
        dsimp only [_root_.Surface.Expr.k]
        apply SiteWalk.bind (child calls.1 left).walk
        intro _
        apply SiteWalk.bind (child calls.2 right).walk
        intro _
        exact SiteWalk.ret _
      case _ base idx pos =>
        intro _ _ _ run
        obtain ⟨_,_,first,_⟩ := BodyExpr.componentRun run
        exact (child calls away.ofExpr.takeExprKind_component).walk first
      case _ base key =>
        obtain ⟨receiver,index⟩ := away.ofExpr.takeExprKind_index
        intro _ _ _ run
        obtain ⟨_,_,ty,_,first,_,second⟩ := BodyExpr.indexRun run
        exact ((child calls.1 receiver).walk first).trans ((child (calls.2 ty) index).walk second)
      case _ op arg =>
        exact (child calls away.ofExpr.takeExprKind_unary).walk.unary
      case _ arg field =>
        intro _ _ _ run
        obtain ⟨_,_,_,_,first,_,_,finish⟩ := BodyExpr.fieldRun run
        have receiver := (child calls away.ofExpr.takeExprKind_field.1).walk first
        cases finish with
        | stored _ _ last => subst_vars; exact receiver
        | derived _ _ write => exact receiver.trans (SiteWalk.note _ _ write)
      case _ pairs =>
        intro _ _ _ run
        obtain ⟨_,_,_,rows⟩ := BodyExpr.mapRun run
        apply Want.mapSteps rows
        intro pair mem
        have sites := away.ofExpr.takeExprKind_map pair mem
        exact ⟨fun {hint _ _ _} visit => (child ((calls pair mem).1 hint) sites.1).walk visit,
          fun {hint _ _ _} visit => (child ((calls pair mem).2 hint) sites.2).walk visit⟩
      case _ items =>
        intro _ _ _ run
        cases items with
        | nil =>
          rw [Check.exprBodyAt.eq_def] at run
          simp only [_root_.Surface.Expr.k,List.isEmpty_nil,↓reduceIte] at run
          split at run <;> cases run <;> exact Carries.refl _
        | cons =>
          obtain ⟨i,_,rfl,_,order⟩ := BodyExpr.setRun run
          exact Want.siblingSteps order fun item mem =>
            element (calls item mem) (away.ofExpr.takeExprKind_set item mem)
      case _ items =>
        intro _ _ _ run
        cases items with
        | nil =>
          rw [Check.exprBodyAt.eq_def] at run
          simp only [_root_.Surface.Expr.k,List.isEmpty_nil,↓reduceIte] at run
          split at run <;> cases run <;> exact Carries.refl _
        | cons =>
          obtain ⟨i,_,rfl,_,order⟩ := BodyExpr.seqRun run
          exact Want.siblingSteps order fun item mem =>
            element (calls item mem) (away.ofExpr.takeExprKind_seq item mem)
      case _ ss tail pos =>
        rw [Check.exprBodyAt.eq_def]
        dsimp only [_root_.Surface.Expr.k]
        cases j with
        | zero => rw [Check.blockAt.eq_def]; exact atSite (Walks.failure _)
        | succ i =>
          obtain ⟨lines,last⟩ := away.ofExpr.takeExprKind_block.unwrapBlock
          apply valueBlock
          · intro p ann rhs loc mem
            obtain ⟨types,values⟩ := calls.1 p ann rhs loc mem
            exact ⟨types,fun hint => (below (Nat.le_succ i) (values hint)
              (lines _ mem).takeStmt_let_.2).walk⟩
          · exact (below (Nat.le_succ i) calls.2 last).walk
      case _ op l r =>
        obtain ⟨left,right⟩ := away.ofExpr.takeExprKind_binary
        split at calls
        case _ member _ =>
          subst op
          exact membership
            (fun hint => below (Nat.sub_le _ _) (calls.1 hint) left)
            (fun hint => below (Nat.sub_le _ _) (calls.2.1 hint) right)
            (child calls.2.2 left)
        case _ cmp _ =>
          exact comparison (.inl cmp)
            (fun hint => below (Nat.sub_le _ _) (calls.1 hint) left)
            (fun hint => below (Nat.sub_le _ _) (calls.2 hint) right)
        case _ pair _ =>
          exact comparison (.inr pair)
            (fun hint => below (Nat.sub_le _ _) (calls.1 hint) left)
            (fun hint => below (Nat.sub_le _ _) (calls.2 hint) right)
        case _ kind flat _ =>
          intro _ _ _ run
          exact Want.chainSteps kind flat run
            (fun x leaf => element (calls.1 x leaf) (leaf.good left))
            (element calls.2 right)
        case _ typed _ =>
          intro _ _ _ run
          obtain ⟨i,rfl,tree⟩ := BodyExpr.TypedOp.recover typed run
          apply Want.typedSteps typed tree
          intro x cost leaf
          have input (hint) := below (Nat.sub_le _ _) (calls x cost leaf hint) (leaf.good away.ofExpr)
          constructor
          · exact fun {hint _ _ _} h => (input hint).walk h
          · generalize i+2-cost = depth at input ⊢
            cases depth with
            | zero => intro _ _ _ _ h; rw [Check.exprInnerAt] at h; contradiction
            | succ n => exact fun {hint _ _ _} h => (input hint).inner h
      exact calls recurs _ rfl

theorem Other.branches (calls : Other c sp k d) (support : Tables (site c sp) c.st)
    (limit : d ≤ checkDepth) {n i} (lt : n+4 < d) (bounds : Bounds c sp k n) (le : i ≤ n)
    (src : Good (quiet k.key u) e) (away : Good ((site c sp).home u) e) :
    Branches c sp (quiet k.key u) i e w := by
  induction i using Nat.strongRecOn generalizing e w with
  | ind i ih =>
    match i with
    | 0 | 1 | 2 => simp only [Branches]
    | j+3 =>
      have child {item hint} (good : Good (quiet k.key u) item)
          (apart : Good ((site c sp).home u) item) : Branches c sp (quiet k.key u) j item hint :=
        ih j (by omega) (by omega) good apart
      obtain ⟨kind,loc⟩ := e
      rw [Branches]
      dsimp only [_root_.Surface.Expr.k]
      split <;> try subst kind
      case _ x arms =>
        obtain ⟨subject,rows⟩ := src.ofExpr.takeExprKind_match_
        obtain ⟨input,sites⟩ := away.ofExpr.takeExprKind_match_
        refine ⟨child subject input,?_⟩
        rintro ⟨p,body,pos⟩ mem hint
        exact child (rows _ mem) (sites _ mem)
      case _ items =>
        intro item mem hint
        exact child (src.ofExpr.takeExprKind_tuple item mem)
          (away.ofExpr.takeExprKind_tuple item mem)
      case _ lo hi inc =>
        obtain ⟨left,right⟩ := src.ofExpr.takeExprKind_range
        obtain ⟨low,high⟩ := away.ofExpr.takeExprKind_range
        exact ⟨child left low,child right high⟩
      case _ base idx pos =>
        exact child src.ofExpr.takeExprKind_component away.ofExpr.takeExprKind_component
      case _ base key =>
        obtain ⟨receiver,index⟩ := src.ofExpr.takeExprKind_index
        obtain ⟨first,second⟩ := away.ofExpr.takeExprKind_index
        exact ⟨child receiver first,
          fun _ => child index second⟩
      case _ op arg =>
        exact child src.ofExpr.takeExprKind_unary away.ofExpr.takeExprKind_unary
      case _ arg field =>
        exact child src.ofExpr.takeExprKind_field.1 away.ofExpr.takeExprKind_field.1
      case _ pairs =>
        intro pair mem
        have values := src.ofExpr.takeExprKind_map pair mem
        have sites := away.ofExpr.takeExprKind_map pair mem
        exact ⟨fun _ => child values.1 sites.1,fun _ => child values.2 sites.2⟩
      case _ items =>
        intro item mem hint
        exact ih (j-1) (by omega) (by omega) (src.ofExpr.takeExprKind_set item mem)
          (away.ofExpr.takeExprKind_set item mem)
      case _ items =>
        intro item mem hint
        exact ih (j-1) (by omega) (by omega) (src.ofExpr.takeExprKind_seq item mem)
          (away.ofExpr.takeExprKind_seq item mem)
      case _ ss tail pos =>
        obtain ⟨lines,last⟩ := src.ofExpr.takeExprKind_block.unwrapBlock
        obtain ⟨sites,final⟩ := away.ofExpr.takeExprKind_block.unwrapBlock
        refine ⟨?_,ih (j-1) (by omega) (by omega) last final⟩
        intro p ann rhs loc mem
        have form := (lines _ mem).takeStmt_let_
        have place := (sites _ mem).takeStmt_let_
        exact ⟨fun t h => bounds.type support (by omega) (by omega) (form.1 t h) (place.1 t h),
          fun _ => ih (j-1) (by omega) (by omega) form.2 place.2⟩
      case _ op l r =>
        have form := src.ofExpr.takeExprKind_binary
        have sites := away.ofExpr.takeExprKind_binary
        split
        · exact ⟨fun _ => ih (j-1) (by omega) (by omega) form.1 sites.1,
            fun _ => ih (j-1) (by omega) (by omega) form.2 sites.2,child form.1 sites.1⟩
        case _ | _ =>
          exact ⟨fun _ => ih (j-3) (by omega) (by omega) form.1 sites.1,
            fun _ => ih (j-3) (by omega) (by omega) form.2 sites.2⟩
        · exact ⟨fun x leaf _ => ih (j-1) (by omega) (by omega) (leaf.good form.1) (leaf.good sites.1),
            fun _ => ih (j-1) (by omega) (by omega) form.2 sites.2⟩
        · intro x cost leaf hint
          exact ih (j-cost) (by omega) (by omega) (leaf.good src.ofExpr) (leaf.good away.ofExpr)
      apply calls _ (by omega) u _ w src away
      dsimp only [_root_.Surface.Expr.k]
      unfold Remaining
      split <;> first | trivial | grind

theorem Other.intrinsic (calls : Other c sp k d) (support : Tables (site c sp) c.st)
    (limit : d ≤ checkDepth) {i} (lt : i+4 < d)
    (src : Good (quiet k.key u) e) (away : Good ((site c sp).home u) e) :
    Intrinsic c sp (quiet k.key u) i e w := by
  induction i using Nat.strongRecOn generalizing e w u with
  | ind i ih =>
    have bounds : Bounds c sp k i :=
      fun h child _ _ good disjoint => ih h (by omega) (by omega) good disjoint
    refine (calls.branches support limit lt bounds (Nat.le_refl _) src away).intrinsic
      support (by omega) ?_ away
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
