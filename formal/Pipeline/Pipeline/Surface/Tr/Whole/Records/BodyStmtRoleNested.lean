import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleCall
import Pipeline.Surface.Tr.Whole.Records.BodyStmtWindow
import Pipeline.Surface.Tr.Whole.Records.BodyValueTail

/-! F0019, #440. Nested alias endpoints can themselves match on values.
Decrease checker depth through both the arms and recursive resolver calls. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
open _root_.Surface
open BodyHistory.RecordingFrame BodyHistory.Slots
open BodyLimits.Occurrence
open BodyExpr (armBody)

variable {c : Cx} {sp loc : Span} {k : Focus} {d u : Nat} {x e : SExpr}
  {arms : List _root_.Surface.Arm} {w : Option Check.Ty}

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

/-- A quantified binder records a pattern type, but the role table
belongs to match patterns. This remains true in specialized bodies. -/
theorem binderNote (pos t) : SiteWalk c sp k (Check.notePat pos t) := by
  intro b x z run src
  have eq : z = { b with patTy := z.patTy, monoPat := z.monoPat, typeClash := z.typeClash } := by
    unfold Check.notePat at run
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    repeat' first | split at run | (cases run; rfl)
  refine ⟨?_,unchanged run (by rw [eq])⟩
  rw [eq]
  refine ⟨⟨src.1.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,src.1.mode⟩,?_⟩
  intro p h
  have q := src.2 p h
  exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩

/-- A binder checks its domain before installing names. Thread both
the inferred types and the forbidden tuple projections through the
actual loop, with the sequence flag supplied by the enclosing form. -/
theorem binderSteps {bs : List SBinder} {seq : Bool}
    (domain : ∀ p e pos, .mk p (.in_ e) pos ∈ bs →
      SiteWalk c sp k (Check.valueDomainAt d e none seq))
    (typed : ∀ p t pos, .mk p (.type t) pos ∈ bs →
      SiteWalk c sp k (Check.domainWantAt d (.type t) none)) :
    SiteWalk c sp k (Check.bindersAt (d+1) bs seq) := by
  rw [Check.bindersAt.eq_def]
  dsimp only
  apply SiteWalk.bind _ (fun _ => SiteWalk.ret _)
  apply SiteWalk.loop
  rintro ⟨p,dom,pos⟩ mem ⟨tys,parts⟩
  cases dom <;> dsimp only
  case' in_ e => apply SiteWalk.bind (domain p e pos mem)
  case' type t => apply SiteWalk.bind (typed p t pos mem)
  all_goals
    intro t
    apply SiteWalk.bind (binderNote _ _)
    intro _
  case' in_ =>
    split
    · exact atSite (Walks.failure _)
  all_goals
    split
    · split
      · exact (atSite (rolePassive.bindName _ _ _)).bind fun _ => SiteWalk.ret _
      · exact atSite (Walks.failure _)
    · apply SiteWalk.bind (atSite (rolePassive.bindName _ _ _))
      intro _
      exact (letNames _ _ _ _).bind fun _ => SiteWalk.ret _
    · exact atSite (Walks.failure _)

private theorem finiteQuery (t : Check.Ty) (seen : List Nat) (n : Nat) :
    SiteWalk c sp k (Check.finite.go t seen n) := by
  apply atSite
  apply Walks.query
  intro b
  induction n generalizing t seen with
  | zero => rw [Check.finite.go.eq_def]; intro _ _ _ _ run; contradiction
  | succ n ih =>
    rw [Check.finite.go.eq_def]
    dsimp only
    cases t <;> dsimp only <;> try unfold Check.defOf
    all_goals recording_pattern

theorem typedDomain {t} (ty : SiteWalk c sp k (Check.tyAt d t)) :
    SiteWalk c sp k (Check.domainWantAt (d+1) (.type t) w) := by
  rw [Check.domainWantAt.eq_def]
  apply SiteWalk.bind ty
  intro a
  split
  · intro _ _ _ run; cases run
  · apply SiteWalk.bind (finiteQuery a [] checkDepth)
    intro _
    split
    · exact SiteWalk.ret _
    · intro _ _ _ run
      obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun run
      contradiction

theorem valueDomain {seq : Bool}
    (input : SiteWalk c sp k (Check.exprAt d e (if seq then none else w.map .set))) :
    SiteWalk c sp k (Check.valueDomainAt (d+1) e w seq) := by
  rw [Check.valueDomainAt.eq_def]
  apply SiteWalk.bind input
  intro v
  split
  · exact SiteWalk.ret _
  · split
    · exact SiteWalk.ret _
    · intro _ _ _ run
      obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun run
      contradiction
  · intro _ _ _ run
    obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun run
    contradiction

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

open BodyLayout.Conditions (Chain Row)

/-- Closing a value conditional stamps nested expression types only.
The stamps preserve every pattern slot, even at a coincident span. -/
theorem closeIf {sites first vs last} :
    SiteWalk c sp k (BodyLayout.Conditions.close sites first vs last) := by
  unfold BodyLayout.Conditions.close
  split
  all_goals
    apply SiteWalk.bind
    · apply SiteWalk.loop
      intro _ _ _
      dsimp only
      split <;> exact SiteWalk.ret _
    intro _
    apply SiteWalk.read
    intro _ _
    split
    · apply SiteWalk.bind
      · rw [← Array.forIn_toList]
        apply SiteWalk.loop
        intro pos _ _
        intro b x z run src
        have eq : z = { b with tyAt := z.tyAt, monoTy := z.monoTy, typeClash := z.typeClash } := by
          simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
          repeat' first | split at run | (cases run; rfl)
        refine ⟨?_,unchanged run (by rw [eq])⟩
        rw [eq]
        refine ⟨⟨src.1.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,src.1.mode⟩,?_⟩
        intro p h
        have q := src.2 p h
        exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩
      · intro _; exact SiteWalk.ret _
    · exact SiteWalk.ret _

/-- One row can be checked before its test when the head needs
context. With no usable row, the final else can supply that type. -/
theorem conditionalSteps {rows : Array Row} {sites : Array Span} {last : SExpr}
    (branches : ∀ r ∈ rows.toList, SiteWalk c sp k (Check.exprAt d r.1 (some .bool)) ∧
      ∀ hint, SiteWalk c sp k (Check.blockAt d r.2 hint))
    (final : ∀ hint, SiteWalk c sp k (Check.exprAt d last hint)) :
    SiteWalk c sp k (BodyLayout.Conditions.check d rows sites last w) := by
  have row (i) (mem : i ∈ List.range rows.size) :
      SiteWalk c sp k (Check.exprAt d rows[i]!.1 (some .bool)) ∧
      ∀ hint, SiteWalk c sp k (Check.blockAt d rows[i]!.2 hint) := by
    rw [getElem!_pos rows i (List.mem_range.mp mem)]
    exact branches _ (List.getElem_mem (l := rows.toList) (n := i)
      (by simpa using List.mem_range.mp mem))
  have finish (acc prior) : SiteWalk c sp k
      (BodyLayout.Conditions.complete d rows sites last acc prior) := by
    unfold BodyLayout.Conditions.complete BodyLayout.Conditions.loop
    apply SiteWalk.bind
    · apply SiteWalk.loop
      intro i mem _
      obtain ⟨test,yes⟩ := row i mem
      apply SiteWalk.bind test
      intro _
      split
      · apply SiteWalk.bind (yes _)
        intro _
        dsimp only
        split <;> exact SiteWalk.ret _
      · exact SiteWalk.ret _
    intro _
    cases prior with
    | some => exact (SiteWalk.ret _).bind fun _ => closeIf
    | none => exact (final _).bind fun _ => closeIf
  unfold BodyLayout.Conditions.check
  apply SiteWalk.bind (atSite Walks.needsContext)
  intro _
  split
  · intro b x z run
    obtain ⟨pick,a,lookup,step⟩ := BodyHistory.bindRun run
    obtain ⟨rfl,index⟩ := BodyExpr.contextIndexRun
      (fun i => BodyLayout.Conditions.tail rows[i]!.2) lookup
    cases pick with
    | some i =>
      obtain ⟨_,_,early,rest⟩ := BodyHistory.bindRun step
      exact ((row i (index i rfl)).2 none early).trans (finish _ _ rest)
    | none =>
      obtain ⟨probe,_,look,choose⟩ := BodyHistory.bindRun step
      cases BodyExpr.contextProbe look
      cases probe with
      | false =>
        obtain ⟨_,_,early,rest⟩ := BodyHistory.bindRun choose
        exact (final none early).trans (finish _ _ rest)
      | true =>
        simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at choose
        exact finish _ _ choose
  · exact finish _ _

private theorem conditionalChildren {ρ} {f : FocusFor ρ} {rs ps last}
    (chain : Chain e rs ps last) (src : Good f e) :
    (∀ r ∈ rs, Good f r.1 ∧ Good f r.2) ∧ Good f last := by
  induction chain with
  | @last x _ =>
    refine ⟨by simp,?_⟩
    unfold BodyLayout.Conditions.finish
    split
    · rename_i t s eq
      rw [← show _root_.Surface.Expr.mk x.k x.sp = x by cases x; rfl,eq] at src
      exact src.ofMk.takeExprKind_block.unwrapBlock.2
    · exact src
  | more tail ih =>
    obtain ⟨test,yes,no⟩ := src.ofMk.takeExprKind_if_
    obtain ⟨rows,final⟩ := ih (no _ rfl)
    exact ⟨List.forall_mem_cons.mpr ⟨⟨test,yes⟩,rows⟩,final⟩

def BlockInputs (c : Cx) (sp : Span) (k : Focus) (d : Nat)
    (child : SExpr → Option Check.Ty → Prop) (b : _root_.Surface.Block) (w : Option Check.Ty) : Prop :=
  match b with
  | .mk ss tail _ =>
    (∀ p ann rhs pos, _root_.Surface.Stmt.let_ p ann rhs pos ∈ ss →
      (∀ t, ann = some t → SiteWalk c sp k (Check.tyAt d t)) ∧ ∀ hint, child rhs hint) ∧ child tail w

def BinderInputs (c : Cx) (sp : Span) (k : Focus) (d : Nat)
    (child : SExpr → Option Check.Ty → Prop) (bs : List SBinder) : Prop :=
  (∀ p e pos, .mk p (.in_ e) pos ∈ bs → child e none) ∧
    ∀ p t pos, .mk p (.type t) pos ∈ bs → SiteWalk c sp k (Check.tyAt d t)

/-- The domain flag and element hint agree with the requested
container. Scope entry precedes the binders, and the projection
starts after the optional Boolean check. -/
theorem comprehensionSteps (seq : Bool) {bs : List SBinder} {value filter}
    (groups : SiteWalk c sp k (Check.bindersAt d bs seq))
    (guard : ∀ f, filter = some f → SiteWalk c sp k (Check.exprAt d f (some .bool)))
    (project : SiteWalk c sp k (Check.exprAt d value
      (if seq then BodyExpr.seqWant w else BodyExpr.setWant w))) :
    SiteWalk c sp k (Check.exprBodyAt (d+1) (.mk
      (if seq then .seqOf value bs filter else .setOf value bs filter) loc) w) := by
  rw [Check.exprBodyAt.eq_def]
  cases seq <;> cases filter <;> apply scope <;> apply SiteWalk.bind groups <;> intro _
  all_goals
    first
    | exact project.bind fun _ => SiteWalk.ret _
    | exact (guard _ rfl).bind fun _ => project.bind fun _ => SiteWalk.ret _

def MapInputs (c : Cx) (sp : Span) (k : Focus) (d : Nat)
    (domain term : SExpr → Option Check.Ty → Prop) (key value : SExpr)
    (bs : List SBinder) (w : Option Check.Ty) : Prop :=
  (∀ bp psp dom pos, bs = [.mk (.mk (.path bp) psp) dom pos] →
    ∀ kp, key.k = .path kp → match dom with
      | .in_ x => domain x ((BodyExpr.mapWants w).1.map .set)
      | .type t => SiteWalk c sp k (Check.tyAt (d-1) t)) ∧
  (∀ xs, key.k = .tuple xs → BinderInputs c sp k (d-2) domain bs ∧ term key none) ∧
  term value (BodyExpr.mapWants w).2

/-- A path key is bound from its hinted domain. A tuple key is
checked under the original binders, which leave scope before the
checker introduces the key projections for the value. -/
theorem mapSteps {bs : List SBinder} {key value : SExpr}
    (single : ∀ bp psp dom pos, bs = [.mk (.mk (.path bp) psp) dom pos] →
      ∀ kp, key.k = .path kp → SiteWalk c sp k (Check.domainWantAt d dom (BodyExpr.mapWants w).1))
    (tuple : ∀ xs, key.k = .tuple xs → SiteWalk c sp k (Check.bindersAt d bs false) ∧
      SiteWalk c sp k (Check.exprAt d key none))
    (item : SiteWalk c sp k (Check.exprAt d value (BodyExpr.mapWants w).2)) :
    SiteWalk c sp k (Check.mapOfAt (d+1) key value bs w loc) := by
  rw [Check.mapOfAt.eq_def]
  dsimp only
  split
  case' h_1 =>
    split
    case' h_1 =>
      split
      · apply scope
        apply SiteWalk.bind (single _ _ _ _ rfl _ (by assumption))
        intro t
        apply SiteWalk.bind (binderNote _ _)
        intro _
        apply SiteWalk.bind (atSite (rolePassive.bindName _ _ _))
        intro _
        exact item.bind fun _ => SiteWalk.ret _
  all_goals
    split
    · have keyTuple : ∃ xs, key.k = .tuple xs := by
        rename_i names found
        split at found
        · exact ⟨_,by assumption⟩
        · contradiction
      obtain ⟨xs,h⟩ := keyTuple
      obtain ⟨groups,read⟩ := tuple xs h
      apply scope
      apply SiteWalk.bind (scope (groups.bind fun _ => read.bind fun v => SiteWalk.ret v.ty))
      intro kt
      split
      · apply SiteWalk.bind (atSite (rolePassive.bindName _ _ _))
        intro _
        apply SiteWalk.bind
        · apply SiteWalk.loop
          rintro ⟨name,t⟩ _ _
          exact (atSite (rolePassive.bindName name t .none)).bind fun _ => SiteWalk.ret _
        · intro _
          exact item.bind fun _ => SiteWalk.ret _
      · intro _ _ _ run; cases run
    · intro _ _ _ run; cases run

theorem quantSteps {bs : List SBinder} {q : _root_.Surface.Quant} {body}
    (groups : SiteWalk c sp k (Check.bindersAt d bs (q == .sum)))
    (value : SiteWalk c sp k (Check.blockAt d body (if q == .sum then none else some .bool))) :
    SiteWalk c sp k (Check.exprBodyAt (d+1) (.mk (.quant q bs body) loc) w) := by
  rw [Check.exprBodyAt.eq_def]
  cases q <;> apply scope <;> apply SiteWalk.bind groups <;> rintro ⟨tys,parts⟩
  all_goals
    apply SiteWalk.bind value
    intro v
    first | exact SiteWalk.ret _ | skip
  by_cases integral : Check.isInt v.ty = true
  · simp only [integral,↓reduceIte]; exact SiteWalk.ret _
  · simp only [integral]
    intro _ _ _ run
    obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun run
    contradiction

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

private def rowSites (n : Nat) (row : _root_.Surface.Arm × Option SExpr) : Collect := do
  visit n (.arm row.1)
  row.2.forM (fun g => visit n (.expr g))

/-- The occurrence walk lists each guard after the whole arm. Isolate
the pattern by membership, independently of the checker's visit order. -/
private theorem guardedSites {rows : List (_root_.Surface.Arm × Option SExpr)}
    (away : Good ((site c sp).home u) (_root_.Surface.Expr.mk (.guardedMatch x rows) loc))
    {p body pos guard} (mem : (.mk p body pos,guard) ∈ rows) :
    ∃ n, u = c.unit → ByRole.Apart sp (visit n (.pat p)) .pattern := by
  by_cases unit : u = c.unit
  · rcases away with bad | apart
    · contradiction
    obtain ⟨n,sep⟩ := apart ⟨unit,rfl⟩
    rw [visit.eq_def] at sep
    dsimp only at sep
    rw [BodyHistory.Slots.loop (g := rowSites n)
      (by rintro ⟨a,g⟩; simp only [rowSites,bind_assoc])] at sep
    have pair : ∀ row, ByRole.Grows sp (rowSites n row) .pattern :=
      fun _ => ByRole.Grows.seq ByRole.growsVisit (ByRole.growsOpt fun _ => ByRole.growsVisit)
    have rest := (sep.seq ByRole.growsAdd (ByRole.Grows.seq ByRole.growsVisit
      (ByRole.Grows.seq (ByRole.growsList pair) ByRole.growsPure))).2
    have loop := (rest.seq ByRole.growsVisit
      (ByRole.Grows.seq (ByRole.growsList pair) ByRole.growsPure)).2
    have both := (loop.seq (ByRole.growsList pair) ByRole.growsPure).1.each pair _ mem
    unfold rowSites at both
    have arm := (both.seq ByRole.growsVisit (ByRole.growsOpt fun _ => ByRole.growsVisit)).1
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := arm; rw [visit] at bad; contradiction
    | succ n =>
      rw [visit.eq_def] at arm
      exact ⟨n,fun _ => (arm.seq ByRole.growsVisit ByRole.growsVisit).1⟩
  · exact ⟨0,fun h => (unit h).elim⟩

/-- A context-free body can bring its row to the front. Every index
still selects a source pattern, then its optional Boolean guard and
body under the same scope. Only unguarded rows enter coverage. -/
theorem guardedSteps {rows : List (_root_.Surface.Arm × Option SExpr)}
    (away : Good ((site c sp).home k.mode.cur) (_root_.Surface.Expr.mk (.guardedMatch x rows) loc))
    (resolve : ∀ i, i < d → ∀ path w, Walks (scopedRole c sp) k (Check.resolveCtorAt i path w))
    (subject : SiteWalk c sp k (Check.exprAt d x none))
    (children : ∀ row ∈ rows, (∀ g, row.2 = some g → SiteWalk c sp k (Check.exprAt d g (some .bool))) ∧
      ∀ hint, SiteWalk c sp k (Check.exprAt d (armBody row.1) hint)) :
    SiteWalk c sp k (Check.exprBodyAt (d+1) (.mk (.guardedMatch x rows) loc) w) := by
  rw [Check.exprBodyAt.eq_def]
  dsimp -zeta only [_root_.Surface.Expr.k,_root_.Surface.Expr.sp]
  extract_lets expr
  apply SiteWalk.read
  intro _ _
  split
  · intro _ _ _ run; contradiction
  apply SiteWalk.bind subject
  intro sv
  extract_lets order visit
  have loop : ∀ indices : List Nat, (∀ i ∈ indices, i ∈ order) →
      SiteWalk c sp k (visit () indices) := by
    intro indices valid
    unfold visit
    apply SiteWalk.bind
    · apply SiteWalk.loop
      intro i mem acc
      have lt := List.mem_range.mp (valid i mem)
      have source : rows[i]! ∈ rows := by
        rw [getElem!_pos rows i lt]
        exact List.getElem_mem _
      dsimp only
      split
      rename_i pat body pos guard shape
      rw [shape] at source
      obtain ⟨n,separate⟩ := guardedSites away source
      obtain ⟨test,tail⟩ := children _ source
      apply SiteWalk.bind
      · apply scope
        apply SiteWalk.bind
        · intro b ip z run
          exact unitPattern resolve separate run
        intro pv
        cases guard with
        | none => exact (tail _).bind fun _ => SiteWalk.ret _
        | some g =>
          have check : SiteWalk c sp k (discard (expr g (some .bool))) :=
            (test g rfl).bind fun _ => SiteWalk.ret _
          exact check.bind fun _ => (tail _).bind fun _ => SiteWalk.ret _
      · intro _
        split <;> exact SiteWalk.ret _
    · intro _
      dsimp only
      split <;> apply SiteWalk.bind (atSite (Walks.exhaustive _ _ _)) <;> intro _ <;>
        try exact SiteWalk.ret _
      split
      · exact SiteWalk.ret _
      · intro _ _ _ run; contradiction
  split
  · intro b v z run
    obtain ⟨choice,m,pick,rest⟩ := BodyHistory.bindRun run
    let probe := (List.range rows.length).findM? fun (i : Nat) => do
      return !(← Check.needsContext (armBody rows[i]!.1))
    have same : probe = ((List.range rows.length).findM? fun (i : Nat) => do
        let .mk _ body _ := rows[i]!.1
        return !(← Check.needsContext body)) := by
      unfold probe
      congr 1
      funext i
      cases rows[i]!.1
      rfl
    have picked : probe.run b = .ok (choice,m) := same.symm ▸ pick
    obtain ⟨rfl,member⟩ := BodyExpr.contextIndexRun (fun i => armBody rows[i]!.1) picked
    cases choice with
    | none => exact loop order (fun _ h => h) rest
    | some i =>
      refine loop (i :: order.filter (· != i)) ?_ rest
      intro j mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact member _ rfl
      · exact (List.mem_filter.mp tail).1
  · exact loop order (fun _ h => h)

/-- The member lookup itself reads the instantiated variant and records
a constructor. Only the preceding instantiation can visit a pattern. -/
theorem genericMember {p args member}
    (inst : ∀ key, SiteWalk c sp k (Check.instGenericAt d key args loc)) :
    SiteWalk c sp k (Check.exprBodyAt (d+1) (.mk (.genericPath p args (some member)) loc) w) := by
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  apply SiteWalk.bind (atSite (Walks.fromEmpty fun _ => Prefix.qualify p))
  intro key
  apply SiteWalk.read
  intro _ _
  split
  · apply SiteWalk.bind (inst key)
    intro t
    apply SiteWalk.bind (atSite (Walks.fromEmpty fun _ => Prefix.variantCtors t))
    intro _
    split
    · split
      · split
        · exact (SiteWalk.note _ _).bind fun _ => SiteWalk.ret _
        · intro _ _ _ run
          obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun run
          contradiction
      · intro _ _ _ run; contradiction
    · intro _ _ _ run; contradiction
  · intro _ _ _ run; contradiction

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

/-- Record the type checks for every expression form at the depths used
by the checker. At depth two or below no intrinsic body can succeed. -/
def Branches (c : Cx) (sp : Span) (k : Focus) : Nat → SExpr → Option Check.Ty → Prop
  | d+3,e,w =>
    match e.k with
    | .path _ => True
    | .call callee args =>
        CallInputs c sp k (d-1) (Branches c sp k (d-1)) (Branches c sp k (d-2))
          (Branches c sp k (d-2)) (Branches c sp k (d-3)) callee args
    | .method recv _ args =>
        Branches c sp k (d-1) recv none ∧ Singleton (Branches c sp k (d-1)) args ∧
        Arguments (Branches c sp k (d-2)) args ∧ Arguments (Branches c sp k (d-3)) args
    | .struct p ts fields base =>
        (ts ≠ [] → ∀ key, SiteWalk c sp k (Check.instGenericAt (d-1) key ts p.span)) ∧
        (∀ f x, (f,some x) ∈ fields → ∀ t, Branches c sp k (d-1) x (some t)) ∧
        ∀ x, base = some x → ∀ id, Branches c sp k (d-1) x (some (.def_ id))
    | .genericPath _ args (some _) =>
        ∀ key, SiteWalk c sp k (Check.instGenericAt d key args e.sp)
    | .match_ x arms =>
      Branches c sp k d x none ∧ ∀ row ∈ arms, ∀ hint, Branches c sp k d (armBody row) hint
    | .guardedMatch x rows =>
      Branches c sp k d x none ∧ ∀ row ∈ rows,
        (∀ g, row.2 = some g → Branches c sp k d g (some .bool)) ∧
        ∀ hint, Branches c sp k d (armBody row.1) hint
    | .tuple items => ∀ item ∈ items, ∀ hint, Branches c sp k d item hint
    | .range lo hi _ => Branches c sp k d lo (some .int) ∧ Branches c sp k d hi (some .int)
    | .component base .. => Branches c sp k d base none
    | .index base key => Branches c sp k d base none ∧ ∀ t, Branches c sp k d key (some t)
    | .unary _ arg | .field arg _ => Branches c sp k d arg none
    | .map pairs => ∀ pair ∈ pairs, (∀ hint, Branches c sp k d pair.1 hint) ∧
        (∀ hint, Branches c sp k d pair.2 hint)
    | .set items | .seq items => ∀ item ∈ items, ∀ hint, Branches c sp k (d-1) item hint
    | .mapOf key value bs =>
        MapInputs c sp k (d-1) (Branches c sp k (d-3)) (Branches c sp k (d-1)) key value bs w
    | .setOf value bs filter =>
        BinderInputs c sp k (d-2) (Branches c sp k (d-2)) bs ∧
        (∀ f, filter = some f → Branches c sp k d f (some .bool)) ∧
        Branches c sp k d value (BodyExpr.setWant w)
    | .seqOf value bs filter =>
        BinderInputs c sp k (d-2) (Branches c sp k (d-2)) bs ∧
        (∀ f, filter = some f → Branches c sp k d f (some .bool)) ∧
        Branches c sp k d value (BodyExpr.seqWant w)
    | .quant q bs body =>
        BinderInputs c sp k (d-2) (Branches c sp k (d-2)) bs ∧
        BlockInputs c sp k (d-1) (Branches c sp k (d-1)) body (if q == .sum then none else some .bool)
    | .block b => BlockInputs c sp k (d-1) (Branches c sp k (d-1)) b w
    | .if_ _ _ (some _) => ∀ rs ps last, Chain e rs ps last →
        (∀ r ∈ rs, Branches c sp k (d-1) r.1 (some .bool) ∧
          ∀ hint, BlockInputs c sp k (d-2) (Branches c sp k (d-2)) r.2 hint) ∧
        ∀ hint, Branches c sp k (d-1) last hint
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
    | .if_ _ _ none | .any .. | .random .. | .within .. | .lambda .. | .closure ..
    | .try_ _ | .genericPath _ _ none => True
    | .bool _ | .int _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _ | .hole | .selfValue => True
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
      have binders {m bs seq} (small : m ≤ j)
          (work : BinderInputs c sp k (m-2) (Branches c sp k (m-2)) bs)
          (good : Good ((site c sp).home k.mode.cur) bs) :
          SiteWalk c sp k (Check.bindersAt m bs seq) := by
        match m with
        | 0 => rw [Check.bindersAt.eq_def]; exact atSite (Walks.failure _)
        | 1 =>
          apply binderSteps
          · intro p e pos mem
            rw [Check.valueDomainAt.eq_def]
            exact atSite (Walks.failure _)
          · intro p t pos mem
            rw [Check.domainWantAt.eq_def]
            exact atSite (Walks.failure _)
        | i+2 =>
          apply binderSteps
          · intro p e pos mem
            apply valueDomain
            simp only [Option.map_none,ite_self]
            exact (below (by omega) (work.1 p e pos mem)
              (good _ mem).takeBinder_mk.2.takeDomain_in_).walk
          · exact fun p t pos mem => typedDomain (work.2 p t pos mem)
      have block {i b hint} (le : i ≤ j)
          (work : BlockInputs c sp k (i-1) (Branches c sp k (i-1)) b hint)
          (good : Good ((site c sp).home k.mode.cur) b) :
          SiteWalk c sp k (Check.blockAt i b hint) := by
        cases i with
        | zero => rw [Check.blockAt.eq_def]; exact atSite (Walks.failure _)
        | succ i =>
          obtain ⟨ss,tail,pos⟩ := b
          obtain ⟨lines,last⟩ := good.unwrapBlock
          apply valueBlock
          · intro p ann rhs loc mem
            obtain ⟨types,values⟩ := work.1 p ann rhs loc mem
            exact ⟨types,fun hint => (below (by omega) (values hint) (lines _ mem).takeStmt_let_.2).walk⟩
          · exact (below (by omega) work.2 last).walk
      obtain ⟨kind,loc⟩ := e
      rw [Branches] at calls
      dsimp only [_root_.Surface.Expr.k] at calls
      split at calls <;> try subst kind
      case _ p =>
        rw [Check.exprBodyAt.eq_def]
        exact (bounds (j+1) (by omega)).readPath support (by omega) (by omega)
      case _ callee args =>
        rw [Check.exprBodyAt.eq_def]
        change SiteWalk c sp k (Check.callExprAt j callee args w loc)
        cases j with
        | zero => rw [Check.callExprAt.eq_def]; exact atSite (Walks.failure _)
        | succ i =>
          have actual {m : Nat} {xs : List _root_.Surface.Arg} (le : m ≤ i+1)
              (good : Good ((site c sp).home k.mode.cur) xs)
              (items : Arguments (Branches c sp k m) xs) :
              Arguments (fun x h => SiteWalk c sp k (Check.exprAt m x h)) xs :=
            fun l x mem t => (below le (items l x mem t) (good _ mem).takeArg_mk).walk
          have children := away.ofExpr.takeExprKind_call.2
          refine callSteps (bounds (i+2) (by omega)) support (by omega)
            ⟨calls.1,actual (m := i-1) (by omega) children calls.2.1,?_⟩
          intro label x mem
          have good := (children _ mem).takeArg_mk
          obtain ⟨direct,probe⟩ := calls.2.2 label x mem
          refine ⟨fun hint => (below (Nat.le_succ i) (direct hint) good).walk,?_⟩
          have form := good.ofExpr
          unfold ProbeInputs at probe ⊢
          split
          · rename_i a m xs shape
            rw [shape] at form probe
            obtain ⟨base,_,items⟩ := form.takeExprKind_method
            exact ⟨(below (i := i-1) (by omega) probe.1 base).walk,
              actual (m := i-2) (by omega) items probe.2⟩
          · rename_i p pos xs shape
            rw [shape] at form probe
            exact actual (m := i-2) (by omega) form.takeExprKind_call.2 probe
          · rename_i p ts member pos xs shape
            rw [shape] at form probe
            exact ⟨probe.1,actual (m := i-2) (by omega) form.takeExprKind_call.2 probe.2⟩
          · exact True.intro
      case _ recv m args =>
        rw [Check.exprBodyAt.eq_def]
        change SiteWalk c sp k (Check.methodExprAt j recv m args loc)
        cases j with
        | zero => rw [Check.methodExprAt.eq_def]; exact atSite (Walks.failure _)
        | succ i =>
          obtain ⟨input,_,values⟩ := away.ofExpr.takeExprKind_method
          apply methodSteps (bounds (i+2) (by omega)) support (by omega)
            (below (Nat.le_succ _) calls.1 input).walk
          · intro label x one hint
            exact (below (Nat.le_succ _) (calls.2.1 label x one hint)
              (values _ (by rw [one]; exact .head _)).takeArg_mk).walk
          · intro label x mem t
            exact (below (i := i-1) (by omega) (calls.2.2.1 label x mem t)
              (values _ mem).takeArg_mk).walk
          · intro label x mem t
            exact (below (i := i-2) (by omega) (calls.2.2.2 label x mem t)
              (values _ mem).takeArg_mk).walk
      case _ p ts fields base =>
        rw [Check.exprBodyAt.eq_def]
        change SiteWalk c sp k (Check.structExprAt j p ts fields base w loc)
        cases j with
        | zero => rw [Check.structExprAt.eq_def]; exact atSite (Walks.failure _)
        | succ m =>
          obtain ⟨_,_,rows,spread⟩ := away.ofExpr.takeExprKind_struct
          apply structSteps (bounds (m+2) (by omega)) support (by omega) calls.1
          · intro f x mem t
            exact (below (Nat.le_succ m) (calls.2.1 f x mem t) (rows _ mem).fieldRow.unsome).walk
          · intro x h id
            exact (below (Nat.le_succ m) (calls.2.2 x h id) (spread x h)).walk
      case _ p args member => exact genericMember calls
      case _ x arms =>
        obtain ⟨n,separate⟩ := matchSites away
        obtain ⟨input,sites⟩ := away.ofExpr.takeExprKind_match_
        have children : ArmCalls c sp k j n arms := by
          refine ⟨⟨support,?_⟩,by omega,bounds j (by omega)⟩
          rintro ⟨p,body,pos⟩ mem _ hint
          exact child (calls.2 _ mem hint) (sites _ mem)
        exact children.whole (child calls.1 input) separate
      case _ x rows =>
        obtain ⟨input,sites⟩ := away.ofExpr.takeExprKind_guardedMatch
        have targets := (bounds j (by omega)).targets support (by omega)
        apply guardedSteps away ((targets.intervals support (by omega)).resolve support (by omega))
          (child calls.1 input).walk
        rintro ⟨⟨p,body,pos⟩,guard⟩ mem
        obtain ⟨test,tail⟩ := calls.2 _ mem
        obtain ⟨arm,filter⟩ := sites _ mem
        exact ⟨fun g h => (child (test g h) (filter g h)).walk,
          fun hint => (child (tail hint) arm.takeArm_mk).walk⟩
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
      case _ key value bs =>
        obtain ⟨input,out,groups⟩ := away.ofExpr.takeExprKind_mapOf
        rw [Check.exprBodyAt.eq_def]
        change SiteWalk c sp k (Check.mapOfAt j key value bs w loc)
        cases j with
        | zero => rw [Check.mapOfAt.eq_def]; exact atSite (Walks.failure _)
        | succ m =>
          apply mapSteps
          · intro bp psp dom pos singleton kp path
            have work := calls.1 bp psp dom pos singleton kp path
            have good := (groups (.mk (.mk (.path bp) psp) dom pos)
              (by rw [singleton]; exact .head _)).takeBinder_mk.2
            cases m with
            | zero => rw [Check.domainWantAt.eq_def]; exact atSite (Walks.failure _)
            | succ n =>
              cases dom with
              | type => exact typedDomain work
              | in_ x =>
                rw [Check.domainWantAt.eq_def]
                cases n with
                | zero =>
                  change SiteWalk c sp k (Check.valueDomainAt 0 x _ false)
                  rw [Check.valueDomainAt.eq_def]; exact atSite (Walks.failure _)
                | succ i =>
                  apply valueDomain
                  exact (below (i := i) (by omega) work good.takeDomain_in_).walk
          · intro xs h
            obtain ⟨list,read⟩ := calls.2.1 xs h
            exact ⟨binders (Nat.le_succ m) list groups,(below (Nat.le_succ m) read input).walk⟩
          · exact (below (Nat.le_succ m) calls.2.2 out).walk
      case _ value bs filter =>
        obtain ⟨item,groups,guard⟩ := away.ofExpr.takeExprKind_setOf
        exact comprehensionSteps false (value := value) (filter := filter)
          (binders (Nat.le_refl _) calls.1 groups) (fun f h => (child (calls.2.1 f h) (guard _ h)).walk)
          (child calls.2.2 item).walk
      case _ value bs filter =>
        obtain ⟨item,groups,guard⟩ := away.ofExpr.takeExprKind_seqOf
        exact comprehensionSteps true (value := value) (filter := filter)
          (binders (Nat.le_refl _) calls.1 groups) (fun f h => (child (calls.2.1 f h) (guard _ h)).walk)
          (child calls.2.2 item).walk
      case _ q bs body =>
        obtain ⟨groups,tail⟩ := away.ofExpr.takeExprKind_quant
        exact quantSteps (binders (Nat.le_refl _) calls.1 groups) (block (Nat.le_refl _) calls.2 tail)
      case _ b =>
        rw [Check.exprBodyAt.eq_def]
        exact block (Nat.le_refl _) calls away.ofExpr.takeExprKind_block
      case _ test yes other =>
        rw [Check.exprBodyAt.eq_def]
        change SiteWalk c sp k (Check.ifExprAt j _ _)
        cases j with
        | zero => rw [Check.ifExprAt.eq_def]; exact atSite (Walks.failure _)
        | succ i =>
          intro b v z run
          obtain ⟨rs,ps,last,chain,body⟩ := BodyLayout.Conditions.checked run
          obtain ⟨rows,final⟩ := conditionalChildren chain away
          obtain ⟨visits,finish⟩ := calls _ _ _ chain
          refine conditionalSteps (fun r mem => ⟨?_,?_⟩) (fun hint => ?_) body
          · exact (below (Nat.le_succ i) (visits r mem).1 (rows r mem).1).walk
          · exact fun hint => block (Nat.le_succ i) ((visits r mem).2 hint) (rows r mem).2
          · exact (below (Nat.le_succ i) (finish hint) final).walk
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
      case _ | _ | _ | _ | _ | _ =>
        intro _ _ _ run
        exact False.elim (BodyLayout.NonValue.bodyImpossible (by constructor) run)
      case _ arg =>
        intro _ _ _ run
        rw [Check.exprBodyAt.eq_def] at run
        contradiction
      case _ p ts =>
        intro _ _ _ run
        rw [Check.exprBodyAt.eq_def] at run
        simp only [_root_.Surface.Expr.k] at run
        obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun run
        contradiction
      all_goals exact (show False from recurs).elim

theorem supportedBranches (support : Tables (site c sp) c.st)
    {n i} (limit : n ≤ checkDepth) (bounds : Bounds c sp k n) (le : i ≤ n)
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
      have binders {m} {bs : List SBinder} (small : m ≤ j) (good : Good (quiet k.key u) bs)
          (apart : Good ((site c sp).home u) bs) :
          BinderInputs c sp (quiet k.key u) (m-2) (Branches c sp (quiet k.key u) (m-2)) bs := by
        constructor
        · intro p e pos mem
          exact ih (m-2) (by omega) (by omega)
            (good _ mem).takeBinder_mk.2.takeDomain_in_ (apart _ mem).takeBinder_mk.2.takeDomain_in_
        · intro p t pos mem
          exact bounds.type support (by omega) (by omega)
            (good _ mem).takeBinder_mk.2.takeDomain_type (apart _ mem).takeBinder_mk.2.takeDomain_type
      have block {m b hint} (small : m ≤ j) (good : Good (quiet k.key u) b)
          (apart : Good ((site c sp).home u) b) :
          BlockInputs c sp (quiet k.key u) (m-1) (Branches c sp (quiet k.key u) (m-1)) b hint := by
        obtain ⟨ss,tail,pos⟩ := b
        obtain ⟨lines,last⟩ := good.unwrapBlock
        obtain ⟨sites,final⟩ := apart.unwrapBlock
        refine ⟨?_,ih (m-1) (by omega) (by omega) last final⟩
        intro p ann rhs loc mem
        have form := (lines _ mem).takeStmt_let_
        have place := (sites _ mem).takeStmt_let_
        exact ⟨fun t h => bounds.type support (by omega) (by omega) (form.1 t h) (place.1 t h),
          fun _ => ih (m-1) (by omega) (by omega) form.2 place.2⟩
      obtain ⟨kind,loc⟩ := e
      rw [Branches]
      dsimp only [_root_.Surface.Expr.k]
      split <;> try subst kind
      case _ p => exact True.intro
      case _ callee args =>
        have actual {m : Nat} {xs : List _root_.Surface.Arg} (le : m ≤ j)
            (good : Good (quiet k.key u) xs) (apart : Good ((site c sp).home u) xs) :
            Arguments (Branches c sp (quiet k.key u) m) xs :=
          fun _ _ mem _ => ih m (by omega) (by omega) (good _ mem).takeArg_mk (apart _ mem).takeArg_mk
        obtain ⟨fn,items⟩ := src.ofExpr.takeExprKind_call
        obtain ⟨name,sites⟩ := away.ofExpr.takeExprKind_call
        refine ⟨?_,actual (Nat.sub_le _ _) items sites,?_⟩
        · intro p ts member shape key
          have good := fn.ofExpr
          have apart := name.ofExpr
          rw [shape] at good apart
          exact bounds.instantiate support (by omega) (by omega)
            good.takeExprKind_genericPath.2 apart.takeExprKind_genericPath.2
        intro label x mem
        have good := (items _ mem).takeArg_mk
        have apart := (sites _ mem).takeArg_mk
        refine ⟨fun _ => ih (j-1) (by omega) (by omega) good apart,?_⟩
        have form := good.ofExpr
        have place := apart.ofExpr
        unfold ProbeInputs
        split
        · rename_i a m xs shape
          rw [shape] at form place
          obtain ⟨base,_,values⟩ := form.takeExprKind_method
          obtain ⟨input,_,args⟩ := place.takeExprKind_method
          exact ⟨ih (j-2) (by omega) (by omega) base input,actual (Nat.sub_le _ _) values args⟩
        · rename_i p pos xs shape
          rw [shape] at form place
          exact actual (Nat.sub_le _ _) form.takeExprKind_call.2 place.takeExprKind_call.2
        · rename_i p ts member pos xs shape
          rw [shape] at form place
          obtain ⟨a,values⟩ := form.takeExprKind_call
          obtain ⟨b,args⟩ := place.takeExprKind_call
          exact ⟨fun _ => bounds.instantiate support (by omega) (by omega)
            a.ofMk.takeExprKind_genericPath.2 b.ofMk.takeExprKind_genericPath.2,
            actual (Nat.sub_le _ _) values args⟩
        · exact True.intro
      case _ recv m args =>
        obtain ⟨base,_,values⟩ := src.ofExpr.takeExprKind_method
        obtain ⟨input,_,sites⟩ := away.ofExpr.takeExprKind_method
        refine ⟨ih (j-1) (by omega) (by omega) base input,?_,?_,?_⟩
        · intro label x one hint
          subst args
          exact ih (j-1) (by omega) (by omega) (values _ (.head _)).takeArg_mk
            (sites _ (.head _)).takeArg_mk
        · intro label x mem t
          exact ih (j-2) (by omega) (by omega) (values _ mem).takeArg_mk (sites _ mem).takeArg_mk
        · intro label x mem t
          exact ih (j-3) (by omega) (by omega) (values _ mem).takeArg_mk (sites _ mem).takeArg_mk
      case _ p ts fields base =>
        obtain ⟨_,types,rows,spread⟩ := src.ofExpr.takeExprKind_struct
        obtain ⟨_,args,sites,last⟩ := away.ofExpr.takeExprKind_struct
        refine ⟨fun _ _ => bounds.instantiate support (by omega) (by omega) types args,?_,?_⟩
        · intro f x mem t
          exact ih (j-1) (by omega) (by omega) (rows _ mem).fieldRow.unsome (sites _ mem).fieldRow.unsome
        · intro x h id
          exact ih (j-1) (by omega) (by omega) (spread x h) (last x h)
      case _ p args member =>
        exact fun _ => bounds.instantiate support (by omega) (by omega)
          src.ofExpr.takeExprKind_genericPath.2 away.ofExpr.takeExprKind_genericPath.2
      case _ x arms =>
        obtain ⟨subject,rows⟩ := src.ofExpr.takeExprKind_match_
        obtain ⟨input,sites⟩ := away.ofExpr.takeExprKind_match_
        refine ⟨child subject input,?_⟩
        rintro ⟨p,body,pos⟩ mem hint
        exact child (rows _ mem) (sites _ mem)
      case _ x rows =>
        obtain ⟨subject,arms⟩ := src.ofExpr.takeExprKind_guardedMatch
        obtain ⟨input,sites⟩ := away.ofExpr.takeExprKind_guardedMatch
        refine ⟨child subject input,?_⟩
        rintro ⟨⟨p,body,pos⟩,guard⟩ mem
        obtain ⟨arm,test⟩ := arms _ mem
        obtain ⟨row,filter⟩ := sites _ mem
        exact ⟨fun g h => child (test g h) (filter g h),
          fun _ => child arm.takeArm_mk row.takeArm_mk⟩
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
      case _ key value bs =>
        obtain ⟨input,out,groups⟩ := src.ofExpr.takeExprKind_mapOf
        obtain ⟨keySite,valueSite,sites⟩ := away.ofExpr.takeExprKind_mapOf
        refine ⟨?_,?_,ih (j-1) (by omega) (by omega) out valueSite⟩
        · intro bp psp dom pos singleton kp path
          have mem : _root_.Surface.Binder.mk (.mk (.path bp) psp) dom pos ∈ bs :=
            by rw [singleton]; exact .head _
          have form := (groups _ mem).takeBinder_mk.2
          have place := (sites _ mem).takeBinder_mk.2
          cases dom with
          | in_ => exact ih (j-3) (by omega) (by omega) form.takeDomain_in_ place.takeDomain_in_
          | type => exact bounds.type support (by omega) (by omega) form.takeDomain_type place.takeDomain_type
        · exact fun xs _ => ⟨binders (Nat.sub_le j 1) groups sites,
            ih (j-1) (by omega) (by omega) input keySite⟩
      case _ value bs filter =>
        obtain ⟨item,groups,guard⟩ := src.ofExpr.takeExprKind_setOf
        obtain ⟨out,sites,test⟩ := away.ofExpr.takeExprKind_setOf
        exact ⟨binders (Nat.le_refl _) groups sites,fun f h => child (guard f h) (test f h),child item out⟩
      case _ value bs filter =>
        obtain ⟨item,groups,guard⟩ := src.ofExpr.takeExprKind_seqOf
        obtain ⟨out,sites,test⟩ := away.ofExpr.takeExprKind_seqOf
        exact ⟨binders (Nat.le_refl _) groups sites,fun f h => child (guard f h) (test f h),child item out⟩
      case _ q bs body =>
        obtain ⟨groups,tail⟩ := src.ofExpr.takeExprKind_quant
        obtain ⟨sites,last⟩ := away.ofExpr.takeExprKind_quant
        exact ⟨binders (Nat.le_refl _) groups sites,block (Nat.le_refl _) tail last⟩
      case _ b =>
        exact block (Nat.le_refl _) src.ofExpr.takeExprKind_block away.ofExpr.takeExprKind_block
      case _ test yes other =>
        intro rs ps last chain
        obtain ⟨rows,final⟩ := conditionalChildren chain src
        obtain ⟨sites,stop⟩ := conditionalChildren chain away
        refine ⟨fun r mem => ⟨?_,?_⟩,fun _ => ih (j-1) (by omega) (by omega) final stop⟩
        · exact ih (j-1) (by omega) (by omega) (rows r mem).1 (sites r mem).1
        · exact fun _ => block (Nat.sub_le j 1) (rows r mem).2 (sites r mem).2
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
      all_goals exact True.intro

theorem supportedIntrinsic (support : Tables (site c sp) c.st)
    {i} (limit : i ≤ checkDepth)
    (src : Good (quiet k.key u) e) (away : Good ((site c sp).home u) e) :
    Intrinsic c sp (quiet k.key u) i e w := by
  induction i using Nat.strongRecOn generalizing e w u with
  | ind i ih =>
    have bounds : Bounds c sp k i :=
      fun h child _ _ good disjoint => ih h (by omega) (by omega) good disjoint
    refine (supportedBranches support limit bounds (Nat.le_refl _) src away).intrinsic
      support (by omega) ?_ away
    intro j smaller h child home term good disjoint
    exact ih h (by omega) (by omega) good disjoint

theorem supportedBounds (support : Tables (site c sp) c.st)
    (limit : d ≤ checkDepth) : Bounds c sp k d :=
  fun _ lt _ _ src away => supportedIntrinsic (k := k) support (by omega) src away

/-- The bodies still needed from the enclosing initializer are local
to its own scrutinee and arms. Only declarations can change units. -/
structure Sources (c : Cx) (sp : Span) (k : Focus) (d : Nat) (x : SExpr)
    (arms : List _root_.Surface.Arm) : Prop where
  supported : Tables (site c sp) c.st
  subject : Good ((site c sp).home k.mode.cur) x → Branches c sp k d x none
  body : ∀ row ∈ arms, Good ((site c sp).home k.mode.cur) (armBody row) →
    ∀ hint, Branches c sp k d (armBody row) hint

theorem Sources.calls {n : Nat} (src : Sources c sp k d x arms) (limit : d ≤ checkDepth) :
    ArmCalls c sp k d (n+1) arms ∧
      (ByRole.Apart sp (visit ((n+1)+1) (.expr x)) .pattern → Intrinsic c sp k d x none) := by
  have bounds := supportedBounds (k := k) src.supported limit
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
