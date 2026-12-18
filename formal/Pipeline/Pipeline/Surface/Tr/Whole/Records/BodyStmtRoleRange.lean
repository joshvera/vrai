import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleIntrinsic

/-! F0019, #440. A declaration range evaluates each endpoint in a
temporary constant body. Only the expression can record a pattern. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory (bindRun bindResult)
open BodyHistory.RecordingFrame BodyHistory.Slots

variable {c : Cx} {sp : Span} {k : Focus} {d : Nat} {mode : Mode} {b z : St}

private theorem replaceBody (body : Check.Body) :
    Carries (policy c sp) (Ready c k) b { b with body := body } := by
  intro start
  refine ⟨⟨⟨start.1.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,start.1.mode⟩,?_⟩,
    unchanged (f := modify (fun s => { s with body := body })) (y := ()) rfl rfl⟩
  intro pos h
  have q := start.2 pos h
  exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩

private theorem record {p name key} (run : Check.recordBound b p name = .ok (key,z)) :
    Carries (policy c sp) (Ready c k) b z := by
  have same : z = { b with boundNames := z.boundNames, boundExprs := z.boundExprs } := by
    unfold Check.recordBound at run
    dsimp only at run
    repeat' first | split at run | contradiction | (cases run; rfl)
  intro start
  rw [same]
  refine ⟨⟨⟨start.1.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,start.1.mode⟩,?_⟩,
    unchanged (f := modify (fun s => { s with boundNames := z.boundNames, boundExprs := z.boundExprs })) (y := ()) rfl rfl⟩
  intro pos h
  have q := start.2 pos h
  exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩

/-- Type arguments and annotations keep the current recording mode.
Entering a declaration resets it. Both routes watch the same address. -/
def Bounds (c : Cx) (sp : Span) (k : Focus) (d : Nat) :=
  ∀ i, i+4 < d → ∀ (m : Mode) (e : SExpr), Good (⟨k.key,m⟩ : Focus) e →
    Good ((site c sp).home m.cur) e → Intrinsic c sp ⟨k.key,m⟩ i e (some .int)

theorem Bounds.endpoint {i dec} {e : SExpr} (calls : Bounds c sp k d) (lt : i+3 < d)
    (src : Good (⟨k.key,mode⟩ : Focus) e) (away : Good ((site c sp).home mode.cur) e) :
    SiteWalk c sp (⟨k.key,mode⟩ : Focus) (Check.boundConstAt i e dec) := by
  intro b x z run
  cases i with
  | zero => rw [Check.boundConstAt.eq_def] at run; contradiction
  | succ i =>
    obtain ⟨_,_,_,body,write⟩ := BodyLayout.endpointWrite run
    simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at body
    obtain ⟨⟨_,m⟩,good,last⟩ := bindResult body
    cases last
    have eval := (calls i (by omega) mode e src away).walk
      (BodyHistory.Pass.uncatch good (fun _ => ⟨_,rfl⟩))
    exact (replaceBody _).trans (eval.trans ((replaceBody b.body).trans (record write)))

theorem Bounds.range {i lo hi closed loc} (calls : Bounds c sp k d) (lt : i+2 < d)
    (src : Good (⟨k.key,mode⟩ : Focus) (_root_.Surface.TypeExpr.mk (.range lo hi closed) loc))
    (away : Good ((site c sp).home mode.cur) (_root_.Surface.TypeExpr.mk (.range lo hi closed) loc)) :
    SiteWalk c sp (⟨k.key,mode⟩ : Focus) (Check.tyAt i (.mk (.range lo hi closed) loc)) := by
  intro b x z run
  cases i with
  | zero => rw [Check.tyAt.eq_def] at run; contradiction
  | succ i =>
    rw [Check.tyAt.eq_def] at run
    obtain ⟨_,_,left,next⟩ := bindRun run
    obtain ⟨_,_,right,last⟩ := bindRun next
    cases last
    exact (calls.endpoint lt src.trange.1 away.trange.1 left).trans
      (calls.endpoint lt src.trange.2 away.trange.2 right)

/-- The bound counts three enclosing calls. A top-level type itself
can use the full checker depth. -/
theorem Bounds.type {i t} (calls : Bounds c sp k d)
    (support : Tables (site c sp) c.st) (limit : d ≤ checkDepth+3) (lt : i+2 < d)
    (src : Good (⟨k.key,mode⟩ : Focus) (t : _root_.Surface.TypeExpr)) (away : Good ((site c sp).home mode.cur) t) :
    SiteWalk c sp (⟨k.key,mode⟩ : Focus) (Check.tyAt i t) := by
  induction i using Nat.strongRecOn generalizing t mode with
  | ind n ih =>
    cases n with
    | zero => intro _ _ _ run; rw [Check.tyAt.eq_def] at run; contradiction
    | succ i =>
      have resolved (j) (le : j ≤ i) (key nm) :
          SiteWalk c sp (⟨k.key,mode⟩ : Focus) (Check.typeNamedAt j key nm) := by
        cases j with
        | zero => intro _ _ _ run; rw [Check.typeNamedAt.eq_def] at run; contradiction
        | succ j =>
          have nested : Targets c sp (⟨k.key,mode⟩ : Focus) (j+3) := by
            intro n below b x target u m t _ _ _ _ source sites _ ready _ _ run
            exact (ih n (by omega) (by omega) source sites run ready).2
          exact atSite (nested.chain support (by omega) (by omega))
      have localName (nm) : SiteWalk c sp (⟨k.key,mode⟩ : Focus) (Check.namedTypeAt i nm) :=
        byName (fun j h => resolved j (Nat.le_of_lt h))
      obtain ⟨kind,loc⟩ := t
      cases kind with
      | range => exact calls.range lt src away
      | path p args =>
        refine path (fun t h a => ih i (by omega) (by omega) h a) localName
          (resolved i (Nat.le_refl _)) ?_ src.tpath away.tpath
        intro key
        cases i with
        | zero => intro _ _ _ run; rw [Check.instGenericAt.eq_def] at run; contradiction
        | succ i =>
          have below (j) (h : j ≤ i) (u) : AtHome c sp k j u :=
            fun t good sites => ih j (by omega) (by omega) good sites
          apply genericAt (fun _ good sites => ih i (by omega) (by omega) good sites) _ src.tpath away.tpath
          intro tys
          cases i with
          | zero => intro _ _ _ run; rw [Check.instTysAt.eq_def] at run; contradiction
          | succ j => exact instanceAt support (below j (Nat.le_succ j))
      | anyTrait => exact trait localName
      | fnType => intro _ _ _ run; rw [Check.tyAt.eq_def] at run; contradiction
      | tuple ts =>
        intro b y z run
        rw [Check.tyAt.eq_def] at run
        obtain ⟨_,_,items,last⟩ := bindRun run
        cases last
        exact SiteWalk.list (fun t h => ih i (by omega) (by omega) (src.ttuple t h) (away.ttuple t h)) items

theorem Bounds.targets (calls : Bounds c sp k d)
    (support : Tables (site c sp) c.st) (limit : d ≤ checkDepth+3) : Targets c sp k d := by
  intro i lt b key target home m t _ _ _ _ src away _ ready _ _ run
  exact (calls.type support limit lt src away run ready).2

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
