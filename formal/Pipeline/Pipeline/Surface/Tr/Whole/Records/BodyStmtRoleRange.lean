import Pipeline.Surface.Tr.Whole.Records.BodyStmtRolePath

/-! F0019, #440. A declaration range evaluates each endpoint in a
temporary constant body. Only the expression can record a pattern. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory (bindRun bindResult)
open BodyHistory.RecordingFrame BodyHistory.Slots

variable {c : Cx} {sp : Span} {k : Focus} {d home : Nat} {b z : St}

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

def Bounds (c : Cx) (sp : Span) (k : Focus) (d : Nat) :=
  ∀ i, i+4 < d → ∀ u (e : SExpr), Good (quiet k.key u) e → Good ((site c sp).home u) e →
    SiteWalk c sp (quiet k.key u) (Check.exprAt i e (some .int))

theorem Bounds.endpoint {i dec} {e : SExpr} (calls : Bounds c sp k d) (lt : i+3 < d)
    (src : Good (quiet k.key home) e) (away : Good ((site c sp).home home) e) :
    SiteWalk c sp (quiet k.key home) (Check.boundConstAt i e dec) := by
  intro b x z run
  cases i with
  | zero => rw [Check.boundConstAt.eq_def] at run; contradiction
  | succ i =>
    obtain ⟨_,_,_,body,write⟩ := BodyLayout.endpointWrite run
    simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at body
    obtain ⟨⟨_,m⟩,good,last⟩ := bindResult body
    cases last
    have eval := calls i (by omega) home e src away (BodyHistory.Pass.uncatch good (fun _ => ⟨_,rfl⟩))
    exact (replaceBody _).trans (eval.trans ((replaceBody b.body).trans (record write)))

theorem Bounds.range {i lo hi closed loc} (calls : Bounds c sp k d) (lt : i+2 < d)
    (src : Good (quiet k.key home) (_root_.Surface.TypeExpr.mk (.range lo hi closed) loc))
    (away : Good ((site c sp).home home) (_root_.Surface.TypeExpr.mk (.range lo hi closed) loc)) :
    SiteWalk c sp (quiet k.key home) (Check.tyAt i (.mk (.range lo hi closed) loc)) := by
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

/-- A generic path first checks its arguments at the use site.
The declaration may then run at a different home. -/
def Generic (c : Cx) (sp : Span) (k : Focus) (d : Nat) : Prop :=
  ∀ i, i+3 < d → ∀ u key args loc, Good (quiet k.key u) args →
    Good ((site c sp).home u) args →
    SiteWalk c sp (quiet k.key u) (Check.instGenericAt i key args loc)

structure Children (c : Cx) (sp : Span) (k : Focus) (d : Nat) : Prop where
  bounds : Bounds c sp k d
  generic : Generic c sp k d

private theorem tuple {ts : List _root_.Surface.TypeExpr} {i}
    (all : ∀ t ∈ ts, SiteWalk c sp k (Check.tyAt i t)) :
    SiteWalk c sp k (ts.mapM (Check.tyAt i)) := by
  induction ts with
  | nil =>
    intro b y z run
    cases run
    exact .refl _
  | cons t ts ih =>
    intro b y z run
    rw [List.mapM_cons] at run
    obtain ⟨_,_,first,rest⟩ := bindRun run
    obtain ⟨_,_,after,last⟩ := bindRun rest
    cases last
    exact (all _ (.head _) first).trans (ih (fun x h => all x (.tail _ h)) after)

theorem Children.type {i t} (calls : Children c sp k d)
    (support : Tables (site c sp) c.st) (limit : d ≤ checkDepth) (lt : i+2 < d)
    (src : Good (quiet k.key home) (t : _root_.Surface.TypeExpr)) (away : Good ((site c sp).home home) t) :
    SiteWalk c sp (quiet k.key home) (Check.tyAt i t) := by
  induction i using Nat.strongRecOn generalizing t home with
  | ind n ih =>
    cases n with
    | zero => intro _ _ _ run; rw [Check.tyAt.eq_def] at run; contradiction
    | succ i =>
      have resolved (j) (le : j ≤ i) (key nm) :
          SiteWalk c sp (quiet k.key home) (Check.typeNamedAt j key nm) := by
        cases j with
        | zero => intro _ _ _ run; rw [Check.typeNamedAt.eq_def] at run; contradiction
        | succ j =>
          have nested : Targets c sp (quiet k.key home) (j+3) := by
            intro n below b x target u m t _ _ _ _ source sites _ ready _ _ run
            exact (ih n (by omega) (by omega) source sites run ready).2
          exact atSite (nested.chain support (by omega) (by omega))
      have localName (nm) : SiteWalk c sp (quiet k.key home) (Check.namedTypeAt i nm) :=
        byName (fun j h => resolved j (Nat.le_of_lt h))
      obtain ⟨kind,loc⟩ := t
      cases kind with
      | range => exact calls.bounds.range lt src away
      | path p args =>
        exact path (fun t h a => ih i (by omega) (by omega) h a) localName
          (resolved i (Nat.le_refl _)) (fun key => calls.generic i lt home key args loc
            src.tpath away.tpath) src.tpath away.tpath
      | anyTrait => exact trait localName
      | fnType => intro _ _ _ run; rw [Check.tyAt.eq_def] at run; contradiction
      | tuple ts =>
        intro b y z run
        rw [Check.tyAt.eq_def] at run
        obtain ⟨_,_,items,last⟩ := bindRun run
        cases last
        exact tuple (fun t h => ih i (by omega) (by omega) (src.ttuple t h) (away.ttuple t h)) items

theorem Children.targets (calls : Children c sp k d)
    (support : Tables (site c sp) c.st) (limit : d ≤ checkDepth) : Targets c sp k d := by
  intro i lt b key target home m t _ _ _ _ src away _ ready _ _ run
  exact (calls.type support limit lt src away run ready).2

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Alias
