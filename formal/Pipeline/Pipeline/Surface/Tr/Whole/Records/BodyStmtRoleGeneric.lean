import Pipeline.Surface.Tr.Whole.Records.BodyStmtRolePath

/-! F0019, #440. Keep pattern support at both ends of a generic
instantiation. Argument types use the caller's unit and payload types
use the declaration's unit and the actual parameter substitution. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory (bindRun)
open BodyHistory.RecordingFrame BodyHistory.Slots

variable {c : Cx} {sp : Span} {k : Focus} {n home : Nat} {α β : Type}

namespace SiteWalk

theorem bind {f : M α} {g : α → M β} (first : SiteWalk c sp k f)
    (rest : ∀ a, SiteWalk c sp k (g a)) : SiteWalk c sp k (f >>= g) := by
  intro b x z run
  obtain ⟨a,_,left,right⟩ := bindRun run
  exact (first left).trans (rest a right)

theorem read {g : St → M α} (rest : ∀ b, Ready c k b → SiteWalk c sp k (g b)) :
    SiteWalk c sp k (get >>= g) := by
  intro b x z run start
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  exact rest b start run start

theorem ret (a : α) : SiteWalk c sp k (pure a) := atSite (Walks.pure _)

theorem loop {xs : List α} {init : β} {f : α → β → M (ForInStep β)}
    (each : ∀ a ∈ xs, ∀ v, SiteWalk c sp k (f a v)) :
    SiteWalk c sp k (forIn xs init f) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind (each x (.head _) init)
    intro step
    cases step with
    | done => exact ret _
    | yield => exact ih (fun a h => each a (.tail _ h))

theorem list {xs : List α} {f : α → M β}
    (each : ∀ a ∈ xs, SiteWalk c sp k (f a)) : SiteWalk c sp k (xs.mapM f) := by
  induction xs with
  | nil => rw [List.mapM_nil]; exact ret _
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply bind (each x (.head _))
    intro _
    apply bind (ih (fun a h => each a (.tail _ h)))
    intro _; exact ret _

theorem declaration {sub} {f : M α} (inner : SiteWalk c sp (quiet k.key home) f) :
    SiteWalk c sp k (Check.inDeclaration home sub f) := by
  intro b x z run start
  obtain ⟨m,work,rfl⟩ := Alias.declared run
  let enter := fun s => { Alias.enter home s with tySubst := sub }
  have ready : Ready c (quiet k.key home) (enter b) := by
    refine ⟨⟨start.1.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,rfl⟩,?_⟩
    intro pos h
    have q := start.2 pos h
    exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩
  obtain ⟨post,steps⟩ := inner work ready
  refine ⟨⟨⟨post.1.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,start.1.mode⟩,?_⟩,
    .seq (unchanged (f := modify enter) (y := ()) rfl rfl)
      (.seq steps (unchanged (f := modify (Alias.restore b)) (y := ()) rfl rfl))⟩
  intro pos h
  have q := post.2 pos h
  exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩

end SiteWalk

namespace Alias

private theorem cache {f : St → St}
    (roles : ∀ s, (f s).patternRoles = s.patternRoles)
    (keep : ∀ s, Ready c k s → Ready c k (f s)) :
    SiteWalk c sp k (modify f : M Unit) := by
  intro b x z run start
  cases run
  exact ⟨keep b start,unchanged (f := modify f) (y := ()) rfl (roles b)⟩

local macro "cache_step" : tactic => `(tactic| (
  refine cache (fun _ => rfl) ?_
  intro s start
  refine ⟨⟨start.1.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,start.1.mode⟩,?_⟩
  intro pos h
  have q := start.2 pos h
  exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩))

private theorem allocate {unit : Nat} {name key : String} {kind : Check.DefKind}
    {tys : List Check.Ty} :
    SiteWalk c sp k (do
      let id := (← get).types.size
      modify fun (s : St) => { s with
        types := s.types.push ⟨name,kind⟩
        typeUnits := s.typeUnits.push unit
        monoTypes := ((key,tys), .def_ id) :: s.monoTypes
        monoOrigin := s.monoOrigin.insert id (key,tys) }
      return id : M Nat) := by
  apply SiteWalk.read
  intro _ _
  apply SiteWalk.bind
  · cache_step
  intro _; exact SiteWalk.ret _

def AtHome (c : Cx) (sp : Span) (k : Focus) (n u : Nat) : Prop :=
  ∀ t : _root_.Surface.TypeExpr, Good (quiet k.key u) t → Good ((site c sp).home u) t →
    SiteWalk c sp (quiet k.key u) (Check.tyAt n t)

/-- A cached constant leaves the slot alone. On a miss follow the
declared type at its own unit, including any patterns in its bounds. -/
theorem constantType {key loc} (support : Tables (site c sp) c.st)
    (ty : ∀ u, AtHome c sp k n u) :
    SiteWalk c sp k (Check.constTyAt (n+1) key loc) := by
  rw [Check.constTyAt.eq_def]
  dsimp only
  apply SiteWalk.read
  intro _ _
  split
  · exact SiteWalk.ret _
  apply SiteWalk.read
  intro _ _
  split
  · exact atSite (Walks.failure _)
  apply SiteWalk.read
  intro b start
  split
  · rename_i row hit
    have src : Good (quiet k.key row.unit) row.item.ty := start.1.sources.consts key _ hit
    have away : Good ((site c sp).home row.unit) row.item.ty := (start.2 sp support).consts key _ hit
    apply SiteWalk.bind
    · cache_step
    intro _
    apply SiteWalk.bind (SiteWalk.declaration (ty row.unit _ src away))
    intro _
    apply SiteWalk.bind
    · cache_step
    intro _
    exact SiteWalk.ret _
  · exact atSite (Walks.failure _)

private theorem fields {ds : List _root_.Surface.FieldDecl} (ty : AtHome c sp k n home)
    (src : Good (quiet k.key home) ds) (away : Good ((site c sp).home home) ds) :
    SiteWalk c sp (quiet k.key home) (do
      let mut out : List Check.Field := []
      for d in ds do
        if out.any (·.name == d.name.text) then
          Check.err d.name.span s!"field {d.name.text} is declared twice"
        out := out ++ [⟨d.name.text, ← Check.tyAt n d.ty⟩]
      return out : M (List Check.Field)) := by
  apply SiteWalk.bind
  · apply SiteWalk.loop
    intro field mem prior
    dsimp only
    split
    · exact atSite (Walks.failure _)
    apply SiteWalk.bind (ty field.ty (src field mem) (away field mem))
    intro _; exact SiteWalk.ret _
  intro _; exact SiteWalk.ret _

set_option maxHeartbeats 1500000 in
/-- A hit skips the declaration. On a miss take both source facts from
the exact table row selected by the checker, before entering its unit. -/
theorem instanceAt {key tys loc} (support : Tables (site c sp) c.st)
    (ty : ∀ u, AtHome c sp k n u) :
    SiteWalk c sp k (Check.instTysAt (n+1) key tys loc) := by
  rw [Check.instTysAt.eq_def]
  apply SiteWalk.read
  intro _ _
  split
  · exact SiteWalk.ret _
  apply SiteWalk.bind
  · apply SiteWalk.list
    intro t _
    exact atSite (Walks.fromEmpty fun _ => Prefix.showTy t)
  intro names
  apply SiteWalk.read
  intro b start
  split
  · rename_i item u hit
    have src : Good (quiet k.key u) item := start.1.sources.structs key _ hit
    have away : Good ((site c sp).home u) item := (start.2 sp support).structs key _ hit
    apply SiteWalk.bind allocate
    intro _
    apply SiteWalk.bind (SiteWalk.declaration (fields (ty u) src.1 away.1))
    intro _
    apply SiteWalk.bind
    · cache_step
    intro _; exact SiteWalk.ret _
  apply SiteWalk.read
  intro b start
  split
  · rename_i item u hit
    have src : Good (quiet k.key u) item.def_ := start.1.sources.types key _ hit
    have away : Good ((site c sp).home u) item.def_ := (start.2 sp support).types key _ hit
    cases form : item.def_ with
    | atoms => exact atSite (Walks.failure _)
    | alias target =>
      rw [form] at src away
      apply SiteWalk.read
      intro _ _
      split
      · exact atSite (Walks.failure _)
      apply SiteWalk.bind
      · cache_step
      intro _
      apply SiteWalk.bind (SiteWalk.declaration (ty u target src away))
      intro _
      apply SiteWalk.bind
      · cache_step
      intro _; exact SiteWalk.ret _
    | variant ds =>
      rw [form] at src away
      apply SiteWalk.bind allocate
      intro _
      apply SiteWalk.bind
      · apply SiteWalk.declaration
        apply SiteWalk.bind
        · apply SiteWalk.loop
          intro ctor mem _
          have left : Good (quiet k.key u) ctor.payload := src ctor mem
          have right : Good ((site c sp).home u) ctor.payload := away ctor mem
          dsimp only
          split
          · exact atSite (Walks.failure _)
          cases p : ctor.payload <;> rw [p] at left right <;> apply SiteWalk.bind
          case none.first => exact SiteWalk.ret _
          case named.first => exact fields (ty u) left right
          case positional.first =>
            apply SiteWalk.list
            rintro ⟨t,j⟩ ht
            have member := (List.of_mem_zip ht).1
            apply SiteWalk.bind (ty u t (left t member) (right t member))
            intro _; exact SiteWalk.ret _
          all_goals intro _; exact SiteWalk.ret _
        intro _; exact SiteWalk.ret _
      intro _
      apply SiteWalk.bind
      · cache_step
      intro _; exact SiteWalk.ret _
  · exact atSite (Walks.failure _)

/-- Check arguments in order before consulting the instance cache. -/
theorem genericAt {key args loc}
    (ty : ∀ t : _root_.Surface.TypeExpr, Good k t → Good ((site c sp).home k.mode.cur) t →
      SiteWalk c sp k (Check.tyAt n t))
    (inst : ∀ tys, SiteWalk c sp k (Check.instTysAt n key tys loc))
    (src : Good k args) (away : Good ((site c sp).home k.mode.cur) args) :
    SiteWalk c sp k (Check.instGenericAt (n+1) key args loc) := by
  rw [Check.instGenericAt.eq_def]
  apply SiteWalk.read
  intro _ _
  dsimp only
  split
  all_goals try exact atSite (Walks.failure _)
  all_goals
    apply SiteWalk.bind (SiteWalk.ret _)
    rintro ⟨_,_⟩
    split
    · exact atSite (Walks.failure _)
    apply SiteWalk.bind (SiteWalk.list (fun t mem => ty t (src t mem) (away t mem)))
    exact inst

end Alias
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
