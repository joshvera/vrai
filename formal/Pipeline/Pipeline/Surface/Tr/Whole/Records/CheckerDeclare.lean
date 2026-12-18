import Pipeline.Surface.Tr.Whole.Records.CheckerBook

/-! Read the two nested loops of declareCallables directly. Each
successful iteration adds exactly its ordinary headers to the book. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

variable {s t : St} {α : Type}

/-- Unit changes and metadata collection leave the recordings alone. -/
def HeaderMeta (s t : St) : Prop :=
  t = {s with
    cur := t.cur
    genericImpls := t.genericImpls
    builtinImpls := t.builtinImpls
    plainReturns := t.plainReturns}

theorem HeaderMeta.trans {z} (a : HeaderMeta s t) (b : HeaderMeta t z) : HeaderMeta s z := by
  unfold HeaderMeta at *
  exact b.trans (by rw [a])

private theorem metadata {β : Type} {xs : List α} {init final : β}
    {f : α → β → M (ForInStep β)}
    (run : (forIn xs init f).run s = .ok (final,t))
    (step : ∀ i acc s t r, (f i acc).run s = .ok (r,t) → HeaderMeta s t) : HeaderMeta s t := by
  induction xs generalizing s init with
  | nil => rw [List.forIn_nil] at run; cases run; rfl
  | cons i xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,z,h,rest⟩ := bindRun run
    apply (step _ _ _ _ _ h).trans
    cases r with
    | done => cases rest; rfl
    | yield => exact ih rest

/-- Type visits between publishing the source item and installing
its signature. An action can also inspect its result's fields. -/
inductive HeaderTypes : St → St → Check.Callable → Prop where
  | formula {s : St} {f fair u} : HeaderTypes s s (.formula f fair u)
  | typed {s x y z : St} {o : Option Ident} {owner init ps rt} {f : FnItem} {row}
      (own : (o.mapM Check.namedType).run s = .ok (owner,x))
      (start : init = [] ∨ ∃ ty, owner = some ty ∧ init = [ty])
      (params : (paramTypes (fun p => Check.withSelfTy owner (Check.ty p)) f.params init).run x =
        .ok (ps,y))
      (result : (Check.withSelfTy owner (Check.ty f.ret)).run y = .ok (rt,z))
      (shape : row = .fn ps rt ∨ row = .action ps rt) : HeaderTypes s z row
  | fields {s z t : St} {row ty fs}
      (prefixRun : HeaderTypes s z row)
      (query : (Check.structFields ty).run z = .ok (fs,t)) : HeaderTypes s t row

/-- Keep each ordinary registration in source order, including its
pre-signature absence test. The type checks can install fresh bounds. -/
inductive HeaderWalk : St → St → Prop where
  | metadata {s t : St} (same : HeaderMeta s t) : HeaderWalk s t
  | append {s t z : St} (a : HeaderWalk s t) (b : HeaderWalk t z) : HeaderWalk s z
  | install {s z : St} {j : Slot} {k row}
      (v : Valid s j) (eq : key s j.1 j.2 = k)
      (fresh : s.callables.get? k = none)
      (types : HeaderTypes (putItem s k j) z row)
      (pre : Progress true (putItem s k j) z)
      (stage : Stage s (putCall z k row) [j]) : HeaderWalk s (putCall z k row)

/-- Retain the actual item and owner of each type check. Two
different source signatures can have the same checked parameter types. -/
inductive HeaderInput (j : Slot) : St → St → Check.Callable → Prop where
  | formula {s : St} {fair} : HeaderInput j s s (.formula j.2.2.2 fair s.cur)
  | typed {s x y z : St} {owner init ps rt row}
      (own : (j.2.1.mapM Check.namedType).run s = .ok (owner,x))
      (start : init = [] ∨ ∃ ty, owner = some ty ∧ init = [ty])
      (params : (paramTypes (fun p => Check.withSelfTy owner (Check.ty p)) j.2.2.2.params init).run x =
        .ok (ps,y))
      (result : (Check.withSelfTy owner (Check.ty j.2.2.2.ret)).run y = .ok (rt,z))
      (shape : row = .fn ps rt ∨ row = .action ps rt) : HeaderInput j s z row
  | fields {s z t : St} {row ty fs}
      (prior : HeaderInput j s z row)
      (query : (Check.structFields ty).run z = .ok (fs,t)) : HeaderInput j s t row

theorem HeaderInput.types {j row} (h : HeaderInput j s t row) : HeaderTypes s t row := by
  induction h with
  | formula => exact .formula
  | typed own start params result shape => exact .typed (f := j.2.2.2) own start params result shape
  | fields _ query ih => exact .fields ih query

inductive Registration : St → St → Slot → Prop where
  | install {s z : St} {j : Slot} {k row}
      (unit : s.cur = j.1) (v : Valid s j) (eq : key s j.1 j.2 = k)
      (fresh : s.callables.get? k = none)
      (types : HeaderInput j (putItem s k j) z row)
      (pre : Progress true (putItem s k j) z)
      (stage : Stage s (putCall z k row) [j]) : Registration s (putCall z k row) j

inductive Registrations (allow : Slot → Prop) : St → St → Prop where
  | metadata {s t : St} (same : HeaderMeta s t) : Registrations allow s t
  | append {s t z : St} (a : Registrations allow s t) (b : Registrations allow t z) :
      Registrations allow s z
  | one {s t j} (ok : allow j) (reg : Registration s t j) : Registrations allow s t

theorem Registrations.walk {allow} (h : Registrations allow s t) : HeaderWalk s t := by
  induction h with
  | metadata same => exact .metadata same
  | append _ _ l r => exact .append l r
  | one _ reg =>
    cases reg with
    | install _ v eq fresh types pre stage => exact .install v eq fresh types.types pre stage

/-- Metadata collection can extend the implementation registries
between headers. Retain the source location invariant at those cuts. -/
inductive LocatedWalk : St → St → Prop where
  | metadata {s t : St} (same : HeaderMeta s t) (keep : Located s → Located t) : LocatedWalk s t
  | append {s t z : St} (a : LocatedWalk s t) (b : LocatedWalk t z) : LocatedWalk s z
  | one {s t : St} {j : Slot} (reg : Registration s t j) : LocatedWalk s t

theorem LocatedWalk.registrations (h : LocatedWalk s t) : Registrations (fun _ => True) s t := by
  induction h with
  | metadata same _ => exact .metadata same
  | append _ _ left right => exact left.append right
  | one reg => exact .one trivial reg

private theorem fold {as : List α} {f : α → PUnit → M (ForInStep PUnit)}
    (out : St → α → List Slot) (domain : St → α → Prop)
    (same : ∀ {s t}, Env s t → ∀ i, out t i = out s i)
    (valid : ∀ {s t}, Env s t → t.cur = s.cur → ∀ i, domain s i → domain t i)
    (all : ∀ i ∈ as, domain s i)
    (run : (forIn as PUnit.unit f).run s = .ok (PUnit.unit,t))
    (step : ∀ i s t r, domain s i → (f i PUnit.unit).run s = .ok (r,t) →
      r = .yield PUnit.unit ∧ Stage s t (out s i) ∧ LocatedWalk s t) :
    Stage s t (as.flatMap (out s)) ∧ LocatedWalk s t := by
  induction as generalizing s with
  | nil => rw [List.forIn_nil] at run; cases run; exact ⟨(Progress.refl _).stage,.metadata rfl id⟩
  | cons i is ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,z,h,run⟩ := bindRun run
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp all
    obtain ⟨rfl,e,head⟩ := step i s z r a h
    have tail := ih (fun j mem => valid e.trail.env e.cur j (b j mem)) run
    rw [funext (same e.trail.env)] at tail
    exact ⟨e.append tail.1,head.append tail.2⟩

private theorem branch {p : Prop} [Decidable p] {a b : M α} {r}
    (run : (if p then a else b).run s = .ok (r,t)) :
    (p ∧ a.run s = .ok (r,t)) ∨ (¬p ∧ b.run s = .ok (r,t)) := by
  split at run <;> simp_all

open Check (err namedType withSelfTy ty structFields) in
/-- The shared continuation of declareCallables after the optional
opaque-return update. The match on the return annotation only selects
a branch, so the proof retains the chosen classification. -/
private def installHeader (u : Nat) (owner : Option Ident) (f : FnItem) (k : String)
    (formula : Option Bool) : M (ForInStep PUnit) := do
  modify fun s => { s with fnDefs := s.fnDefs.insert k (f,u) }
  if let some fair := formula then
    if f.kind == .action || f.selfParam.isSome || !f.params.isEmpty then
      err f.name.span s!"{f.name.text} returns a formula, so it is a `fn` without parameters"
    let cur := (← get).cur
    modify fun s => { s with callables := s.callables.insert k (.formula f fair cur) }
    return .yield ()
  let ownerTy ← owner.mapM namedType
  let mut params : List Check.Ty := []
  if let some sp := f.selfParam then
    let some o := ownerTy | err sp.span "`self` is a parameter of a method, in an `impl`"
    params := [o]
  for p in f.params do
    let .mk _ pt _ := p
    params := params ++ [← withSelfTy ownerTy (ty pt)]
  let ret ← withSelfTy ownerTy (ty f.ret)
  match f.kind with
  | .fn => modify fun s => { s with callables := s.callables.insert k (.fn params ret) }
  | .action =>
    let state := match ret with | .tuple [a, _] => a | t => t
    let read := f.selfParam.any (·.mode == .borrow)
    if !read && !(← get).plainReturns.contains k && (← structFields state).isNone then
      err f.ret.sp s!"action {f.name.text} must return a state, a struct, or a state and a result: `-> (S, T)`"
    modify fun s => { s with callables := s.callables.insert k (.action params ret) }
  return .yield ()

private theorem installed {u o i f k formula r} (unit : s.cur = u)
    (v : Valid s (u,o,i,f)) (eq : key s u (o,i,f) = k)
    (fresh : s.callables.get? k = none)
    (classify : formulaClass f = formula)
    (run : (installHeader u o f k formula).run s = .ok (r,t)) :
    r = .yield PUnit.unit ∧ Stage s t [(u,o,i,f)] ∧ LocatedWalk s t := by
  unfold installHeader at run
  obtain ⟨⟨⟩,z,put,ok⟩ := bindRun run
  clear run
  have base : z = putItem s k (u,o,i,f) := by cases put; rfl
  clear put
  cases formula with
  | some fair =>
    rcases branch ok with ⟨_,bad⟩ | ⟨_,good⟩
    · contradiction
    · cases good
      subst z
      have pre := Progress.refl (b := true) (putItem s k (u,o,i,f))
      have stage := Stage.register (c := .formula f fair s.cur) v eq fresh pre
        (by intro a h; contradiction)
      exact ⟨rfl,stage,.one (.install unit v eq fresh .formula pre stage)⟩
  | none =>
    obtain ⟨owner,x,own,rest⟩ := bindRun ok
    have ownerEffect : Progress true (putItem s k (u,o,i,f)) x := by
      rw [← base]
      refine Safe.progress ?_ own
      checker_effect
    subst z
    clear ok
    have types : ∀ o pt, Safe (Check.withSelfTy o (Check.ty pt)) := by
      intros; checker_effect
    cases self : f.selfParam <;> simp only [self] at rest
    case' some sp =>
      cases owner
      case none => contradiction
    all_goals
      obtain ⟨ps,y,par,ret⟩ := bindRun rest
      have hp : Progress true x y ∧ ps.length = f.params.length + f.selfParam.toList.length := by
        rw [self]
        first | exact params (xs := f.params) (init := []) (types _) par
              | exact params (xs := f.params) (init := [_]) (types _) par
      obtain ⟨rt,w,rtRun,write⟩ := bindRun ret
      have pre := (ownerEffect.trans hp.1).trans ((types _ _).progress rtRun)
      have checked {row : Check.Callable} (shape : row = .fn ps rt ∨ row = .action ps rt) :
          HeaderInput (u,o,i,f) (putItem s k (u,o,i,f)) w row := by
        first
        | exact .typed own (.inl rfl) par rtRun shape
        | exact .typed own (.inr ⟨_,rfl,rfl⟩) par rtRun shape
      clear rest ret
      cases kind : f.kind <;> simp only [kind] at write
      case fn =>
        cases write
        have stage := Stage.register (c := .fn ps rt) v eq fresh pre
          (by intro a sig; cases sig; exact ⟨kind,hp.2,classify⟩)
        exact ⟨rfl,stage,.one (.install unit v eq fresh (checked (.inl rfl)) pre stage)⟩
      case action =>
        rw [StateT.run_bind,StateT.run_get,pure_bind] at write
        obtain ⟨fields,last,query,check⟩ := bindRun write
        rcases branch check with ⟨_,bad⟩ | ⟨_,done⟩
        · contradiction
        cases done
        have post := pre.trans ((Safe.structFields _).progress query)
        have stage := Stage.register (c := .action ps rt) v eq fresh post
          (by intro a sig; cases sig; exact ⟨kind,hp.2,classify⟩)
        exact ⟨rfl,stage,.one (.install unit v eq fresh (.fields (checked (.inr rfl)) query) post stage)⟩

set_option maxHeartbeats 1500000 in
theorem locatedWalk (run : Check.declareCallables.run s = .ok ((),t)) :
    Stage s t (slots s (List.range s.units.size)) ∧ LocatedWalk s t := by
  unfold Check.declareCallables at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟩,z,loop,last⟩ := bindRun run
  cases last
  refine fold (fun s u => (items s u).map (u,·)) (fun s u => u ∈ List.range s.units.size)
    (fun e i => by rw [e.itemsEq]) (fun e _ i h => by rwa [e.units])
    (fun _ h => h) loop ?_
  intro u a b r hu ok
  clear loop run
  dsimp only at ok
  obtain ⟨⟨⟩,c,inside,done⟩ := bindRun ok
  cases done
  obtain ⟨z,body,rfl⟩ := inUnitEffect inside
  suffices staged : Stage {a with cur := u} z ((items a u).map (u,·)) ∧
      LocatedWalk {a with cur := u} z from
    ⟨rfl,Stage.localUnit staged.1,.append (.metadata (t := {a with cur := u}) rfl id)
      (staged.2.append (.metadata rfl id))⟩
  obtain ⟨file,x,unit,afterUnit⟩ := bindRun body
  obtain ⟨returns,y,prep,checking⟩ := bindRun afterUnit
  have ex : Progress true {a with cur := u} x := (show Safe Check.unit by checker_effect).progress unit
  have ey : Progress true x y := by
    have valid : u < x.units.size := by
      rw [ex.toEffect.env.units]
      exact List.mem_range.mp hu
    refine (show From true x _ from ?_) (.refl _) prep
    apply forMembers
    intro item member acc
    cases item <;> dsimp only <;> try checker_effect
    case impl i =>
      have src : HasImpl x.units u i := by
        cases unit
        exact ⟨valid,member⟩
      apply seq
      · checker_effect
      intro builtin
      split
      · apply seq
        · intro s prior v t ok
          cases ok
          apply prior.trans
          refine ⟨.same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl,rfl,.same rfl rfl,?_,
            (fun _ => .same rfl rfl rfl rfl rfl rfl rfl),.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl,fun _ => .same rfl⟩
          intro h
          refine ⟨h.1,?_,h.2.2⟩
          intro k imp mem
          rcases List.mem_append.mp mem with old | new
          · exact h.2.1 _ _ old
          · cases List.mem_singleton.mp new
            exact (show HasImpl s.units u i by rwa [prior.toEffect.env.units])
        · checker_effect
      · apply seq
        · checker_effect
        intro mono
        split
        · apply seq
          · checker_effect
          intro key
          apply seq
          · intro s prior v t ok
            cases ok
            apply prior.trans
            refine ⟨.same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl,rfl,.same rfl rfl,?_,
              (fun _ => .same rfl rfl rfl rfl rfl rfl rfl),.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl,fun _ => .same rfl⟩
            intro h
            refine ⟨?_,h.2⟩
            intro k rows hit j imp mem
            simp only [Std.HashMap.get?_insert] at hit
            split at hit
            · cases hit
              rcases List.mem_append.mp mem with old | new
              · rw [Std.HashMap.getD_eq_getD_getElem?] at old
                cases decl : s.genericImpls[key]? <;> rw [decl] at old
                · contradiction
                · exact h.1 key _ decl _ _ old
              · cases List.mem_singleton.mp new
                exact (show HasImpl s.units u i by rwa [prior.toEffect.env.units])
            · exact h.1 _ _ hit _ _ mem
          · checker_effect
        · checker_effect
  have metaStep : HeaderMeta x y := by
    clear ok body inside checking afterUnit
    refine metadata prep ?_
    intro item acc s t r h
    cases item <;> dsimp only at h <;> try (cases h; rfl)
    case trait tr =>
      split at h
      · obtain ⟨_,_,loop,done⟩ := bindRun h
        cases done
        exact metadata loop (by intros; rename_i head; cases head; rfl)
      cases h; rfl
    case impl i =>
      obtain ⟨v,w,head,tail⟩ := bindRun h
      have same : w = s := by
        clear tail h prep
        unfold Check.builtinHead Check.q Check.unit at head
        split at head
        · cases head; rfl
        split at head
        · cases head; rfl
        simp only [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at head
        split at head <;> cases head <;> rfl
      subst w
      split at tail
      · cases tail; rfl
      obtain ⟨_,w,mono,tail⟩ := bindRun tail
      have eq : w = s := by
        unfold Check.monoImpl at mono
        rw [StateT.run_bind,head,okBind] at mono
        cases mono; rfl
      subst w
      split at tail <;> cases tail <;> rfl
  have metaUnit : HeaderMeta {a with cur := u} x := by cases unit; rfl
  clear unit prep inside body afterUnit ok
  have start := ex.trans ey
  rw [StateT.run_bind,itemsRun,okBind] at checking
  obtain ⟨⟨⟩,d,steps,last⟩ := bindRun checking
  cases last
  refine (fun (rest : Stage y z ((items a u).map (u,·)) ∧ LocatedWalk y z) => ⟨Stage.before start rest.1,
    .append (.metadata (metaUnit.trans metaStep) start.located) rest.2⟩) ?_
  have eu : Env a y := ⟨start.input,(start.names rfl).1,(start.names rfl).2⟩
  have cur : y.cur = u := start.cur
  rw [← eu.itemsEq]
  rw [cur] at steps
  clear checking
  have flatten : (items y u).map (u,·) = (items y u).flatMap (fun h => [(u,h)]) := by
    generalize items y u = hs
    induction hs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [flatten]
  refine fold (fun _ h => [(u,h)]) (fun s h => s.cur = u ∧ Valid s (u,h))
    (fun _ _ => rfl) (fun e hc _ h => ⟨hc.trans h.1,e.valid.mpr h.2⟩)
    (fun h hh => ⟨cur,by simpa only [eu.units] using hu,hh⟩) steps ?_
  rintro ⟨o,i,f⟩ a b r ⟨hc,v⟩ run
  clear steps
  rcases branch run with ⟨_,choose⟩ | ⟨_,bad⟩
  case inr => contradiction
  clear run
  obtain ⟨k,w,query,rest⟩ := bindRun choose
  have ans := keyRun a (o,i,f)
  rw [ans] at query
  cases query
  obtain ⟨d,x,read,check⟩ := bindRun rest
  cases read
  rcases branch check with ⟨_,bad⟩ | ⟨miss,record⟩
  · contradiction
  have eq : key a u (o,i,f) = key a a.cur (o,i,f) := by rw [hc]
  have fresh := absent miss
  clear choose rest check
  let form : Option Bool := match f.ret with
    | .mk (.path p []) _ => match p.segments with
      | [n] => if n.text == "Temporal" then some false else if n.text == "Fairness" then some true else none
      | _ => none
    | _ => none
  split at record
  · split at record
    · split at record
      · exact installed (formula := form) hc v eq fresh rfl record
      · obtain ⟨⟨⟩,z,plain,body⟩ := bindRun record
        have eff : Progress true a z := by
          refine Safe.progress ?_ plain
          checker_effect
        have same : z.callables = a.callables := by cases plain; rfl
        have vz := eff.toEffect.env.valid.mpr v
        have ez := (eff.toEffect.env.keyEq _ _).trans eq
        have done := installed (formula := form) (eff.cur.trans hc) vz ez (by rw [same]; exact fresh) rfl body
        exact ⟨done.1,Stage.before eff done.2.1,.append (.metadata (by cases plain; rfl) eff.located) done.2.2⟩
    · exact installed (formula := form) hc v eq fresh rfl record
  · exact installed (formula := form) hc v eq fresh rfl record

theorem registrations (run : Check.declareCallables.run s = .ok ((),t)) :
    Stage s t (slots s (List.range s.units.size)) ∧ Registrations (fun _ => True) s t := by
  obtain ⟨stage,walk⟩ := locatedWalk run
  exact ⟨stage,walk.registrations⟩

theorem declareWalk (run : Check.declareCallables.run s = .ok ((),t)) :
    Stage s t (slots s (List.range s.units.size)) ∧ HeaderWalk s t :=
  let h := registrations run
  ⟨h.1,h.2.walk⟩

theorem declare (run : Check.declareCallables.run s = .ok ((),t)) :
    Stage s t (slots s (List.range s.units.size)) := (declareWalk run).1

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
