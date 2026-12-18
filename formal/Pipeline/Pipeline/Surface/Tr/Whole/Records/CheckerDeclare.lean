import Pipeline.Surface.Tr.Whole.Records.CheckerBook

/-! Read the two nested loops of declareCallables directly. Each
successful iteration adds exactly its ordinary headers to the book. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

variable {s t : St} {α : Type}

private theorem fold {as : List α} {f : α → PUnit → M (ForInStep PUnit)}
    (out : St → α → List Slot) (domain : St → α → Prop)
    (same : ∀ {s t}, Env s t → ∀ i, out t i = out s i)
    (valid : ∀ {s t}, Env s t → t.cur = s.cur → ∀ i, domain s i → domain t i)
    (all : ∀ i ∈ as, domain s i)
    (run : (forIn as PUnit.unit f).run s = .ok (PUnit.unit,t))
    (step : ∀ i s t r, domain s i → (f i PUnit.unit).run s = .ok (r,t) →
      r = .yield PUnit.unit ∧ Stage s t (out s i)) :
    Stage s t (as.flatMap (out s)) := by
  induction as generalizing s with
  | nil => rw [List.forIn_nil] at run; cases run; exact (Progress.refl _).stage
  | cons i is ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,z,h,run⟩ := bindRun run
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp all
    obtain ⟨rfl,e⟩ := step i s z r a h
    have tail := ih (fun j mem => valid e.trail.env e.cur j (b j mem)) run
    rw [funext (same e.trail.env)] at tail
    exact e.append tail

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

private theorem installed {u o i f k formula r}
    (v : Valid s (u,o,i,f)) (eq : key s u (o,i,f) = k)
    (fresh : s.callables.get? k = none)
    (classify : formulaClass f = formula)
    (run : (installHeader u o f k formula).run s = .ok (r,t)) :
    r = .yield PUnit.unit ∧ Stage s t [(u,o,i,f)] := by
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
      refine ⟨rfl,Stage.register (c := .formula f fair z.cur) (z := z) v eq fresh
        (by rw [base]; exact .refl _) ?_⟩
      intro a h; contradiction
  | none =>
    obtain ⟨owner,x,own,rest⟩ := bindRun ok
    have ownerEffect : Progress true (putItem s k (u,o,i,f)) x := by
      rw [← base]
      refine Safe.progress ?_ own
      checker_effect
    clear own base ok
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
      clear rest ret
      cases kind : f.kind <;> simp only [kind] at write
      case fn =>
        cases write
        refine ⟨rfl,Stage.register (c := .fn ps rt) v eq fresh pre ?_⟩
        intro a sig; cases sig; exact ⟨kind,hp.2,classify⟩
      case action =>
        rw [StateT.run_bind,StateT.run_get,pure_bind] at write
        obtain ⟨fields,last,query,check⟩ := bindRun write
        rcases branch check with ⟨_,bad⟩ | ⟨_,done⟩
        · contradiction
        cases done
        refine ⟨rfl,Stage.register (c := .action ps rt) v eq fresh
          (pre.trans ((Safe.structFields _).progress query)) ?_⟩
        intro a sig; cases sig; exact ⟨kind,hp.2,classify⟩

set_option maxHeartbeats 1500000 in
theorem declare (run : Check.declareCallables.run s = .ok ((),t)) :
    Stage s t (slots s (List.range s.units.size)) := by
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
  refine ⟨rfl,Stage.localUnit (i := u) ?_⟩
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
  clear unit prep inside body afterUnit
  have start := ex.trans ey
  rw [StateT.run_bind,itemsRun,okBind] at checking
  obtain ⟨⟨⟩,d,steps,last⟩ := bindRun checking
  cases last
  apply Stage.before start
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
  clear steps ok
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
      · exact installed (formula := form) v eq fresh rfl record
      · obtain ⟨⟨⟩,z,plain,body⟩ := bindRun record
        have eff : Progress true a z := by
          refine Safe.progress ?_ plain
          checker_effect
        have same : z.callables = a.callables := by cases plain; rfl
        have vz := eff.toEffect.env.valid.mpr v
        have ez := (eff.toEffect.env.keyEq _ _).trans eq
        have done := installed (formula := form) vz ez (by rw [same]; exact fresh) rfl body
        exact ⟨done.1,Stage.before eff done.2⟩
    · exact installed (formula := form) v eq fresh rfl record
  · exact installed (formula := form) v eq fresh rfl record

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
