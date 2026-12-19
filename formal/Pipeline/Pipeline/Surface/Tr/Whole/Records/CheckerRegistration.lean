import Pipeline.Surface.Tr.Whole.Records.CheckerQueries

/-! Registration is a pair of writes separated only by the return
from declareMonoAt. Its type checks may themselves register methods. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

variable {s t z : St} {b : Bool}

def paramTypes (ty : TypeExpr → M Check.Ty) (xs : List Param) (init : List Check.Ty) : M (List Check.Ty) :=
  forIn xs init fun (p : Param) ps => do
    let .mk _ pt _ := p
    return .yield (ps ++ [← ty pt])

theorem params {ty : TypeExpr → M Check.Ty} (safe : ∀ a, Safe (ty a)) {xs init ps}
    (ok : (paramTypes ty xs init).run s = .ok (ps,t)) :
    Progress b s t ∧ ps.length = xs.length + init.length := by
  unfold paramTypes at ok
  induction xs generalizing init s with
  | nil => rw [List.forIn_nil] at ok; cases ok; exact ⟨.refl _,by simp⟩
  | cons p xs ih =>
    cases p with
    | mk n pt sp =>
      rw [List.forIn_cons] at ok
      obtain ⟨v,a,one,rest⟩ := bindRun ok
      obtain ⟨x,y,run,last⟩ := bindRun one
      cases last
      obtain ⟨eff,len⟩ := ih rest
      refine ⟨((safe _).progress run).trans eff,?_⟩
      simp only [len,List.length_append,List.length_nil,List.length_cons]
      omega

theorem absent {k : String} (miss : ¬ s.callables.contains k = true) :
    s.callables.get? k = none := by
  exact Std.HashMap.getElem?_eq_none (by simpa using miss)

private theorem register {mb : Check.Pending} {c : Check.Callable} {a : Signature}
    {r : St} (base : Progress b r s) (valid : Located r → HasMethod r.units mb.unit mb.item)
    (absent : s.callables.get? mb.key = none) (prior : Progress b s z)
    (sig : signature (some c) = some a)
    (kind : mb.item.kind = (if a.action then .action else .fn))
    (arity : a.params.length = mb.item.params.length + mb.item.selfParam.toList.length)
    (items : t.fnDefs = z.fnDefs.insert mb.key (mb.item,mb.unit))
    (calls : t.callables = z.callables.insert mb.key c)
    (queue : t.pending = z.pending ++ [mb])
    (order : t.callableOrder = mb.key :: z.callableOrder)
    (input : Stable z t) (cur : t.cur = z.cur) (flags : modeBits t = modeBits z)
    (names : t.names = z.names) (generic : t.genericStructs = z.genericStructs)
    (clear : t.opaqueTys = z.opaqueTys) (tables : Tables z t)
    (impl : t.genericImpls = z.genericImpls) (builtin : t.builtinImpls = z.builtinImpls)
    (values : t.boundExprs = z.boundExprs) (owners : t.boundNames = z.boundNames)
    (resolutions : ResFrame z t) (plan : constantPlan t = constantPlan z)
    (marks : t.monoClash = z.monoClash) (rows : t.derived = z.derived)
    (patterns : BodyQuant.PatternTrail z t) :
    Progress b r t := by
  have growth (nd : t.callableOrder.Nodup) : Growth z t := by
    rw [order] at nd
    have fresh := (prior.outside mb.key (List.nodup_cons.mp nd).1).1.trans absent
    exact Growth.register fresh sig kind arity items calls queue
  have all := base.trans prior
  refine ⟨all.toEffect.trans ⟨input,cur,flags,fun _ => ⟨names,generic⟩,
    by rw [order]; exact List.suffix_cons _ _,?_,growth⟩,
    clear.trans all.clear,?_,?_,(fun h => (all.tables h).trans tables),
    all.bounds.trans (.same values owners),all.resolutions.trans resolutions,plan.trans all.plan,
    all.clashes.trans (.same marks),all.getters.trans
      ⟨by rw [rows]; exact List.Subset.refl _,fun nd h => h.transfer rows (growth nd).read⟩
      (by rw [order]; exact List.suffix_cons _ _),all.patterns.trans patterns,?_⟩
  · intro k hk
    have ne : mb.key ≠ k := by intro e; apply hk; rw [order,e]; exact .head _
    rw [calls,items,Std.HashMap.get?_insert,Std.HashMap.get?_insert,
      ite_eq_right (by simpa using ne),ite_eq_right (by simpa using ne)]
    exact ⟨rfl,rfl⟩
  · intro xs h
    rw [order,queue,List.reverse_cons,all.ledger _ h,List.map_append,List.append_assoc]
    rfl
  · intro loc
    have good := all.located loc
    unfold Located
    rw [impl,builtin,queue,tables.units]
    refine ⟨good.1,good.2.1,?_⟩
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact good.2.2 _ h
    · cases List.mem_singleton.mp h
      rw [show z.units = r.units from congrArg BodyLimits.Cache.Source.units all.input]
      exact valid loc
  · intro nd
    have log : z.callableOrder <:+ t.callableOrder := by rw [order]; exact List.suffix_cons _ _
    exact (all.writers (log.sublist.nodup nd)).trans (.same values) (.same values owners)
      (congrArg Prod.fst flags) log resolutions (growth nd).read

private theorem install {n} (safe : ∀ a, Safe (Check.tyAt n a)) {u o k f sub}
    {r : St} (base : Progress b r s) (valid : Located r → HasMethod r.units u f)
    (cur : s.cur = u) (miss : s.callables.get? k = none)
    (ok : (Check.declareMonoAt (n+1) k o f).run s = .ok ((),t)) :
    Progress b r {t with pending := t.pending ++ [⟨u,o,k,f,sub⟩]} := by
  rw [Check.declareMonoAt.eq_def] at ok
  dsimp only at ok
  let mb : Check.Pending := ⟨u,o,k,f,sub⟩
  cases he : f.selfParam <;> simp only [he,Option.isSome_none,Option.isSome_some,
    Bool.false_eq_true,↓reduceIte] at ok
  all_goals
    obtain ⟨ps,y,run,ok⟩ := bindRun ok
    obtain ⟨ret,a,ty,ok⟩ := bindRun ok
    cases ok
    have h : Progress b s y ∧ ps.length = f.params.length + f.selfParam.toList.length := by
      rw [he]
      first | exact params (xs := f.params) (init := []) safe run
            | exact params (xs := f.params) (init := [o]) safe run
    have pre := h.1.trans ((safe _).progress ty)
    have eq : a.cur = mb.unit := pre.cur.trans cur
    refine register (mb := mb) (a := ⟨ps,f.kind == .action,ret⟩)
      (c := match f.kind with | .fn => .fn ps ret | .action => .action ps ret)
      base valid miss pre ?_ ?_ h.2 ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl (.same rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl
      (.same rfl rfl rfl) rfl rfl rfl (.same rfl rfl rfl)
    · cases f.kind <;> rfl
    · dsimp only [mb]; cases f.kind <;> rfl
    · dsimp only [mb] at *
      rw [eq]

theorem stamp {n} (safe : ∀ d, n = d+1 → ∀ a, Safe (Check.tyAt d a)) u imp o sub :
    ∀ b r, (Located r → HasImpl r.units u imp) → From b r (Check.stampImplAt (n+1) u imp o sub) := by
  rw [Check.stampImplAt.eq_def]
  dsimp only
  intro b r valid
  apply seq (Safe.showTy _ _ _)
  intro name
  apply underDeclaration
  apply Safe.withSelfTy
  apply seq
  · apply forMembers
    intro f member acc a pre v t ok
    rw [StateT.run_bind,StateT.run_get,pure_bind] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨_,_,bad,_⟩ := bindRun ok
      contradiction
    · rename_i miss
      obtain ⟨⟨⟩,z,one,rest⟩ := bindRun ok
      cases rest
      cases n with
      | zero => rw [Check.declareMonoAt.eq_def] at one; contradiction
      | succ n =>
        exact install (safe n rfl) pre
          (fun h => ⟨(valid h).1,imp,(valid h).2,member⟩) pre.cur (absent miss) one
  · intro; apply ret

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
