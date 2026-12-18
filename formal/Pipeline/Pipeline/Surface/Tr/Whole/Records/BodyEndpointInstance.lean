import Pipeline.Surface.Tr.Whole.Records.BodyEndpointTypeVisit

/-! F0019, #440. Follow the first ordinary type-slot write inside a
fresh instance. Only the declaration's own type checks can write it,
including checks after an earlier field allocated another instance. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory
open _root_.Surface.Check (St M)
open BoundOrigin (GenericPart TypeTrace declarationStart declarationExit)
open BodyExpr.Lexical (Keeps)

variable {base s a b z : St} {d u home : Nat} {t sp : Span} {name : String}
  {tys : List Check.Ty} {ty : Check.Ty} {params : List Ident} {P : TypeExpr → Prop}

/-- The exact type check before the declaration frame is restored. -/
def Located (s : St) (u : Nat) (t : Span) (d home : Nat) (P : TypeExpr → Prop) : Prop :=
  ∃ te a ty b, P te ∧ a.cur = home ∧ Environment s a ∧ Valid a ∧
    (Check.tyAt d te).run a = .ok (ty,b) ∧ Written u t a b

private def Searching (s : St) (u : Nat) (t : Span) (d home : Nat) (P : TypeExpr → Prop)
    (a : St) : Prop :=
  Located s u t d home P ∨
    (a.tyAt.get? (u,t.lo,t.hi) = none ∧ a.cur = home ∧ Environment s a ∧ Valid a)

private theorem one {te} (src : P te) :
    Keeps (Searching s u t d home P) (Check.tyAt d te) := by
  intro a prior v b run
  rcases prior with found | ⟨empty,cur,env,valid⟩
  · exact .inl found
  by_cases vacant : b.tyAt.get? (u,t.lo,t.hi) = none
  · have step := ((Pass.step d).tyAt te).progress (b := true) run
    exact .inr ⟨vacant,step.cur.trans cur,env.advance step,
      ((Index.step d).tyAt te (Index.Extent.refl _) valid run).2.1⟩
  exact .inl ⟨te,a,v,b,src,cur,env,valid,run,empty,vacant⟩

private theorem fields {fs} (src : ∀ f ∈ fs, P (FieldDecl.ty f)) :
    Keeps (Searching s u t d home P) (TypeTrace.fieldsOf d fs) := by
  unfold TypeTrace.fieldsOf
  apply BodyExpr.Lexical.seq
  · apply BodyExpr.Registry.members
    intro f mem acc
    dsimp only
    split
    · intro a _ r b err
      obtain ⟨_,_,bad,_⟩ := bindRun err
      contradiction
    exact BodyExpr.Lexical.seq (one (src _ mem)) (fun _ => BodyExpr.Lexical.ret)
  exact fun _ => BodyExpr.Lexical.ret

private theorem variants {item cs} (src : ∀ c ∈ cs, ∀ te, BoundOrigin.PayloadType c te → P te) :
    Keeps (Searching s u t d home P) (TypeTrace.payloads d item cs) := by
  unfold TypeTrace.payloads
  apply BodyExpr.Lexical.seq
  · apply BodyExpr.Registry.members
    intro c mem acc
    dsimp only
    split
    · intro a _ r b err
      obtain ⟨_,_,bad,_⟩ := bindRun err
      contradiction
    split <;> refine BodyExpr.Lexical.seq ?_ (fun _ => BodyExpr.Lexical.ret)
    · exact BodyExpr.Lexical.ret
    · rename_i fs eq
      exact fields fun f h => src _ mem _ (.inr ⟨fs,eq,f,h,rfl⟩)
    · rename_i ts eq
      apply BodyExpr.Lexical.listMap
      rintro ⟨x,i⟩ member
      exact BodyExpr.Lexical.seq (one (src _ mem _ (.inl ⟨ts,eq,(List.of_mem_zip member).1⟩)))
        (fun _ => BodyExpr.Lexical.ret)
  exact fun _ => BodyExpr.Lexical.ret

open Index in
private theorem reserve {mangled kind} (valid : Valid s) (args : Good (extent s) tys)
    (empty : Good (extent s) kind) :
    Valid {s with
      types := s.types.push ⟨mangled,kind⟩
      typeUnits := s.typeUnits.push home
      monoTypes := ((name,tys),.def_ s.types.size) :: s.monoTypes
      monoOrigin := s.monoOrigin.insert s.types.size (name,tys)} := by
  have le := Extent.grow (extent s)
  have old := newer le valid
  have more := Bound.more le args
  have fresh : Good (extent s).push (Check.Ty.def_ s.types.size) := Nominal.single (Nat.lt_succ_self _)
  unfold Valid
  simp only [extent,Array.size_push]
  exact ⟨Good.arrayPush old.types (Good.row (Bound.more le empty)),
    old.names,old.ctors,old.atoms,old.aliases,old.consts,old.callables,old.derived,old.body,
    old.self,old.subst,Good.cons (Good.makePair (Good.makePair trivial more) fresh) old.monoTypes,
    Good.insert old.origin (Good.makePair trivial more),old.pending,old.homes.push,old.entries.rows .push,
    old.tyAt,old.monoTy,old.patTy,old.monoPat,old.owned,old.getters⟩

open Index in
private theorem enter (valid : Valid s) (args : Good (extent s) tys) :
    Valid (declarationStart s home ((params.map (·.text)).zip tys)) := by
  have names : Good (extent s) (params.map (·.text)) := fun _ _ => trivial
  cases valid
  constructor <;> first | assumption | exact Good.fresh | exact Good.none |
    exact Owned.quiet rfl rfl | exact Good.zip names args

private theorem locate {α : Type} {f : M α} {v}
    (start : BoundOrigin.GenericStart s name tys home base) (valid : Valid base)
    (args : Index.Good (Index.extent s) tys) (hit : Written u t s z)
    (run : (Check.inDeclaration home ((params.map (·.text)).zip tys) f).run base = .ok (v,z))
    (walk : Keeps (Searching s u t d home P) f) : Located s u t d home P := by
  obtain ⟨_,body,rfl⟩ := declarationExit run
  have before : Searching s u t d home P
      (declarationStart base home ((params.map (·.text)).zip tys)) := by
    refine .inr ⟨?_,rfl,?_,enter valid ?_⟩
    · cases start <;> exact hit.1
    · cases start <;> exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩
    · cases start with
      | pending => exact args
      | reserve =>
        simp only [Index.extent,Array.size_push]
        exact Index.Bound.more (Index.Extent.grow _) args
  rcases walk before body with found | keep
  · exact found
  exact (hit.2 keep.1).elim

/-- A fresh generic check can first write a slot in its alias target,
one of its fields or an argument of a constructor. The reservation and
final publication leave recording tables unchanged. -/
theorem Written.instanceVisit (hit : Written u t s z) (valid : Valid s)
    (args : Index.Good (Index.extent s) tys)
    (run : (Check.instTysAt (d+1) name tys sp).run s = .ok (ty,z)) :
    s.monoTypes.lookup (name,tys) = none ∧
      ∃ home params, Located s u t d home (GenericPart s name home params) := by
  rw [Check.instTysAt.eq_def,StateT.run_bind,StateT.run_get,pure_bind] at run
  cases cache : s.monoTypes.lookup (name,tys) with
  | some old =>
    rw [cache] at run
    cases run
    exact (hit.changed rfl).elim
  | none =>
    rw [cache] at run
    refine ⟨rfl,?_⟩
    obtain ⟨⟨shown,q⟩,showing,rest⟩ := bindResult run
    cases BoundOrigin.shownTypes showing
    clear run
    dsimp only at rest
    change StateT.run _ s = _ at rest
    rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
    split at rest
    · rename_i item home row
      obtain ⟨_,_,alloc,more⟩ := bindRun rest
      obtain ⟨_,w,body,last⟩ := bindRun more
      cases last
      cases alloc
      refine ⟨home,item.typeParams,locate (.reserve _ _) ?_ args
        (show Written u t s w from ⟨hit.1,hit.2⟩) body ?_⟩
      · exact reserve valid args (Index.Good.makeRecords Index.Good.nil)
      exact fields (fs := item.fields) fun _ mem => .field row mem
    rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
    split at rest
    · rename_i item home row
      refine ⟨home,item.typeParams,?_⟩
      split at rest
      · rename_i te kind
        rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
        split at rest
        · obtain ⟨_,_,err,_⟩ := bindRun rest; contradiction
        rw [StateT.run_bind,StateT.run_modify,pure_bind] at rest
        obtain ⟨_,w,body,last⟩ := bindRun rest
        cases last
        refine locate .pending ?_ args (show Written u t s w from ⟨hit.1,hit.2⟩)
          body (one (.alias row kind))
        cases valid; constructor <;> assumption
      · rename_i cs kind
        obtain ⟨_,_,alloc,more⟩ := bindRun rest
        obtain ⟨_,w,body,last⟩ := bindRun more
        cases last
        cases alloc
        refine locate (.reserve _ _) ?_ args (show Written u t s w from ⟨hit.1,hit.2⟩) body ?_
        · exact reserve valid args (Index.Good.makeVariants Index.Good.nil)
        exact variants (item := item) (cs := cs) fun _ mem _ part => .payload row kind mem part
      · contradiction
    · contradiction

theorem Environment.trans (first : Environment s a) (next : Environment a b) :
    Environment s b :=
  ⟨⟨first.names.trans next.names,first.types.trans next.types,first.structs.trans next.structs⟩,
    first.constants.trans next.constants,first.units.trans next.units⟩

/-- The declaration belongs to the home file even when the call was
made from another unit or inside another instance. -/
theorem Located.declared {g m st} {hist : History g m st} (p : Phases hist)
    (loc : Located s u t d home (GenericPart s name home params))
    (scope : BoundOrigin.TypeScope st s) :
    ∃ te a ty b, DeclarationType st home te ∧ a.cur = home ∧
      Environment s a ∧ Valid a ∧ (Check.tyAt d te).run a = .ok (ty,b) ∧ Written u t a b := by
  obtain ⟨te,a,v,b,part,rest⟩ := loc
  refine ⟨te,a,v,b,part.source ?_ ?_,rest⟩
  · intro r row
    rw [← scope.structs] at row
    obtain ⟨lt,mem,_⟩ := (BoundOrigin.genericRows p).2 _ _ _ row
    exact ⟨lt,mem⟩
  · intro r row
    rw [← scope.types] at row
    obtain ⟨lt,mem,_⟩ := (BoundOrigin.genericRows p).1 _ _ _ row
    exact ⟨lt,mem⟩

/-- An instance body can instantiate further generics, including via
aliases. The child runs at a smaller depth even when it allocates
additional rows before the field responsible for the write. -/
theorem Source.resolve (src : Source u t base d) :
    ∃ n a b x adj, n < d ∧ Environment base a ∧ EndpointWrite u t a b n x adj := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases src with
    | endpoint lt env visit => exact ⟨_,_,_,_,_,lt,env,visit⟩
    | @instanceOf n a b key ts loc v lt env valid good _ run hit =>
      obtain ⟨_,_,_,te,w,ty,z,_,_,inside,ok,check,write⟩ := hit.instanceVisit valid good run
      obtain ⟨_,_,_,_,_,smaller,scope,visit⟩ :=
        ih n lt (write.source ok check (env.trans inside))
      exact ⟨_,_,_,_,_,Nat.lt_trans smaller lt,scope,visit⟩

theorem FillWriter.endpoint (h : FillWriter u t s z) :
    ∃ n a b x adj, n < checkDepth ∧ EndpointWrite u t a b n x adj := by
  obtain ⟨_,_,_,_,_,depth,_,_,_,src⟩ := h.source
  obtain ⟨_,_,_,_,_,lt,_,visit⟩ := src.resolve
  exact ⟨_,_,_,_,_,by omega,visit⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
