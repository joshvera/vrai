import Pipeline.Surface.Tr.Whole.Records.BodyEndpointInstance
import Pipeline.Surface.Tr.Whole.Records.CheckerIndexHeaders

/-! F0019, #440. An ordinary header publishes its item before checking
its receiver, parameters and result. Trace a type-slot write to one
of those checks, inside the actual temporary Self scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory
open _root_.Surface.Check (St)
open Pass (Registration Registrations Slot)
open NamedDispatch.HeaderName (types)

variable {s a b z base st : St} {u : Nat} {t : Span} {owner : Option Check.Ty}
  {xs : List Param} {init ps : List Check.Ty} {ret : TypeExpr} {rt : Check.Ty}
  {j : Slot} {row : Check.Callable} {allow : Slot → Prop}

/-- Keep the source type, checked owner and entry reached after all
earlier parameter visits. Restoring Self cannot introduce a recording. -/
def Annotation (u : Nat) (t : Span) (base : St) (owner : Option Check.Ty)
    (ts : List TypeExpr) : Prop :=
  ∃ te ∈ ts, ∃ a ty b, Pass.Progress true base a ∧
    let before := {a with selfTy? := owner}
    Valid before ∧ (Check.ty te).run before = .ok (ty,b) ∧ Written u t before b

private theorem annotation {te ty ts} (hit : Written u t s z)
    (prior : Pass.Progress true base s) (valid : Valid s)
    (good : Index.Good (Index.extent s) owner) (mem : te ∈ ts)
    (run : (Check.withSelfTy owner (Check.ty te)).run s = .ok (ty,z)) :
    Annotation u t base owner ts := by
  simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,b⟩,body,last⟩ := bindResult run
  cases last
  have check := Pass.uncatch body (fun _ => ⟨_,rfl⟩)
  refine ⟨te,mem,s,_,b,prior,?_,check,hit.1,hit.2⟩
  cases valid
  constructor <;> assumption

/-- At each cut only a still-vacant slot can move the search right.
A later narrowing cannot displace an earlier writer. -/
theorem Written.parameters (hit : Written u t s z)
    (prior : Pass.Progress true base s) (valid : Valid s)
    (good : Index.Good (Index.extent s) owner)
    (params : (Pass.paramTypes (fun p => Check.withSelfTy owner (Check.ty p)) xs init).run s =
      .ok (ps,a))
    (result : (Check.withSelfTy owner (Check.ty ret)).run a = .ok (rt,z)) :
    Annotation u t base owner (xs.map (fun | .mk _ te _ => te) ++ [ret]) := by
  unfold Pass.paramTypes at params
  induction xs generalizing s init with
  | nil =>
    rw [List.forIn_nil] at params
    cases params
    exact annotation hit prior valid good (.head _) result
  | cons p xs ih =>
    obtain ⟨_,te,_⟩ := p
    rw [List.forIn_cons] at params
    obtain ⟨_,b,first,rest⟩ := bindRun params
    obtain ⟨_,_,check,last⟩ := bindRun first
    cases last
    rw [List.map_cons,List.cons_append]
    rcases hit.cut b with early | later
    · exact annotation early prior valid good (.head _) check
    have progress : Pass.Progress true s b :=
      (show Pass.Safe (Check.withSelfTy owner (Check.ty te)) from
        fun _ _ => Pass.Safe.withSelfTy (Pass.Safe.ty _ _ _)).progress check
    obtain ⟨le,next,_⟩ := Index.Safe.withSelfTy good (fun _ _ => Index.Safe.ty te)
      (Index.Extent.refl _) valid check
    obtain ⟨x,mem,visit⟩ := ih later (prior.trans progress) next (Index.Bound.more le good) rest
    exact ⟨x,.tail _ mem,visit⟩

/-- Receiver resolution can follow an alias. Explicit types are
checked with the result of that lookup, including the no-owner case. -/
def HeaderVisit (u : Nat) (t : Span) (s : St) (j : Slot) : Prop :=
  (∃ id, j.2.1 = some id ∧ AliasWrite u t (checkDepth-2) s) ∨
    ∃ owner a, (j.2.1.mapM Check.namedType).run s = .ok (owner,a) ∧
      Annotation u t s owner (types j.2.2.2)

theorem Written.header (hit : Written u t s z) (valid : Valid s)
    (input : Pass.HeaderInput j s z row) : HeaderVisit u t s j := by
  induction input with
  | formula => exact (hit.changed rfl).elim
  | @typed x y z owner init ps rt row own _ params result _ =>
    rcases hit.cut x with recv | later
    · cases eq : j.2.1 with
      | none =>
        rw [eq] at own
        cases own
        exact (recv.changed rfl).elim
      | some id =>
        rw [eq,Option.mapM_some,← bind_pure_comp] at own
        obtain ⟨_,_,call,last⟩ := bindRun own
        cases last
        exact .inl ⟨id,eq,recv.named valid call⟩
    have safe : Index.Safe (Index.extent s) (j.2.1.mapM Check.namedType) := by checker_index
    obtain ⟨_,ok,good⟩ := safe (Index.Extent.refl _) valid own
    have effects : Pass.Safe (j.2.1.mapM Check.namedType) := by checker_effect
    exact .inr ⟨owner,x,own,later.parameters (effects.progress own) ok good params result⟩
  | @fields a b row ty fs _ query ih =>
    have same : BodyExpr.Lexical.Keeps (· = a) (Check.structFields ty) := by
      unfold Check.structFields Check.defOf
      lexical_effect
    have eq : b = a := same rfl query
    exact ih (eq ▸ hit)

theorem HeaderVisit.endpoint (visit : HeaderVisit u t s j) :
    ∃ n a b x adj, n < checkDepth ∧ Environment s a ∧ EndpointWrite u t a b n x adj := by
  rcases visit with ⟨_,_,alias⟩ | ⟨_,_,_,explicit⟩
  · obtain ⟨_,_,_,_,_,_,_,pre,_,ok,_,run,write⟩ := alias
    have src := write.source ok run ((Environment.refl s).advance pre).declaration
    exact (src.more (Nat.sub_le checkDepth 2)).resolve
  · obtain ⟨_,_,_,_,_,pre,ok,run,write⟩ := explicit
    have env := (Environment.refl s).advance pre
    exact (write.source ok run
      (show Environment s _ from ⟨⟨env.names,env.types,env.structs⟩,env.constants,env.units⟩)).resolve

/-- Keep the registration itself and its two neighbouring intervals.
A metadata update and either callable table insertion leave tyAt alone. -/
theorem Written.cutRegistration (hit : Written u t s z) (walk : Registrations allow s z) :
    ∃ a b j, Registrations allow s a ∧ allow j ∧ Registration a b j ∧
      Registrations allow b z ∧ Written u t a b := by
  induction walk with
  | metadata same =>
    unfold Pass.HeaderMeta at same
    exact (hit.changed (by rw [same])).elim
  | @one s z j ok reg => exact ⟨s,z,j,.metadata rfl,ok,reg,.metadata rfl,hit⟩
  | @append s mid z left right ih jh =>
    rcases hit.cut mid with first | later
    · obtain ⟨_,_,_,pre,ok,reg,post,write⟩ := ih first
      exact ⟨_,_,_,pre,ok,reg,post.append right,write⟩
    obtain ⟨_,_,_,pre,ok,reg,post,write⟩ := jh later
    exact ⟨_,_,_,left.append pre,ok,reg,post,write⟩

theorem Written.registration (hit : Written u t s z) (valid : Valid s)
    (reg : Registration s z j) :
    s.cur = j.1 ∧ Pass.Valid s j ∧
      HeaderVisit u t (Pass.putItem s (Pass.key s j.1 j.2) j) j := by
  cases reg with
  | @install b j k row unit v eq _ types _ _ =>
    refine ⟨unit,v,?_⟩
    rw [eq]
    have used : Written u t (Pass.putItem _ k j) b := ⟨hit.1,hit.2⟩
    exact used.header (by cases valid; constructor <;> assumption) types

theorem Passes.headerEnv (h : Passes st z) : Index.HeaderEnv h.defined := by
  have init := Pass.Safe.declareTypes _ (.refl _) h.typesRun
  have front := (Pass.Safe.checkGivens.progress h.givenRun).trans
    (Pass.Safe.defineTypes _ (.refl _) h.defineRun)
  have same := ((init.toEffect.trans (Pass.installConstants h.constantsRun).1).trans front.toEffect).input
  refine ⟨h.defined,?_,.refl _⟩
  rw [show BodyEntry.recordingStart h.defined = BodyEntry.recordingStart st from Index.sameInput same]
  unfold Index.beforeHeaders
  rw [StateT.run_bind,h.typesRun,okBind,StateT.run_bind,h.constantsRun,okBind,
    StateT.run_bind,h.givenRun,okBind]
  exact h.defineRun

theorem Passes.registrationWriter (h : Passes st z)
    (hit : Written u t h.defined h.registered) :
    ∃ a b j, Registrations (fun _ => True) h.defined a ∧ Registration a b j ∧
      Registrations (fun _ => True) b h.registered ∧ Written u t a b ∧ Valid a ∧
      a.cur = j.1 ∧ Pass.Valid a j ∧ HeaderVisit u t (Pass.putItem a (Pass.key a j.1 j.2) j) j := by
  obtain ⟨a,b,j,left,_,reg,right,write⟩ := hit.cutRegistration (Pass.registrations h.registerRun).2
  have ready := Index.registrationInput h.typesRun h.constantsRun h.givenRun h.defineRun
  have valid := (Index.headerInterval left.walk h.headerEnv ready).valid
  exact ⟨a,b,j,left,reg,right,write,valid,write.registration valid reg⟩

/-- An occupied ordinary slot before the constant schedule must
come from a range expression, even when encountered in a signature. -/
theorem Passes.beforeConstants (h : Passes st z)
    (used : h.specs.tyAt.get? (u,t.lo,t.hi) ≠ none) :
    ∃ n a b x adj, n < checkDepth ∧ EndpointWrite u t a b n x adj := by
  rw [h.metadata] at used
  by_cases empty : h.defined.tyAt.get? (u,t.lo,t.hi) = none
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,visit⟩ := h.registrationWriter (u := u) (t := t) ⟨empty,used⟩
    obtain ⟨_,_,_,_,_,lt,_,write⟩ := visit.endpoint
    exact ⟨_,_,_,_,_,lt,write⟩
  exact (h.definitionWriter empty).endpoint

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
