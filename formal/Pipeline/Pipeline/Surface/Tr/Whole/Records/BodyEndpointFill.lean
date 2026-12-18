import Pipeline.Surface.Tr.Whole.Records.BodyEndpointEarly
import Pipeline.Surface.Tr.Whole.Records.BodyBoundGeneric

/-! F0019, #440. Locate a previously empty ordinary slot written during
type definition. Retain the actual indexed check, including its depth
and the declaration scope used for a terminal alias. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory
open _root_.Surface.Check (St M)
open BoundOrigin (PayloadType declarationStart declarationExit)
open BodyExpr.Lexical (Keeps)

variable {base s a b z st : St} {u d : Nat} {t : Span} {P : TypeExpr → Prop}

abbrev Valid (s : St) := Index.State (Index.extent s) s

/-- A write in a single committed type visit, before setKind or
constructor publication. The type itself need not be a range. -/
def CheckedWrite (base : St) (u : Nat) (t : Span) (d : Nat) (P : TypeExpr → Prop) : Prop :=
  ∃ te before ty after, P te ∧ Pass.Progress false base before ∧ Valid before ∧
    (Check.tyAt d te).run before = .ok (ty,after) ∧ Written u t before after

/-- Carry the first writer past later fields, even if the recorded
type is narrowed again or a conflict is recorded. -/
def Seen (base : St) (u : Nat) (t : Span) (d : Nat) (P : TypeExpr → Prop) (s : St) : Prop :=
  Pass.Progress false base s ∧ Valid s ∧
    (s.tyAt.get? (u,t.lo,t.hi) = none ∨ CheckedWrite base u t d P)

theorem Seen.one {te} (source : P te) : Keeps (Seen base u t d P) (Check.tyAt d te) := by
  intro s prior ty z run
  refine ⟨prior.1.trans (((Pass.step d).tyAt te).progress run),
    ((Index.step d).tyAt te (Index.Extent.refl _) prior.2.1 run).2.1,?_⟩
  by_cases empty : z.tyAt.get? (u,t.lo,t.hi) = none
  · exact .inl empty
  rcases prior.2.2 with fresh | found
  · exact .inr ⟨te,s,ty,z,source,prior.1,prior.2.1,run,fresh,empty⟩
  exact .inr found

theorem Seen.fields {fs} (source : ∀ f ∈ fs, P (FieldDecl.ty f)) :
    Keeps (Seen base u t checkDepth P) (Check.fields fs) := by
  unfold Check.fields
  apply BodyExpr.Lexical.seq
  · apply BodyExpr.Registry.members
    intro f mem acc
    dsimp only
    split
    · intro a _ r b err
      obtain ⟨_,_,bad,_⟩ := bindRun err
      contradiction
    exact BodyExpr.Lexical.seq (one (source _ mem)) (fun _ => BodyExpr.Lexical.ret)
  exact fun _ => BodyExpr.Lexical.ret

theorem Seen.positional {ts : List TypeExpr} (src : ∀ te ∈ ts, P te) :
    Keeps (Seen base u t checkDepth P) ((ts.zip (List.range ts.length)).mapM
      (fun (p : TypeExpr × Nat) => (do
        let (te,j) := p
        return (⟨toString j, ← Check.ty te⟩ : Check.Field) : M Check.Field))) := by
  generalize eq : ts.zip (List.range ts.length) = pairs
  have sub : ∀ p ∈ pairs, P p.1 := by
    rw [← eq]
    exact fun _ mem => src _ (List.of_mem_zip mem).1
  clear eq
  induction pairs with
  | nil => rw [List.mapM_nil]; exact BodyExpr.Lexical.ret
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact BodyExpr.Lexical.seq (BodyExpr.Lexical.seq (one (sub _ (.head _)))
      (fun _ => BodyExpr.Lexical.ret)) (fun _ => BodyExpr.Lexical.seq
      (ih (fun p m => sub p (.tail _ m))) (fun _ => BodyExpr.Lexical.ret))

set_option maxHeartbeats 1500000 in
theorem Seen.variants {ds : List CtorDecl} {id : Nat} {owner : Ident} {key : String} {cs}
    (named : s.names.get? key = some (.def_ id))
    (src : ∀ c ∈ ds, ∀ te, PayloadType c te → P te) (prior : Seen base u t checkDepth P s)
    (run : (forIn (ds.zip (List.range ds.length)) [] (Pass.extendVariant owner id)).run s =
      .ok (cs,z)) : Seen base u t checkDepth P z := by
  refine (BodyExpr.Registry.members (P := fun a =>
    Seen base u t checkDepth P a ∧ a.names.get? key = some (.def_ id)) ?_ ⟨prior,named⟩ run).1
  rintro ⟨c,i⟩ member acc a ⟨pre,hit⟩ result b one
  have source := src c (List.of_mem_zip member).1
  have step : Pass.Progress false a b := by
    refine (show ∀ x, Pass.From false x _ from ?_) a (.refl _) one
    unfold Pass.extendVariant
    checker_effect
  unfold Pass.extendVariant at one
  dsimp only at one
  split at one
  · contradiction
  split at one
  all_goals
    obtain ⟨fs,r,fields,tail⟩ := bindRun one
    obtain ⟨_,_,read,rest⟩ := bindRun tail
    cases read
    obtain ⟨_,_,write,done⟩ := bindRun rest
    cases done
    have same : Pass.Tables a r := by
      refine (show Pass.Safe _ from ?_).tables fields
      checker_effect
    have named' : r.names.get? key = some (.def_ id) := by rw [same.names,hit]
    suffices Seen base u t checkDepth P r by
      have valid : Index.State (Index.extent r) r := this.2.1
      have allocated : Index.Good (Index.extent r) (Check.Ty.def_ id) := by checker_index
      have next : Valid b := by
        refine ((show Index.Safe (Index.extent r) _ from ?_) (Index.Extent.refl _) valid write).2.1
        checker_index
      cases write
      exact ⟨⟨pre.1.trans step,next,this.2.2⟩,named'⟩
  · cases fields; exact pre
  · rename_i fs' eq _
    exact Seen.fields (fun f mem => source _ (.inr ⟨fs',eq,f,mem,rfl⟩)) pre fields
  · rename_i ts eq _
    exact Seen.positional (fun te mem => source _ (.inl ⟨ts,eq,mem⟩)) pre fields

/-- The terminal target can belong to an imported unit. Keep its
declaration entry, instead of attributing the write to the first name. -/
def AliasWrite (u : Nat) (t : Span) (d : Nat) (s : St) : Prop :=
  ∃ key te home a ty b, s.names.get? key = some (.alias te home) ∧
    Pass.Progress true s a ∧ a.aliasTys.get? key = none ∧
    let start := declarationStart a home []
    Valid start ∧ (Check.bareAliasStepAt d te).run start = .ok (none,start) ∧
      (Check.tyAt d te).run start = .ok (ty,b) ∧ Written u t start b

private theorem bare {te r} (run : (Check.bareAliasStepAt d te).run a = .ok (r,b)) :
    b = a := by
  cases d with
  | zero => rw [Check.bareAliasStepAt.eq_1] at run; contradiction
  | succ n =>
    suffices Keeps (· = a) (Check.bareAliasStepAt (n+1) te) from this rfl run
    rw [Check.bareAliasStepAt.eq_def]
    unfold Check.qualify Check.scopedPath Check.scalarType? Check.q Check.unit
    lexical_effect

private def Along (u : Nat) (t : Span) (d : Nat) (s a : St) : Prop :=
  AliasWrite u t d s ∨ (a.tyAt.get? (u,t.lo,t.hi) = none ∧ Pass.Progress true s a ∧ Valid a)

set_option maxHeartbeats 1800000 in
private theorem link {j acc} : Keeps (Along u t d s) (Pass.aliasLink d j acc) := by
  intro a prior result b run
  rcases prior with found | ⟨empty,pre,valid⟩
  · exact .inl found
  simp only [Pass.aliasLink,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run; exact .inr ⟨empty,pre,valid⟩
  · rename_i te home row
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · cases run; exact .inr ⟨empty,pre,valid⟩
    rename_i miss
    have cold : a.aliasTys.get? acc.1 = none := by
      cases h : a.aliasTys.get? acc.1 with
      | none => rfl
      | some v => exact (miss v h).elim
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
    rw [StateT.run_bind,StateT.run_modify,pure_bind] at run
    obtain ⟨next,w,first,rest⟩ := bindRun run
    obtain ⟨_,probe,rfl⟩ := declarationExit first
    cases bare probe
    let pushed := {a with aliasStack := acc.1 :: a.aliasStack}
    have ok : Index.State (Index.extent pushed) pushed := by
      unfold pushed
      unfold Valid at valid
      checker_index
    have ih := Index.step d
    have push : Pass.Progress true a pushed := by
      apply Pass.sameFields <;> first | rfl | exact .same rfl rfl rfl
    cases next with
    | some pair =>
      obtain ⟨k,x⟩ := pair
      cases rest
      exact .inr ⟨empty,pre.trans push,ok⟩
    | none =>
      obtain ⟨ty,z,call,ret⟩ := bindRun rest
      cases ret
      obtain ⟨out,check,rfl⟩ := declarationExit call
      by_cases clear : out.tyAt.get? (u,t.lo,t.hi) = none
      · have same := (show Pass.Safe _ from fun _ _ =>
          Pass.Safe.inDeclaration fun _ _ => (Pass.step d).tyAt te _ _).progress (b := true) call
        have safe : Index.Safe (Index.extent pushed)
            (Check.inDeclaration home [] (Check.tyAt d te)) := by
          checker_index
        exact .inr ⟨clear,(pre.trans push).trans same,(safe (Index.Extent.refl _) ok call).2.1⟩
      refine .inl ⟨acc.1,te,home,pushed,ty,out,?_,pre.trans push,cold,?_,probe,check,empty,clear⟩
      · rw [← (pre.tables rfl).names]; exact row
      unfold Valid declarationStart
      checker_index
  · obtain ⟨_,_,qread,tail⟩ := bindRun run
    cases qread
    split at tail
    · obtain ⟨_,_,scalar,ret⟩ := bindRun tail
      split at ret
      · cases ret
        have pureState {name} : Keeps (· = a) (Check.scalarType? name) := by
          unfold Check.scalarType? Check.q Check.unit
          lexical_effect
        cases pureState rfl scalar
        exact .inr ⟨empty,pre,valid⟩
      · obtain ⟨_,_,bad,_⟩ := bindRun ret; contradiction
    · obtain ⟨_,_,bad,_⟩ := bindRun tail; contradiction

theorem Written.typeNamed {key x ty} (write : Written u t s z) (valid : Valid s)
    (run : (Check.typeNamedAt (d+1) key x).run s = .ok (ty,z)) :
    AliasWrite u t d s := by
  rw [Check.typeNamedAt.eq_def] at run
  dsimp only at run
  obtain ⟨r,a,loop,finish⟩ := bindRun run
  change (forIn [:checkDepth] (key,x,[],none,false) (Pass.aliasLink d)).run s = .ok (r,a) at loop
  have start : Along u t d s s := .inr ⟨write.1,.refl _,valid⟩
  have result := BodyExpr.Lexical.rangeLoop (fun _ _ => link) start loop
  split at finish
  · cases finish
    exact result.resolve_right (fun empty => write.2 empty.1)
  contradiction

theorem Written.named {x ty} (write : Written u t s z) (valid : Valid s)
    (run : (Check.namedTypeAt (d+2) x).run s = .ok (ty,z)) :
    AliasWrite u t d s := by
  rw [Check.namedTypeAt.eq_def] at run
  dsimp only at run
  obtain ⟨_,_,read,next⟩ := bindRun run
  cases read
  exact write.typeNamed valid next

/-- The declaration pass checks ordinary fields and payloads at full
depth. Two name-resolution steps precede an alias target check. -/
inductive FillRead (u : Nat) (t : Span) (s : St) : St → St → Prop where
  | fields {fs rows b id z}
      (read : (Check.fields fs).run s = .ok (rows,b))
      (write : CheckedWrite s u t checkDepth (fun te => ∃ f ∈ fs, te = f.ty))
      (publish : (Check.setKind id (.struct rows)).run b = .ok ((),z)) :
      FillRead u t s b z
  | variants {ds : List CtorDecl} {id name key rows b z}
      (owner : s.names.get? key = some (.def_ id))
      (read : (forIn (ds.zip (List.range ds.length)) [] (Pass.extendVariant name id)).run s =
        .ok (rows,b))
      (write : CheckedWrite s u t checkDepth (fun te => ∃ c ∈ ds, PayloadType c te))
      (publish : (Check.setKind id (.variant rows)).run b = .ok ((),z)) :
      FillRead u t s b z
  | alias {name ty b} (read : (Check.namedType name).run s = .ok (ty,b))
      (write : AliasWrite u t (checkDepth-2) s) : FillRead u t s b b

def FillWriter (u : Nat) (t : Span) (s z : St) : Prop :=
  ∃ a b c, Pass.Fills s a ∧ Valid a ∧ Written u t a b ∧ FillRead u t a b c ∧
    Pass.Fills a c ∧ Pass.Fills c z

theorem Written.definitions (write : Written u t s z) (valid : Valid s)
    (fills : Pass.Fills s z) : FillWriter u t s z := by
  induction fills with
  | refl | unit => exact False.elim (write.2 write.1)
  | @trans s m z left right ih jh =>
    by_cases empty : m.tyAt.get? (u,t.lo,t.hi) = none
    · obtain ⟨a,b,c,pre,hit⟩ := jh ⟨empty,write.2⟩ (Index.definitionIndices left valid)
      exact ⟨a,b,c,left.trans pre,hit⟩
    obtain ⟨a,b,c,pre,ok,used,atSite,one,post⟩ := ih ⟨write.1,empty⟩ valid
    exact ⟨a,b,c,pre,ok,used,atSite,one,post.trans right⟩
  | @fields s b z id k xs fs read blank publish =>
    have fill := Pass.Fills.fields read blank publish
    have inner : Written u t s b := by cases publish; exact write
    have seen := Seen.fields (P := fun te => ∃ f ∈ xs, te = f.ty)
      (fun f mem => ⟨f,mem,rfl⟩) (base := s) (u := u) (t := t)
      ⟨.refl _,valid,.inl write.1⟩ read
    exact ⟨s,b,z,.refl,valid,inner,.fields read (seen.2.2.resolve_left inner.2) publish,
      fill,.refl⟩
  | @ctors s b z id k ds name cs owner read blank initial publish =>
    have fill := Pass.Fills.ctors owner read blank initial publish
    have inner : Written u t s b := by cases publish; exact write
    have seen := Seen.variants (P := fun te => ∃ c ∈ ds, PayloadType c te)
      owner (fun c mem _ src => ⟨c,mem,src⟩) (base := s) (u := u) (t := t)
      ⟨.refl _,valid,.inl write.1⟩ read
    exact ⟨s,b,z,.refl,valid,inner,.variants owner read (seen.2.2.resolve_left inner.2) publish,
      fill,.refl⟩
  | @mark s z id xs run =>
    have keeps : Keeps (fun a => entries a = entries s) (Pass.markPlain id xs) := by
      unfold Pass.markPlain
      early_type_effect
    have same : z.tyAt = s.tyAt := keeps rfl run
    exact False.elim (write.2 (by rw [same]; exact write.1))
  | alias read =>
    exact ⟨_,_,_,.refl,valid,write,.alias read (write.named (d := checkDepth-2) valid read),
      .alias read,.refl⟩

theorem Passes.fills (h : Passes st z) : Valid h.inputs ∧ Pass.Fills h.inputs h.defined := by
  have owners : Pass.Owners (BodyEntry.recordingStart st) :=
    ⟨rfl,by intro name i hit; simp [BodyEntry.recordingStart] at hit⟩
  have one := (Index.Safe.declareTypes (Index.Extent.refl _) (Index.recordingInitial st) h.typesRun).2.1
  have two := (Index.Safe.declareConsts _ (Index.Extent.refl _) one h.constantsRun).2.1
  exact ⟨(Index.Safe.checkGivens (Index.Extent.refl _) two h.givenRun).2.1,
    (Pass.definitionFills h.defineRun
      (Pass.beforeDefinition owners h.typesRun h.constantsRun h.givenRun)).2⟩

theorem Passes.definitionWriter (h : Passes st z)
    (used : h.defined.tyAt.get? (u,t.lo,t.hi) ≠ none) :
    FillWriter u t h.inputs h.defined :=
  Written.definitions ⟨h.initial u t,used⟩ h.fills.1 h.fills.2

/-- At entry to callable registration, any occupied prefix must come
from an indexed type check. No empty-table premise is required. -/
theorem FillWriter.visit (h : FillWriter u t s z) :
    ∃ d te a ty b, (d = checkDepth ∨ d = checkDepth-2) ∧ Valid a ∧
      (Check.tyAt d te).run a = .ok (ty,b) ∧ Written u t a b := by
  obtain ⟨_,_,_,_,_,_,site,_⟩ := h
  cases site with
  | fields _ hit _ | variants _ _ hit _ =>
    obtain ⟨_,_,_,_,_,_,valid,check,atSite⟩ := hit
    exact ⟨_,_,_,_,_,.inl rfl,valid,check,atSite⟩
  | alias _ hit =>
    obtain ⟨_,_,_,_,_,_,_,_,_,valid,_,check,atSite⟩ := hit
    exact ⟨_,_,_,_,_,.inr rfl,valid,check,atSite⟩

open ConstantRows (checkType checkValue)

/-- Refine the declaration alternative before considering later
writes in ordinary registration and the two constant schedules. -/
theorem beforeBodies {g m} {hist : History g m st} (p : Phases hist) (u : Nat) (t : Span) :
    PrefixEmpty p.declared u t ∨ ∃ h : Passes st p.declared,
      FillWriter u t h.inputs h.defined ∨ Written u t h.defined h.registered ∨
      Scheduled u t checkType h.specs h.specs.constOrder h.typed ∨
      Scheduled u t checkValue h.typed h.specs.constOrder p.declared := by
  rcases declarationCases p u t with empty | ⟨h,write⟩
  · exact .inl empty
  refine .inr ⟨h,?_⟩
  rcases write with first | later
  · exact .inl (h.definitionWriter first.2)
  exact .inr later

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
