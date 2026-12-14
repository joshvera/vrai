import Pipeline.Surface.Tr.FragmentSeriesRun
import Pipeline.Surface.Tr.FragmentLocalGuardStep

/-! # Experimental F0019 / #248, charging visits against independent nodes -/

namespace Pipeline.Surface.Tr.Fragment.Series
open _root_.Surface _root_.Surface.Check Syntax Mixed LocalTail Sequential TypedTLA CoveredBody
open CompareGuards (view atFuel)
open DualTail (Live empty)
open IntLet (inScope write_under)
open Scope (Seen)
open LocalGuards (Recorded)

variable {s : Schema} {h : Header} {ss : List SStmt} {e : SExpr} {a : Info}
  {p sp : Span} {st last : St} {id : Nat} {w : Writes}

/-- All costs are source computations. Unrecognized syntax is refused
by Conditions, independently of the numeric value of cost. -/
def Conditions (ss : List SStmt) := ∀ stmt ∈ ss, ∃ c q a, stmt = .require c q ∧ inspect c = some a

def cost : List SStmt → Nat
  | .require c _ :: tail => 1 + ((inspect c).map Info.height).getD 0 + cost tail
  | _ => 0

def budget (ss : List SStmt) := 3 * cost ss + 4

inductive Plan (sp : Span) : List SStmt → Writes → Prop where
  | done : Plan sp [] ⟨[(sp,.state)],[]⟩
  | guard {c q a ss w} (ok : inspect c = some a) (tail : Plan sp ss w) :
      Plan sp (.require c q :: ss) (a.marks.thenWrite w)

theorem derive {outer} (placed : Placed h.2) (sig : Signature s h) (input : BodyInput s h)
    (size : Budget s h) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (forms : Conditions ss) :
    h.2.selfParam.isSome = true ∧ cost ss ≤ 256 ∧ ∃ w, Plan sp ss w := by
  refine CompareGuards.scan placed sig input size shape Conditions (fun xs => ∃ w, Plan sp xs w)
    cost forms rfl ⟨_,.done⟩ ?_ ?_
  · intro _ _ ok
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨_,_,_,rfl,_⟩ := first
    exact ⟨_,_,rfl,rest⟩
  · intro c q tail v ok _ val ih
    obtain ⟨_,_,_,eq,run⟩ := (List.forall_mem_cons.mp ok).1
    cases eq
    obtain ⟨_,rest⟩ := ih
    have len := (inspect_sound run).size val
    exact ⟨by simp [cost,run]; omega,_,.guard run rest⟩

include s h in
theorem Plan.range (plan : Plan sp ss w) (loc : Suffix p ss (.mk .selfValue sp)) : Fits p w := by
  induction plan generalizing p with
  | done => exact ⟨⟨List.forall_mem_singleton.mpr loc.nil.span,List.pairwise_singleton _ _⟩,
      by simp [LocalRange]⟩
  | @guard c _ _ _ _ ok _ ih =>
    cases c
    obtain ⟨here,_,sub,sep,later⟩ := SuffixAt.require loc
    exact ((inspect_sound ok).range (s := s) (h := h) here).concat (ih later) here.span sub sep

theorem Guard.consume {q c ty outer} (ok : Guard c a) (small : a.height ≤ 256)
    (loc : Located p c) (ready : Ready s h id st a.marks.types) (has : h.2.selfParam.isSome = true) :
    (stepBlockAt checkDepth (.mk (.require c q :: ss) e outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss e outer) ty).run
        (write id (headerKey h) st a.marks.types a.marks.names) := by
  cases ok with | @block x path pat v pos stmt body root rest tail a tree =>
  obtain ⟨_,_,_,_,inside⟩ := loc.suffix
  let b : Sequential.Binding := ⟨x,path,pat,.mk (.bool v) pos,stmt⟩
  obtain ⟨l,_,_,_,r⟩ := binding_at (b := b) inside
  apply LocalGuards.Leaves.consumeBlock (w := (cons (literal pos) a).marks)
  refine (LocalGuards.Leaves.popVisit (w := (cons (literal pos) a).marks)
    (d := 99991) ?_ (IntLet.under ready []) has).1
  intro fresh
  have slots : Ready s (view h) id (inScope [] st) (a.marks.types ++ (literal pos).marks.types) := fresh
  have live : Live empty [] (inScope [] st) := by simp [Live,empty]
  have flag : Fusion.Value empty .flag b.value (literal pos).marks 1 := .flag (.lit _ _)
  have init := flag.boolean (by decide) l live slots.append.1 (d := 99991) (by decide) (.inl rfl)
  simp only [guardInfo,cons,literal,atom] at small
  obtain ⟨out,run⟩ := tree.visit r (live.push x.text .flag _ _ _)
    ((slots.locals (literal pos).marks.names).append.2) (d := 99991) (by omega)
  refine ⟨out,?_⟩
  simp only [cons,Writes.thenWrite,write_append]
  exact FlagTail.visitFlag b init run

theorem Plan.run {outer} (plan : Plan sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (slots : Ready s h id st w.types) (small : cost ss ≤ 256) :
    (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) := by
  unfold Check.stepBlock
  induction plan generalizing st p with
  | done => exact step_block_state_ok 99994 outer (slots.self has) (slots.fresh _ (.head _))
  | @guard c _ a _ v ok _ ih =>
    cases c
    obtain ⟨here,_,_,_,later⟩ := SuffixAt.require loc
    have fresh : Ready s h id st (v.types ++ a.marks.types) := slots
    simp only [cost,ok,Option.map_some,Option.getD_some] at small
    rw [(inspect_sound ok).consume (by omega) here fresh.append.1 has,
        ih (st := write id (headerKey h) st a.marks.types a.marks.names) later
          ((fresh.locals a.marks.names).append.2) (by omega)]
    simp only [Writes.thenWrite,write_append]

theorem Guard.render (ok : Guard e a) (loc : Located p e)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) a.marks) {d : Nat} (room : 3 * a.height ≤ d) :
    ∃ t : Tm .empty (Model.selfTy .int) .bool,
      tr d .empty (Model.selfTy .int) (NamedLt.bound h last) e = .ok ⟨.bool,t⟩ := by
  cases ok with | @block x path pat v pos stmt body root rest tail a tree =>
  obtain ⟨_,_,sub,_,inside⟩ := loc.suffix
  let b : Sequential.Binding := ⟨x,path,pat,.mk (.bool v) pos,stmt⟩
  obtain ⟨l,_,i,_,r⟩ := binding_at (b := b) inside
  have visible := Scope.origin (view h) last
  rw [CompareGuards.context has] at visible
  let cx := NamedLt.bound h last
  have env : DualTail.Env h empty (Model.selfTy .int) cx := ⟨visible,by simp [empty]⟩
  have state : cx.st = last := (Witness.Action.context_frame true h last).1
  have no : NamedLt.Plain cx.st := by rw [state]; exact plain
  simp only [guardInfo,cons,literal,atom] at room
  obtain ⟨k,rfl⟩ : ∃ j, d = j+3 := ⟨d-3,by omega⟩
  have flag : Fusion.Value empty .flag b.value (literal pos).marks 1 := .flag (.lit _ _)
  have concrete : Scalar s id cx.st := by rw [state]; exact scalar
  obtain ⟨u,init⟩ := flag.translate env no concrete (raiseLoc (loc.span.trans sub) l)
    safe seen.tail.seq.1 k (by omega)
  obtain ⟨t,run⟩ := tree.translate (env.push x.text .flag) no concrete
    ((loc.span.trans sub).trans i) r safe seen.tail.seq.2 (k+1) (by omega)
  refine ⟨Tm.letIn (cx.name x.text) u t,?_⟩
  rw [tr,no.want]
  change trBlock (k+2) .empty (Model.selfTy .int) cx (b.stmt :: rest) tail = _
  rw [trBlock.eq_def]
  simp only [Binding.stmt,trLetValue,init,show b.binder = x from rfl,Bind.bind,Except.bind,run]
  rfl

theorem Plan.render (plan : Plan sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {k : Nat} (room : budget ss ≤ k) :
    ∃ t, atFuel h last ss sp k = .ok t := by
  unfold budget at room
  induction plan generalizing p k with
  | done =>
    simp only [cost] at room
    have no : NamedLt.Plain (NamedLt.bound h last).st := by
      rw [show (NamedLt.bound h last).st = last from (Witness.Action.context_frame true h last).1]
      exact plain
    have self : (NamedLt.bound h last).self = some "self" := by
      obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp has
      simp [NamedLt.bound,Cx.bindState,eq]
    exact ⟨_,(Fuel.self_run (p := sp) (Γ := Model.selfTy .int) (S := .int) .empty
      no self rfl).enough (by omega)⟩
  | @guard c _ a _ v ok _ ih =>
    cases c
    obtain ⟨here,_,sub,_,later⟩ := SuffixAt.require loc
    simp only [cost,ok,Option.map_some,Option.getD_some] at room
    obtain ⟨d,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    obtain ⟨x,guardTerm⟩ := (inspect_sound ok).render here has plain scalar safe seen.seq.1 (d := d) (by omega)
    obtain ⟨y,suffix⟩ := ih later (fun q i => safe q (sub.trans i)) seen.seq.2 (k := d+1) (by omega)
    refine ⟨(Alg.act .empty .int).req x y,?_⟩
    unfold atFuel at suffix ⊢
    rw [trBlockA.eq_def]
    simp only [BoolTree.atBool guardTerm,suffix]
    rfl


theorem Plan.advance {outer} (plan : Plan sp ss w) (small : cost ss ≤ 256)
    (has : h.2.selfParam.isSome = true) (act : h.2.kind = .action)
    (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    Variant.Advance s h (TypedChain.After h (Recorded s h w)) :=
  LocalGuards.advanceRecorded has act shape (plan.range (s := s) (h := h))
    (fun loc slots => plan.run loc has slots small)

theorem Plan.finish {outer} (plan : Plan sp ss w) (recorded : Recorded s h w last)
    (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (owner : last.names.get? s.state = some (.def_ id))
    {k} (room : budget ss ≤ k) : ∃ t, atFuel h last ss sp k = .ok t := by
  obtain ⟨j,st,hs,ready,name,_,_,body,range,seen,_⟩ := recorded
  cases name.symm.trans owner
  obtain ⟨_,sub,loc⟩ := (ready.inputs _ (.head _)).1.suffix shape
  exact plan.render loc has plain scalar
    (fun q i => written_no_bv range.1 ready body plain scalar (sub.trans i)) seen room

def family : LocalGuards.Measured cost budget 772 where
  upper := by decide
  bound := fun _ h => by unfold budget; omega
  conditions := Conditions
  plan := fun _ _ sp ss w => cost ss ≤ 256 ∧ Plan sp ss w
  derive := by
    intro s h ss sp outer placed sig input size shape forms
    obtain ⟨has,lim,w,plan⟩ := derive placed sig input size shape forms
    exact ⟨has,lim,fun _ _ => ⟨w,lim,plan⟩⟩
  execute := fun p => p.2.advance p.1
  render := fun r p => p.2.finish r

end Pipeline.Surface.Tr.Fragment.Series
