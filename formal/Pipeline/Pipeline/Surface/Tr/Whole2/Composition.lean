import Pipeline.Surface.Tr.Whole2.Initial
import Pipeline.Surface.Tr.Whole2.Steps

/-! The two bodies are independent of sibling declarations and the request
frame. The last theorem runs a batch with its order and multiplicity intact. -/

namespace Pipeline.Surface.Tr.Fragment.Whole2
open _root_.Surface TypedTLA
open Preservation MixedLayout

inductive Next (g : Graph) (cx : Cx) (id : Nat) (owner : String) :
    Kinds → List String → SExpr → Prop where
  | stay {σ ks} (sp : Span) : Next g cx id owner σ ks (.mk .selfValue sp)
  | dispatch {field : Ident} {base proj : Span} {arms}
      (fresh : cx.matchVar ≠ "self")
      (record : cx.tyAtRec cx.unit base = some (.def_ id))
      (number : cx.tyAtRec cx.unit proj = some .int)
      (cases : Arms g cx id owner field.text 997 arms) (sp : Span) :
      Next g cx id owner (fun _ => .int) [field.text]
        (.mk (.match_ (scrutinee field base proj) arms) sp)

structure UnitInput (j : Job Plan) (st : Check.St) (u id : Nat) (σ : Kinds)
    (ks : List String) : Prop extends Selected j st u where
  state : st.stateTy = some (.def_ id)
  home : st.typeUnits[id]? = some j.source.init.unit
  layout : MixedLayout.Layout σ ks j.source.layout (typeCx st j.source.init.unit) id
  initial : Initial j.source st id σ ks
  nextBody : ∃ span e outer, j.source.next.decl.selfParam = some ⟨.move,span⟩ ∧
    j.source.next.decl.params = [] ∧ j.source.next.decl.body = .mk [] e outer ∧
    Next j.graph (j.source.next.caller st) id j.source.layout.state σ ks e

variable {g : Graph} {p : Plan} {st : Check.St} {u id : Nat} {σ : Kinds} {ks : List String}

theorem Next.block {e} (h : Next g (p.next.caller st) id p.layout.state σ ks e)
    (l : MixedLayout.Layout σ ks p.layout (typeCx st p.init.unit) id)
    (plain : NamedLt.Plain st) :
    ∃ t, trBlockA 1000 .empty (Model.selfTy (shape σ ks)) (p.next.caller st)
      _ (Alg.act .empty (shape σ ks)) (Out.top (shape σ ks)) [] e = .ok t := by
  let cx := p.next.caller st
  cases h with
  | @stay σ ks sp =>
    let S := shape σ ks
    have bound : Model.selfTy S "self" = some S := by simp [Model.selfTy,TyEnv.extend]
    refine ⟨Ta.ret ⟨.var "self",.var bound⟩,?_⟩
    have read : tr 998 .empty (Model.selfTy S) cx (.mk .selfValue sp) =
        .ok ⟨S,⟨.var "self",.var bound⟩⟩ := by
      rw [tr,NamedLt.Plain.want (c := cx) plain]
      exact IntLayout.variable_term bound
    rw [trBlockA.eq_def]
    change trA 999 .empty (Model.selfTy S) cx _ (Alg.act .empty S) (Out.top S) _ = _
    rw [trA.eq_def]
    simp [read,Out.top,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]
  | @dispatch field base proj arms fresh record number cases sp =>
    have layout : Witness.Action.FieldLayout id cx p.layout.state field.text := ⟨plain,l.slot⟩
    have bound : Model.selfTy .int "self" = some .int := by simp [Model.selfTy,TyEnv.extend]
    obtain ⟨t,hit⟩ := matched (k := 994) (field := field) layout rfl bound fresh rfl
      record number cases sp
    refine ⟨t,?_⟩
    rw [trBlockA.eq_def]
    exact hit

def Covered (j : Job Plan) := ∃ st u id σ ks, UnitInput j st u id σ ks

theorem selected : Job.Sound Covered Kept := by
  rintro j ⟨st,u,id,σ,ks,h⟩
  have lay := state h.layout h.state
  have range := noBounds h.layout h.home
  obtain ⟨_,init⟩ := h.initial.sound h.plain h.layout
  obtain ⟨_,e,_,recv,params,body,next⟩ := h.nextBody
  obtain ⟨t,hit⟩ := next.block h.layout h.plain
  have checked : (j.source.next.cx st).checkedState j.source.next.decl =
      .ok (j.source.next.caller st) := by
    simp only [Ref.cx,Cx.checkedState,h.plain.effects,Cx.bindState,recv,params]
    rfl
  apply h.assemble (n := t) lay range init
  rw [Ref.resolved,ChoiceBridge.stepActOf_receiver_block _ _ checked body]
  exact hit

theorem batch (jobs : List (Job Plan)) (covered : ∀ j ∈ jobs, Covered j) :
    ∃ ts, jobs.mapM Job.run = .ok ts ∧ Job.Paired (Job.Exact Kept) jobs ts :=
  Job.batch selected jobs covered

/-- Original and extended units may also appear in the same batch. -/
abbrev Request := Sum Source Plan

def Independent (j : Job Request) : Prop :=
  match j.source with
  | .inl s => Job.Original ⟨j.graph,j.name,s⟩
  | .inr p => Covered ⟨j.graph,j.name,p⟩

def Preserved : Request → Check.St → TFull → Prop := Sum.elim Retains Kept

theorem combined (jobs : List (Job Request)) (covered : ∀ j ∈ jobs, Independent j) :
    ∃ ts, jobs.mapM Job.run = .ok ts ∧ Job.Paired (Job.Exact Preserved) jobs ts := by
  refine Job.batch (C := Independent) ?_ jobs covered
  rintro ⟨g,m,s | p⟩ h
  · exact Job.original ⟨g,m,s⟩ h
  · exact selected ⟨g,m,p⟩ h

end Pipeline.Surface.Tr.Fragment.Whole2
