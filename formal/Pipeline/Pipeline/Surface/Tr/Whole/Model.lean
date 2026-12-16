import Pipeline.Surface.Tr.Whole.Frame
import Pipeline.Surface.Tr.Preservation.RecordTranslation
import Pipeline.Surface.Tr.Preservation.ActionForest

/-! Experimental #248. The outer model proof depends only on two interfaces
for expressions in a receiver context. Both use the actual entry budgets. -/

namespace Pipeline.Surface.Tr.Fragment.Whole
open _root_.Surface TypedTLA Preservation

def initCx (p : Input) : Cx :=
  let f := p.src.init
  { st := p.st, unit := 0, key := "::".intercalate f.path,
    fn := f.decl.name.text, stack := [f.decl.name.text] }

def context (p : Input) (b : Binding) :=
  Composition.caller p.st b.decl 0 ("::".intercalate b.path)

def Initial (p : Input) : Prop :=
  ∃ owner x n lit sp outer, p.src.init.decl.selfParam = none ∧ p.src.init.decl.params = [] ∧
    p.src.init.decl.body = .mk [] (.mk (.struct owner [] [(x,some (.mk (.int n) lit))] none) sp) outer ∧
    x.text = "n" ∧ i64 n = true ∧
    (initCx p).tyAtRec 0 sp = some (.def_ p.id) ∧ (initCx p).tyAtRec 0 lit = some .int

def Moved (b : Binding) (e : SExpr) : Prop :=
  ∃ self outer, b.decl.selfParam = some ⟨.move,self⟩ ∧ b.decl.params = [] ∧
    b.decl.body = .mk [] e outer

abbrev Grammar := Input → Binding → SExpr → Prop

structure Covered (actions tests : Grammar) (p : Input) : Prop where
  initial : Initial p
  next : ∃ e, Moved p.src.next e ∧ actions p p.src.next e
  constraint : ∃ e, Moved p.src.constraint e ∧ tests p p.src.constraint e
  invariant : ∃ e, Moved p.src.invariant e ∧ tests p p.src.invariant e

def ActionsSound (actions : Grammar) :=
  ∀ {g m p b e}, Valid g m p → actions p b e → ∃ t, stepTr Γ (context p b) 999 e = .ok t

def TestsSound (tests : Grammar) :=
  ∀ {g m p b e}, Valid g m p → tests p b e → ∃ t, trAt 999 .empty Γ (context p b) .bool e = .ok t

variable {g : Graph} {m : String} {p : Input} {b : Binding} {e : SExpr}

theorem Valid.layout (v : Valid g m p) (b : Binding) :
    Preservation.Layout p.src.layout p.id (context p b) "n" :=
  ⟨v.fields,⟨v.plain,v.slot⟩,rfl⟩

theorem initial (v : Valid g m p) (h : Initial p) :
    ∃ t, stepActOf p.st .int p.src.init.resolved (fun _ => none) false = .ok t := by
  obtain ⟨owner,x,n,lit,sp,outer,_,_,body,label,fits,ty,num⟩ := h
  let cx := initCx p
  let Δ : TyEnv := fun _ => none
  let gs : IntLayout.Entries := [(x,some (.mk (.int n) lit))]
  have plain : NamedLt.Plain cx.st := v.plain
  have layout : IntLayout.Layout ["n"] cx p.id :=
    ⟨by simp,⟨_,v.slot⟩,by rw [plain.clear]; rfl,by decide⟩
  have bv : bvAt cx lit = none := by
    change cx.tyAtRec cx.unit lit = some .int at num
    rw [bvAt,num]; rfl
  have written : IntLayout.Written ["n"] p.src.layout 1 996 [] cx Δ (targetEnv 0) (fun _ => n) gs := by
    refine ⟨v.fields,by simp [IntLayout.names,gs],by simp [IntLayout.names,gs,label],?_⟩
    intro entry mem
    obtain rfl := List.mem_singleton.mp mem
    exact IntLayout.literal (k := 993) rfl fits (plain.want lit) bv
  obtain ⟨t,_,wp⟩ := IntLayout.construct_wp layout written (by simp [IntLayout.names,gs,label])
    (sp := sp) ty (plain.want sp) owner
  have term := IntLayout.okOfWp wp
  refine ⟨Ta.ret t,?_⟩
  simp only [stepActOf,stepIn,Binding.resolved,Bool.false_eq_true,↓reduceIte,pure,Except.pure,
    Bind.bind,Except.bind,body]
  change trBlockA 1000 .empty Δ cx _ (Alg.act .empty .int) (Out.top .int) []
    (.mk (.struct owner [] gs none) sp) = _
  rw [trBlockA.eq_def]
  change trA 999 .empty Δ cx _ (Alg.act .empty .int) (Out.top .int) (.mk (.struct owner [] gs none) sp) = _
  rw [trA.eq_def]
  change (do let u ← tr 998 .empty Δ cx (.mk (.struct owner [] gs none) sp)
             (Out.top (Φ := .empty) .int).k Δ u) = _
  rw [term]
  rfl

private theorem bindReceiver (v : Valid g m p) (h : Moved b e) :
    Cx.checkedState { st := p.st, unit := 0, key := "::".intercalate b.path, fn := b.decl.name.text, stack := [b.decl.name.text] } b.decl = .ok (context p b) := by
  obtain ⟨_,_,recv,params,_⟩ := h
  simp only [Cx.checkedState,v.plain.effects,Cx.bindState,recv,params]
  rfl

private theorem predicateBlock {cx : Cx} {t}
    (hit : trAt 999 .empty Γ cx .bool e = .ok t) :
    trBlockAt 1000 .empty Γ cx .bool [] e = .ok t := by
  rw [trAt.eq_def] at hit
  change (do let u ← tr 998 .empty Γ cx e; u.at .bool "an expression") = _ at hit
  rw [trBlockAt.eq_def]
  change (do let u ← trBlock 999 .empty Γ cx [] e; u.at .bool "a block") = _
  rw [trBlock.eq_def]
  change (do let u ← tr 998 .empty Γ cx e; u.at .bool "a block") = _
  cases h : tr 998 .empty Γ cx e with
  | error => rw [h] at hit; contradiction
  | ok u =>
    rw [h] at hit
    simp only [Bind.bind,Except.bind,STm.at,Tm.at?] at hit ⊢
    split <;> rename_i eq <;> simp only [eq, ↓reduceDIte] at hit ⊢ <;> first | exact hit | contradiction

theorem complete {actions tests : Grammar} (act : ActionsSound actions) (test : TestsSound tests)
    (v : Valid g m p) (h : Covered actions tests p) : Translates g m p.src := by
  have predicate {b : Binding} (w : ∃ e, Moved b e ∧ tests p b e) :
      ∃ t, statePredFn p.st .int (fun _ => none) b.resolved = .ok t := by
    obtain ⟨tail,moved,cert⟩ := w
    obtain ⟨t,hit⟩ := test v cert
    have bound := bindReceiver v moved
    obtain ⟨_,_,recv,params,body⟩ := moved
    refine ⟨t,?_⟩
    simp only [statePredFn,Binding.resolved,recv,params,body,bound]
    exact predicateBlock hit
  obtain ⟨_,first⟩ := initial v h.initial
  obtain ⟨_,allow⟩ := predicate h.constraint
  obtain ⟨_,safe⟩ := predicate h.invariant
  obtain ⟨tail,moved,cert⟩ := h.next
  obtain ⟨t,hit⟩ := act v cert
  have bound := bindReceiver v moved
  obtain ⟨_,_,_,_,body⟩ := moved
  apply v.assemble (n := t) first _ allow safe
  rw [Binding.resolved,ChoiceBridge.stepActOf_receiver_block .int Γ bound body,trBlockA.eq_def]
  exact hit

end Pipeline.Surface.Tr.Fragment.Whole
