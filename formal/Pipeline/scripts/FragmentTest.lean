import Lean
import Surface.Json
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.Tr.FragmentComplete
import Pipeline.Surface.Tr.FragmentReceiverWitness
import Pipeline.Surface.Tr.FragmentReceiverConjunction
import Pipeline.Surface.Tr.FragmentGuardSequence
import Pipeline.Surface.Tr.FragmentReuse
import Pipeline.Surface.Tr.FragmentAnySites
import Pipeline.Surface.Tr.FragmentChoicePredicates
import Pipeline.Surface.Tr.FragmentChoicePrefix
import Pipeline.Surface.Tr.FragmentGuardChoice
import Pipeline.Surface.Tr.Preservation.GuardedBuilder
import Pipeline.Surface.Tr.Preservation.BodyBudget
import Pipeline.Surface.Tr.Preservation.Witness

/-! Experimental #248. Keep executable observations separate from the kernel proofs. -/

-- Compare theorem types structurally. Merely applying a stronger theorem could
-- hide a change to the source premises or to the retention conclusion.
namespace Pipeline.Surface.Tr.Fragment.Reuse.Contract
open _root_.Surface

theorem translation {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    (form : Supported src) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t :=
  fragment_translate v form

theorem initializer (s : Schema) (h : Header) {n ρ e}
    (source : Annotated.ArithmeticCoverage.Tree (Inside n) ρ 16 e) :
    ActionScope.ValueRoot e ∧ ∃ a, Annotated.typedPick (n + 1) ρ e = some (.num,a) ∧
      Annotated.ScopedValue .num ρ e a := numeric_initializer s h source

theorem numericExit {n : Nat} {ρ : DualTail.Context} {e : SExpr} :
    Inside (n+1) ρ .num e ↔ Annotated.ArithmeticCoverage.Tree (Inside n) ρ 16 e :=
  Inside.numeric_iff

theorem fields {g : Graph} {m : String} {src : Source}
    (v : Valid g m src) (init : Initialization src.init.decl.body)
    {ss : List _root_.Surface.Stmt} {tail : _root_.Surface.Expr} {outer : Span}
    {path : _root_.Surface.Path} {pat : Span}
    {ann : Option _root_.Surface.TypeExpr} {base : Span} {field : Ident} {proj pos : Span}
    (shape : src.next.decl.body = .mk ss tail outer)
    (occurs : .let_ (.mk (.path path) pat) ann
      (.mk (.field (.mk .selfValue base) field) proj) pos ∈ ss) :
    src.layout.fields = [(field.text,.int)] :=
  projection_fields v init shape occurs

theorem projectionStep {g : Graph} {m : String} {src : Source}
    (v : Valid g m src) (init : Initialization src.init.decl.body)
    {ss : List _root_.Surface.Stmt} {tail : _root_.Surface.Expr} {outer : Span}
    {ρ : DualTail.Context} {suffix : List SStmt} {ann : Option _root_.Surface.TypeExpr}
    {base : _root_.Surface.Expr} {field : Ident} {proj pos : Span} (x : Ident) (lhs pat : Span)
    (shape : src.next.decl.body = .mk ss tail outer)
    (occurs : Annotated.stmt ⟨x,lhs,pat,.mk (.field base field) proj,pos⟩ ann ∈ ss)
    (safe : x.text ≠ "self") (note : Annotated.ArithmeticCoverage.Annotation .num ann)
    (receiver : SelfGroups base) (rest : Sequence (DualTail.push ρ x.text .num) suffix) :
    src.layout.fields = [(field.text,.int)] ∧
      Sequence ρ (Annotated.stmt ⟨x,lhs,pat,.mk (.field base field) proj,pos⟩ ann :: suffix) :=
  Sequence.project_of_valid v init x lhs pat shape occurs safe note receiver rest

theorem missingInvariant (src : Source) (st : _root_.Surface.Check.St) (t : TFull) :
    ¬ Retains src st { t with invNames := [] } :=
  dropped_invariant src st t

theorem literalStep {g : Graph} {m : String} {src : Source}
    (v : Valid g m src) (init : Initialization src.init.decl.body)
    {ss : List _root_.Surface.Stmt} {tail : _root_.Surface.Expr} {outer : Span}
    {ρ : DualTail.Context} {suffix : List SStmt} {ann : Option _root_.Surface.TypeExpr}
    {b : SStmt} {bs : List SStmt} {base body group : Span} {field : Ident} {proj pos : Span}
    (x : Ident) (lhs pat : Span)
    (shape : src.next.decl.body = .mk ss tail outer)
    (occurs : Annotated.stmt ⟨x,lhs,pat,
      ActionScope.localField base body group (b::bs) field proj,pos⟩ ann ∈ ss)
    (safe : x.text ≠ "self") (note : Annotated.ArithmeticCoverage.Annotation .num ann)
    (locals : LiteralLocals (b::bs)) (rest : Sequence (DualTail.push ρ x.text .num) suffix) :
    src.layout.fields = [(field.text,.int)] ∧
      (∃ method env value, expr src.layout method 15 env false (some .state)
        (.mk (.block (.mk (b::bs) (.mk .selfValue base) body)) group) = some value ∧
          value.size.depth = 4) ∧
      Sequence ρ (Annotated.stmt ⟨x,lhs,pat,
        ActionScope.localField base body group (b::bs) field proj,pos⟩ ann :: suffix) :=
  Sequence.local_of_valid v init x lhs pat shape occurs safe note locals rest

theorem copyStep {g : Graph} {m : String} {src : Source}
    (v : Valid g m src) (init : Initialization src.init.decl.body)
    {ss : List _root_.Surface.Stmt} {tail : _root_.Surface.Expr} {outer : Span}
    {ρ : DualTail.Context} {suffix : List SStmt} {ann : Option _root_.Surface.TypeExpr}
    {b : SStmt} {bs : List SStmt} {base body group : Span} {field : Ident} {proj pos : Span}
    (x : Ident) (lhs pat : Span)
    (shape : src.next.decl.body = .mk ss tail outer)
    (occurs : Annotated.stmt ⟨x,lhs,pat,
      ActionScope.localField base body group (b::bs) field proj,pos⟩ ann ∈ ss)
    (safe : x.text ≠ "self") (note : Annotated.ArithmeticCoverage.Annotation .num ann)
    (locals : CopyLocals ρ (b::bs)) (rest : Sequence (DualTail.push ρ x.text .num) suffix) :
    src.layout.fields = [(field.text,.int)] ∧
      (∃ method env value, expr src.layout method 15 env false (some .state)
        (.mk (.block (.mk (b::bs) (.mk .selfValue base) body)) group) = some value ∧
          value.size.depth = 4) ∧
      Sequence ρ (Annotated.stmt ⟨x,lhs,pat,
        ActionScope.localField base body group (b::bs) field proj,pos⟩ ann :: suffix) :=
  Sequence.copies_of_valid v init x lhs pat shape occurs safe note locals rest

theorem groupStep {g : Graph} {m : String} {src : Source}
    (v : Valid g m src) (init : Initialization src.init.decl.body)
    {ss : List _root_.Surface.Stmt} {tail : _root_.Surface.Expr} {outer : Span}
    {ρ : DualTail.Context} {suffix : List SStmt} {ann : Option _root_.Surface.TypeExpr}
    {b : SStmt} {bs : List SStmt} {base body group : Span} {field : Ident} {proj pos : Span}
    (x : Ident) (lhs pat : Span)
    (shape : src.next.decl.body = .mk ss tail outer)
    (occurs : Annotated.stmt ⟨x,lhs,pat,
      ActionScope.localField base body group (b::bs) field proj,pos⟩ ann ∈ ss)
    (safe : x.text ≠ "self") (note : Annotated.ArithmeticCoverage.Annotation .num ann)
    (locals : GroupLocals ρ (b::bs)) (rest : Sequence (DualTail.push ρ x.text .num) suffix) :
    src.layout.fields = [(field.text,.int)] ∧ GroupLocals.tallest (b::bs) ≤ 14 ∧
      Sequence ρ (Annotated.stmt ⟨x,lhs,pat,
        ActionScope.localField base body group (b::bs) field proj,pos⟩ ann :: suffix) :=
  Sequence.groups_of_valid v init x lhs pat shape occurs safe note locals rest

theorem groupScan {ρ : DualTail.Context} {ss : List SStmt}
    (line : GroupLocals ρ ss) (base : Span) (room : GroupLocals.tallest ss ≤ 16) :
    ActionScope.receiverGroups base ρ ss =
      some (GroupLocals.writes base ss,3*(GroupLocals.tallest ss-1)) :=
  GroupLocals.scanned line base room

theorem treeStep {g : Graph} {m : String} {src : Source}
    (v : Valid g m src) (init : Initialization src.init.decl.body)
    {ss : List _root_.Surface.Stmt} {tail : _root_.Surface.Expr} {outer : Span}
    {ρ : DualTail.Context} {suffix : List SStmt} {ann : Option _root_.Surface.TypeExpr}
    {b : SStmt} {bs : List SStmt} {base body group : Span} {field : Ident} {proj pos : Span}
    (x : Ident) (lhs pat : Span)
    (shape : src.next.decl.body = .mk ss tail outer)
    (occurs : Annotated.stmt ⟨x,lhs,pat,
      ActionScope.localField base body group (b::bs) field proj,pos⟩ ann ∈ ss)
    (safe : x.text ≠ "self") (note : Annotated.ArithmeticCoverage.Annotation .num ann)
    (locals : TreeLocals ρ (b::bs)) (rest : Sequence (DualTail.push ρ x.text .num) suffix) :
    src.layout.fields = [(field.text,.int)] ∧ TreeLocals.tallest (b::bs) ≤ 14 ∧
      Sequence ρ (Annotated.stmt ⟨x,lhs,pat,
        ActionScope.localField base body group (b::bs) field proj,pos⟩ ann :: suffix) :=
  Sequence.trees_of_valid v init x lhs pat shape occurs safe note locals rest

theorem treeScan {ρ : DualTail.Context} {ss : List SStmt}
    (line : TreeLocals ρ ss) (base : Span) (room : TreeLocals.tallest ss ≤ 16) :
    ActionScope.receiverGroups base ρ ss =
      some (TreeLocals.writes base ss,3*(TreeLocals.tallest ss-1)) :=
  TreeLocals.scanned line base room

theorem fieldStep {g : Graph} {m : String} {src : Source}
    (v : Valid g m src) (init : Initialization src.init.decl.body)
    {ss : List _root_.Surface.Stmt} {tail : _root_.Surface.Expr} {outer : Span}
    {ρ : DualTail.Context} {suffix : List SStmt} {ann : Option _root_.Surface.TypeExpr}
    {b : SStmt} {bs : List SStmt} {base body group : Span} {field : Ident} {proj pos : Span}
    (x : Ident) (lhs pat : Span)
    (shape : src.next.decl.body = .mk ss tail outer)
    (occurs : Annotated.stmt ⟨x,lhs,pat,
      ActionScope.localField base body group (b::bs) field proj,pos⟩ ann ∈ ss)
    (safe : x.text ≠ "self") (note : Annotated.ArithmeticCoverage.Annotation .num ann)
    (locals : FieldLocals ρ (b::bs)) (rest : Sequence (DualTail.push ρ x.text .num) suffix) :
    src.layout.fields = [(field.text,.int)] ∧ FieldLocals.tallest (b::bs) ≤ 14 ∧
      (∀ k ∈ FieldLocals.keys (b::bs), k = field.text) ∧
      Sequence ρ (Annotated.stmt ⟨x,lhs,pat,
        ActionScope.localField base body group (b::bs) field proj,pos⟩ ann :: suffix) :=
  Sequence.fields_of_valid v init x lhs pat shape occurs safe note locals rest

theorem fieldScan {ρ : DualTail.Context} {ss : List SStmt}
    (line : FieldLocals ρ ss) (f : Ident) (base : Span) (room : FieldLocals.tallest ss ≤ 16)
    (labels : ∀ k ∈ FieldLocals.keys ss, k = f.text) :
    ActionScope.receiverNumbers f base ρ ss =
      some (FieldLocals.writes base ss,3*(FieldLocals.tallest ss-1)) :=
  FieldLocals.scanned line f base room labels

theorem fieldContext {ρ : DualTail.Context} {e : SExpr} {d k : Nat} (tree : FieldTree ρ e)
    (room : FieldTree.height e ≤ d) (more : d ≤ k) :
    needsContext d e = needsContext k e :=
  FieldTree.context tree room more

theorem fieldCombine {ρ : DualTail.Context} {l r : SExpr} {d : Nat}
    (left : FieldTree ρ l) (right : FieldTree ρ r)
    (hl : FieldTree.height l ≤ d) (hr : FieldTree.height r ≤ d) (lim : d ≤ 16)
    (op : _root_.Surface.BinaryOp) (sp : Span) :
    Series.combine d op sp l r (FieldTree.info l) (FieldTree.info r) =
      FieldTree.info (.mk (.binary op l r) sp) :=
  FieldTree.combine left right hl hr lim op sp

open Lean in
run_cmd do
  let env ← getEnv
  for (claim, contract) in [
      (``fragment_translate, ``Contract.translation),
      (``numeric_initializer, ``Contract.initializer),
      (``Inside.numeric_iff, ``Contract.numericExit),
      (``projection_fields, ``Contract.fields),
      (``Sequence.project_of_valid, ``Contract.projectionStep),
      (``dropped_invariant, ``Contract.missingInvariant),
      (``Sequence.local_of_valid, ``Contract.literalStep),
      (``Sequence.copies_of_valid, ``Contract.copyStep),
      (``Sequence.groups_of_valid, ``Contract.groupStep),
      (``GroupLocals.scanned, ``Contract.groupScan),
      (``Sequence.trees_of_valid, ``Contract.treeStep),
      (``TreeLocals.scanned, ``Contract.treeScan),
      (``Sequence.fields_of_valid, ``Contract.fieldStep),
      (``FieldLocals.scanned, ``Contract.fieldScan),
      (``FieldTree.context, ``Contract.fieldContext),
      (``FieldTree.combine, ``Contract.fieldCombine)] do
    let some (.thmInfo actual) := env.find? claim | throwError "missing theorem {claim}"
    let some (.thmInfo wanted) := env.find? contract | throwError "missing contract {contract}"
    unless actual.type == wanted.type do throwError "wrong statement for {claim}"

end Pipeline.Surface.Tr.Fragment.Reuse.Contract

-- Project n through empty groups around self. Check the actual bounded reader
-- before invoking the theorem, then remove only the invariant label.
namespace Pipeline.Surface.Tr.Fragment.Reuse.Checks
open _root_.Surface Witness Witness.Compare

theorem active_init {ss src} (v : Valid (graphWith ss) "demo" src) :
    Initialization src.init.decl.body := by
  have hf : (graphWith ss).files = [fileWith ss] := rfl
  obtain ⟨mo,sp,model,spec,_⟩ := request_paths v hf
  have t := Inventory.targets v hf model spec
  have init : ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3],
      parameterTypes 0 h.2 = [] → Initialization h.2.body := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨fun _ => .inl ⟨Capture.init,⟨70,84⟩,rfl⟩,fun bad => by contradiction,
      fun bad => by contradiction,fun bad => by contradiction,fun _ bad => bad.elim⟩
  obtain ⟨o,mi,_⟩ := t.init.header
  have arity := t.init.arity 0
  rw [ite_eq_left (beq_iff_eq.mpr rfl)] at arity
  exact init (o,src.init.decl) mi arity

/-- Any statement sequence fitting the demo's spans can be checked independently. -/
theorem supported {ss src} (v : Valid (graphWith ss) "demo" src) (grammar : Statements ss) :
    Supported src := by
  have hf : (graphWith ss).files = [fileWith ss] := rfl
  obtain ⟨mo,sp,model,spec,_⟩ := request_paths v hf
  have t := Inventory.targets v hf model spec
  have pred : ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3],
      h.2.kind = .fn → Predicate h.2.body := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    refine ⟨fun bad => by contradiction,fun bad => by contradiction,fun _ => .inl ?_,
      fun _ => .inl ?_,fun _ bad => bad.elim⟩
    · exact ⟨.mk (.bool true) ⟨265,269⟩,⟨263,271⟩,_,rfl,.lit _ _⟩
    · exact ⟨.mk (.block (.mk [] (FuelCases.negations 302 1) ⟨300,309⟩)) ⟨300,309⟩,
        ⟨298,312⟩,_,rfl,.group _ _ (.neg _ (.lit _ _))⟩
  obtain ⟨c,mc,_⟩ := t.allow.header
  obtain ⟨a,ma,_⟩ := t.safe.header
  exact ⟨active_init v,
    ⟨ss,⟨180,184⟩,⟨112,233⟩,congrArg (fun x => x.1.body) (selectedWith v),grammar⟩,
    pred (c,src.constraint.decl) mc t.kinds.allow,pred (a,src.invariant.decl) ma t.kinds.safe⟩

open LocalTail
def nest (lo : Nat) : Nat → SExpr
  | 0 => .mk .selfValue ⟨lo,lo+4⟩
  | n+1 => let sp := Span.mk lo (lo+6+2*n)
           .mk (.block (.mk [] (nest (lo+1) n) sp)) sp
def projection (lo n : Nat) (label : String) : SExpr :=
  .mk (.field (nest lo n) (ident label (lo+5+2*n))) ⟨lo,lo+6+2*n⟩
def model (n : Nat) (key := "n") := [ActionLocals.binding "x" 114 (projection 118 n key)]

theorem nest_form (lo n : Nat) : SelfGroups (nest lo n) := by
  induction n generalizing lo with
  | zero => exact .leaf _
  | succ n ih => exact .group _ _ (ih (lo+1))

theorem coverage {src n key} (v : Valid (graphWith (model n key)) "demo" src) :
    src.layout.fields = [(key,.int)] ∧ Statements (model n key) := by
  have body : src.next.decl.body = .mk (model n key) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ :=
    congrArg (fun x => x.1.body) (selectedWith v)
  obtain ⟨fields,seq⟩ := Sequence.project_of_valid v (active_init v)
    (ρ := DualTail.empty) (suffix := []) (ann := none) (field := ident key (118+5+2*n))
    (proj := ⟨118,118+6+2*n⟩) (pos := ⟨114,118+6+2*n⟩)
    (ident "x" 114) ⟨114,115⟩ ⟨114,115⟩ body (.head _) (by decide)
    .inferred (nest_form 118 n) .done
  exact ⟨fields,.inr (.inl seq)⟩

theorem every {src n key} (v : Valid (graphWith (model n key)) "demo" src) :
    src.layout.fields = [(key,.int)] ∧ Supported src ∧
      ∃ st t, Front.run (graphWith (model n key)) "demo" = .ok st ∧ trFull st = .ok t ∧
        accept (graphWith (model n key)) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
        Retains src st t ∧ ¬ Retains src st {t with invNames := []} := by
  obtain ⟨label,form⟩ := coverage v
  have sup := supported v form
  obtain ⟨st,t,run,full,ok,typed,kept⟩ := fragment_translate v sup
  exact ⟨label,sup,_,_,run,full,ok,typed,kept,dropped_invariant src st t⟩

theorem accepted (n : Nat) (choice : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) :
    ∃ src st t, Valid (graphWith (model n)) "demo" src ∧ Supported src ∧
      Front.run (graphWith (model n)) "demo" = .ok st ∧ trFull st = .ok t ∧
      accept (graphWith (model n)) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ ¬ Retains src st {t with invNames := []} := by
  have v : ∃ src, Valid (graphWith (model n)) "demo" src := by
    simp only [← bounded_iff,← Option.isSome_iff_exists]
    rcases choice with rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨src,ok⟩ := v
  obtain ⟨_,sup,st,t,more⟩ := every (n := n) (key := "n") ok
  exact ⟨src,st,t,ok,sup,more⟩

def full := model 4 ++ [FuelCases.checkAt 146 10]

theorem boundary :
    (bounded (graphWith (model 1)) "demo").map Source.size = some ⟨52,9⟩ ∧
    (bounded (graphWith (model 4)) "demo").map Source.size = some ⟨58,15⟩ ∧
    (bounded (graphWith full) "demo").map Source.size = some ⟨70,16⟩ ∧
    (read (graphWith (model 5)) "demo").map Source.size = some ⟨60,17⟩ ∧
    wellFormed (graphWith (model 5)) ∧ (bounded (graphWith (model 5)) "demo").isNone := by
  decide +kernel

end Pipeline.Surface.Tr.Fragment.Reuse.Checks

-- A grouped operand inside a receiver binding must preserve both the
-- outer scope and the order of the scanner's type and name writes.
namespace Pipeline.Surface.Tr.Fragment.Reuse.Enclosed
open _root_.Surface Witness Witness.Compare
open Pipeline.Surface.Tr.Fragment.Reuse.Checks (supported active_init)

theorem positive {ss} (v : ∃ src, Valid (graphWith ss) "demo" src) (form : Statements ss) :
    ∃ src st t, Valid (graphWith ss) "demo" src ∧ Front.run (graphWith ss) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graphWith ss) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ ¬ Retains src st { t with invNames := [] } := by
  obtain ⟨src,v⟩ := v
  obtain ⟨st,t,run,full,ok,typed,kept⟩ := fragment_translate v (supported v form)
  exact ⟨src,st,t,v,run,full,ok,typed,kept,dropped_invariant src st t⟩

theorem result {ss w k} (v : ∃ src, Valid (graphWith ss) "demo" src)
    (form : Statements ss) (nonempty : ss ≠ [])
    (hit : ActionScope.analyze ⟨180,184⟩ DualTail.empty ss = some (w,k)) :
    ∃ src st t, Valid (graphWith ss) "demo" src ∧ Supported src ∧
      Front.run (graphWith ss) "demo" = .ok st ∧ trFull st = .ok t ∧
      accept (graphWith ss) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ ¬ Retains src st { t with invNames := [] } ∧
      LocalGuards.Recorded src.layout (stepWith ss) w st ∧ k ≤ 768 ∧
      ∀ fuel, k ≤ fuel → ∃ u, CompareGuards.atFuel (stepWith ss) st ss ⟨180,184⟩ fuel = .ok u := by
  cases ss with
  | nil => contradiction
  | cons b bs =>
    obtain ⟨src,st,t,ok,run,full,accepts,typed,kept,missing⟩ := positive v form
    obtain ⟨bound,st',_,other,_,_,_,_,_,recorded,fuel,_⟩ :=
      ActionScope.complete (h := stepWith (b::bs)) (file := fileWith (b::bs))
        (outer := ⟨112,233⟩) hit ok rfl (.tail _ (.head _)) rfl rfl
        (GuardSequence.other_headers (b::bs))
    cases run.symm.trans other
    exact ⟨_,_,_,ok,supported ok form,run,full,accepts,typed,kept,missing,recorded,bound,fuel⟩

def one := ActionLocals.binding "x" 114 (.mk (.bool true) ⟨118,122⟩)

def localOne := ActionLocals.binding "t" 119 (.mk (.int 1) ⟨123,124⟩)
def copyT := ActionLocals.binding "u" 125
  (.mk (.binary .add
    (.mk (.block (.mk []
      (ActionScope.receiverField ⟨130,134⟩ (ident "n" 135) ⟨130,136⟩) ⟨129,137⟩)) ⟨129,137⟩)
    (.mk (.int 1) ⟨138,139⟩)) ⟨129,139⟩)
def localReceiver := ActionLocals.binding "x" 114
  (.mk (.field (.mk (.block (.mk [localOne,copyT] (.mk .selfValue ⟨140,144⟩) ⟨118,145⟩)) ⟨118,145⟩)
    (ident "n" 146)) ⟨118,147⟩)
def residual := localReceiver
theorem residual_valid : ∃ src, Valid (graphWith [residual]) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

def sumKey (k : String) := ActionLocals.binding "u" 125
  (.mk (.binary .add
    (.mk (.block (.mk []
      (ActionScope.receiverField ⟨130,134⟩ (ident k 135) ⟨130,136⟩) ⟨129,137⟩)) ⟨129,137⟩)
    (.mk (.int 1) ⟨138,139⟩)) ⟨129,139⟩)
open LocalTail
def project (label : String) := ActionLocals.binding "x" 114
  (ActionScope.localField ⟨140,144⟩ ⟨118,145⟩ ⟨118,145⟩ [localOne,sumKey label] (ident label 146) ⟨118,147⟩)
def first (nm : String) (init : Option String) :=
  ActionLocals.binding nm 132
    (match init with
     | some k => .mk (.binary .add (ref k 133) (.mk (.int 1) ⟨135,136⟩)) ⟨133,136⟩
     | none => .mk (.int 1) ⟨134,135⟩)
def second (nm : String) (a : Option String) :=
  Annotated.stmt ⟨ident "u" 136,⟨136,137⟩,⟨136,137⟩,
    .mk (.binary .add (ref nm 141)
      (.mk (.block (.mk []
        (ActionScope.receiverField ⟨143,147⟩ (ident "n" 148) ⟨143,149⟩) ⟨142,150⟩)) ⟨142,150⟩)) ⟨141,150⟩,⟨136,150⟩⟩
    (a.map fun s => ty s (if s = "Bool" then 137 else 138))
def third (nm : String) := ActionLocals.binding "u" 150 (.mk (.binary .sub (.mk (.int 2) ⟨151,152⟩) (ref nm 153)) ⟨151,154⟩)
def proj (nm key : String) (ann inside : Option String)
    (init : Option String := none) (fromName := nm) (lastName := "u") :=
  Annotated.stmt ⟨ident "y" 124,⟨124,125⟩,⟨124,125⟩,
    ActionScope.localField ⟨154,158⟩ ⟨130,159⟩ ⟨130,159⟩
      [first nm init,second fromName inside,third lastName]
      (ident key 160) ⟨130,161⟩,⟨124,161⟩⟩ (ann.map fun s => ty s 126)
def checkX (x : String) : SStmt := .require (ref x 164) ⟨161,166⟩
def later (x : String) : SStmt := .require (ActionLocals.test x 172 false) ⟨167,179⟩
def note (a : Bool) := if a then some "Int" else none
def mixed (shadow a : Bool) (label := "n") :=
  [one,proj (if shadow then "x" else "t") label (note a) (note a),checkX "x",later "y"]

-- The one-group action costs 25. Its suffix crosses the reader limit at depth 17.
namespace Bounds

def testDepth (n : Nat) := [residual,FuelCases.checkAt 148 n]

theorem coverage {ss src} (v : Valid (graphWith (residual::ss)) "demo" src)
    (after : Sequence (DualTail.push DualTail.empty "x" .num) ss) :
    src.layout.fields = [("n",.int)] ∧ Statements (residual::ss) := by
  have body : src.next.decl.body = .mk (residual::ss) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ :=
    congrArg (fun x => x.1.body) (selectedWith v)
  obtain ⟨label,_,_,seq⟩ := Sequence.fields_of_valid v (active_init v)
    (ρ := DualTail.empty) (suffix := ss) (ann := none) (b := localOne) (bs := [copyT])
    (base := ⟨140,144⟩) (body := ⟨118,145⟩) (group := ⟨118,145⟩) (field := ident "n" 146)
    (proj := ⟨118,147⟩) (pos := ⟨114,147⟩) (ident "x" 114) ⟨114,115⟩ ⟨114,115⟩
    body (.head _) (by decide) .inferred
    (.bind (ident "t" 119) ⟨119,120⟩ ⟨119,120⟩ ⟨119,124⟩ (by decide) .inferred (.leaf (.int 1 ⟨123,124⟩))
      (.bind (ident "u" 125) ⟨125,126⟩ ⟨125,126⟩ ⟨125,139⟩ (by decide) .inferred
        (.pair (op := .add) ⟨129,139⟩ (.inl rfl)
          (.group ⟨129,137⟩ ⟨129,137⟩ (.field ⟨130,134⟩ (ident "n" 135) ⟨130,136⟩))
          (.leaf (.int 1 ⟨138,139⟩))) .done)) after
  exact ⟨label,.inr (.inl seq)⟩

def single : Writes :=
  ⟨[(⟨180,184⟩,.state),(⟨118,147⟩,.number),(⟨118,145⟩,.state),(⟨140,144⟩,.state),(⟨129,139⟩,.number),
    (⟨138,139⟩,.number),(⟨129,137⟩,.number),(⟨130,136⟩,.number),(⟨130,134⟩,.state),(⟨123,124⟩,.number)],[]⟩

theorem original :
    ∃ src st t, Valid (graphWith [residual]) "demo" src ∧ Supported src ∧
      src.layout.fields = [("n",.int)] ∧
      Front.run (graphWith [residual]) "demo" = .ok st ∧ trFull st = .ok t ∧
      accept (graphWith [residual]) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ ¬ Retains src st {t with invNames := []} ∧
      LocalGuards.Recorded src.layout (stepWith [residual]) single st ∧
      ∀ fuel, 25 ≤ fuel → ∃ u, CompareGuards.atFuel (stepWith [residual]) st
        [residual] ⟨180,184⟩ fuel = .ok u := by
  obtain ⟨src,v⟩ := residual_valid
  have form := (coverage v .done).2
  obtain ⟨src',st,t,ok,sup,front,full,yes,typed,kept,bad,marks,_,fuel⟩ :=
    result (ss := [residual]) (k := 25) (w := single) ⟨src,v⟩ form (by simp) rfl
  exact ⟨_,_,_,ok,sup,(coverage ok .done).1,front,full,yes,typed,kept,bad,marks,fuel⟩

def full := testDepth 10
theorem at_limit :
    ∃ src st t, Valid (graphWith full) "demo" src ∧ Supported src ∧
      Front.run (graphWith full) "demo" = .ok st ∧ trFull st = .ok t ∧
      accept (graphWith full) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ ¬ Retains src st {t with invNames := []} := by
  have v : ∃ src, Valid (graphWith full) "demo" src := by
    simp only [← bounded_iff,← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src,ok⟩ := v
  have body : src.next.decl.body = .mk full (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ :=
    congrArg (fun x => x.1.body) (selectedWith ok)
  have after : Sequence (DualTail.push DualTail.empty "x" .num) [FuelCases.checkAt 148 10] := by
    refine .guard ⟨148,171⟩ ?_ .done
    repeat' refine .neg _ ?_ (by decide)
    exact .flag (.bool _ _)
  have sup := supported ok (coverage ok after).2
  obtain ⟨st,t,run,tr,acc,typed,kept⟩ := fragment_translate ok sup
  exact ⟨_,_,_,ok,sup,run,tr,acc,typed,kept,dropped_invariant src st t⟩

theorem boundary :
    (bounded (graphWith [residual]) "demo").map Source.size = some ⟨63,14⟩ ∧
    (bounded (graphWith (testDepth 9)) "demo").map Source.size = some ⟨74,15⟩ ∧
    (bounded (graphWith full) "demo").map Source.size = some ⟨75,16⟩ ∧
    (read (graphWith (testDepth 11)) "demo").map Source.size = some ⟨76,17⟩ ∧
    wellFormed (graphWith (testDepth 11)) ∧ (bounded (graphWith (testDepth 11)) "demo").isNone := by
  decide +kernel

theorem cost :
    (ActionScope.analyze ⟨180,184⟩ DualTail.empty (testDepth 9)).map Prod.snd = some 34 ∧
    (ActionScope.analyze ⟨180,184⟩ DualTail.empty full).map Prod.snd = some 37 ∧
    (ActionScope.analyze ⟨180,184⟩ DualTail.empty (testDepth 11)).map Prod.snd = some 40 :=
  ⟨rfl,rfl,rfl⟩

end Bounds

-- Each of the two groups around self.n must leave a distinct type mark.
namespace Layered

def layers : Nat → SExpr
  | 0 => ActionScope.receiverField ⟨140,144⟩ (ident "n" 145) ⟨140,146⟩
  | k+1 => .mk (.block (.mk [] (layers k) ⟨139-k,147+k⟩)) ⟨139-k,147+k⟩
def more (k : Nat) := ActionLocals.binding "u" 125
  (.mk (.binary .add (layers k) (.mk (.int 1) ⟨152,153⟩)) ⟨140-k,153⟩)
def term (k : Nat) := ActionLocals.binding "x" 114 (ActionScope.localField
  ⟨154,158⟩ ⟨118,159⟩ ⟨118,159⟩ [localOne,more k] (ident "n" 160) ⟨118,161⟩)
def twice := term 2
theorem two_valid : ∃ src, Valid (graphWith [twice]) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

theorem distance :
    (bounded (graphWith [twice]) "demo").map Source.size = some ⟨65,16⟩ ∧
    (read (graphWith [term 3]) "demo").map Source.size = some ⟨67,18⟩ ∧
    wellFormed (graphWith [term 3]) ∧ (bounded (graphWith [term 3]) "demo").isNone := by
  decide +kernel

theorem coverage {ss src} (v : Valid (graphWith (twice::ss)) "demo" src)
    (after : Sequence (DualTail.push DualTail.empty "x" .num) ss) :
    src.layout.fields = [("n",.int)] ∧ Statements (twice::ss) := by
  have body : src.next.decl.body = .mk (twice::ss) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ :=
    congrArg (fun x => x.1.body) (selectedWith v)
  obtain ⟨label,_,_,seq⟩ := Sequence.fields_of_valid v (active_init v)
    (ρ := DualTail.empty) (suffix := ss) (ann := none) (b := localOne) (bs := [more 2])
    (base := ⟨154,158⟩) (body := ⟨118,159⟩) (group := ⟨118,159⟩) (field := ident "n" 160)
    (proj := ⟨118,161⟩) (pos := ⟨114,161⟩) (ident "x" 114) ⟨114,115⟩ ⟨114,115⟩
    body (.head _) (by decide) .inferred
    (.bind (ident "t" 119) ⟨119,120⟩ ⟨119,120⟩ ⟨119,124⟩ (by decide) .inferred (.leaf (.int 1 ⟨123,124⟩))
      (.bind (ident "u" 125) ⟨125,126⟩ ⟨125,126⟩ ⟨125,153⟩ (by decide) .inferred
        (.pair (op := .add) ⟨138,153⟩ (.inl rfl)
          (.group ⟨138,148⟩ ⟨138,148⟩
            (.group ⟨139,147⟩ ⟨139,147⟩ (.field ⟨140,144⟩ (ident "n" 145) ⟨140,146⟩)))
          (.leaf (.int 1 ⟨152,153⟩))) .done)) after
  exact ⟨label,.inr (.inl seq)⟩

def single : Writes :=
  ⟨[(⟨180,184⟩,.state),(⟨118,161⟩,.number),(⟨118,159⟩,.state),(⟨154,158⟩,.state),(⟨138,153⟩,.number),
    (⟨152,153⟩,.number),(⟨138,148⟩,.number),(⟨139,147⟩,.number),(⟨140,146⟩,.number),
    (⟨140,144⟩,.state),(⟨123,124⟩,.number)],[]⟩

theorem original :
    ∃ src st t, Valid (graphWith [twice]) "demo" src ∧ Supported src ∧
      src.layout.fields = [("n",.int)] ∧
      Front.run (graphWith [twice]) "demo" = .ok st ∧ trFull st = .ok t ∧
      accept (graphWith [twice]) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ ¬ Retains src st {t with invNames := []} ∧
      LocalGuards.Recorded src.layout (stepWith [twice]) single st ∧
      ∀ fuel, 28 ≤ fuel → ∃ u, CompareGuards.atFuel (stepWith [twice]) st
        [twice] ⟨180,184⟩ fuel = .ok u := by
  obtain ⟨src,v⟩ := two_valid
  have form := (coverage v .done).2
  obtain ⟨src',st,t,ok,sup,front,full,yes,typed,kept,bad,marks,_,fuel⟩ :=
    result (ss := [twice]) (k := 28) (w := single) ⟨src,v⟩ form (by simp) rfl
  exact ⟨_,_,_,ok,sup,(coverage ok .done).1,front,full,yes,typed,kept,bad,marks,fuel⟩

theorem lost_group :
    let hit := ActionScope.analyze ⟨180,184⟩ DualTail.empty [twice]
    hit ≠ some ({single with types := single.types.eraseIdx 6},28) ∧
    hit ≠ some ({single with types := single.types.eraseIdx 7},28) ∧
    hit ≠ some (single,25) := by
  have h : ActionScope.analyze ⟨180,184⟩ DualTail.empty [twice] = some (single,28) := rfl
  dsimp only
  rw [h]
  simp [single,List.eraseIdx]

end Layered

-- Additional sums change the height and cost without adding local reads.
namespace Nested

def tower : Nat → SExpr
  | 0 => .mk (.block (.mk [] (ActionScope.receiverField ⟨140,144⟩ (ident "n" 145) ⟨140,146⟩) ⟨139,147⟩)) ⟨139,147⟩
  | n+1 =>
    let sp : Span := ⟨139,149+2*n⟩
    .mk (.binary .add (tower n) (.mk (.int 1) ⟨148+2*n,149+2*n⟩)) sp
def tallCopy (n : Nat) := ActionLocals.binding "u" 125 (tower n)
def high (n : Nat) := [ActionLocals.binding "x" 114 (ActionScope.localField
    ⟨164,168⟩ ⟨118,169⟩ ⟨118,169⟩ [localOne,tallCopy n] (ident "n" 170) ⟨118,171⟩)]

theorem tall_grammar (n : Nat) :
    FieldTree (DualTail.push DualTail.empty "t" .num) (tower n) ∧ FieldTree.height (tower n) = n+3 := by
  induction n with
  | zero => exact ⟨.group ⟨139,147⟩ ⟨139,147⟩ (.field ⟨140,144⟩ (ident "n" 145) ⟨140,146⟩),rfl⟩
  | succ n ih =>
    constructor
    · exact .pair (op := .add) _ (.inl rfl) ih.1 (.leaf (.int _ _))
    · rw [tower,FieldTree.height,ih.2]; simp [FieldTree.height]

theorem tall_form {n src} (v : Valid (graphWith (high n)) "demo" src) :
    n+3 ≤ 14 ∧ Statements (high n) := by
  have body : src.next.decl.body = .mk (high n) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ :=
    congrArg (fun x => x.1.body) (selectedWith v)
  obtain ⟨_,size,_,seq⟩ := Sequence.fields_of_valid v (active_init v)
    (ρ := DualTail.empty) (suffix := []) (ann := none) (b := localOne) (bs := [tallCopy n])
    (base := ⟨164,168⟩) (body := ⟨118,169⟩) (group := ⟨118,169⟩) (field := ident "n" 170)
    (proj := ⟨118,171⟩) (pos := ⟨114,171⟩) (ident "x" 114) ⟨114,115⟩ ⟨114,115⟩
    body (.head _) (by decide) .inferred
    (.bind (ident "t" 119) ⟨119,120⟩ ⟨119,120⟩ ⟨119,124⟩ (by decide) .inferred (.leaf (.int 1 ⟨123,124⟩))
      (.bind (ident "u" 125) ⟨125,126⟩ ⟨125,126⟩ ⟨125,(tower n).sp.hi⟩ (by decide) .inferred
        (tall_grammar n).1 .done)) .done
  refine ⟨?_,.inr (.inl seq)⟩
  change max 1 (max (FieldTree.height (tower n)) 0) ≤ 14 at size
  rw [(tall_grammar n).2] at size
  omega

theorem tower_keys (n : Nat) : FieldTree.keys (tower n) = ["n"] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower,FieldTree.keys,ih]; rfl
theorem tall_scan (n : Nat) (room : n+3 ≤ 16) :
    ActionScope.receiverNumbers (ident "n" 170) ⟨164,168⟩ DualTail.empty [localOne,tallCopy n] =
      some (FieldLocals.writes ⟨164,168⟩ [localOne,tallCopy n],3*(n+2)) := by
  have line : FieldLocals DualTail.empty [localOne,tallCopy n] :=
    .bind (ident "t" 119) ⟨119,120⟩ ⟨119,120⟩ ⟨119,124⟩ (by decide) .inferred (.leaf (.int 1 ⟨123,124⟩))
      (.bind (ident "u" 125) ⟨125,126⟩ ⟨125,126⟩ ⟨125,(tower n).sp.hi⟩ (by decide) .inferred
        (tall_grammar n).1 .done)
  have h : FieldLocals.tallest [localOne,tallCopy n] = n+3 := by
    change max 1 (max (FieldTree.height (tower n)) 0) = n+3
    rw [(tall_grammar n).2]
    omega
  rw [line.scanned (ident "n" 170) _ (by omega) (by
    change ∀ k ∈ ([] ++ (FieldTree.keys (tower n) ++ [])), k = "n"
    simp [tower_keys]),h]
  rfl
def highMarks : Writes :=
  ⟨[(⟨180,184⟩,.state),(⟨118,171⟩,.number),(⟨118,169⟩,.state),(⟨164,168⟩,.state),
    (⟨139,153⟩,.number),(⟨152,153⟩,.number),(⟨150,151⟩,.number),(⟨148,149⟩,.number),
    (⟨139,147⟩,.number),(⟨140,146⟩,.number),(⟨140,144⟩,.state),
    (⟨123,124⟩,.number)],[]⟩

theorem tall_boundary :
    (bounded (graphWith (high 2)) "demo").map Source.size = some ⟨65,15⟩ ∧
    (bounded (graphWith (high 3)) "demo").map Source.size = some ⟨67,16⟩ ∧
    (read (graphWith (high 4)) "demo").map Source.size = some ⟨69,17⟩ ∧
    wellFormed (graphWith (high 4)) ∧ (bounded (graphWith (high 4)) "demo").isNone := by
  decide +kernel

theorem tall_kept :
    ∃ src st t, Valid (graphWith (high 3)) "demo" src ∧ Supported src ∧
      Front.run (graphWith (high 3)) "demo" = .ok st ∧ trFull st = .ok t ∧
      accept (graphWith (high 3)) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ ¬ Retains src st { t with invNames := [] } ∧
      LocalGuards.Recorded src.layout (stepWith (high 3)) highMarks st ∧ 31 ≤ 768 ∧
      ∀ fuel, 31 ≤ fuel → ∃ u, CompareGuards.atFuel (stepWith (high 3)) st
        (high 3) ⟨180,184⟩ fuel = .ok u := by
  obtain ⟨src,good,_⟩ := Option.map_eq_some_iff.mp tall_boundary.2.1
  have v := bounded_iff.mp good
  exact result (ss := high 3) (w := highMarks) (k := 31) ⟨src,v⟩
    (tall_form v).2 (by simp [high]) rfl

theorem moved_read :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (high 3) ≠
      some ({highMarks with names := [(⟨139,153⟩,"t")]},31) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (high 3) ≠
      some ({highMarks with types := highMarks.types.take 6 ++ [(⟨139,151⟩,.number)] ++ highMarks.types.drop 6},31) := by
  have exactScan : ActionScope.analyze ⟨180,184⟩ DualTail.empty (high 3) =
      some (highMarks,31) := rfl
  rw [exactScan]
  simp [highMarks]

end Nested

-- Check fresh and shadowed bindings with both inferred and explicit Int annotations.
theorem mixed_form (shadow a : Bool) {src} (v : Valid (graphWith (mixed shadow a)) "demo" src) :
    src.layout.fields = [("n",.int)] ∧ Statements (mixed shadow a) := by
  let nm := if shadow then "x" else "t"
  have body : src.next.decl.body = .mk (mixed shadow a) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ :=
    congrArg (fun z => z.1.body) (selectedWith v)
  have after : Sequence (DualTail.push (DualTail.push DualTail.empty "x" .flag) "y" .num)
      [checkX "x",later "y"] :=
    .guard ⟨161,166⟩ (.flag (.flagRef (ident "x" 164) ⟨164,165⟩ ⟨164,165⟩ (by decide)))
      (.guard ⟨167,179⟩ (.compare (op := .lt) ⟨172,177⟩ (.inl rfl)
        (.atom (.numRef (ident "y" 172) ⟨172,173⟩ ⟨172,173⟩ (by decide) (by decide)))
        (.atom (.int _ _))) .done)
  have annotation (p : Nat) : Annotated.ArithmeticCoverage.Annotation .num ((note a).map fun s => ty s p) := by
    cases a
    · exact .inferred
    · exact .explicit ⟨p,p+3⟩ ⟨p,p+3⟩ ⟨p,p+3⟩
  have line : FieldLocals (DualTail.push DualTail.empty "x" .flag)
      [first nm none,second nm (note a),third "u"] := by
    refine .bind (ident nm 132) ⟨132,133⟩ ⟨132,133⟩ ⟨132,135⟩
      (by unfold nm; cases shadow <;> decide) .inferred (.leaf (.int 1 ⟨134,135⟩)) ?_
    refine .bind (ident "u" 136) ⟨136,137⟩ ⟨136,137⟩ ⟨136,150⟩ (by decide)
      (by cases a; exact .inferred; exact .explicit ⟨138,141⟩ ⟨138,141⟩ ⟨138,141⟩)
      (.pair (op := .add) ⟨141,150⟩ (.inl rfl)
        (.leaf (.path (ident nm 141) (ident nm 141).span (ident nm 141).span ?_ ?_))
        (.group ⟨142,150⟩ ⟨142,150⟩ (.field ⟨143,147⟩ (ident "n" 148) ⟨143,149⟩)))
      (.bind (ident "u" 150) ⟨150,151⟩ ⟨150,151⟩ ⟨150,154⟩ (by decide) .inferred
        (.pair (op := .sub) ⟨151,154⟩ (.inr rfl) (.leaf (.int 2 ⟨151,152⟩))
          (.leaf (.path (ident "u" 153) ⟨153,154⟩ ⟨153,154⟩ ?_ ?_))) .done)
    all_goals unfold nm; cases shadow <;> decide
  obtain ⟨label,_,_,seq⟩ := Sequence.fields_of_valid v (active_init v)
    (ρ := DualTail.push DualTail.empty "x" .flag) (suffix := [checkX "x",later "y"])
    (ann := (note a).map fun s => ty s 126) (b := first nm none) (bs := [second nm (note a),third "u"])
    (base := ⟨154,158⟩) (body := ⟨130,159⟩) (group := ⟨130,159⟩) (field := ident "n" 160)
    (proj := ⟨130,161⟩) (pos := ⟨124,161⟩) (ident "y" 124) ⟨124,125⟩ ⟨124,125⟩
    body (.tail _ (.head _)) (by decide) (annotation 126) line after
  exact ⟨label,.inr (.inl (.bind ⟨ident "x" 114,⟨114,115⟩,⟨114,115⟩,.mk (.bool true) ⟨118,122⟩,⟨114,122⟩⟩
    (by decide) .inferred (.flag (.bool _ _)) seq))⟩
def marks (shadow : Bool) : Writes :=
  ⟨[(⟨180,184⟩,.state),(⟨172,177⟩,.flag),(⟨176,177⟩,.number),(⟨172,173⟩,.number),
    (⟨164,165⟩,.flag),(⟨130,161⟩,.number),(⟨130,159⟩,.state),(⟨154,158⟩,.state),
    (⟨151,154⟩,.number),(⟨151,152⟩,.number),(⟨153,154⟩,.number),(⟨141,150⟩,.number),
    (⟨142,150⟩,.number),(⟨143,149⟩,.number),(⟨143,147⟩,.state),(⟨141,142⟩,.number),
    (⟨134,135⟩,.number),(⟨118,122⟩,.flag)],
    [(⟨172,173⟩,"y"),(⟨164,165⟩,"x"),(⟨153,154⟩,"u"),(⟨141,142⟩,if shadow then "x" else "t")]⟩
theorem schedule (shadow a : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (mixed shadow a) = some (marks shadow,29) ∧
    ActionScope.beforeEnclosedFields ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (mixed shadow a) = none := by
  cases shadow <;> cases a <;> exact ⟨rfl,rfl⟩

theorem mixed_kept (shadow a : Bool) :
    let ss := mixed shadow a
    ∃ src st t, Valid (graphWith ss) "demo" src ∧ Supported src ∧
      src.layout.fields = [("n",.int)] ∧ Front.run (graphWith ss) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graphWith ss) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ ¬ Retains src st { t with invNames := [] } ∧
      LocalGuards.Recorded src.layout (stepWith ss) (marks shadow) st ∧
      ∀ fuel, 29 ≤ fuel → ∃ u, CompareGuards.atFuel (stepWith ss) st ss ⟨180,184⟩ fuel = .ok u := by
  have good : ∃ src, Valid (graphWith (mixed shadow a)) "demo" src := by
    simp only [← bounded_iff,← Option.isSome_iff_exists]
    cases shadow <;> cases a <;> decide +kernel
  obtain ⟨src,st,t,v,sup,front,full,ok,typed,kept,bad,mem,_,fuel⟩ :=
    result good (mixed_form shadow a good.choose_spec).2 (by simp [mixed]) (schedule shadow a).1
  exact ⟨_,_,_,v,sup,(mixed_form shadow a v).1,front,full,ok,typed,kept,bad,mem,fuel⟩

theorem mutations (shadow a : Bool) :
    let scan := ActionScope.analyze ⟨180,184⟩ DualTail.empty (mixed shadow a)
    let w := marks shadow
    scan ≠ some (marks (!shadow),29) ∧
    scan ≠ some ({w with names := w.names.eraseIdx 3},29) ∧
    scan ≠ some ({w with names := w.names.take 2 ++ (w.names.drop 2).reverse},29) ∧
    scan ≠ some ({w with names := w.names.reverse},29) ∧
    scan ≠ some ({w with types := w.types.eraseIdx 8},29) ∧
    scan ≠ some ({w with types := w.types.eraseIdx 6},29) ∧
    scan ≠ some ({w with types := w.types.take 8 ++
      [(⟨141,150⟩,.number),(⟨142,150⟩,.number),(⟨143,149⟩,.number),
       (⟨143,147⟩,.state),(⟨141,142⟩,.number),(⟨151,154⟩,.number),
       (⟨151,152⟩,.number),(⟨153,154⟩,.number)] ++ w.types.drop 16},29) ∧
    scan ≠ some ({w with types := w.types.take 9 ++ [(⟨153,154⟩,.number),(⟨151,152⟩,.number)] ++ w.types.drop 11},29) ∧
    scan ≠ some ({w with types := w.types.take 12 ++
      [(⟨141,142⟩,.number),(⟨142,150⟩,.number),
       (⟨143,149⟩,.number),(⟨143,147⟩,.state)] ++ w.types.drop 16},29) ∧
    scan ≠ some (w,28) := by
  dsimp only
  rw [(schedule shadow a).1]
  cases shadow <;> simp [marks,List.eraseIdx]

-- The initializer sees the outer binding before the new one takes effect.
def seed := ActionLocals.binding "x" 114 (.mk (.int 3) ⟨118,119⟩)
def fromOuter := proj "x" "n" none none (some "x")
def withOuter := [seed,fromOuter,later "x"]
def uses : Writes :=
  ⟨[(⟨180,184⟩,.state),(⟨172,177⟩,.flag),(⟨176,177⟩,.number),(⟨172,173⟩,.number),
    (⟨130,161⟩,.number),(⟨130,159⟩,.state),(⟨154,158⟩,.state),
    (⟨151,154⟩,.number),(⟨151,152⟩,.number),(⟨153,154⟩,.number),(⟨141,150⟩,.number),
    (⟨142,150⟩,.number),(⟨143,149⟩,.number),(⟨143,147⟩,.state),(⟨141,142⟩,.number),
    (⟨133,136⟩,.number),(⟨135,136⟩,.number),(⟨133,134⟩,.number),(⟨118,119⟩,.number)],
    [(⟨172,173⟩,"x"),(⟨153,154⟩,"u"),(⟨141,142⟩,"x"),(⟨133,134⟩,"x")]⟩
theorem incoming :
    ∃ src st t, Valid (graphWith withOuter) "demo" src ∧ Supported src ∧
      Front.run (graphWith withOuter) "demo" = .ok st ∧ trFull st = .ok t ∧
      accept (graphWith withOuter) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ ¬ Retains src st { t with invNames := [] } ∧
      LocalGuards.Recorded src.layout (stepWith withOuter) uses st ∧
      ∀ fuel, 29 ≤ fuel → ∃ u, CompareGuards.atFuel (stepWith withOuter) st withOuter ⟨180,184⟩ fuel = .ok u := by
  have good : ∃ src, Valid (graphWith withOuter) "demo" src := by
    simp only [← bounded_iff,← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨s,v⟩ := good
  have body : s.next.decl.body = .mk withOuter (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ :=
    congrArg (fun z => z.1.body) (selectedWith v)
  have line : FieldLocals (DualTail.push DualTail.empty "x" .num)
      [first "x" (some "x"),second "x" none,third "u"] := by
    refine .bind (ident "x" 132) ⟨132,133⟩ ⟨132,133⟩ ⟨132,136⟩ (by decide) .inferred
      (.pair (op := .add) ⟨133,136⟩ (.inl rfl)
        (.leaf (.path (ident "x" 133) ⟨133,134⟩ ⟨133,134⟩ (by decide) (by decide)))
        (.leaf (.int 1 ⟨135,136⟩))) ?_
    exact .bind (ident "u" 136) ⟨136,137⟩ ⟨136,137⟩ ⟨136,150⟩ (by decide) .inferred
      (.pair (op := .add) ⟨141,150⟩ (.inl rfl)
        (.leaf (.path (ident "x" 141) ⟨141,142⟩ ⟨141,142⟩ (by decide) (by decide)))
        (.group ⟨142,150⟩ ⟨142,150⟩ (.field ⟨143,147⟩ (ident "n" 148) ⟨143,149⟩)))
      (.bind (ident "u" 150) ⟨150,151⟩ ⟨150,151⟩ ⟨150,154⟩ (by decide) .inferred
        (.pair (op := .sub) ⟨151,154⟩ (.inr rfl) (.leaf (.int 2 ⟨151,152⟩))
          (.leaf (.path (ident "u" 153) ⟨153,154⟩ ⟨153,154⟩ (by decide) (by decide)))) .done)
  obtain ⟨_,_,_,seq⟩ := Sequence.fields_of_valid v (active_init v)
    (ρ := DualTail.push DualTail.empty "x" .num) (suffix := [later "x"])
    (ann := none) (b := first "x" (some "x")) (bs := [second "x" none,third "u"])
    (base := ⟨154,158⟩) (body := ⟨130,159⟩) (group := ⟨130,159⟩) (field := ident "n" 160)
    (proj := ⟨130,161⟩) (pos := ⟨124,161⟩) (ident "y" 124) ⟨124,125⟩ ⟨124,125⟩
    body (.tail _ (.head _)) (by decide) .inferred line
    (.guard ⟨167,179⟩ (.compare (op := .lt) ⟨172,177⟩ (.inl rfl)
      (.atom (.numRef (ident "x" 172) ⟨172,173⟩ ⟨172,173⟩ (by decide) (by decide)))
      (.atom (.int _ _))) .done)
  have form : Statements withOuter :=
    .inr (.inl (.bind ⟨ident "x" 114,⟨114,115⟩,⟨114,115⟩,.mk (.int 3) ⟨118,119⟩,⟨114,119⟩⟩
      (by decide) .inferred (.number (.atom (.int _ _))) seq))
  obtain ⟨src,st,t,h,sup,front,full,ok,typed,kept,bad,mem,_,fuel⟩ :=
    result (ss := withOuter) (w := uses) (k := 29) ⟨s,v⟩ form (by simp [withOuter]) rfl
  exact ⟨_,_,_,h,sup,front,full,ok,typed,kept,bad,mem,fuel⟩
theorem without_outer :
    wellFormed (graphWith [fromOuter]) ∧ (read (graphWith [fromOuter]) "demo").isNone ∧
    (ActionScope.analyze ⟨180,184⟩ DualTail.empty [fromOuter]).isNone := by
  exact ⟨by decide +kernel,by decide +kernel,rfl⟩

-- A shallow context probe on {None} reverses the subtraction traversal.
namespace ContextOrder

def startNone := Sequential.Binding.stmt ⟨ident "None" 119,⟨119,123⟩,⟨119,123⟩,.mk (.int 1) ⟨124,125⟩,⟨119,125⟩⟩
def leftSum : SExpr := .mk (.binary .add (.mk (.int 1) ⟨130,131⟩) (ref "None" 132)) ⟨130,136⟩
def localArg : SExpr := .mk (.block (.mk [] (ref "None" 138) ⟨137,143⟩)) ⟨137,143⟩
def rhsField : SExpr := .mk (.block (.mk [] (ActionScope.receiverField
  ⟨145,149⟩ (ident "n" 150) ⟨145,151⟩) ⟨144,152⟩)) ⟨144,152⟩
def rightSub : SExpr := .mk (.binary .sub localArg rhsField) ⟨137,152⟩
def combined : SExpr := .mk (.binary .add leftSum rightSub) ⟨130,152⟩
def treeBind := ActionLocals.binding "u" 126 combined
def branch := [ActionLocals.binding "x" 114 (ActionScope.localField
    ⟨153,157⟩ ⟨118,158⟩ ⟨118,158⟩ [startNone,treeBind] (ident "n" 159) ⟨118,160⟩)]

theorem structure_exact :
    FieldTree (DualTail.push DualTail.empty "None" .num) combined ∧
    FieldTree.height combined = 5 ∧ (FieldTree.info combined).height = 5 := by
  refine ⟨.pair (op := .add) _ (.inl rfl)
    (.pair (op := .add) _ (.inl rfl) (.leaf (.int _ _))
      (.leaf (.path (ident "None" 132) ⟨132,136⟩ ⟨132,136⟩ (by decide) (by decide))))
    (.pair (op := .sub) _ (.inr rfl)
      (.group _ _ (.leaf (.path (ident "None" 138) ⟨138,142⟩ ⟨138,142⟩ (by decide) (by decide))))
      (.group _ _ (.field _ _ _))),rfl,rfl⟩

theorem short_probe : needsContext 1 localArg = false ∧ needsContext 2 localArg = true ∧
    needsContext 16 localArg = true ∧ needsContext 16 rhsField = false ∧
    (Series.combine 1 .sub ⟨137,152⟩ localArg rhsField (FieldTree.info localArg)
      (FieldTree.info rhsField)).marks.types ≠ (FieldTree.info rightSub).marks.types := by
  refine ⟨rfl,rfl,rfl,rfl,fun h => ?_⟩
  have diff := congrArg (List.map (fun p => p.1.lo)) h
  contradiction

def written : Writes :=
  ⟨[(⟨180,184⟩,.state),(⟨118,160⟩,.number),(⟨118,158⟩,.state),(⟨153,157⟩,.state),
    (⟨130,152⟩,.number),(⟨137,152⟩,.number),(⟨137,143⟩,.number),(⟨138,142⟩,.number),
    (⟨144,152⟩,.number),(⟨145,151⟩,.number),(⟨145,149⟩,.state),(⟨132,136⟩,.number),
    (⟨130,131⟩,.number),(⟨124,125⟩,.number)],[(⟨138,142⟩,"None"),(⟨132,136⟩,"None")]⟩
theorem branch_ok :
    ∃ src st t, Valid (graphWith branch) "demo" src ∧ Supported src ∧
      Front.run (graphWith branch) "demo" = .ok st ∧ trFull st = .ok t ∧
      accept (graphWith branch) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ ¬ Retains src st { t with invNames := [] } ∧
      LocalGuards.Recorded src.layout (stepWith branch) written st ∧ 28 ≤ 768 ∧
      ∀ fuel, 28 ≤ fuel → ∃ u, CompareGuards.atFuel (stepWith branch) st
        branch ⟨180,184⟩ fuel = .ok u := by
  have good : ∃ src, Valid (graphWith branch) "demo" src := by
    simp only [← bounded_iff,← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src,v⟩ := good
  have body : src.next.decl.body = .mk branch (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ :=
    congrArg (fun x => x.1.body) (selectedWith v)
  obtain ⟨_,_,_,seq⟩ := Sequence.fields_of_valid v (active_init v)
    (ρ := DualTail.empty) (suffix := []) (ann := none) (b := startNone) (bs := [treeBind])
    (base := ⟨153,157⟩) (body := ⟨118,158⟩) (group := ⟨118,158⟩) (field := ident "n" 159)
    (proj := ⟨118,160⟩) (pos := ⟨114,160⟩) (ident "x" 114) ⟨114,115⟩ ⟨114,115⟩
    body (.head _) (by decide) .inferred
    (.bind (ident "None" 119) ⟨119,123⟩ ⟨119,123⟩ ⟨119,125⟩ (by decide) .inferred (.leaf (.int 1 ⟨124,125⟩))
      (.bind (ident "u" 126) ⟨126,127⟩ ⟨126,127⟩ ⟨126,152⟩ (by decide) .inferred
        structure_exact.1 .done)) .done
  exact result (ss := branch) (w := written) (k := 28) ⟨src,v⟩
    (.inr (.inl seq)) (by simp [branch]) rfl

theorem bad_writes :
    let hit := ActionScope.analyze ⟨180,184⟩ DualTail.empty branch
    hit ≠ some ({written with names := written.names.reverse},28) ∧
    hit ≠ some ({written with types := written.types.eraseIdx 8},28) ∧
    hit ≠ some ({written with types := written.types.take 6 ++
      [(⟨144,152⟩,.number),(⟨145,151⟩,.number),(⟨145,149⟩,.state),
       (⟨137,143⟩,.number),(⟨138,142⟩,.number)] ++ written.types.drop 11},28) ∧
    hit ≠ some ({written with types := written.types.take 11 ++
      [(⟨130,131⟩,.number),(⟨132,136⟩,.number)] ++ written.types.drop 13},28) := by
  have h : ActionScope.analyze ⟨180,184⟩ DualTail.empty branch = some (written,28) := rfl
  dsimp only
  rw [h]
  simp [written,List.eraseIdx]

end ContextOrder

-- Distinguish a wrong inner key, a wrong outer key and a consistent schema rename.
theorem schedule_typo (shadow a : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (mixed shadow a "z") = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (mixed shadow a "n") =
      some (marks shadow,29) := by cases shadow <;> cases a <;> exact ⟨rfl,rfl⟩
def innerWrong := ActionLocals.binding "x" 114
  (ActionScope.localField ⟨140,144⟩ ⟨118,145⟩ ⟨118,145⟩ [localOne,sumKey "z"] (ident "n" 146) ⟨118,147⟩)
theorem bad_inner :
    FieldLocals DualTail.empty [localOne,sumKey "z"] ∧
    wellFormed (graphWith [innerWrong]) ∧ (read (graphWith [innerWrong]) "demo").isNone ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty [innerWrong] = none := by
  refine ⟨?_,by decide +kernel,by decide +kernel,rfl⟩
  exact .bind (ident "t" 119) ⟨119,120⟩ ⟨119,120⟩ ⟨119,124⟩ (by decide) .inferred (.leaf (.int 1 ⟨123,124⟩))
      (.bind (ident "u" 125) ⟨125,126⟩ ⟨125,126⟩ ⟨125,139⟩ (by decide) .inferred
        (.pair (op := .add) ⟨129,139⟩ (.inl rfl) (.group ⟨129,137⟩ ⟨129,137⟩ (.field ⟨130,134⟩ (ident "z" 135) ⟨130,136⟩))
          (.leaf (.int 1 ⟨138,139⟩))) .done)

-- The same scanner result can accompany different independent reader results.
namespace Rename

def recd (key : String) : IntRecord := {Capture.init with field := ident key 76}
def renameFile (key access : String) : SourceFile :=
  let f := fileWith [project access]
  let items := f.ast.items.map fun
    | .struct s => _root_.Surface.Item.struct {s with fields := s.fields.map fun d => {d with name := ident key 28}}
    | .impl i => .impl {i with items := i.items.map fun fn =>
        if fn.name.text == "start" then {fn with body := .mk [] (recd key).term ⟨70,84⟩} else fn}
    | i => i
  {f with ast := ⟨items⟩}
def renamed (key access : String) :=
  {graphWith [project access] with files := [renameFile key access]}

theorem changed_key :
    ∃ src st t, Valid (renamed "z" "z") "demo" src ∧ Supported src ∧
      src.layout.fields = [("z",.int)] ∧ Front.run (renamed "z" "z") "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (renamed "z" "z") "demo" = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ ¬ Retains src st {t with invNames := []} := by
  have existsSrc : ∃ src, Valid (renamed "z" "z") "demo" src := by
    simp only [← bounded_iff,← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src,v⟩ := existsSrc
  have hf : (renamed "z" "z").files = [renameFile "z" "z"] := rfl
  obtain ⟨mo,sp,model,spec,_⟩ := request_paths v hf
  have t := Inventory.targets v hf model spec
  let start : Header := (some (ident "S" 42),
    {(FuelCases.item false 0).2 with body := .mk [] (recd "z").term ⟨70,84⟩})
  have pred : ∀ h ∈ [start,stepWith [project "z"],FuelCases.item false 2,FuelCases.item false 3],
      h.2.kind = .fn → Predicate h.2.body := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    refine ⟨fun bad => by contradiction,fun bad => by contradiction,fun _ => .inl ?_,
      fun _ => .inl ?_,fun _ bad => bad.elim⟩
    · exact ⟨.mk (.bool true) ⟨265,269⟩,⟨263,271⟩,_,rfl,.lit _ _⟩
    · exact ⟨.mk (.block (.mk [] (FuelCases.negations 302 1) ⟨300,309⟩)) ⟨300,309⟩,
        ⟨298,312⟩,_,rfl,.group _ _ (.neg _ (.lit _ _))⟩
  have init : ∀ h ∈ [start,stepWith [project "z"],FuelCases.item false 2,FuelCases.item false 3],
      parameterTypes 0 h.2 = [] → Initialization h.2.body := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨fun _ => .inl ⟨recd "z",⟨70,84⟩,rfl⟩,fun bad => by contradiction,
      fun bad => by contradiction,fun bad => by contradiction,fun _ bad => bad.elim⟩
  obtain ⟨o,mi,_⟩ := t.init.header
  obtain ⟨c,mc,_⟩ := t.allow.header
  obtain ⟨a,ma,_⟩ := t.safe.header
  have arity := t.init.arity 0
  rw [ite_eq_left (beq_iff_eq.mpr rfl)] at arity
  have sel : ∀ h ∈ [start,stepWith [project "z"],FuelCases.item false 2,FuelCases.item false 3],
      h.2.kind = .action → parameterTypes 0 h.2 = [.def_ 0] →
      h.2.body = .mk [project "z"] (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨fun _ bad => by contradiction,fun _ _ => rfl,fun bad => by contradiction,
      fun bad => by contradiction,fun _ bad => bad.elim⟩
  obtain ⟨n,mn,_⟩ := t.next.header
  have args := t.next.arity 0
  rw [ite_eq_right (mt beq_iff_eq.mp t.kinds.distinct)] at args
  have body := sel (n,src.next.decl) mn t.kinds.next args
  have startForm := init (o,src.init.decl) mi arity
  obtain ⟨label,_,_,seq⟩ := Sequence.fields_of_valid v startForm
    (ρ := DualTail.empty) (suffix := []) (ann := none) (b := localOne) (bs := [sumKey "z"])
    (base := ⟨140,144⟩) (body := ⟨118,145⟩) (group := ⟨118,145⟩) (field := ident "z" 146)
    (proj := ⟨118,147⟩) (pos := ⟨114,147⟩) (ident "x" 114) ⟨114,115⟩ ⟨114,115⟩
    body (.head _) (by decide) .inferred
    (.bind (ident "t" 119) ⟨119,120⟩ ⟨119,120⟩ ⟨119,124⟩ (by decide) .inferred (.leaf (.int 1 ⟨123,124⟩))
      (.bind (ident "u" 125) ⟨125,126⟩ ⟨125,126⟩ ⟨125,139⟩ (by decide) .inferred
        (.pair (op := .add) ⟨129,139⟩ (.inl rfl)
          (.group ⟨129,137⟩ ⟨129,137⟩ (.field ⟨130,134⟩ (ident "z" 135) ⟨130,136⟩))
          (.leaf (.int 1 ⟨138,139⟩))) .done)) .done
  have sup : Supported src :=
    ⟨init (o,src.init.decl) mi arity,⟨_,_,_,body,.inr (.inl seq)⟩,
      pred (c,src.constraint.decl) mc t.kinds.allow,pred (a,src.invariant.decl) ma t.kinds.safe⟩
  obtain ⟨st,t,front,full,ok,typed,kept⟩ := fragment_translate v sup
  exact ⟨_,_,_,v,sup,label,front,full,ok,typed,kept,dropped_invariant src st t⟩

theorem wrong_key :
    wellFormed (renamed "z" "n") ∧ (read (renamed "z" "n") "demo").isNone ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty [project "z"] =
      ActionScope.analyze ⟨180,184⟩ DualTail.empty [project "n"] :=
  ⟨by decide +kernel,by decide +kernel,rfl⟩

end Rename

-- Keep reader rejection independent of the scanner. All 16 graphs are well formed.
def badCases := [
  [one,proj "t" "n" none none (some "u"),checkX "x",later "y"],
  [one,proj "t" "n" none none (some "t"),checkX "x",later "y"],
  [one,proj "t" "n" none none none "u",checkX "x",later "y"],
  [one,proj "t" "n" none none none "t" "y",checkX "x",later "y"],
  [one,proj "t" "n" none (some "Int") none "x",checkX "x",later "y"],
  [one,proj "t" "n" none none,checkX "x",later "t"],
  [one,proj "x" "n" none none,checkX "x",later "x"],
  [one,proj "t" "n" none none,checkX "x",later "u"],
  [one,proj "x" "n" none none,checkX "y",later "y"],
  [one,proj "t" "n" (some "Bool") none,checkX "x",later "y"],
  [one,proj "x" "n" none (some "Bool"),checkX "x",later "y"]]
def casesInOrder := badCases ++ [[project "z"],
  mixed false false "z", mixed true false "z", mixed false true "z", mixed true true "z"]

def annotationName : Option _root_.Surface.TypeExpr → String
  | some (.mk (.path ⟨[x],_⟩ []) _) => x.text
  | _ => "-"

def readName : SExpr → String
  | .mk (.binary _ l r) _ => readName l ++ readName r
  | .mk (.block (.mk [] e _)) _ => readName e
  | .mk (.path ⟨[x],_⟩) _ => x.text
  | _ => "-"
def localTag : SStmt → List String
  | .let_ (.mk (.path ⟨[x],_⟩) _) a rhs _ => [x.text,annotationName a,readName rhs]
  | _ => []
def coord : SStmt → List String
  | .let_ _ ann (.mk (.field (.mk (.block (.mk ss _ _)) _) f) _) _ =>
      annotationName ann :: f.text :: ss.flatMap localTag
  | .require (.mk (.binary .lt (.mk (.path ⟨[x],_⟩) _) _) _) _ => ["lt",x.text]
  | .require (.mk (.path ⟨[x],_⟩) _) _ => ["use",x.text]
  | _ => []
def coordinates (ss : List SStmt) := ss.map coord
example : casesInOrder.length = 16 ∧ casesInOrder.Nodup := by
  constructor
  · rfl
  · apply List.Pairwise.of_map (S := (· ≠ ·)) coordinates (fun _ _ ne eq => ne (congrArg coordinates eq))
    change (casesInOrder.map coordinates).Nodup
    decide +kernel

def invalid (ss : List SStmt) : Prop :=
  wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone

-- Check reads before binding and a Boolean read in numeric position.
namespace EarlyReads

theorem rejects : ∀ ss ∈ (badCases.take 5), invalid ss := by
  simp [badCases,invalid]
  repeat' first | apply And.intro | decide +kernel

theorem independent (ss : List SStmt) (mem : ss ∈ (badCases.take 5)) :
    ¬ ∃ src, Valid (graphWith ss) "demo" src := by
  rintro ⟨src,ok⟩
  have bad := (rejects _ mem).2
  rw [ok.1] at bad
  contradiction

theorem lexical : ∀ ss ∈ (badCases.take 5), ActionScope.analyze ⟨180,184⟩ DualTail.empty ss = none := by
  simp only [badCases,List.take,List.forall_mem_cons,List.not_mem_nil]
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ h => h.elim⟩

end EarlyReads

-- Reject leaking locals, wrong sorts and bad annotations.
namespace ScopeExit

theorem rejects : ∀ ss ∈ (badCases.drop 5), invalid ss := by
  simp [badCases,invalid]
  repeat' first | apply And.intro | decide +kernel

theorem independent (ss : List SStmt) (mem : ss ∈ (badCases.drop 5)) :
    ¬ ∃ src, Valid (graphWith ss) "demo" src := by
  rintro ⟨src,ok⟩
  have bad := (rejects _ mem).2
  rw [ok.1] at bad
  contradiction

theorem lexical : ∀ ss ∈ (badCases.drop 5), ActionScope.analyze ⟨180,184⟩ DualTail.empty ss = none := by
  simp only [badCases,List.drop,List.forall_mem_cons,List.not_mem_nil]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ h => h.elim⟩

end ScopeExit

-- A matching inner and outer key can still disagree with the schema.
namespace WrongKey

theorem rejects : ∀ ss ∈ (casesInOrder.drop 11), invalid ss := by
  simp [casesInOrder,badCases,invalid]
  repeat' first | apply And.intro | decide +kernel

theorem independent (ss : List SStmt) (mem : ss ∈ (casesInOrder.drop 11)) :
    ¬ ∃ src, Valid (graphWith ss) "demo" src := by
  rintro ⟨src,ok⟩
  have bad := (rejects _ mem).2
  rw [ok.1] at bad
  contradiction

end WrongKey

end Pipeline.Surface.Tr.Fragment.Reuse.Enclosed

-- Nonempty literal choices, source refusals and the exact no-Sites contracts.
namespace Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice.Examples
open _root_.Surface Witness Witness.Compare
def fileWith (ss : List IntRecord) : SourceFile :=
  let f := FuelCases.file false
  let items : List _root_.Surface.Item := f.ast.items.map fun
    | .impl i => _root_.Surface.Item.impl {i with items := i.items.map fun m =>
        if m.name.text == "step" then
          {m with body := .mk [] (choice ss ⟨120,228⟩) ⟨112,233⟩}
        else m}
    | .spec _ => .spec ⟨ident "behavior" 320, [
        .set (ident "init" 331) (methodRef "start" 338 346) ⟨331,347⟩,
        .set (ident "next" 348) (methodRef "step" 353 363) ⟨348,363⟩], ⟨315,365⟩⟩
    | i => i
  {f with ast := ⟨items⟩}

def graphWith (ss : List IntRecord) := {FuelCases.graph false with files := [fileWith ss]}
def stepWith (ss : List IntRecord) := ((fileWith ss).ast.items.flatMap headers)[1]'(by change 1 < 4; decide)
theorem selectedWith {ss : List IntRecord} {src : Source} (v : Valid (graphWith ss) "demo" src) :
    src.next.resolved = ((stepWith ss).2,0,headerKey (stepWith ss)) := by
  obtain ⟨f,_,_,_,_,_,id,_,p⟩ := Inventory.prepare v
  have t := p.plan.targets
  obtain ⟨o,mem,path⟩ := t.next.header
  have arity := t.next.arity id
  rw [ite_eq_right (mt beq_iff_eq.mp t.kinds.distinct)] at arity
  have only : ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3],
      h.2.kind = .action → parameterTypes id h.2 = [.def_ id] → h = stepWith ss := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨fun _ bad => by contradiction,fun _ _ => True.intro,fun bad => by contradiction,
      fun bad => by contradiction,fun _ bad => bad.elim⟩
  have eq : fileWith ss = f := List.singleton_inj.mp p.file
  subst f
  have chosen := only (o,src.next.decl) mem t.kinds.next arity
  unfold Binding.resolved
  rw [← path,chosen]
  have key : "::".intercalate (headerPath (stepWith ss)) = headerKey (stepWith ss) := rfl
  rw [key]
  exact congrArg (fun d => (d,0,headerKey (stepWith ss))) (congrArg Prod.snd chosen)
theorem other {ss src} (v : Valid (graphWith ss) "demo" src) :
    Initialization src.init.decl.body ∧ Predicate src.constraint.decl.body ∧
      Predicate src.invariant.decl.body := by
  have hf : (graphWith ss).files = [fileWith ss] := rfl
  obtain ⟨mo,sp,model,spec,_⟩ := request_paths v hf
  have t := Inventory.targets v hf model spec
  have pred : ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3],
      h.2.kind = .fn → Predicate h.2.body := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    refine ⟨fun bad => by contradiction,fun bad => by contradiction,fun _ => .inl ?_,
      fun _ => .inl ?_,fun _ bad => bad.elim⟩
    · exact ⟨.mk (.bool true) ⟨265,269⟩,⟨263,271⟩,_,rfl,.lit _ _⟩
    · exact ⟨.mk (.block (.mk [] (FuelCases.negations 302 1) ⟨300,309⟩)) ⟨300,309⟩,
        ⟨298,312⟩,_,rfl,.group _ _ (.neg _ (.lit _ _))⟩
  have init : ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3],
      parameterTypes 0 h.2 = [] → Initialization h.2.body := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨fun _ => .inl ⟨Capture.init,⟨70,84⟩,rfl⟩,fun bad => by contradiction,
      fun bad => by contradiction,fun bad => by contradiction,fun _ bad => bad.elim⟩
  obtain ⟨o,mi,_⟩ := t.init.header
  obtain ⟨c,mc,_⟩ := t.allow.header
  obtain ⟨a,ma,_⟩ := t.safe.header
  have arity := t.init.arity 0
  rw [ite_eq_left (beq_iff_eq.mpr rfl)] at arity
  exact ⟨init (o,src.init.decl) mi arity,
    pred (c,src.constraint.decl) mc t.kinds.allow,pred (a,src.invariant.decl) ma t.kinds.safe⟩

def arm (p : Nat) (i : Int) (field : String := "n") : IntRecord :=
  ⟨ident "S" p,⟨p,p+1⟩,ident field (p+4),i,⟨p+7,p+8⟩,⟨p,p+10⟩⟩

def single := [arm 128 3]
def pair := [arm 128 3, arm 160 7]

def Tested (rs : List IntRecord) (a : TypedTLA.Action) :=
  ∃ src n st t, Valid (graphWith rs) "demo" src ∧
    Front.run (graphWith rs) "demo" = .ok st ∧ trFull st = .ok t ∧
    accept (graphWith rs) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
    Retains src st t ∧ ¬ Retains src st { t with invNames := [] } ∧
    t.model.M.next = a ∧ CompareGuards.Recorded src.layout (n,src.next.decl) (marks rs) st

theorem exercise {first rest}
    (hit : (bounded (graphWith (first::rest)) "demo").isSome) :
    Tested (first::rest) (action (first::rest)) := by
  obtain ⟨src,ok⟩ := Option.isSome_iff_exists.mp hit
  have v := bounded_iff.mp ok
  have body : src.next.decl.body = .mk [] (choice (first::rest) ⟨120,228⟩) ⟨112,233⟩ :=
    congrArg (fun x => x.1.body) (selectedWith v)
  obtain ⟨init,allow,inv⟩ := other v
  obtain ⟨n,st,t,front,full,accepted,typed,kept,_,eq,recorded⟩ :=
    LiteralChoice.complete_of_valid v init allow inv body
  exact ⟨src,n,st,t,v,front,full,accepted,typed,kept,dropped_invariant src st t,eq,recorded⟩

theorem singleton : Tested single (.any [.ret (.intLit 3)]) := by
  apply exercise (first := arm 128 3) (rest := [])
  decide +kernel

theorem ordered : Tested pair (.any [.ret (.intLit 3),.ret (.intLit 7)]) := by
  apply exercise (first := arm 128 3) (rest := [arm 160 7])
  decide +kernel

theorem order_control :
    action pair ≠ .any [.ret (.intLit 7),.ret (.intLit 3)] := by
  decide +kernel

theorem absent : (bounded (graphWith []) "demo").isNone := by decide +kernel
theorem wrong_label :
    (bounded (graphWith [arm 128 3,arm 160 7 "z"]) "demo").isNone := by decide +kernel

-- Swapping whole arms preserves the fields but inverts the byte ranges.
theorem reversed_sites : ¬ Sites ⟨120,228⟩ [arm 160 7,arm 128 3] := by
  intro h
  have impossible := (List.pairwise_cons.mp h.order).1 (arm 128 3) (.head _)
  change 170 ≤ 128 at impossible
  exact (by decide : ¬ 170 ≤ 128) impossible

theorem reversed_source :
    (bounded (graphWith [arm 160 7,arm 128 3]) "demo").isNone := by decide +kernel

-- An invalid label has perfectly good locations. It must still fail wrong_label.
theorem wrong_label_well_placed :
    Sites ⟨120,228⟩ [arm 128 3,arm 160 7 "z"] := by
  constructor <;> simp [arm,Syntax.Inside,List.pairwise_cons]

end Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice.Examples

namespace Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice
open _root_.Surface

theorem contract {g : Graph} {m : String} {src : Source} {sp outer : Span}
    {first : IntRecord} {rest : List IntRecord}
    (valid : Valid g m src) (initial : Initialization src.init.decl.body)
    (constraint : Predicate src.constraint.decl.body) (invariant : Predicate src.invariant.decl.body)
    (nextBody : src.next.decl.body = .mk [] (choice (first::rest) sp) outer) :
    ∃ n final target, Front.run g m = .ok final ∧ trFull final = .ok target ∧
      accept g m = .ok target ∧ target.model.M.Typed target.model.S ∧
      Retains src final target ∧ target.model.S = .int ∧
      target.model.M.next = action (first::rest) ∧
      CompareGuards.Recorded src.layout (n,src.next.decl) (marks (first::rest)) final :=
  complete_of_valid valid initial constraint invariant nextBody

theorem locations_contract {g : Graph} {m : String} {src : Source} {outer sp : Span}
    {rs : List IntRecord} (v : Valid g m src)
    (shape : src.next.decl.body = .mk [] (choice rs sp) outer) : Sites sp rs :=
  sites_of_valid v shape

theorem weakened : True := True.intro
open Lean in
run_cmd do
  let env ← getEnv
  let some (.thmInfo value) := env.find? ``LiteralChoice.complete_of_valid | throwError "missing theorem"
  let some (.thmInfo wanted) := env.find? ``contract | throwError "missing contract"
  let some (.thmInfo bad) := env.find? ``weakened | throwError "missing control"
  let some (.thmInfo old) := env.find? ``LiteralChoice.complete | throwError "missing parent"
  let some (.thmInfo loc) := env.find? ``LiteralChoice.sites_of_valid | throwError "missing derivation"
  let some (.thmInfo spec) := env.find? ``locations_contract | throwError "missing location contract"
  unless loc.type == spec.type do throwError "location premises"
  if old.type == wanted.type then throwError "still requires Sites"
  unless value.type == wanted.type do throwError "wrong type"
  if bad.type == wanted.type then throwError "accepted weakening"

end Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice

-- Scoped arithmetic and enum comparisons in the same selected model.
namespace Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice.PredicateExamples
open _root_.Surface Witness Witness.Compare
def seed : Sequential.Binding :=
  ⟨ident "x" 300,⟨300,301⟩,⟨300,301⟩,.mk (.int 1) ⟨302,303⟩,⟨299,303⟩⟩

def enumTest : _root_.Surface.Block :=
  .mk [] (.mk (.binary .eq (ref "A" 265) (ref "B" 268)) ⟨265,269⟩) ⟨263,271⟩

def sumAt (x : String) : SExpr :=
  .mk (.binary .add (ref x 304) (.mk (.int 1) ⟨306,307⟩)) ⟨304,307⟩

def localTest (x : String) : _root_.Surface.Block :=
  .mk [seed.stmt] (.mk (.binary .lt
    (.mk (.block (.mk [] (sumAt x) ⟨304,308⟩)) ⟨304,308⟩)
    (.mk (.int 2) ⟨309,310⟩)) ⟨304,310⟩) ⟨298,312⟩

theorem enumBody : Comparison.Body enumTest :=
  .inr ⟨[],.mk (.binary .eq (ref "A" 265) (ref "B" 268)) ⟨265,269⟩,⟨263,271⟩,rfl,
    .eq ⟨265,269⟩ (.path (Witness.path "A" 265) ⟨265,266⟩)
      (.path (Witness.path "B" 268) ⟨268,269⟩)⟩

theorem localBody : Comparison.Body (localTest "x") :=
  .inr ⟨[seed.stmt],.mk (.binary .lt
    (.mk (.block (.mk [] (sumAt "x") ⟨304,308⟩)) ⟨304,308⟩)
    (.mk (.int 2) ⟨309,310⟩)) ⟨304,310⟩,⟨298,312⟩,rfl,
    .bind seed (.lit 1 ⟨302,303⟩)
      (.lt ⟨304,310⟩ (.group ⟨304,308⟩ ⟨304,308⟩
        (.add ⟨304,307⟩ (.ref (ident "x" 304) ⟨304,305⟩ ⟨304,305⟩ (.head _))
          (.lit 1 ⟨306,307⟩))) (.lit 2 ⟨309,310⟩))⟩

theorem strict_gain : ¬ Predicate (localTest "x") := by
  rintro (⟨_,_,_,h,_⟩ | ⟨_,_,h⟩) <;> cases h

def fileUsing (ss : List IntRecord) (x : String) : SourceFile :=
  let f := FuelCases.file false
  let items : List _root_.Surface.Item := f.ast.items.map fun
    | .impl i => _root_.Surface.Item.impl {i with items := i.items.map fun m =>
        if m.name.text == "step" then
          {m with body := .mk [] (choice ss ⟨120,228⟩) ⟨112,233⟩}
        else if m.name.text == "allowed" then {m with body := enumTest}
        else if m.name.text == "safe" then {m with body := localTest x}
        else m}
    | .spec _ => .spec ⟨ident "behavior" 320, [
        .set (ident "init" 331) (methodRef "start" 338 346) ⟨331,347⟩,
        .set (ident "next" 348) (methodRef "step" 353 363) ⟨348,363⟩], ⟨315,365⟩⟩
    | i => i
  {f with ast := ⟨items⟩}

def fileWith (ss : List IntRecord) := fileUsing ss "x"
def graphWith (ss : List IntRecord) := {FuelCases.graph false with files := [fileWith ss]}
def stepWith (ss : List IntRecord) := ((fileWith ss).ast.items.flatMap headers)[1]'(by change 1 < 4; decide)
def allowWith (ss : List IntRecord) := ((fileWith ss).ast.items.flatMap headers)[2]'(by change 2 < 4; decide)
def safeWith (ss : List IntRecord) := ((fileWith ss).ast.items.flatMap headers)[3]'(by change 3 < 4; decide)
theorem selectedWith {ss : List IntRecord} {src : Source} (v : Valid (graphWith ss) "demo" src) :
    src.next.resolved = ((stepWith ss).2,0,headerKey (stepWith ss)) := by
  obtain ⟨f,_,_,_,_,_,id,_,p⟩ := Inventory.prepare v
  have t := p.plan.targets
  obtain ⟨o,mem,path⟩ := t.next.header
  have arity := t.next.arity id
  rw [ite_eq_right (mt beq_iff_eq.mp t.kinds.distinct)] at arity
  have only : ∀ h ∈ [FuelCases.item false 0,stepWith ss,allowWith ss,safeWith ss],
      h.2.kind = .action → parameterTypes id h.2 = [.def_ id] → h = stepWith ss := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨fun _ bad => by contradiction,fun _ _ => True.intro,fun bad => by contradiction,
      fun bad => by contradiction,fun _ bad => bad.elim⟩
  have eq : fileWith ss = f := List.singleton_inj.mp p.file
  subst f
  have chosen := only (o,src.next.decl) mem t.kinds.next arity
  unfold Binding.resolved
  rw [← path,chosen]
  have key : "::".intercalate (headerPath (stepWith ss)) = headerKey (stepWith ss) := rfl
  rw [key]
  exact congrArg (fun d => (d,0,headerKey (stepWith ss))) (congrArg Prod.snd chosen)
theorem other {ss src} (v : Valid (graphWith ss) "demo" src) :
    Initialization src.init.decl.body ∧ Comparison.Body src.constraint.decl.body ∧
      Comparison.Body src.invariant.decl.body := by
  have hf : (graphWith ss).files = [fileWith ss] := rfl
  obtain ⟨mo,sp,model,spec,_⟩ := request_paths v hf
  have t := Inventory.targets v hf model spec
  have pred : ∀ h ∈ [FuelCases.item false 0,stepWith ss,allowWith ss,safeWith ss],
      h.2.kind = .fn → Comparison.Body h.2.body := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨fun bad => by contradiction,fun bad => by contradiction,
      fun _ => enumBody,fun _ => localBody,fun _ bad => bad.elim⟩
  have init : ∀ h ∈ [FuelCases.item false 0,stepWith ss,allowWith ss,safeWith ss],
      parameterTypes 0 h.2 = [] → Initialization h.2.body := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨fun _ => .inl ⟨Capture.init,⟨70,84⟩,rfl⟩,fun bad => by contradiction,
      fun bad => by contradiction,fun bad => by contradiction,fun _ bad => bad.elim⟩
  obtain ⟨o,mi,_⟩ := t.init.header
  obtain ⟨c,mc,_⟩ := t.allow.header
  obtain ⟨a,ma,_⟩ := t.safe.header
  have arity := t.init.arity 0
  rw [ite_eq_left (beq_iff_eq.mpr rfl)] at arity
  exact ⟨init (o,src.init.decl) mi arity,
    pred (c,src.constraint.decl) mc t.kinds.allow,pred (a,src.invariant.decl) ma t.kinds.safe⟩

open Examples (arm single pair)

def Tested (rs : List IntRecord) (a : TypedTLA.Action) :=
  ∃ src n st t, Valid (graphWith rs) "demo" src ∧
    Front.run (graphWith rs) "demo" = .ok st ∧ trFull st = .ok t ∧
    accept (graphWith rs) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
    Retains src st t ∧ ¬ Retains src st { t with invNames := [] } ∧
    t.model.M.next = a ∧ CompareGuards.Recorded src.layout (n,src.next.decl) (marks rs) st

theorem exercise {first rest}
    (hit : (bounded (graphWith (first::rest)) "demo").isSome) :
    Tested (first::rest) (action (first::rest)) := by
  obtain ⟨src,ok⟩ := Option.isSome_iff_exists.mp hit
  have v := bounded_iff.mp ok
  have body : src.next.decl.body = .mk [] (choice (first::rest) ⟨120,228⟩) ⟨112,233⟩ :=
    congrArg (fun x => x.1.body) (selectedWith v)
  obtain ⟨init,allow,inv⟩ := other v
  obtain ⟨n,st,t,front,full,accepted,typed,kept,_,eq,recorded⟩ :=
    LiteralChoice.complete_with_comparisons v init allow inv body
  exact ⟨src,n,st,t,v,front,full,accepted,typed,kept,dropped_invariant src st t,eq,recorded⟩

theorem singleton : Tested single (.any [.ret (.intLit 3)]) := by
  apply exercise (first := arm 128 3) (rest := [])
  decide +kernel

theorem ordered : Tested pair (.any [.ret (.intLit 3),.ret (.intLit 7)]) := by
  apply exercise (first := arm 128 3) (rest := [arm 160 7])
  decide +kernel

theorem absent : (bounded (graphWith []) "demo").isNone := by decide +kernel
theorem wrong_label :
    (bounded (graphWith [arm 128 3,arm 160 7 "z"]) "demo").isNone := by decide +kernel

theorem reversed_source :
    (bounded (graphWith [arm 160 7,arm 128 3]) "demo").isNone := by decide +kernel

def missingLocal := {FuelCases.graph false with files := [fileUsing pair "z"]}

theorem unbound :
    wellFormed missingLocal = true ∧ (bounded missingLocal "demo").isNone := by decide +kernel

end Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice.PredicateExamples

namespace Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice
open _root_.Surface

theorem comparison_contract {g : Graph} {m : String} {src : Source} {sp outer : Span}
    {first : IntRecord} {rest : List IntRecord}
    (valid : Valid g m src) (initial : Initialization src.init.decl.body)
    (constraint : Comparison.Body src.constraint.decl.body) (invariant : Comparison.Body src.invariant.decl.body)
    (nextBody : src.next.decl.body = .mk [] (choice (first::rest) sp) outer) :
    ∃ n final target, Front.run g m = .ok final ∧ trFull final = .ok target ∧
      accept g m = .ok target ∧ target.model.M.Typed target.model.S ∧
      Retains src final target ∧ target.model.S = .int ∧
      target.model.M.next = action (first::rest) ∧
      CompareGuards.Recorded src.layout (n,src.next.decl) (marks (first::rest)) final :=
  complete_with_comparisons valid initial constraint invariant nextBody

open Lean in
run_cmd do
  let env ← getEnv
  let some (.thmInfo value) := env.find? ``LiteralChoice.complete_with_comparisons | throwError "missing theorem"
  let some (.thmInfo wanted) := env.find? ``comparison_contract | throwError "missing contract"
  let some (.thmInfo bad) := env.find? ``weakened | throwError "missing control"
  let some (.thmInfo old) := env.find? ``LiteralChoice.complete_of_valid | throwError "missing parent"
  if old.type == wanted.type then throwError "old predicate restriction"
  unless value.type == wanted.type do throwError "wrong type"
  if bad.type == wanted.type then throwError "accepted weakening"

end Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice

-- Source typing across a prefix, including reads from a later choice arm.
namespace Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice.PrefixExamples
open _root_.Surface Witness Witness.Compare
def fileWith (ss : _root_.Surface.Block) : SourceFile :=
  let f := FuelCases.file false
  let items : List _root_.Surface.Item := f.ast.items.map fun
    | .impl i => _root_.Surface.Item.impl {i with items := i.items.map fun m =>
        if m.name.text == "step" then
          {m with body := ss}
        else m}
    | .spec _ => .spec ⟨ident "behavior" 320, [
        .set (ident "init" 331) (methodRef "start" 338 346) ⟨331,347⟩,
        .set (ident "next" 348) (methodRef "step" 353 363) ⟨348,363⟩], ⟨315,365⟩⟩
    | i => i
  {f with ast := ⟨items⟩}

def graphWith (ss : _root_.Surface.Block) := {FuelCases.graph false with files := [fileWith ss]}
def stepWith (ss : _root_.Surface.Block) := ((fileWith ss).ast.items.flatMap headers)[1]'(by change 1 < 4; decide)
theorem selectedWith {ss : _root_.Surface.Block} {src : Source} (v : Valid (graphWith ss) "demo" src) :
    src.next.resolved = ((stepWith ss).2,0,headerKey (stepWith ss)) := by
  obtain ⟨f,_,_,_,_,_,id,_,p⟩ := Inventory.prepare v
  have t := p.plan.targets
  obtain ⟨o,mem,path⟩ := t.next.header
  have arity := t.next.arity id
  rw [ite_eq_right (mt beq_iff_eq.mp t.kinds.distinct)] at arity
  have only : ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3],
      h.2.kind = .action → parameterTypes id h.2 = [.def_ id] → h = stepWith ss := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨fun _ bad => by contradiction,fun _ _ => True.intro,fun bad => by contradiction,
      fun bad => by contradiction,fun _ bad => bad.elim⟩
  have eq : fileWith ss = f := List.singleton_inj.mp p.file
  subst f
  have chosen := only (o,src.next.decl) mem t.kinds.next arity
  unfold Binding.resolved
  rw [← path,chosen]
  have key : "::".intercalate (headerPath (stepWith ss)) = headerKey (stepWith ss) := rfl
  rw [key]
  exact congrArg (fun d => (d,0,headerKey (stepWith ss))) (congrArg Prod.snd chosen)

open Examples (arm)

def route (ss : List SStmt) (es : List SExpr) : _root_.Surface.Block :=
  .mk ss (.mk (.any [] (.arms es)) ⟨170,228⟩) ⟨112,233⟩

def localCheck (ann key : String) : List SStmt :=
  [.let_ (.mk (.path (Witness.path "x" 123)) ⟨123,124⟩) (some (Witness.ty ann 126))
    (.mk (.int 1) ⟨133,134⟩) ⟨120,135⟩,
   .require (.mk (.binary .lt (Witness.ref key 145) (.mk (.int 2) ⟨149,150⟩))
    ⟨145,150⟩) ⟨139,152⟩]

def mixed (key : String) : List SExpr :=
  [Witness.ret 180 191 (Witness.ref key 187), .mk .selfValue ⟨205,209⟩]

def Derived (ss : List SStmt) (es : List SExpr) :=
  ∃ src n σ cost, Valid (graphWith (route ss es)) "demo" src ∧
    headerPath (n,src.next.decl) = src.next.path ∧
    Prefix src.layout n.isSome (Sequential.locals (n,src.next.decl) []) ss σ cost ∧
    ss.length ≤ cost ∧ cost ≤ 256 ∧
    ∀ e ∈ es, ∃ a, expr src.layout n.isSome 15 σ true (some .state) e = some a ∧ a.ty = .state

theorem derive {ss es} (ok : (bounded (graphWith (route ss es)) "demo").isSome) :
    Derived ss es := by
  obtain ⟨src,hit⟩ := Option.isSome_iff_exists.mp ok
  have v := bounded_iff.mp hit
  have shape : src.next.decl.body = route ss es := congrArg (fun x => x.1.body) (selectedWith v)
  obtain ⟨_,_,_,n,σ,cost,t,path,line,_,cap,arms⟩ := prefix_of_valid
    (ss := ss) (es := es) (bs := []) (sp := ⟨170,228⟩) (outer := ⟨112,233⟩) v shape
  exact ⟨src,n,σ,cost,v,path,line,line.length_le,by omega,arms⟩

theorem local_arm : Derived (localCheck "Int" "x") (mixed "x") := by
  apply derive
  decide +kernel

theorem single_guard : Derived (Witness.Compare.guards .literal) [(arm 180 3).term] := by
  apply derive
  decide +kernel

theorem strict_gain {e p} :
    route (localCheck "Int" "x") (mixed "x") ≠ .mk [] e p := by
  intro impossible
  cases impossible

def Rejected (ss : List SStmt) (es : List SExpr) : Bool :=
  let g := graphWith (route ss es)
  wellFormed g && (read g "demo").isNone

theorem wrong_annotation : Rejected (localCheck "Bool" "x") (mixed "x") := by decide +kernel
theorem unbound_guard : Rejected (localCheck "Int" "z") (mixed "x") := by decide +kernel
theorem unbound_arm : Rejected (localCheck "Int" "x") (mixed "z") := by decide +kernel
theorem wrong_field : Rejected (Witness.Compare.guards .literal) [(arm 180 3 "z").term] := by
  decide +kernel
theorem no_arms : Rejected (Witness.Compare.guards .literal) [] := by decide +kernel

-- Reuse the empty-prefix fixture to check the list endpoint against the
-- same ordered action and dropped invariant as the original theorem.
theorem ordered : Examples.Tested Examples.pair (.any [.ret (.intLit 3),.ret (.intLit 7)]) := by
  have hit : (bounded (Examples.graphWith Examples.pair) "demo").isSome := by decide +kernel
  obtain ⟨src,ok⟩ := Option.isSome_iff_exists.mp hit
  have v := bounded_iff.mp ok
  have shape : src.next.decl.body = .mk [] (choice Examples.pair ⟨120,228⟩) ⟨112,233⟩ :=
    congrArg (fun x => x.1.body) (Examples.selectedWith v)
  obtain ⟨init,allow,inv⟩ := Examples.other v
  obtain ⟨n,st,t,front,full,accepted,typed,kept,_,eq,recorded⟩ :=
    complete_from_lists (bs := []) (rs := Examples.pair) (sp := ⟨120,228⟩) (outer := ⟨112,233⟩)
      v init (Comparison.of_predicate allow) (Comparison.of_predicate inv) shape
  exact ⟨src,n,st,t,v,front,full,accepted,typed,kept,dropped_invariant src st t,eq,recorded⟩
end Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice.PrefixExamples

-- The first guard binds x only inside its own block. The second reads
-- the receiver, and the literal arms follow both guards in source order.
namespace Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice.GuardExamples
open _root_.Surface Witness LocalTail
open PrefixExamples (fileWith graphWith stepWith selectedWith route)
open Examples (arm)
open Witness.ReceiverConjunction (localBlock localTree blockMarks test testTree testMarks)

theorem other {ss src} (v : Valid (graphWith ss) "demo" src) :
    Initialization src.init.decl.body ∧ Predicate src.constraint.decl.body ∧
      Predicate src.invariant.decl.body := by
  have hf : (graphWith ss).files = [fileWith ss] := rfl
  obtain ⟨mo,sp,model,spec,_⟩ := request_paths v hf
  have t := Inventory.targets v hf model spec
  have pred : ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3],
      h.2.kind = .fn → Predicate h.2.body := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    refine ⟨fun bad => by contradiction,fun bad => by contradiction,fun _ => .inl ?_,
      fun _ => .inl ?_,fun _ bad => bad.elim⟩
    · exact ⟨.mk (.bool true) ⟨265,269⟩,⟨263,271⟩,_,rfl,.lit _ _⟩
    · exact ⟨.mk (.block (.mk [] (FuelCases.negations 302 1) ⟨300,309⟩)) ⟨300,309⟩,
        ⟨298,312⟩,_,rfl,.group _ _ (.neg _ (.lit _ _))⟩
  have init : ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3],
      parameterTypes 0 h.2 = [] → Initialization h.2.body := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨fun _ => .inl ⟨Capture.init,⟨70,84⟩,rfl⟩,fun bad => by contradiction,
      fun bad => by contradiction,fun bad => by contradiction,fun _ bad => bad.elim⟩
  obtain ⟨o,mi,_⟩ := t.init.header
  obtain ⟨c,mc,_⟩ := t.allow.header
  obtain ⟨a,ma,_⟩ := t.safe.header
  have arity := t.init.arity 0
  rw [ite_eq_left (beq_iff_eq.mpr rfl)] at arity
  exact ⟨init (o,src.init.decl) mi arity,
    pred (c,src.constraint.decl) mc t.kinds.allow,pred (a,src.invariant.decl) ma t.kinds.safe⟩

def Outcome (ss : List SStmt) (rs : List IntRecord) (w : Writes) : Prop :=
  let g := graphWith (route ss (rs.map IntRecord.term))
  ∃ src n st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
    trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
    Retains src st t ∧ ¬ Retains src st {t with invNames := []} ∧
    LocalGuards.Recorded src.layout (n,src.next.decl) w st ∧
    Emits (NamedLt.bound (n,src.next.decl) st) rs ss 1000 t.model.M.next

theorem exercise {ss rs w k} (plan : Guards rs ss w k)
    (ok : (bounded (graphWith (route ss (rs.map IntRecord.term))) "demo").isSome) :
    Outcome ss rs w := by
  obtain ⟨src,hit⟩ := Option.isSome_iff_exists.mp ok
  have v := bounded_iff.mp hit
  have decl : src.next.decl = (stepWith (route ss (rs.map IntRecord.term))).2 :=
    congrArg (fun a => a.1) (selectedWith v)
  have shape : src.next.decl.body = route ss (rs.map IntRecord.term) :=
    congrArg (fun x => x.1.body) (selectedWith v)
  have has : src.next.decl.selfParam.isSome = true := by
    rw [decl]
    rfl
  obtain ⟨init,allow,inv⟩ := other v
  obtain ⟨_,n,st,t,front,full,accepted,typed,kept,_,recorded,order⟩ :=
    complete_guarded (bs := []) (rs := rs) (ss := ss) (sp := ⟨170,228⟩) (outer := ⟨112,233⟩)
      v init (Comparison.of_predicate allow) (Comparison.of_predicate inv) has shape plan
  exact ⟨src,n,st,t,v,front,full,accepted,typed,kept,dropped_invariant src st t,recorded,order⟩

def oneGuard : List SStmt := [.require (.mk (.bool true) ⟨128,132⟩) ⟨120,133⟩]

theorem singleton : Outcome oneGuard [arm 180 3]
    ⟨[(⟨180,190⟩,.state),(⟨187,188⟩,.number),(⟨128,132⟩,.flag)],[]⟩ := by
  apply exercise (k := 10)
  · exact .guard (.grouped (.lit true ⟨128,132⟩) (by decide)) .done
  · decide +kernel

def two (c : SExpr) : List SStmt :=
  [.require (localBlock 120) ⟨115,140⟩,.require c ⟨141,165⟩]

def pair := [arm 180 3,arm 204 7]

def schedule : Writes :=
  (blockMarks 120).thenWrite ((testMarks 148 true).thenWrite ⟨marks pair,[]⟩)

theorem scoped_guards : Outcome (two (test 148 true "n")) pair schedule := by
  apply exercise (k := 12)
  · exact .guard (localTree 120) (.guard (testTree 148 true "n") .done)
  · decide +kernel

theorem dropped_guard (cx : Cx) :
    ¬ Emits cx pair oneGuard 1000 (action pair) := by
  intro bad
  unfold oneGuard action at bad
  cases bad

theorem wrong_order :
    schedule.types ≠ (testMarks 148 true).types ++ marks pair ++ (blockMarks 120).types := by
  intro eq
  have first := congrArg (fun ps : TypeWrites => ps.head?.map (fun w => w.1.lo)) eq
  change some 204 = some 148 at first
  exact (by decide : (some 204 : Option Nat) ≠ some 148) first

def rejected (ss : List SStmt) (rs : List IntRecord) : Bool :=
  PrefixExamples.Rejected ss (rs.map IntRecord.term)

theorem leakage : rejected (two (Witness.ref "x" 148)) pair := by decide +kernel
theorem wrong_field : rejected (two (test 148 true "z")) pair := by decide +kernel
theorem wrong_sort : rejected (two (.mk (.int 1) ⟨148,149⟩)) pair := by decide +kernel
theorem wrong_arm : rejected oneGuard [arm 180 3 "z"] := by decide +kernel
theorem empty_arms : rejected oneGuard [] := by decide +kernel

open Preservation

def Built (ss : List SStmt) (rs : List IntRecord) : Prop :=
  let g := graphWith (route ss (rs.map IntRecord.term))
  ∃ src last t, ∃ v : Valid g "demo" src, Front.run g "demo" = .ok last ∧
    accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src last t ∧
    (Builder.fromValid v).isSome = true

theorem exercise_builder {ss rs w k} (plan : Builder.Requirements rs ss w k)
    (ok : (bounded (graphWith (route ss (rs.map IntRecord.term))) "demo").isSome) :
    Built ss rs := by
  obtain ⟨src,hit⟩ := Option.isSome_iff_exists.mp ok
  have v := bounded_iff.mp hit
  have shape : src.next.decl.body = route ss (rs.map IntRecord.term) :=
    congrArg (fun x => x.1.body) (selectedWith v)
  have has : src.next.decl.selfParam.isSome = true := by
    rw [show src.next.decl = (stepWith (route ss (rs.map IntRecord.term))).2 from
      congrArg (fun x => x.1) (selectedWith v)]
    rfl
  obtain ⟨init,allow,inv⟩ := other v
  obtain ⟨yes,last,t,_,_,_,front,_,accepted,typed,kept,_⟩ :=
    Builder.guarded_composed (bs := []) (sp := ⟨170,228⟩) (outer := ⟨112,233⟩)
      v init (Comparison.of_predicate allow) (Comparison.of_predicate inv) has shape plan
  exact ⟨src,last,t,v,front,accepted,typed,kept,yes⟩

private theorem local_composed (i : Nat) :
    Builder.Composed (localBlock i) (blockMarks i) (blockMarks i) 2 := by
  let b : Sequential.Binding := ⟨ident "x" (i+1),⟨i+1,i+2⟩,⟨i+1,i+2⟩,
    .mk (.bool true) ⟨i+7,i+11⟩,⟨i+1,i+11⟩⟩
  exact .binding b (ident "x" (i+13)) ⟨i+13,i+14⟩ ⟨i+13,i+14⟩ ⟨i,i+19⟩ ⟨i,i+19⟩
    (ann := some (ty "Bool" (i+2))) rfl rfl (.grouped (.lit true ⟨i+7,i+11⟩) (by decide))

theorem scoped_positive : Built (two (test 148 true "n")) pair := by
  apply exercise_builder (w := schedule) (k := 12)
  · exact .guard (local_composed 120) (.guard (.grouped (.test _ (.inl rfl)
      (.plain (.lit _ _)) (.plain (.field .receiver ⟨153,157⟩ (ident "n" 158) ⟨153,159⟩)))
      (by decide)) .done)
  · decide +kernel

def conjunction : List SStmt :=
  [.require (.mk (.binary .and (.mk (.bool true) ⟨123,127⟩)
    (.mk (.bool false) ⟨130,135⟩)) ⟨123,135⟩) ⟨120,136⟩]

theorem conjunction_positive : Built conjunction pair := by
  refine exercise_builder (k := 10) (.guard (.conj ⟨123,135⟩
    (.grouped (.lit true ⟨123,127⟩) (by decide))
    (.grouped (.lit false ⟨130,135⟩) (by decide))) .done) ?_
  decide +kernel

theorem scoped_conjunction : Built [.require (.mk (.binary .and (localBlock 120)
    (localBlock 144)) ⟨120,163⟩) ⟨115,164⟩] pair := by
  refine exercise_builder (.guard (.conj _ (local_composed 120) (local_composed 144)) .done) ?_
  decide +kernel

def unused : List SStmt :=
  [.require (.mk (.block (.mk
    [NestedAnn.bind "x" "Bool" 121 131 (.mk (.bool true) ⟨127,131⟩)]
    (.mk (.bool false) ⟨133,138⟩) ⟨120,139⟩)) ⟨120,139⟩) ⟨115,140⟩]

private def localBinder (x : String) (p q : Nat) (arg : SExpr) : Sequential.Binding :=
  ⟨ident x p,⟨p,p+1⟩,⟨p,p+1⟩,arg,⟨p,q⟩⟩

theorem unused_positive : Built unused pair := by
  let b := localBinder "x" 121 131 (.mk (.bool true) ⟨127,131⟩)
  let u := Sorted.flagInfo ⟨[(⟨127,131⟩,.flag)],[]⟩ 1
  let v := Sorted.flagInfo ⟨[(⟨133,138⟩,.flag)],[]⟩ 1
  refine exercise_builder (.guard (.block ⟨120,139⟩ ⟨120,139⟩
    (.step b (ann := some (ty "Bool" 122)) (u := u) (v := v) (j := .flag) rfl
      (.flag true _) (by decide) (.done (.flag false _) (by decide))) rfl) .done) ?_
  decide +kernel

private def localRef (x : String) (p : Nat) : SExpr :=
  .mk (.path (path x p)) ⟨p,p+1⟩

theorem shadow_copy : Built [.require (.mk (.block (.mk
    [NestedAnn.bind "x" "Int" 121 128 (.mk (.int 3) ⟨127,128⟩),
     NestedAnn.bind "x" "Bool" 130 141 (.mk (.bool true) ⟨137,141⟩),
     NestedAnn.bind "y" "Bool" 143 150 (localRef "x" 149)]
    (localRef "y" 153) ⟨120,156⟩)) ⟨120,156⟩) ⟨115,157⟩] pair := by
  let a := localBinder "x" 121 128 (.mk (.int 3) ⟨127,128⟩)
  let b := localBinder "x" 130 141 (.mk (.bool true) ⟨137,141⟩)
  let c := localBinder "y" 143 150 (localRef "x" 149)
  let t := Series.atom ⟨[(⟨127,128⟩,.number)],[]⟩
  let u := Sorted.flagInfo ⟨[(⟨137,141⟩,.flag)],[]⟩ 1
  let v := Sorted.flagInfo (Series.flag ⟨ident "x" 149,⟨149,150⟩,⟨149,150⟩⟩) 1
  let w := Sorted.flagInfo (Series.flag ⟨ident "y" 153,⟨153,154⟩,⟨153,154⟩⟩) 1
  refine exercise_builder (.guard (.block ⟨120,156⟩ ⟨120,156⟩
    (.step a (ann := some (ty "Int" 122)) (u := t) (j := .num) rfl (.num 3 _) (by decide)
    (.step b (ann := some (ty "Bool" 131)) (u := u) (j := .flag) rfl (.flag true _) (by decide)
    (.step c (ann := some (ty "Bool" 144)) (u := v) (v := w) (j := .flag) rfl
      (.read _ _ _ (by decide)) (by decide)
      (.done (.read _ _ _ (by decide)) (by decide))))) rfl) .done) ?_
  decide +kernel

def numericBlock : SExpr :=
  .mk (.block (.mk [NestedAnn.bind "x" "Int" 121 128 (.mk (.int 3) ⟨127,128⟩)]
    (localRef "x" 133) ⟨120,139⟩)) ⟨120,139⟩
def scopedLt : List SStmt :=
  [.require (.mk (.binary .lt numericBlock (.mk (.int 4) ⟨142,143⟩)) ⟨120,143⟩) ⟨115,145⟩]

theorem numeric_positive : Built scopedLt pair := by
  let x := localBinder "x" 121 128 (.mk (.int 3) ⟨127,128⟩)
  let u := Series.atom ⟨[(⟨127,128⟩,.number)],[]⟩
  let v := Series.atom ⟨[(⟨133,134⟩,.number)],[(⟨133,134⟩,"x")]⟩
  refine exercise_builder (.guard (.compare ⟨120,143⟩ (.inl rfl)
    (.block ⟨120,139⟩ ⟨120,139⟩
      (.step x (ann := some (ty "Int" 122)) (u := u) (v := v) (j := .num) rfl
        (.num 3 _) (by decide) (.done (.read _ _ _ (by decide)) (by decide))) rfl)
    (.lit 4 ⟨142,143⟩)) .done) ?_
  decide +kernel

theorem numeric_mixed : Built [.require (.mk (.binary .lt (.mk (.block (.mk
    [NestedAnn.bind "x" "Int" 121 128 (.mk (.int 3) ⟨127,128⟩),
     NestedAnn.bind "b" "Bool" 130 141 (.mk (.bool true) ⟨137,141⟩)]
    (localRef "x" 153) ⟨120,156⟩)) ⟨120,156⟩) (.mk (.int 4) ⟨159,160⟩))
    ⟨120,160⟩) ⟨115,161⟩] pair := by
  let a := localBinder "x" 121 128 (.mk (.int 3) ⟨127,128⟩)
  let b := localBinder "b" 130 141 (.mk (.bool true) ⟨137,141⟩)
  let u := Series.atom ⟨[(⟨127,128⟩,.number)],[]⟩
  let v := Sorted.flagInfo ⟨[(⟨137,141⟩,.flag)],[]⟩ 1
  let w := Series.atom ⟨[(⟨153,154⟩,.number)],[(⟨153,154⟩,"x")]⟩
  refine exercise_builder (.guard (.compare ⟨120,160⟩ (.inl rfl)
    (.block ⟨120,156⟩ ⟨120,156⟩
      (.step a (ann := some (ty "Int" 122)) (u := u) (j := .num) rfl (.num 3 _) (by decide)
      (.step b (ann := some (ty "Bool" 131)) (u := v) (v := w) (j := .flag) rfl
        (.flag true _) (by decide) (.done (.read _ _ _ (by decide)) (by decide)))) rfl)
    (.lit 4 ⟨159,160⟩)) .done) ?_
  decide +kernel

theorem numeric_shadow : Built [.require (.mk (.binary .eq (.mk (.int 3) ⟨117,118⟩)
    (.mk (.block (.mk
      [NestedAnn.bind "x" "Bool" 121 132 (.mk (.bool true) ⟨128,132⟩),
       NestedAnn.bind "x" "Int" 134 141 (.mk (.int 3) ⟨140,141⟩),
       NestedAnn.bind "x" "Int" 143 150 (localRef "x" 149)]
      (localRef "x" 153) ⟨120,156⟩)) ⟨120,156⟩)) ⟨117,156⟩) ⟨113,157⟩] pair := by
  let a := localBinder "x" 121 132 (.mk (.bool true) ⟨128,132⟩)
  let b := localBinder "x" 134 141 (.mk (.int 3) ⟨140,141⟩)
  let c := localBinder "x" 143 150 (localRef "x" 149)
  let t := Sorted.flagInfo ⟨[(⟨128,132⟩,.flag)],[]⟩ 1
  let u := Series.atom ⟨[(⟨140,141⟩,.number)],[]⟩
  let v := Series.atom ⟨[(⟨149,150⟩,.number)],[(⟨149,150⟩,"x")]⟩
  let w := Series.atom ⟨[(⟨153,154⟩,.number)],[(⟨153,154⟩,"x")]⟩
  refine exercise_builder (.guard (.compare ⟨117,156⟩ (.inr rfl) (.lit 3 ⟨117,118⟩)
    (.block ⟨120,156⟩ ⟨120,156⟩
      (.step a (ann := some (ty "Bool" 122)) (u := t) (j := .flag) rfl (.flag true _) (by decide)
      (.step b (ann := some (ty "Int" 135)) (u := u) (j := .num) rfl (.num 3 _) (by decide)
      (.step c (ann := some (ty "Int" 144)) (u := v) (v := w) (j := .num) rfl
        (.read _ _ _ (by decide)) (by decide)
        (.done (.read _ _ _ (by decide)) (by decide))))) rfl)) .done) ?_
  decide +kernel

theorem reject_stale {cx : Cx} {i : Nat}
    (stale : cx.resAtRec cx.unit ⟨133,134⟩ ≠ some (.local_ "x")) :
    (Builder.build i "n" cx Γ 16 1000 (two (test 148 true "n")) (choice pair ⟨170,228⟩)).isSome ≠ true := by
  intro yes
  refine Builder.missing_local ?_ (Builder.sound yes)
  exact stale

end Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice.GuardExamples

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface TypedTLA

def quiet := choice [result 119 1, disabled]

private theorem quiet_body : Body 1 "n" (Capture.stepCx mixedTable) Γ 16 1000 [] quiet := by
  apply Body.any
  intro e mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  case' inl => refine .ret _ _ rfl ?_ (.lit 1 ?_)
  case' inr => refine .block _ _ (.require _ (.flag _ false) (.ret _ _ rfl ?_ (.lit 2 ?_)))
  all_goals
    simp only [bvAt, Capture.stepCx, Cx.tyAtRec, mixedTable, Std.HashMap.get?_insert]
    simp <;> rfl

def sibling (e : SExpr) (err : Bool) : Prop :=
  (Builder.build 1 "n" (Capture.stepCx mixedTable) Γ 16 1000 [] e).isSome = true ∧
    ∃ src a, Valid (graph [] e) "demo" src ∧
      stepActOf mixedTable .int src.next.resolved Γ true = .ok a ∧
      successors src (row "n" 0) = ([row "n" 1], err) ∧
      evalActionM elabCfg (targetEnv 0) a.a = ([.int 1], err)

private theorem sibling_of_body {e err} (out : observed (graph [] e) 0 ([row "n" 1], err))
    (body : Body 1 "n" (Capture.stepCx mixedTable) Γ 16 1000 [] e) : sibling e err := by
  obtain ⟨src,v,run⟩ := out
  have step := next_decl (ss := []) (e := e) v
  have layout : Witness.Action.Layout 1 (Capture.stepCx mixedTable) :=
    ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨a,built,eq⟩ := selected_step (i := implementation [] e) v (by rw [step]; rfl)
    (sp := ⟨112,233⟩) (by rw [step]) layout body
  refine ⟨Builder.complete body,src,a,v,built,run,?_⟩
  obtain ⟨ns,raw,vals,flag⟩ := eq 0
  rw [run] at raw flag
  obtain _ | ⟨i, _ | ns⟩ := ns <;> simp [row] at raw
  subst i
  exact Prod.ext vals flag.symm

/-- The first arm survives in both raw outcomes. Only overflow sets the error bit. -/
theorem sibling_guard_error : sibling mixed true ∧ sibling quiet false := by
  refine ⟨sibling_of_body mixed_error mixed_body, sibling_of_body ?_ quiet_body⟩
  rw [observed_iff]
  decide +kernel

end Pipeline.Surface.Tr.Fragment.Preservation.Cases

namespace Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice
open _root_.Surface

theorem input_contract {statements : List SStmt} {p q : Span}
    {binders : List _root_.Surface.Binder} {arms : List SExpr}
    {g : Graph} {m : String} {src : Source}
    (valid : Valid g m src)
    (body : src.next.decl.body = .mk statements (.mk (.any binders (.arms arms)) p) q) :
    binders = [] ∧ arms ≠ [] ∧ arms.length ≤ 8 ∧
    ∃ owner env nodes result, headerPath (owner,src.next.decl) = src.next.path ∧
      Prefix src.layout owner.isSome (Sequential.locals (owner,src.next.decl) []) statements env nodes ∧
      expr src.layout owner.isSome 16 env true (some .state) (.mk (.any [] (.arms arms)) p) = some result ∧
      1 + result.size.nodes + nodes ≤ 256 ∧
      ∀ e ∈ arms, ∃ a, expr src.layout owner.isSome 15 env true (some .state) e = some a ∧ a.ty = .state :=
  prefix_of_valid valid body

theorem endpoint_contract {p q : Span} {binders : List _root_.Surface.Binder}
    {g : Graph} {m : String} {src : Source} {literals : List IntRecord}
    (valid : Valid g m src) (initial : Initialization src.init.decl.body)
    (constraint : Comparison.Body src.constraint.decl.body) (invariant : Comparison.Body src.invariant.decl.body)
    (body : src.next.decl.body = .mk [] (.mk (.any binders (.arms (literals.map IntRecord.term))) p) q) :
    ∃ owner final target, Front.run g m = .ok final ∧ trFull final = .ok target ∧
      accept g m = .ok target ∧ target.model.M.Typed target.model.S ∧
      Retains src final target ∧ target.model.S = .int ∧ target.model.M.next = action literals ∧
      CompareGuards.Recorded src.layout (owner,src.next.decl) (marks literals) final :=
  complete_from_lists valid initial constraint invariant body

theorem guarded_contract {ss : List SStmt} {w : LocalTail.Writes} {k : Nat}
    {sp outer : Span} {rs : List IntRecord} {g : Graph} {m : String} {src : Source}
    {bs : List _root_.Surface.Binder}
    (valid : Valid g m src) (initial : Initialization src.init.decl.body)
    (constraint : Comparison.Body src.constraint.decl.body)
    (invariant : Comparison.Body src.invariant.decl.body)
    (self : src.next.decl.selfParam.isSome = true)
    (body : src.next.decl.body = .mk ss (.mk (.any bs (.arms (rs.map IntRecord.term))) sp) outer)
    (plan : Guards rs ss w k) :
    k ≤ 770 ∧ ∃ owner final target, Front.run g m = .ok final ∧ trFull final = .ok target ∧
      accept g m = .ok target ∧ target.model.M.Typed target.model.S ∧ Retains src final target ∧
      target.model.S = .int ∧ LocalGuards.Recorded src.layout (owner,src.next.decl) w final ∧
      Emits (NamedLt.bound (owner,src.next.decl) final) rs ss 1000 target.model.M.next :=
  complete_guarded valid initial constraint invariant self body plan

open Lean in
run_cmd do
  let env ← getEnv
  let some (.thmInfo bad) := env.find? ``weakened | throwError "missing mutation"
  for (actual, spec) in [(``LiteralChoice.prefix_of_valid, ``input_contract),
                        (``LiteralChoice.complete_from_lists, ``endpoint_contract),
                        (``LiteralChoice.complete_guarded, ``guarded_contract)] do
    let some (.thmInfo value) := env.find? actual | throwError "missing theorem"
    let some (.thmInfo wanted) := env.find? spec | throwError "missing proposition"
    unless value.type == wanted.type do throwError "unexpected type"
    if bad.type == wanted.type then throwError "accepted weakening"

end Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice

open Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment
open Surface

-- Keep the per-name check separate from the large literal to bound code generation.
@[noinline] private def auditOne (n : Lean.Name) : Lean.CoreM Unit := do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let axs ← Lean.collectAxioms n
  for a in axs do
    unless std.contains a do throwError "{n} depends on {a}"
  if n.toString.startsWith "Pipeline.Surface.Tr.Fragment.Reuse." ||
      n == ``Syntax.Located.any_arms then
    let some (.thmInfo _) := (← Lean.getEnv).find? n | throwError "missing theorem {n}"
    -- Order contradictions and structural witnesses use no axioms.
    -- Span placement needs no choice.
    let expected :=
      if n == ``Reuse.LiteralChoice.Examples.order_control ||
          n == ``Reuse.LiteralChoice.Examples.reversed_sites ||
          n == ``Reuse.Comparison.of_predicate ||
          n == ``Reuse.LiteralChoice.PredicateExamples.enumBody ||
          n == ``Reuse.LiteralChoice.PredicateExamples.localBody ||
          n == ``Reuse.LiteralChoice.PredicateExamples.strict_gain ||
          n == ``Reuse.LiteralChoice.PrefixExamples.strict_gain ||
          n == ``Reuse.LiteralChoice.GuardExamples.wrong_order then []
      else if n == ``Reuse.LiteralChoice.Examples.wrong_label_well_placed then
        [``propext, ``Quot.sound]
      else std
    unless axs.size == expected.length && expected.all (fun a => axs.contains a) do
      throwError "changed axiom set for {n}"
  IO.println s!"{n}: {axs.toList}"

#eval show Lean.CoreM Unit from do
  -- Compile the audit inventory in chunks, keeping one ordered traversal.
  for n in [fun () => [``wellFormed_file, ``request_keys, ``request_paths, ``resolve_model,
            ``pure_read, ``no_lift, ``no_interfaces, ``resolve_plain, ``single_unit,
            ``front_plain, ``run_root, ``declare_types, ``declaration_passes, ``schema_fields,
            ``named_type, ``bool_type, ``int_type, ``check_fields, ``allocated_fields,
            ``definition_inputs, ``define_types, ``constructor_index, ``constructor_at,
            ``free_identifier, ``model_identifier, ``each_success, ``no_bv, ``owner_type,
            ``signature_inputs, ``signature_ty, ``declare_callables,
            ``declare_derived, ``declare_specs,
            ``fn_items, ``key_owner, ``no_constants, ``body_inputs, ``callable_body,
            ``bodyLoop_nil, ``bodyLoop_cons, ``define_consts,
            ``inner_bool, ``block_bool, ``state_inner, ``step_block_state,
            ``bool_callable, ``self_callable, ``param_callable, ``capture_bool,
            ``discipline_plain, ``accept_plain, ``bounded_iff,
            ``Witness.capture_valid, ``Witness.named_valid, ``local_bytes,
            ``match_bytes, ``match_fresh, ``match_local, ``named_state,
            ``checked_state_valid, ``checked_state_effects,
            ``Check.Ty.beq_iff_eq, ``Check.instLawfulBEqTy,
            ``compatible_self, ``bool_refl, ``record_refl, ``block_bool_ok, ``step_block_state_ok,
            ``bool_callable_ok, ``self_callable_ok, ``param_callable_ok, ``capture_bool_ok,
            ``BoolNest.bound, ``BoolNest.expr_ok, ``BoolNest.block_ok, ``BoolNest.loop_cons,
            ``BoolNest.callable_ok, ``saveBools_frame, ``Witness.nested_ok,
            ``Syntax.Inside.trans, ``Syntax.function_ranges, ``Syntax.Placed.tail,
            ``Syntax.Located.span, ``Syntax.Located.unary, ``Syntax.Located.group,
            ``Syntax.Located.pathSpan, ``param_leaf, ``header_ranges,
            ``BoolNest.inside, ``recording_start, ``LoopReady.fresh,
            ``LoopReady.slots, ``LoopReady.save_type, ``LoopReady.save_local,
            ``LoopReady.advance, ``LoopReady.prefix, ``LoopReady.run_prefix,
            ``recording_prefix, ``Witness.ordered_recordings,
            ``Syntax.Located.one_field, ``int_value_ok, ``IntRecord.struct_ok,
            ``IntRecord.expr_ok, ``IntRecord.step_block_ok, ``LoopReady.record_tail,
            ``IntRecord.inputs, ``IntRecord.layout, ``IntRecord.advance,
            ``afterVisits_types, ``recording_record, ``define_record_callables,
            ``Witness.ordered_callables,
            ``Syntax.Placed.let_record, ``Syntax.Located.field_value,
            ``IntRecord.local_value_ok, ``IntRecord.local_expr_ok,
            ``LocalRecord.step_block_ok, ``LoopReady.local_record_tail,
            ``LocalRecord.inputs, ``LocalRecord.recorded, ``LocalRecord.advance,
            ``recording_local, ``define_local_callables, ``Witness.local_callables,
            ``Syntax.Located.projection, ``Syntax.Placed.let_projection,
            ``Syntax.Placed.param_name, ``Syntax.Located.path_inside,
            ``IntRecord.scalar_local_value, ``state_value_ok, ``projection_ok,
            ``FieldCopy.step_block_ok, ``LoopReady.copy_tail, ``IntRecord.singleton_layout,
            ``FieldCopy.inputs, ``FieldCopy.recorded, ``FieldCopy.types, ``FieldCopy.advance,
            ``recording_projection, ``define_projection_callables,
            ``Witness.projection_callables,
            ``Syntax.Placed.let_path, ``arm_scope, ``FieldCopy.let_step, ``bare_tag,
            ``tag_pattern, ``tag_default_exhaustive, ``Capture.step_block,
            ``Capture.recorded, ``Capture.suffix, ``Capture.advance, ``Capture.apart,
            ``Capture.through_match, ``Witness.capture_match,
            ``int_pair_rhs, ``FieldLt.expr_ok, ``FieldLt.block_ok, ``Capture.safe_block,
            ``Capture.safe_loop, ``Capture.predicate_loop, ``Capture.keep_actions,
            ``Capture.predicate_types, ``Capture.after_types, ``Capture.result_trace,
            ``Capture.define_callables, ``Witness.capture_callables,
            ``first_error_nil, ``Capture.Root.resolve, ``Capture.method_ref,
            ``Capture.spec_settings, ``Capture.find_spec, ``Capture.behavior_ok,
            ``Capture.requested_invariant, ``Capture.requested_constraint,
            ``Capture.lower_model, ``Capture.ready_to_lower, ``Capture.resolved_refs,
            ``Capture.keep_bodies, ``Capture.lower_frame, ``Capture.lower_root,
            ``Capture.run_to_recursion, ``Capture.through_lower, ``Witness.capture_lower,
            ``mark_recursion_empty, ``declaration_refs, ``Capture.result_refs,
            ``Capture.lowered_refs, ``Capture.run_ok, ``Witness.capture_run,
            ``declaration_effects, ``front_from_run, ``Capture.lowered_result_effects,
            ``Capture.front_ok, ``Witness.capture_front,
            ``declaration_transparent, ``Capture.layout_frame, ``Capture.lowered_ready,
            ``Capture.stateful, ``Capture.lay_state, ``Capture.state_of,
            ``Capture.state_ok, ``Witness.capture_state,
            ``Capture.entries_in, ``Capture.action_frame, ``Capture.action_defs,
            ``Capture.behavior_of, ``Capture.source_actions, ``Capture.recorded_behavior,
            ``Witness.capture_behavior,
            ``Capture.no_assumptions, ``Capture.tr_zero, ``Capture.field_value,
            ``Capture.field_list, ``Capture.tr_record, ``Capture.recorded_init,
            ``Capture.Reads.want, ``Capture.Reads.ty, ``Capture.return_record,
            ``Capture.init_body, ``Capture.init_act, ``Capture.action_inputs,
            ``Capture.init_ok, ``Witness.capture_init, ``Capture.apart_match,
            ``Capture.arm_lookup, ``Capture.tr_local, ``Capture.tr_fallback,
            ``Capture.tr_copy, ``Capture.tag_payloads, ``Capture.tr_tag,
            ``Capture.match_action, ``Capture.tr_projection, ``Capture.step_body,
            ``Capture.step_act, ``Capture.steps_ok, ``Witness.capture_steps,
            ``allocation_units, ``declaration_units, ``Capture.unit_frame,
            ``Capture.type_ok_of, ``Capture.predicate_defs, ``Capture.type_ok,
            ``Witness.capture_type_ok, ``Capture.at_int, ``Capture.pred_field,
            ``Capture.tr_safe, ``Capture.pred_block, ``Capture.pred_fn,
            ``Capture.allowed_fn, ``Capture.safe_fn, ``Capture.source_predicates,
            ``Capture.predicate_refs, ``Capture.predicate_entries, ``Capture.predicate_lists,
            ``Capture.predicates_ok, ``Witness.capture_predicates, ``Capture.settings_of,
            ``Capture.settings_run, ``Capture.model_of, ``Capture.model_ok,
            ``Witness.capture_model, ``Capture.predicate_names, ``Capture.metadata,
            ``Capture.full_of, ``Capture.full_ok, ``Capture.complete,
            ``Syntax.Located.binary, ``LoopReady.comparison_tail, ``IntRecord.int_layout,
            ``NamedLt.positions, ``NamedLt.inputs, ``NamedLt.recorded,
            ``NamedLt.advance, ``NamedLt.Plain.want, ``NamedLt.tr_param,
            ``NamedLt.tr_field, ``NamedLt.tr_lt, ``NamedLt.translate,
            ``NamedLt.Plain.visits, ``NamedLt.frame, ``NamedLt.fields,
            ``NamedLt.checked, ``recording_named, ``Witness.named_after_match,
            ``Witness.named_source, ``Witness.named_predicate, ``Witness.shadow_predicate,
            ``Syntax.impl_before_spec, ``Stable.trans, ``Stable.plain, ``Earlier.refl,
            ``Earlier.trans, ``Earlier.enter, ``Earlier.leave, ``Earlier.save_type,
            ``Earlier.save_local, ``Earlier.save_bools, ``Earlier.recorded, ``CoveredBody.restored,
            ``CoveredBody.keeps, ``CoveredBody.Scalar.slot, ``CoveredBody.Scalar.transfer,
            ``CoveredBody.advance, ``covered_prefix, ``NamedLt.Available.transfer,
            ``NamedLt.Available.translate, ``NamedLt.Available.reference, ``NamedLt.through_bodies,
            ``define_covered, ``request_arity, ``Witness.roles, ``Witness.select_methods,
            ``Witness.Selection.installed, ``Earlier.resolve, ``Earlier.lowered,
            ``Witness.ready_after_bodies, ``Witness.front_after_bodies,
            ``Witness.PredicateRequest.early, ``Witness.PredicateRequest.selected,
            ``Witness.PredicateRequest.front, ``Witness.selected_front, ``Witness.shadow_shape,
            ``Witness.shadow_front, ``Witness.paired_front,
            ``Syntax.Located.path_name, ``CoveredBody.type_units, ``covered_units,
            ``Witness.final_units, ``Witness.traverse, ``Witness.Traversal.site,
            ``Witness.Site.definition, ``Witness.Action.context_frame,
            ``Witness.Action.Active.mono, ``Witness.Action.Active.reads,
            ``Witness.Action.Active.receiver, ``Witness.Action.Active.named,
            ``Witness.Action.literal, ``Witness.Action.return_struct, ``Witness.Action.local_value,
            ``Witness.Action.let_record, ``Witness.Action.projection, ``Witness.Action.Active.leaf,
            ``Witness.Action.Active.identity, ``Witness.Action.Active.body,
            ``Witness.Action.Active.translate, ``Witness.Selection.actions,
            ``Witness.Traversal.actions, ``Witness.actions_front, ``BoolNest.translate,
            ``Witness.nested_predicate, ``Witness.Site.predicate, ``Witness.Traversal.predicate,
            ``Witness.Traversal.model, ``Witness.covered_full, ``Witness.covered_complete,
            ``Witness.paired_complete, ``Witness.copy_complete, ``Witness.local_complete,
            ``Syntax.Apart.inside, ``Syntax.EntriesPlaced.inside, ``Syntax.EntriesPlaced.apart,
            ``Syntax.request_ranges, ``setting_path, ``Paths.Selected.separate,
            ``Paths.Selected.avoids, ``request_sites, ``Paths.Separate.resolved,
            ``Paths.Avoids.resolution, ``Paths.Avoids.reads, ``Paths.Recorded.ref,
            ``Paths.After.earlier, ``Positions.Form.ranges, ``Positions.Form.methods,
            ``Positions.Methods.selected, ``Positions.method_ref, ``Positions.spec_settings,
            ``Positions.find_spec, ``Positions.behavior_ok, ``Positions.invariant_run,
            ``Positions.constraint_run, ``Positions.lower_model, ``Positions.Method.installed,
            ``Positions.Methods.fields, ``Positions.entries_in, ``Positions.Methods.references,
            ``Positions.Methods.behavior, ``Positions.Form.frame, ``Positions.Ready.lowered,
            ``Positions.covered_sites, ``Positions.Result.site, ``Positions.front,
            ``Witness.split_front,
            ``Witness.Action.lay_field, ``Witness.Action.return_field, ``Witness.Action.let_field,
            ``Witness.Action.project_field, ``Witness.Action.Active.body_of_reads,
            ``Witness.Action.step_of_body, ``Positions.front_with_layout,
            ``Positions.Result.at_header, ``Positions.BodyAt.action, ``Positions.BodyAt.comparison,
            ``Positions.Result.action, ``Positions.Result.actions,
            ``Positions.Result.predicate_body, ``Positions.Result.predicate,
            ``Positions.Result.predicates, ``Positions.Result.state_layout,
            ``Positions.Result.settings, ``Positions.Settings.run, ``Positions.Result.model,
            ``Positions.Result.metadata, ``Positions.Result.with_names, ``Positions.full,
            ``Witness.split_covered, ``Witness.Renamed.inputs, ``Positions.complete,
            ``Witness.split_complete, ``Witness.Renamed.complete,
            ``Inventory.Chosen.hit, ``Inventory.targets, ``Inventory.expansion,
            ``Inventory.Expansion.local_only, ``Inventory.find_spec, ``Inventory.Expansion.entries,
            ``Inventory.absent, ``Inventory.lookup_append, ``Inventory.Expansion.action,
            ``Inventory.Expansion.local_setting, ``Inventory.Expansion.only,
            ``Inventory.Expansion.no_other, ``Inventory.Expansion.ignored, ``Inventory.plan,
            ``Inventory.Plan.frame, ``Inventory.Plan.stateful, ``Inventory.Plan.deadlock_on,
            ``Inventory.Chosen.lookup, ``Inventory.Chosen.reference, ``Inventory.Predicate.names,
            ``Inventory.Predicate.terms, ``Inventory.Plan.predicate, ``Inventory.Plan.behavior,
            ``Inventory.Plan.result, ``Inventory.requests_of_valid, ``Inventory.Result.defaults,
            ``Inventory.Result.model, ``Inventory.Result.metadata, ``Inventory.Result.with_names,
            ``Inventory.Result.model_layout, ``Inventory.Result.full_layout,
            ``Inventory.qualify_root, ``Inventory.write, ``Inventory.Chosen.call,
            ``Inventory.Targets.predicate_call, ``Inventory.Plan.calls, ``Inventory.Calls.writes,
            ``Inventory.Writes.behavior, ``Inventory.predicate_form,
            ``Inventory.Result.retention_iff, ``Inventory.retention,
            ``Capture.run_to_recursion_of_info, ``Positions.init_fields, ``Inventory.set_entry,
            ``Inventory.settings_lookup, ``Inventory.Expansion.spec_sets,
            ``Inventory.Expansion.model_sets, ``Inventory.Expansion.unique, ``Inventory.scan_sets,
            ``Inventory.Expansion.spec_settings, ``Inventory.Expansion.spec_lookup,
            ``Inventory.Expansion.no_fairness, ``Inventory.Plan.actions,
            ``Inventory.Expansion.model_scan, ``Inventory.Expansion.model_lookup,
            ``Inventory.Expansion.missing, ``Inventory.Plan.predicates,
            ``Inventory.Plan.lower_model, ``Inventory.prepare, ``Inventory.Prepared.lower,
            ``Inventory.lowering, ``Inventory.Prepared.finish, ``Inventory.Targets.fields,
            ``Inventory.front, ``Witness.Shared.inputs, ``Witness.Shared.front,
            ``Inventory.front_retention,
            ``Witness.Action.Active.shape, ``Witness.Action.Shape.receiver,
            ``Witness.Action.Shape.named, ``Witness.Action.Reads.hits, ``Witness.Action.Shape.leaf,
            ``Witness.Action.Shape.identity, ``Witness.Action.Shape.body_of_reads,
            ``Inventory.Checked.state_of, ``Inventory.Checked.type_ok, ``Inventory.context_key,
            ``Inventory.action_hits, ``Inventory.Chosen.visit, ``Inventory.Checked.action,
            ``Inventory.Checked.actions, ``Inventory.Checked.predicate, ``Inventory.Checked.terms,
            ``Inventory.terms, ``Witness.Mono.inputs, ``Inventory.complete,
            ``Inventory.complete_of_covered, ``Witness.Shared.complete, ``Witness.Mono.complete,
            ``LoopReady.receiver_tail, ``Inventory.body_at, ``Inventory.covered_predicate,
            ``Inventory.Checked.predicate_arity, ``ReceiverLt.inputs, ``ReceiverLt.Inputs.fields,
            ``ReceiverLt.positions, ``ReceiverLt.advance, ``ReceiverLt.keeps, ``ReceiverLt.recorded,
            ``ReceiverLt.tr_lt, ``ReceiverLt.translate, ``Inventory.Extended.advance,
            ``Inventory.extended_loop, ``Inventory.Targets.extended_fields,
            ``Inventory.Chosen.translated, ``Inventory.Checked.selected_terms,
            ``Inventory.extended_terms, ``ReceiverLt.outside, ``Witness.Receiver.inputs,
            ``Inventory.complete_extended, ``Witness.Receiver.complete,
            ``BoolSlot.after, ``BoolSlot.step, ``bool_group, ``LoopReady.bool_tail,
            ``BoolTree.inside, ``BoolTree.closed, ``BoolTree.bound, ``BoolTree.context_free,
            ``BoolTree.check, ``BoolTree.inputs, ``BoolTree.advance, ``BoolTree.tables,
            ``BoolTree.recorded, ``BoolTree.root, ``BoolTree.translate, ``BoolTree.predicate,
            ``Inventory.Branching.advance, ``Inventory.branching_loop,
            ``Inventory.Targets.branching_fields, ``Inventory.branching_terms,
            ``Witness.Tree.outside, ``Witness.Tree.inputs, ``Inventory.complete_branching,
            ``Witness.Tree.complete,
            ``BoolFormula.inside, ``BoolFormula.closed, ``BoolFormula.bound,
            ``BoolFormula.rest_cons, ``BoolFormula.terminal, ``BoolFormula.scan_conj,
            ``BoolFormula.and_body, ``BoolFormula.conjunction, ``BoolFormula.context_free,
            ``BoolFormula.runs, ``BoolFormula.inputs, ``BoolFormula.advance, ``BoolFormula.missing,
            ``BoolFormula.reads, ``BoolFormula.no_bv, ``BoolFormula.translate,
            ``BoolFormula.predicate, ``BoolTree.formula, ``BoolTree.atBool,
            ``BoolTree.predicate_of_term, ``Inventory.Branching.formulas,
            ``Inventory.WithFormulas.advance, ``Inventory.formula_loop,
            ``Inventory.Targets.formula_fields, ``Inventory.formula_terms,
            ``Inventory.formula_visit, ``Inventory.formula_reads, ``Inventory.complete_formulas,
            ``Witness.Chain.formula, ``Witness.Chain.outside, ``Witness.Chain.inputs,
            ``Witness.Chain.operands, ``Witness.Chain.complete,
            ``Syntax.Located.tight, ``Syntax.Located.unary_start, ``Syntax.Located.group_end,
            ``fresh_bool_step, ``FieldLt.comparison_body, ``LoopReady.written_tail,
            ``BoolFormula.equality_of_checks, ``Mixed.positions, ``Mixed.closed,
            ``Mixed.Input.receiver, ``Mixed.Input.neg, ``Mixed.Input.group, ``Mixed.Input.pair,
            ``Mixed.bound, ``Mixed.inputs, ``Mixed.frame, ``Mixed.untouched, ``Mixed.Ready.cons,
            ``Mixed.Ready.append, ``Mixed.Ready.group, ``Mixed.context_free, ``Mixed.scan_conj,
            ``Mixed.conjunction, ``Mixed.runs, ``Mixed.inside, ``Mixed.advance, ``Mixed.keeps,
            ``Mixed.reads, ``Mixed.no_bv, ``Mixed.translate, ``Mixed.predicate,
            ``Inventory.WithMixed.advance, ``Inventory.mixed_loop,
            ``Inventory.Targets.mixed_fields, ``Inventory.mixed_terms, ``Inventory.mixed_reads,
            ``Witness.Blend.conjunction, ``Witness.Blend.equality, ``Witness.Blend.outside,
            ``Witness.Blend.inputs, ``Witness.Blend.recordings, ``Inventory.complete_mixed,
            ``Witness.Blend.complete,
            ``ReceiverLt.tr_comparison, ``Mixed.params, ``Mixed.param_positions,
            ``Mixed.param_closed, ``Mixed.Input.named, ``Mixed.Input.param_pair,
            ``Mixed.param_bound, ``Mixed.param_inputs, ``Mixed.local_frame, ``Mixed.commute,
            ``Mixed.write_append, ``Mixed.Scoped.cons, ``Mixed.Scoped.append,
            ``Mixed.Scoped.group, ``Mixed.param_context_free, ``Mixed.param_scan_conj,
            ``Mixed.param_conjunction, ``Mixed.scalar_fields, ``Mixed.param_runs,
            ``Mixed.local_positions, ``Mixed.param_inside, ``Mixed.param_advance,
            ``Mixed.param_keeps, ``Mixed.param_types, ``Mixed.param_names, ``Mixed.param_no_bv,
            ``Mixed.param_translate, ``Mixed.param_predicate, ``Inventory.WithMixed.params,
            ``Inventory.WithParams.advance, ``Inventory.param_loop,
            ``Inventory.Targets.param_fields, ``Inventory.param_terms, ``Inventory.param_reads,
            ``Witness.Arguments.conjunction, ``Witness.Arguments.equality,
            ``Witness.Arguments.outside, ``Witness.Arguments.inputs,
            ``Witness.Arguments.recordings, ``Inventory.complete_params,
            ``Witness.Arguments.complete,
            ``fresh_int_step, ``ParamFormula.numeric, ``Mixed.int_positions,
            ``Mixed.numeric_positions, ``Mixed.numeric_closed, ``Mixed.Input.field,
            ``Mixed.int_closed, ``Mixed.Input.split_pair, ``Mixed.int_bound,
            ``Mixed.numeric_bound, ``Mixed.numeric_inputs, ``Mixed.int_pair, ``Mixed.int_runs,
            ``Mixed.test_body, ``Mixed.numeric_context_free, ``Mixed.numeric_runs,
            ``Mixed.int_locals, ``Mixed.numeric_locals, ``Mixed.numeric_inside,
            ``Mixed.numeric_advance, ``Mixed.numeric_keeps, ``Mixed.numeric_types,
            ``Mixed.numeric_names, ``Mixed.within, ``Mixed.operands, ``Mixed.int_translate,
            ``Mixed.test_translate, ``Mixed.numeric_no_bv, ``Mixed.numeric_translate,
            ``Mixed.numeric_predicate, ``Inventory.WithParams.integers,
            ``Inventory.WithIntegers.advance, ``Inventory.numeric_loop,
            ``Inventory.Targets.numeric_fields, ``Inventory.numeric_terms,
            ``Inventory.numeric_reads, ``Witness.Numbers.conjunction,
            ``Witness.Numbers.equality, ``Witness.Numbers.outside, ``Witness.Numbers.inputs,
            ``Witness.Numbers.recordings, ``Inventory.complete_integers,
            ``Witness.Numbers.complete,
            ``ArithOperand.binary, ``IntOperand.arith, ``NumericFormula.arith,
            ``Mixed.operand_positions, ``Mixed.arith_positions, ``Mixed.arith_closed,
            ``Mixed.operand_closed, ``Mixed.operand_bound, ``Mixed.arith_bound,
            ``Mixed.arith_inputs, ``Mixed.sum_start, ``Mixed.diff_start, ``Mixed.sum_next,
            ``Mixed.diff_next, ``Mixed.chain_start, ``Mixed.arith_body, ``Mixed.operand_pair,
            ``Mixed.first_flat, ``Mixed.more_flat, ``Mixed.arith_runs_both,
            ``Mixed.operand_runs, ``Mixed.arith_test_body, ``Mixed.arith_context_free,
            ``Mixed.arith_runs, ``Mixed.operand_locals, ``Mixed.arith_locals,
            ``Mixed.arith_inside, ``Mixed.arith_advance, ``Mixed.arith_keeps,
            ``Mixed.arith_types, ``Mixed.arith_names, ``Mixed.operand_translate,
            ``Mixed.arith_test_translate, ``Mixed.arith_no_bv, ``Mixed.arith_translate,
            ``Mixed.arith_predicate, ``Inventory.WithIntegers.arithmetic,
            ``Inventory.WithArithmetic.advance, ``Inventory.arith_loop,
            ``Inventory.Targets.arith_fields, ``Inventory.arith_terms, ``Inventory.arith_reads,
            ``Witness.Arithmetic.comparison, ``Witness.Arithmetic.equality,
            ``Witness.Arithmetic.outside, ``Witness.Arithmetic.inputs,
            ``Witness.Arithmetic.recordings, ``Inventory.complete_arithmetic,
            ``Witness.Arithmetic.complete,
            ``GroupedOperand.binary, ``ArithFormula.grouped, ``Mixed.grouped_positions,
            ``Mixed.group_positions, ``Mixed.group_closed, ``Mixed.grouped_closed,
            ``Mixed.grouped_bound, ``Mixed.group_bound, ``Mixed.group_inputs,
            ``Mixed.Scoped.block_tail, ``Mixed.grouped_context_free, ``Mixed.integer_group,
            ``Mixed.grouped_runs_both, ``Mixed.grouped_runs, ``Mixed.group_test_body,
            ``Mixed.group_context_free, ``Mixed.group_runs, ``Mixed.grouped_locals,
            ``Mixed.group_locals, ``Mixed.group_inside, ``Mixed.group_advance,
            ``Mixed.group_keeps, ``Mixed.group_types, ``Mixed.group_names,
            ``Mixed.grouped_translate, ``Mixed.group_test_translate, ``Mixed.group_no_bv,
            ``Mixed.group_translate, ``Mixed.group_predicate, ``Inventory.WithArithmetic.groups,
            ``Inventory.WithGroups.advance, ``Inventory.group_loop,
            ``Inventory.Targets.group_fields, ``Inventory.group_terms, ``Inventory.group_reads,
            ``Witness.Groups.comparison, ``Witness.Groups.equality, ``Witness.Groups.outside,
            ``Witness.Groups.inputs, ``Witness.Groups.recordings, ``Inventory.complete_groups,
            ``Witness.Groups.complete,
            ``Syntax.Placed.let_value, ``Mixed.written_suffix, ``Mixed.written_keeps,
            ``Mixed.written_types, ``Mixed.written_names, ``Mixed.written_no_bv,
            ``IntLet.inputs, ``IntLet.locations, ``IntLet.ranges, ``IntLet.context,
            ``IntLet.read_int, ``IntLet.check_tail, ``IntLet.block_ok, ``IntLet.advance,
            ``IntLet.local_read, ``IntLet.comparison_term, ``IntLet.block_term,
            ``IntLet.predicate, ``Inventory.WithLets.advance, ``Inventory.let_loop,
            ``Inventory.Targets.let_fields, ``Inventory.let_terms, ``Inventory.let_reads,
            ``Witness.Lets.difference, ``Witness.Lets.zero, ``Witness.Lets.outside,
            ``Witness.Lets.inputs, ``Witness.Lets.recordings, ``Inventory.complete_lets,
            ``Witness.Lets.complete,
            ``Mixed.join, ``Mixed.Ready.locals, ``Mixed.checked, ``Mixed.number,
            ``Mixed.negative, ``Mixed.same_op, ``Mixed.push_operand, ``Mixed.local_join,
            ``LocalRef.path_int, ``LocalRef.context, ``LocalRef.after_note, ``LocalRef.read_int,
            ``IntLet.under, ``IntLet.check_binding, ``LocalRef.local_read,
            ``LocalTail.Operand.binary, ``LocalTail.Operand.input, ``LocalTail.Test.input,
            ``LocalTail.init_int, ``LocalTail.Form.inputs, ``LocalTail.Operand.ranges,
            ``LocalTail.Test.ranges, ``LocalTail.Form.locations, ``LocalTail.Form.ranges,
            ``LocalTail.Slots.mark, ``LocalTail.Slots.seq, ``LocalTail.Operand.probe,
            ``LocalTail.check_pair, ``LocalTail.more_flat, ``LocalTail.Operand.runs,
            ``LocalTail.Test.run, ``LocalTail.Form.block_ok, ``LocalTail.Form.advance,
            ``LocalTail.Operand.direct, ``LocalTail.Operand.translate,
            ``LocalTail.Test.translate, ``LocalTail.Form.block_term, ``LocalTail.Form.predicate,
            ``Inventory.WithTails.advance, ``Inventory.tail_loop,
            ``Inventory.Targets.tail_fields, ``Inventory.tail_terms, ``Inventory.tail_reads,
            ``Witness.Tails.projection, ``Witness.Tails.zero, ``Witness.Tails.bare,
            ``Witness.Tails.difference, ``Witness.Tails.sum, ``Witness.Tails.outside,
            ``Witness.Tails.inputs, ``Witness.Tails.recordings, ``Inventory.complete_tails,
            ``Witness.Tails.complete,
            ``Syntax.Placed.suffix, ``Syntax.Suffix.cons, ``Syntax.Suffix.nil,
            ``IntLet.write_under, ``LocalTail.split, ``LocalTail.agree, ``LocalTail.ints,
            ``LocalTail.Fits.concat, ``Sequential.operand_input, ``Sequential.test_input,
            ``Sequential.Form.inputs, ``Sequential.budgets, ``Sequential.binding_location,
            ``Sequential.More.ranges, ``Sequential.Form.locations, ``Sequential.Form.ranges,
            ``Sequential.Form.block_ok, ``Sequential.Form.advance, ``Sequential.Visible.push,
            ``Sequential.direct, ``Sequential.translate, ``Sequential.comparison,
            ``Sequential.Resolved.translate, ``Sequential.Form.predicate,
            ``Inventory.WithSeq.fuel, ``Inventory.WithFuel.advance, ``Inventory.seq_loop,
            ``Inventory.Targets.seq_fields, ``Inventory.seq_fuel, ``Inventory.seq_terms,
            ``Inventory.seq_reads, ``Witness.Seq.dependency, ``Witness.Seq.one,
            ``Witness.Seq.rebinding, ``Witness.Seq.outside, ``Witness.Seq.inputs,
            ``Witness.Seq.recordings, ``Inventory.complete_seq, ``Witness.Seq.complete,
            ``Syntax.SuffixAt.cons, ``Syntax.SuffixAt.nil, ``Syntax.Located.suffix,
            ``Sequential.scanAt_step, ``Sequential.binding_at, ``Sequential.widen,
            ``Sequential.visitAt_cons, ``Sequential.raiseLoc, ``Nested.Tree.derive,
            ``Nested.inputs, ``Nested.Tree.ranges, ``Nested.ranges, ``Nested.Available.push,
            ``Nested.Available.enter, ``Nested.pop, ``Nested.Checked.visit,
            ``Nested.Checked.initializer, ``Nested.block_ok, ``Nested.advance,
            ``Nested.Checked.translate, ``Nested.predicate, ``Inventory.NestedFuel.advance,
            ``Inventory.nested_loop, ``Inventory.Targets.nested_fields, ``Inventory.nested_fuel,
            ``Inventory.nested_terms, ``Inventory.nested_reads, ``Witness.Scopes.projection,
            ``Witness.Scopes.dependency, ``Witness.Scopes.distinct, ``Witness.Scopes.outside,
            ``Witness.Scopes.inputs, ``Witness.Scopes.recordings, ``Inventory.complete_nested,
            ``Witness.Scopes.complete,
            ``Nested.result, ``Nested.inner_input, ``Nested.enclose, ``Nested.nested_value,
            ``First.Tree.derive, ``First.Tree.ranges, ``First.inputs, ``First.ranges,
            ``First.visit, ``First.Typed.runs, ``First.Typed.initializer, ``First.block_ok,
            ``First.advance, ``First.Typed.translate, ``First.predicate,
            ``Inventory.NestedForm.first, ``Inventory.WithNested.first,
            ``Inventory.NestedFuel.first, ``Inventory.FirstFuel.advance, ``Inventory.first_loop,
            ``Inventory.Targets.first_fields, ``Inventory.first_fuel, ``Inventory.first_terms,
            ``Inventory.first_reads, ``Witness.Initial.projection, ``Witness.Initial.dependency,
            ``Witness.Initial.constant, ``Witness.Initial.distinct, ``Witness.Initial.outside,
            ``Witness.Initial.inputs, ``Witness.Initial.recordings, ``Inventory.complete_first,
            ``Witness.Initial.complete,
            ``Mixed.paired, ``Mixed.group_info, ``Mixed.arithmetic, ``Mixed.flat_of_info,
            ``Mixed.longer, ``Mixed.separate, ``Mixed.pair_reads, ``Nested.inner_input_at,
            ``Nested.block_runs, ``Nested.Checked.visitAtType, ``BlockMath.of_first,
            ``BlockMath.Tree.derive, ``BlockMath.Tree.ranges, ``BlockMath.inputs,
            ``BlockMath.ranges, ``BlockMath.Typed.info, ``BlockMath.Typed.runs_both,
            ``BlockMath.Typed.runs, ``BlockMath.advance, ``BlockMath.Typed.translate,
            ``BlockMath.predicate, ``Inventory.FirstForm.math, ``Inventory.WithFirst.math,
            ``Inventory.FirstFuel.math, ``Inventory.MathFuel.advance, ``Inventory.math_loop,
            ``Inventory.Targets.math_fields, ``Inventory.math_fuel, ``Inventory.math_terms,
            ``Inventory.math_reads, ``Witness.Chains.subtraction, ``Witness.Chains.dependency,
            ``Witness.Chains.addition, ``Witness.Chains.distinct, ``Witness.Chains.outside,
            ``Witness.Chains.inputs, ``Witness.Chains.recordings, ``Inventory.complete_math,
            ``Witness.Chains.complete,
            ``Mixed.enclose, ``Mixed.atom, ``Mixed.test_of_info, ``Mixed.step, ``Mixed.terminal,
            ``Direct.Number.arith, ``Direct.Number.block, ``Direct.Predicate.compare,
            ``Direct.Predicate.conj, ``Direct.of_grouped, ``Direct.branches, ``Direct.derive,
            ``Direct.inputs, ``Direct.positions, ``Direct.locals, ``Direct.ranges,
            ``Direct.context_free, ``Direct.runs, ``Direct.advance, ``Direct.comparison,
            ``Direct.translate, ``Direct.predicate, ``Inventory.DirectFuel.advance,
            ``Inventory.direct_loop, ``Inventory.Targets.direct_fields, ``Inventory.direct_fuel,
            ``Inventory.direct_terms, ``Inventory.direct_reads, ``Witness.Sides.forms,
            ``Witness.Sides.outside, ``Witness.Sides.valid, ``Witness.Sides.comparison,
            ``Witness.Sides.equality, ``Witness.Sides.recordings, ``Inventory.complete_direct,
            ``Witness.Sides.family, ``Witness.Sides.complete,
            ``Mixed.field, ``LocalTail.drop, ``LocalTail.pair_fit,
            ``LocalTail.Lookup.Slots.mark, ``LocalTail.Lookup.Slots.seq,
            ``LocalTail.Lookup.check_pair, ``LocalTail.Lookup.arithmetic,
            ``LocalTail.Lookup.first_flat, ``LocalTail.Lookup.more_flat,
            ``LocalTail.Lookup.longer, ``LocalTail.Lookup.compare, ``Sequential.path_iff,
            ``Sequential.read, ``Scope.state_base, ``Scope.Number.derive, ``Scope.Tree.derive,
            ``Scope.inputs, ``Scope.Number.ranges, ``Scope.Test.ranges, ``Scope.Tree.ranges,
            ``Scope.ranges, ``Scope.start, ``Scope.Live.push, ``Scope.Live.slots,
            ``Scope.Number.probe, ``Scope.Number.runs, ``Scope.Test.run, ``Scope.Checked.visit,
            ``Scope.advance, ``Scope.origin, ``Scope.VisibleAt.push, ``Scope.Seen.seq,
            ``Scope.Seen.pair, ``Scope.Seen.tail, ``Scope.VisibleAt.base,
            ``Scope.Number.translate, ``Scope.Test.translate, ``Scope.Checked.translate,
            ``Scope.predicate, ``Inventory.ScopeFuel.advance, ``Inventory.scope_loop,
            ``Inventory.Targets.scope_fields, ``Inventory.scope_fuel, ``Inventory.scope_terms,
            ``Inventory.scope_reads, ``Witness.Links.prepend, ``Witness.Links.forms,
            ``Witness.Links.valid, ``Witness.Links.outside, ``Witness.Links.comparison,
            ``Witness.Links.equality, ``Witness.Links.recordings, ``Inventory.complete_scope,
            ``Witness.Links.family, ``Witness.Links.complete,
            ``Inner.of_scope, ``Inner.Number.derive, ``Inner.Tree.derive, ``Inner.inputs,
            ``Inner.Number.ranges, ``Inner.Test.ranges, ``Inner.Tree.ranges, ``Inner.ranges,
            ``Inner.push, ``Inner.restore, ``Inner.Number.probe, ``Inner.Number.runs,
            ``Inner.Number.lookups, ``Inner.Test.run, ``Inner.Checked.visit, ``Inner.advance,
            ``Inner.Number.translate, ``Inner.Test.translate, ``Inner.Checked.translate,
            ``Inner.predicate, ``Inventory.ScopeForm.inner, ``Inventory.WithScope.inner,
            ``Inventory.ScopeFuel.inner, ``Inventory.InnerFuel.advance, ``Inventory.inner_loop,
            ``Inventory.Targets.inner_fields, ``Inventory.inner_fuel, ``Inventory.inner_terms,
            ``Inventory.inner_reads, ``Witness.Links.excludes_direct, ``Witness.Shadow.wraps,
            ``Witness.Shadow.forms, ``Witness.Shadow.valid, ``Witness.Shadow.outside,
            ``Witness.Shadow.comparison, ``Witness.Shadow.recordings,
            ``Inventory.complete_inner, ``Witness.Shadow.family, ``Witness.Shadow.complete,
            ``Many.of_inner, ``Many.Layer.derive, ``Many.Tree.derive, ``Many.inputs,
            ``Many.Layer.ranges, ``Many.Test.ranges, ``Many.Tree.ranges, ``Many.ranges,
            ``Many.push, ``Many.Layer.probe, ``Many.Layer.runs, ``Many.Layer.lookups,
            ``Many.Test.run, ``Many.Checked.visit, ``Many.advance, ``Many.Layer.translate,
            ``Many.Test.translate, ``Many.Checked.translate, ``Many.predicate,
            ``Inventory.InnerForm.many, ``Inventory.WithInner.many, ``Inventory.InnerFuel.many,
            ``Inventory.ManyFuel.advance, ``Inventory.many_loop,
            ``Inventory.Targets.many_fields, ``Inventory.many_fuel, ``Inventory.many_terms,
            ``Inventory.many_reads, ``Witness.Series.prepend, ``Witness.Series.forms,
            ``Witness.Series.valid, ``Witness.Series.outside, ``Witness.Series.comparison,
            ``Witness.Series.recordings, ``Inventory.complete_many, ``Witness.Series.family,
            ``Witness.Series.complete,
            ``Many.Tree.entry, ``Many.Value.traces, ``Many.integer_path, ``Many.copy_lt,
            ``Many.Body.scan, ``Many.Body.traces, ``Many.Tree.bounds, ``Many.Checked.block,
            ``Many.Tree.advance, ``Many.Tree.predicate, ``Inventory.EntryFuel.advance,
            ``Inventory.entry_loop, ``Inventory.Targets.entry_fields, ``Inventory.entry_fuel,
            ``Inventory.entry_terms, ``Inventory.entry_reads, ``Inventory.complete_entry,
            ``Witness.Entry.value, ``Witness.Entry.valid, ``Witness.Entry.forms,
            ``Witness.Entry.outside_first, ``Witness.Entry.outside_direct, ``Witness.Entry.refused,
            ``Witness.Entry.shared, ``Witness.Entry.initial_tree, ``Witness.Entry.direct_tree,
            ``Witness.Entry.recordings, ``Witness.Entry.family, ``Witness.Entry.complete,
            ``Copy.group_input, ``Copy.Read.resolve, ``Copy.Demand.integer, ``Copy.demanded,
            ``Copy.local_only, ``Copy.no_first, ``Copy.Read.derive, ``Copy.Body.result,
            ``Copy.Body.derive, ``Copy.Body.entry, ``Copy.Init.ranges, ``Copy.Checked.ranges,
            ``Copy.Checked.bounds, ``Copy.Init.run, ``Copy.Checked.visit, ``Copy.Checked.block,
            ``Copy.Init.translate, ``Copy.Checked.translate, ``Copy.Checked.advance,
            ``Copy.Checked.predicate, ``Inventory.CopyFuel.advance, ``Inventory.copy_loop,
            ``Inventory.Targets.copy_fields, ``Inventory.copy_fuel, ``Inventory.copy_terms,
            ``Inventory.copy_reads, ``Inventory.complete_copy, ``Witness.Copies.valid,
            ``Witness.Copies.outside, ``Witness.Copies.refused, ``Witness.Copies.constraint,
            ``Witness.Copies.invariant, ``Witness.Copies.forms, ``Witness.Copies.shadow_breaks,
            ``Witness.Copies.collisions, ``Witness.Copies.unused, ``Witness.Copies.terminal,
            ``Witness.Copies.family, ``Witness.Copies.complete,
            ``Flow.Edge.operands, ``Flow.Use.integer, ``Flow.Need.integer, ``Flow.demanded,
            ``Flow.Value.derive, ``Flow.Body.result, ``Flow.Body.derive, ``Flow.Body.entry,
            ``Inventory.CopyForm.demand, ``Inventory.WithCopy.demand, ``Inventory.CopyFuel.demand,
            ``Inventory.DemandFuel.advance, ``Inventory.demand_loop,
            ``Inventory.Targets.demand_fields, ``Inventory.demand_fuel, ``Inventory.demand_terms,
            ``Inventory.demand_reads, ``Inventory.complete_demand, ``Witness.Sums.valid,
            ``Witness.Sums.outside, ``Witness.Sums.refused, ``Witness.Sums.passive,
            ``Witness.Sums.beyond_lt, ``Witness.Sums.constraint, ``Witness.Sums.invariant,
            ``Witness.Sums.forms, ``Witness.Sums.family, ``Witness.Sums.complete,
            ``Stack.PathTo.integer, ``Stack.Need.integer, ``Stack.Form.derive, ``Stack.Body.result,
            ``Stack.Body.derive, ``Stack.Body.entry, ``Stack.Trace.ranges, ``Stack.Checked.ranges,
            ``Stack.Checked.bounds, ``Stack.Trace.runs, ``Stack.Trace.lookups, ``Stack.Checked.visit,
            ``Stack.Checked.block, ``Stack.Trace.translate, ``Stack.Checked.translate,
            ``Stack.Checked.advance, ``Stack.Checked.predicate, ``Inventory.DemandForm.stack,
            ``Inventory.WithDemand.stack, ``Inventory.DemandFuel.stack,
            ``Inventory.StackFuel.advance, ``Inventory.stack_loop, ``Inventory.Targets.stack_fields,
            ``Inventory.stack_fuel, ``Inventory.stack_terms, ``Inventory.stack_reads,
            ``Inventory.complete_stack, ``Witness.Frames.valid, ``Witness.Frames.refused,
            ``Witness.Frames.outside, ``Witness.Frames.alternate_valid, ``Witness.Frames.returned,
            ``Witness.Frames.protected_parameter, ``Witness.Frames.inward, ``Witness.Frames.nested,
            ``Witness.Frames.invariant, ``Witness.Frames.forms, ``Witness.Frames.family,
            ``Witness.Frames.complete,
            ``Operands.int_context, ``Operands.Fixed.integer, ``Operands.Value.derive,
            ``Operands.Body.result, ``Operands.Body.derive, ``Operands.Body.entry,
            ``Operands.Trace.ranges, ``Operands.Test.ranges, ``Operands.Init.ranges,
            ``Operands.Checked.ranges, ``Operands.Checked.bounds, ``Operands.Trace.probe,
            ``Operands.Trace.runs, ``Operands.Trace.lookups, ``Operands.Test.run,
            ``Operands.Init.runs, ``Operands.Checked.visit, ``Operands.Checked.block,
            ``Operands.Trace.translate, ``Operands.Test.translate, ``Operands.Init.translate,
            ``Operands.Checked.translate, ``Operands.Checked.advance, ``Operands.Checked.predicate,
            ``Inventory.StackForm.operands, ``Inventory.WithStack.operands,
            ``Inventory.StackFuel.operands, ``Inventory.OperandsFuel.advance,
            ``Inventory.operands_loop, ``Inventory.Targets.operands_fields,
            ``Inventory.operands_fuel, ``Inventory.operands_terms, ``Inventory.operands_reads,
            ``Inventory.complete_operands, ``Witness.Folds.valid, ``Witness.Folds.positions,
            ``Witness.Folds.timing, ``Witness.Folds.refused, ``Witness.Folds.outside,
            ``Witness.Folds.nested, ``Witness.Folds.arithmetic, ``Witness.Folds.demand,
            ``Witness.Folds.invariant, ``Witness.Folds.forms, ``Witness.Folds.family,
            ``Witness.Folds.complete,
            ``Operands.sizes_of, ``Operands.charge, ``Witness.Folds.layer, ``Witness.Folds.old_tree,
            ``Witness.Folds.old_body, ``Witness.Folds.old_stack, ``Joint.Form.derive,
            ``Joint.Body.result, ``Joint.Body.derive, ``Joint.Body.entry, ``Joint.Trace.ranges,
            ``Joint.Test.ranges, ``Joint.Checked.ranges, ``Joint.Checked.bounds, ``Joint.Trace.probe,
            ``Joint.Trace.runs, ``Joint.Trace.lookups, ``Joint.Test.run, ``Joint.Checked.visit,
            ``Joint.Checked.block, ``Joint.Trace.translate, ``Joint.Test.translate,
            ``Joint.Checked.translate, ``Joint.Checked.advance, ``Joint.Checked.predicate,
            ``Inventory.OperandsForm.joint, ``Inventory.WithOperands.joint,
            ``Inventory.OperandsFuel.joint, ``Inventory.JointFuel.advance, ``Inventory.joint_loop,
            ``Inventory.Targets.joint_fields, ``Inventory.joint_fuel, ``Inventory.joint_terms,
            ``Inventory.joint_reads, ``Inventory.complete_joint, ``Witness.Weave.valid,
            ``Witness.Weave.tail_valid, ``Witness.Weave.boundary, ``Witness.Weave.refused,
            ``Witness.Weave.outside, ``Witness.Weave.nested, ``Witness.Weave.arithmetic,
            ``Witness.Weave.enclosing, ``Witness.Weave.invariant, ``Witness.Weave.forms,
            ``Witness.Weave.family, ``Witness.Weave.complete,
            ``Wrapped.Fixed.integer, ``Wrapped.Form.derive, ``Wrapped.Body.result,
            ``Wrapped.Body.derive, ``Wrapped.Body.entry, ``Wrapped.Trace.probeAt,
            ``Wrapped.Trace.probe, ``Wrapped.check_pair, ``Wrapped.arithmetic, ``Wrapped.first_flat,
            ``Wrapped.compare, ``Wrapped.Trace.ranges, ``Wrapped.Test.ranges,
            ``Wrapped.Checked.ranges, ``Wrapped.Checked.bounds, ``Wrapped.Trace.runs,
            ``Wrapped.Trace.lookups, ``Wrapped.Test.run, ``Wrapped.Checked.visit,
            ``Wrapped.Checked.block, ``Wrapped.Trace.translate, ``Wrapped.Test.translate,
            ``Wrapped.Checked.translate, ``Wrapped.Checked.advance, ``Wrapped.Checked.predicate,
            ``Inventory.JointForm.wrapped, ``Inventory.WithJoint.wrapped,
            ``Inventory.JointFuel.wrapped, ``Inventory.WrappedFuel.advance, ``Inventory.wrapped_loop,
            ``Inventory.Targets.wrapped_fields, ``Inventory.wrapped_fuel, ``Inventory.wrapped_terms,
            ``Inventory.wrapped_reads, ``Inventory.complete_wrapped, ``Witness.Parens.valid,
            ``Witness.Parens.positions, ``Witness.Parens.boundary, ``Witness.Parens.refused,
            ``Witness.Parens.directions, ``Witness.Parens.outside, ``Witness.Parens.grouped,
            ``Witness.Parens.anchored, ``Witness.Parens.invariant, ``Witness.Parens.forms,
            ``Witness.Parens.family, ``Witness.Parens.complete,
            ``Wrapped.fits_order, ``Wrapped.group_runs, ``Wrapped.restore, ``Wrapped.seen_order,
            ``Wrapped.advance_of, ``Wrapped.predicate_of, ``Grouped.Form.derive,
            ``Grouped.Body.result, ``Grouped.Body.derive, ``Grouped.Body.entry,
            ``Grouped.Trace.ranges, ``Grouped.Test.ranges, ``Grouped.Checked.ranges,
            ``Grouped.Checked.bounds, ``Grouped.Trace.probeAt, ``Grouped.Trace.probe,
            ``Grouped.Trace.runs, ``Grouped.Trace.lookups, ``Grouped.Trace.initializer,
            ``Grouped.Test.run, ``Grouped.Checked.visit, ``Grouped.Checked.block,
            ``Grouped.Trace.translate, ``Grouped.Test.translate, ``Grouped.Checked.translate,
            ``Grouped.Checked.advance, ``Grouped.Checked.predicate, ``Inventory.WrappedForm.grouped,
            ``Inventory.WithWrapped.grouped, ``Inventory.WrappedFuel.grouped,
            ``Inventory.GroupedFuel.advance, ``Inventory.grouped_loop,
            ``Inventory.Targets.grouped_fields, ``Inventory.grouped_fuel, ``Inventory.grouped_terms,
            ``Inventory.grouped_reads, ``Inventory.complete_grouped, ``Witness.Parens.old_tree,
            ``Witness.Parens.old_body, ``Witness.Parens.old_joint, ``Witness.Shadows.valid,
            ``Witness.Shadows.positions, ``Witness.Shadows.boundary, ``Witness.Shadows.timing,
            ``Witness.Shadows.outside, ``Witness.Shadows.arithmetic, ``Witness.Shadows.initializer,
            ``Witness.Shadows.enclosing, ``Witness.Shadows.invariant, ``Witness.Shadows.forms,
            ``Witness.Shadows.family, ``Witness.Shadows.complete,
            ``Anchored.Fixed.integer, ``Anchored.equality, ``Anchored.Body.result,
            ``Anchored.Body.derive, ``Anchored.Body.entry, ``Inventory.GroupedForm.anchored,
            ``Inventory.WithGrouped.anchored, ``Inventory.GroupedFuel.anchored,
            ``Inventory.AnchoredFuel.advance, ``Inventory.anchored_loop,
            ``Inventory.Targets.anchored_fields, ``Inventory.anchored_fuel,
            ``Inventory.anchored_terms, ``Inventory.anchored_reads, ``Inventory.complete_anchored,
            ``Witness.Links.excludes_block, ``Witness.Pivots.valid, ``Witness.Pivots.positions,
            ``Witness.Pivots.boundary, ``Witness.Pivots.selection, ``Witness.Pivots.enumTail,
            ``Witness.Pivots.timing, ``Witness.Pivots.outside, ``Witness.Pivots.outer,
            ``Witness.Pivots.localTail, ``Witness.Pivots.invariant, ``Witness.Pivots.forms,
            ``Witness.Pivots.family, ``Witness.Pivots.complete,
            ``Inference.source_traces, ``Inference.source_checked, ``Inference.of_valid,
            ``Inference.source_steps, ``Inference.reads, ``Inventory.step_of_checked,
            ``Inventory.AnchoredFuel.toStep, ``Inventory.step_loop, ``Inventory.step_terms,
            ``Inventory.anchored_steps, ``Inventory.step_reads, ``Inventory.complete_steps,
            ``Inventory.complete_inferred, ``Witness.Trial.valid, ``Witness.Trial.numeric,
            ``Witness.Trial.constructors, ``Witness.Trial.limits, ``Witness.Trial.inputs,
            ``Witness.Trial.split_inputs, ``Witness.Trial.family, ``Witness.Trial.complete,
            ``Witness.Trial.split,
            ``Variant.tables, ``Variant.Aligned.choose, ``Variant.Bare.select,
            ``Variant.of_expr, ``Variant.enter, ``Variant.Tables.transfer,
            ``Variant.start, ``Variant.record, ``Variant.Trace.runs,
            ``Variant.reads, ``Variant.Reads.transfer, ``Variant.inject,
            ``Variant.Reads.translate, ``Variant.of_scan, ``Variant.Basis.scope,
            ``Variant.Basis.write, ``Variant.Agrees.push, ``Variant.write_names,
            ``Variant.Tail.visit,
            ``Variant.Tail.bounds, ``Variant.preserved, ``Variant.Tail.block,
            ``Variant.outer_fresh, ``Variant.Reads.enclose, ``Variant.of_operand,
            ``Variant.of_equality, ``Variant.of_valid, ``Variant.emit_names,
            ``Variant.Operand.runs,
            ``Witness.Tags.valid, ``Witness.Tags.direction, ``Witness.Tags.traces,
            ``Witness.Tags.erasure, ``Witness.Tags.shadow,
            ``Variant.SameAt.trans, ``Variant.Frame.trans, ``Variant.Frame.widen,
            ``Variant.Frame.refl, ``Variant.Frame.earlier, ``Variant.type_frame,
            ``Variant.write_frame, ``Variant.Operand.frame, ``Variant.SameAt.update,
            ``Variant.SameAt.mark, ``Variant.SameAt.replay, ``Variant.SameAt.type_other,
            ``Variant.SameAt.note_other, ``Variant.SameAt.resolved, ``Variant.SameAt.typed,
            ``Variant.Operand.probe, ``Variant.Input.restrict, ``Variant.Input.after,
            ``Variant.Tail.order, ``Variant.History.transfer, ``Variant.identical,
            ``Variant.Operand.one, ``Variant.pair, ``Variant.Equality.input,
            ``Variant.Frame.suffix, ``Variant.children, ``Variant.Unchanged.trans,
            ``Variant.Equality.advance, ``Variant.Tail.before, ``Variant.Tail.prefix,
            ``Variant.Tail.translate, ``Variant.variant_not_bv, ``Variant.Operand.translate,
            ``Variant.Equality.saved, ``Variant.History.recorded, ``Variant.covered,
            ``Variant.numeric, ``Variant.visit, ``Variant.loop,
            ``Variant.terms, ``Variant.complete, ``Witness.Tags.inputs,
            ``Witness.Tags.complete, ``Witness.Tags.Early.complete,
            ``Variant.same_sort, ``Variant.equality_cases, ``Variant.path_probe,
            ``Variant.Operand.side, ``Variant.pair_of_sides, ``Variant.bool_of_pair,
            ``Variant.numeric_prefix, ``Variant.at_sum, ``Variant.terms_of_visits,
            ``Variant.Deep.Keeps.move, ``Variant.Deep.Region.restrict, ``Variant.Deep.Region.numeric,
            ``Variant.Deep.Keeps.cons, ``Variant.Deep.input_scope, ``Variant.Deep.input_push,
            ``Variant.Deep.strip, ``Variant.Deep.Chain.visit, ``Variant.Deep.Chain.block,
            ``Variant.Deep.Tree.side, ``Variant.Deep.Tree.run, ``Variant.Deep.direct,
            ``Variant.Deep.fresh, ``Variant.Deep.saved, ``Variant.Deep.Region.inner,
            ``Variant.Deep.wrap, ``Variant.Deep.render_side, ``Variant.Deep.join,
            ``Variant.Deep.deriveChain, ``Variant.Deep.deriveTree, ``Variant.Deep.derive,
            ``Variant.Deep.enter_input, ``Variant.Deep.suffix, ``Variant.Deep.predicate,
            ``Variant.Deep.visit, ``Variant.Deep.visits, ``Witness.Tags.Nested.valid,
            ``Witness.Tags.Nested.direction, ``Witness.Tags.Nested.negative, ``Witness.Tags.Nested.captured,
            ``Variant.Deep.complete, ``Witness.Tags.Nested.inputs, ``Witness.Tags.Nested.complete,
            ``Classify.terminal, ``Classify.endpoint, ``Classify.scan_end,
            ``Classify.constructor_tag, ``Classify.path_sort, ``Classify.side_iff,
            ``Classify.path_tail, ``Classify.side_sort, ``Classify.eq_inputs,
            ``Classify.classify_eq, ``Classify.classify, ``Classify.of_previous,
            ``Classify.previous, ``Classify.marked, ``Classify.fields,
            ``Classify.source, ``Classify.cases_iff, ``Witness.Lexical.valid,
            ``Witness.Lexical.coverage, ``Witness.Lexical.falsifier, ``Witness.Lexical.selected,
            ``Witness.Lexical.mixed_refused, ``Witness.Lexical.outside, ``Witness.Lexical.missing_producer,
            ``Classify.complete, ``Witness.Lexical.complete,
            ``Variant.pair_def_rhs, ``Variant.loop_with,
            ``Variant.terms_with, ``Classify.fields_of_actions,
            ``TagLet.Shape.unique, ``TagLet.Shape.excludes,
            ``TagLet.local_sort, ``TagLet.derive,
            ``TagLet.ReadsLocal.move, ``TagLet.probe,
            ``TagLet.one, ``TagLet.compare,
            ``TagLet.ReadsLocal.excludes, ``TagLet.ReadsLocal.lookup,
            ``TagLet.ReadsLocal.no_bv, ``TagLet.render,
            ``TagLet.block, ``TagLet.visit,
            ``TagLet.previous, ``TagLet.cover,
            ``TagLet.visits, ``Witness.TagCopies.copyB,
            ``Witness.TagCopies.valid, ``Witness.TagCopies.shape,
            ``Witness.TagCopies.gain, ``Witness.TagCopies.later,
            ``Witness.TagCopies.refused, ``Witness.TagCopies.reverse_boundary,
            ``TagLet.complete, ``Witness.TagCopies.complete,
            ``Sequential.scan_induction, ``TypedChain.Matches.push,
            ``TypedChain.Matches.atom, ``TypedChain.derivePrefix,
            ``TypedChain.Side.derive, ``TypedChain.equality,
            ``TypedChain.derive, ``Witness.TypedCopies.shape,
            ``Witness.TypedCopies.planned, ``Witness.TypedCopies.selection,
            ``Witness.TypedCopies.boundary],
            fun () => [``Variant.advance_loop, ``TypedChain.replay_scope,
            ``TypedChain.Preserves.restrict, ``TypedChain.Preserves.before,
            ``TypedChain.Output.widen, ``TypedChain.Output.join,
            ``TypedChain.Output.strip, ``TypedChain.Context.restrict,
            ``TypedChain.Context.slot, ``TypedChain.Context.after,
            ``TypedChain.Context.scope, ``TypedChain.Context.push,
            ``TypedChain.local_run, ``TypedChain.Atom.run,
            ``TypedChain.Atom.probe, ``TypedChain.framed,
            ``TypedChain.visit_cons, ``TypedChain.Chain.visit,
            ``TypedChain.Chain.block, ``TypedChain.Operand.length,
            ``TypedChain.Operand.probe, ``TypedChain.returned,
            ``TypedChain.Operand.run, ``TypedChain.framed_close,
            ``TypedChain.order_split, ``TypedChain.two,
            ``TypedChain.pair, ``TypedChain.compared,
            ``TypedChain.Context.enter, ``TypedChain.Read.rebase,
            ``TypedChain.advance, ``TypedChain.previous,
            ``TypedChain.fields, ``TypedChain.step,
            ``TypedChain.front, ``Witness.TypedCopies.coverage,
            ``Witness.TypedCopies.checked,
            ``TypedChain.step_with, ``TypedChain.produced,
            ``TypedChain.Visible.push, ``TypedChain.local_term,
            ``TypedChain.Atom.render, ``TypedChain.Chain.render,
            ``TypedChain.render_return, ``TypedChain.Operand.root,
            ``TypedChain.Operand.render, ``TypedChain.AsTag.unique,
            ``TypedChain.render_equal, ``TypedChain.render_body,
            ``TypedChain.Plan.translated, ``TypedChain.terms,
            ``TypedChain.complete, ``Witness.TypedCopies.complete,
            ``TypedChain.Operand.atDepth, ``TypedChain.Operand.scoped,
            ``TypedChain.Operand.writes_eq, ``TypedChain.advance_chain,
            ``TypedChain.produced_for, ``TypedChain.render_pair,
            ``TypedChain.render_chain, ``TypedChain.Scoped.Form.derive,
            ``TypedChain.Scoped.equality, ``TypedChain.Scoped.derive,
            ``TypedChain.Scoped.prefix_length, ``TypedChain.Scoped.Tree.length,
            ``TypedChain.Scoped.Tree.probe, ``TypedChain.Scoped.framed_unwind,
            ``TypedChain.Scoped.flat, ``TypedChain.Scoped.Tree.run,
            ``TypedChain.Scoped.framed_close, ``TypedChain.Scoped.order_split,
            ``TypedChain.Scoped.two, ``TypedChain.Scoped.pair,
            ``TypedChain.Scoped.compared, ``TypedChain.Scoped.Tree.root,
            ``TypedChain.Scoped.Tree.positive, ``TypedChain.Scoped.inner_depth,
            ``TypedChain.Scoped.Tree.term, ``TypedChain.Scoped.Tree.render,
            ``TypedChain.Scoped.prefix_map, ``TypedChain.Scoped.of_side,
            ``TypedChain.Scoped.lift_shape, ``TypedChain.Scoped.previous,
            ``TypedChain.Scoped.advance, ``TypedChain.Scoped.step,
            ``TypedChain.Scoped.Plan.translated, ``TypedChain.Scoped.terms,
            ``Witness.NestedCopies.shape, ``Witness.NestedCopies.valid,
            ``Witness.NestedCopies.boundary, ``Witness.NestedCopies.coverage,
            ``Witness.NestedCopies.endpoint, ``Witness.NestedCopies.gain,
            ``TypedChain.Scoped.complete, ``Witness.NestedCopies.complete,
            ``TypedChain.Scoped.Tree.prepared, ``TypedChain.Scoped.two_ready,
            ``TypedChain.Scoped.pair_ready, ``TypedChain.Scoped.compare_ready,
            ``TypedChain.advance_block, ``TypedChain.Branch.scan,
            ``TypedChain.Branch.Form.derive, ``TypedChain.Branch.equality,
            ``TypedChain.Branch.derive, ``TypedChain.Branch.Spine.perm,
            ``TypedChain.Branch.Value.perm, ``TypedChain.Branch.Plan.perm,
            ``TypedChain.Branch.replay_append, ``TypedChain.Branch.Spine.visit,
            ``TypedChain.Branch.Spine.block, ``TypedChain.Branch.Value.probe,
            ``TypedChain.Branch.Value.run, ``TypedChain.Branch.Value.prepared,
            ``TypedChain.Branch.framed_close, ``TypedChain.Branch.compared,
            ``TypedChain.Branch.advance, ``TypedChain.Branch.Spine.render,
            ``TypedChain.Branch.term, ``TypedChain.Branch.Value.root,
            ``TypedChain.Branch.Value.render, ``TypedChain.Branch.render_pair,
            ``TypedChain.Branch.render_body, ``TypedChain.Branch.previous,
            ``TypedChain.Branch.step, ``TypedChain.Branch.Plan.translated,
            ``TypedChain.Branch.terms, ``Witness.Initializers.key_form,
            ``Witness.Initializers.shape, ``Witness.Initializers.valid,
            ``Witness.Initializers.boundary, ``Witness.Initializers.coverage,
            ``Witness.Initializers.path_first, ``Witness.Initializers.outside,
            ``Witness.Initializers.gain, ``Witness.Initializers.split_init,
            ``Witness.Initializers.terminal, ``Witness.Initializers.inside,
            ``Witness.Initializers.path, ``Witness.Initializers.localMark,
            ``Witness.Initializers.qualified, ``Witness.Initializers.key_order,
            ``Witness.Initializers.order, ``Witness.Initializers.order_of_plan,
            ``TypedChain.Branch.complete, ``Witness.Initializers.complete,
            ``TypedChain.path_atom, ``TypedChain.visit_literal_cons,
            ``TypedChain.Scoped.Prepared.equip, ``TypedChain.Scoped.two_with,
            ``TypedChain.Scoped.pair_with, ``TypedChain.Scoped.compare_with,
            ``TypedChain.Branch.Spine.line, ``TypedChain.Branch.Value.tree,
            ``TypedChain.Branch.Line.perm, ``TypedChain.Branch.Tree.perm,
            ``TypedChain.Branch.Integers.enter, ``TypedChain.Branch.after_bind,
            ``TypedChain.Branch.Entry.run, ``TypedChain.Branch.Line.visit,
            ``TypedChain.Branch.Line.block, ``TypedChain.Branch.Tree.probe,
            ``TypedChain.Branch.Tree.run, ``TypedChain.Branch.Tracks.push,
            ``TypedChain.Branch.scan_mixed, ``TypedChain.Branch.Equal.pairOf,
            ``TypedChain.Branch.Allowed.derive, ``TypedChain.Branch.mixed_equality,
            ``TypedChain.Branch.schedule, ``TypedChain.Branch.Schedule.perm,
            ``TypedChain.Branch.Tree.equipped, ``TypedChain.Branch.compared_line,
            ``TypedChain.Branch.advance_line, ``TypedChain.Branch.Bound.push,
            ``TypedChain.Branch.Entry.render, ``TypedChain.Branch.Line.render,
            ``TypedChain.Branch.tree_term, ``TypedChain.Branch.Tree.root,
            ``TypedChain.Branch.Tree.render, ``TypedChain.Branch.render_equality,
            ``TypedChain.Branch.render_line, ``TypedChain.Branch.include_previous,
            ``TypedChain.Branch.mixed_step, ``TypedChain.Branch.Schedule.translated,
            ``TypedChain.Branch.mixed_terms, ``Witness.Interleave.shape,
            ``Witness.Interleave.valid, ``Witness.Interleave.boundary,
            ``Witness.Interleave.wrong_sort, ``Witness.Interleave.coverage,
            ``Witness.Interleave.prefix_tail, ``Witness.Interleave.split,
            ``Witness.Interleave.not_number, ``Witness.Interleave.outside,
            ``Witness.Interleave.gain, ``Witness.Interleave.next_entry,
            ``Witness.Interleave.tail, ``Witness.Interleave.path,
            ``Witness.Interleave.inside, ``Witness.Interleave.qualified_init,
            ``Witness.Interleave.hit_init, ``Witness.Interleave.num_init,
            ``Witness.Interleave.literal_init, ``Witness.Interleave.order,
            ``TypedChain.Branch.mixed_complete, ``Witness.Interleave.complete,
            ``Witness.Interleave.restored,
            ``TypedChain.Branch.Walk.line, ``TypedChain.Branch.Line.atTail,
            ``TypedChain.Branch.Entry.perm, ``TypedChain.Branch.Line.visitFlags,
            ``TypedChain.Branch.Line.blockFlags, ``TypedChain.Branch.Entry.checked,
            ``TypedChain.Branch.Returns.endpoint, ``TypedChain.Branch.Checks.executes,
            ``TypedChain.Branch.Series.map, ``TypedChain.Branch.Allowed.blocks,
            ``TypedChain.Branch.Interleaved.blocks, ``TypedChain.Branch.basic,
            ``TypedChain.Branch.scanWith, ``TypedChain.Branch.numeric,
            ``TypedChain.Branch.Side.deriveWith, ``TypedChain.Branch.equalityWith,
            ``TypedChain.Branch.scheduleWith, ``TypedChain.Branch.Line.renderWith,
            ``TypedChain.Branch.include_mixed, ``TypedChain.Branch.block_step,
            ``TypedChain.Branch.block_terms, ``Witness.IntScope.shape,
            ``Witness.IntScope.valid, ``Witness.IntScope.flags,
            ``Witness.IntScope.boundary, ``Witness.IntScope.coverage,
            ``Witness.IntScope.outside, ``Witness.IntScope.last_site,
            ``Witness.IntScope.no_group, ``Witness.IntScope.gain,
            ``Witness.IntScope.endpoint, ``Witness.IntScope.intBlock,
            ``Witness.IntScope.intGroup, ``Witness.IntScope.order,
            ``TypedChain.Branch.blocks_complete, ``Witness.IntScope.complete,
            ``TypedChain.Branch.number_block, ``TypedChain.Branch.path_tags,
            ``TypedChain.Branch.tag_block, ``TypedChain.Branch.equalityBy,
            ``TypedChain.Branch.scheduleBy, ``TypedChain.Branch.prefix_series,
            ``TypedChain.Branch.recognized_series, ``TypedChain.Branch.class_cases,
            ``TypedChain.Branch.prefix_binding, ``TypedChain.Branch.Numeric.classified,
            ``TypedChain.Branch.Series.classified, ``TypedChain.Branch.Side.classified,
            ``TypedChain.Branch.BlockShape.recognized, ``TypedChain.Branch.classified_traces,
            ``TypedChain.Branch.schedule_recognized, ``TypedChain.Branch.include_blocks,
            ``TypedChain.Branch.structural_step, ``TypedChain.Branch.structural_terms,
            ``Witness.Derived.shape, ``Witness.Derived.valid,
            ``Witness.Derived.selection, ``Witness.Derived.boundary,
            ``Witness.Derived.coverage, ``Witness.Derived.outside,
            ``Witness.Derived.first_kind, ``Witness.Derived.excluded,
            ``Witness.Derived.gain, ``Witness.Derived.bareMark,
            ``Witness.Derived.number_order, ``Witness.Derived.order,
            ``TypedChain.Branch.structural_complete, ``Witness.Derived.complete,
            ``Fuel.nest, ``Fuel.descent,
            ``Fuel.suffix, ``Fuel.predicate_bound,
            ``Fuel.step_inputs, ``Fuel.Exact.enough,
            ``Fuel.Exact.short, ``Fuel.at_bool,
            ``Fuel.translate, ``Fuel.pred_run,
            ``Fuel.prepend, ``Fuel.self_run,
            ``Fuel.step_run, ``Fuel.context_plain,
            ``Fuel.pred_exact, ``Fuel.step_exact,
            ``Fuel.selected_pred, ``Fuel.selected_step,
            ``Fuel.selected, ``Witness.FuelCases.depth,
            ``Witness.FuelCases.length, ``Witness.FuelCases.shallow,
            ``Witness.FuelCases.deep, ``Witness.FuelCases.cutoffs,
            ``Witness.FuelCases.inputs, ``Witness.FuelCases.boundaries,
            ``Syntax.SuffixAt.require, ``Guarded.derive,
            ``Guarded.Trace.positions, ``Guarded.push,
            ``Guarded.consume, ``Guarded.Trace.strip,
            ``Guarded.frame, ``Guarded.Trace.run,
            ``Guarded.entries, ``Guarded.ordered,
            ``Guarded.bool_read, ``Guarded.Trace.advance,
            ``Guarded.previous, ``Guarded.prior_action,
            ``Guarded.outside, ``Guarded.fields,
            ``Guarded.advance, ``Guarded.Form.translated,
            ``Guarded.terms, ``Witness.FuelCases.coverage,
            ``Witness.FuelCases.outside, ``Witness.FuelCases.positions,
            ``Guarded.complete, ``Witness.FuelCases.complete,
            ``Syntax.Placed.guardSignature, ``Guarded.Prior.translated,
            ``CompareGuards.previous, ``CompareGuards.key,
            ``CompareGuards.context, ``CompareGuards.derive,
            ``CompareGuards.Plan.range, ``CompareGuards.ordered,
            ``CompareGuards.push, ``CompareGuards.consume,
            ``CompareGuards.Plan.run, ``CompareGuards.Plan.render,
            ``CompareGuards.entry, ``CompareGuards.Recorded.render,
            ``CompareGuards.preserve, ``CompareGuards.Plan.advance,
            ``CompareGuards.fields, ``CompareGuards.advance,
            ``CompareGuards.Post.finish, ``CompareGuards.Final.translated,
            ``CompareGuards.terms, ``Witness.Compare.valid,
            ``Witness.Compare.forms, ``Witness.Compare.coverage,
            ``Witness.Compare.fresh, ``Witness.Compare.outside,
            ``Witness.Compare.positions, ``CompareGuards.complete,
            ``Witness.Compare.selected, ``Witness.Compare.complete,
            ``Scope.Tree.resultAt, ``Scope.Tree.deriveAt,
            ``Scope.Tree.rangesAt, ``Scope.Checked.visitDepth,
            ``Scope.Checked.translateAt, ``CompareGuards.scan,
            ``CompareGuards.fields_of, ``CompareGuards.terms_for,
            ``LocalGuards.previous, ``LocalGuards.Condition.check,
            ``LocalGuards.derive, ``LocalGuards.Guard.range,
            ``LocalGuards.Plan.range, ``LocalGuards.block_run,
            ``LocalGuards.Guard.consume, ``LocalGuards.Plan.run,
            ``LocalGuards.ordered, ``LocalGuards.Guard.render,
            ``LocalGuards.Plan.render, ``LocalGuards.Recorded.render,
            ``LocalGuards.Plan.advance, ``LocalGuards.advance,
            ``LocalGuards.terms, ``Witness.LocalGuard.valid,
            ``Witness.LocalGuard.isolation, ``Witness.LocalGuard.forms,
            ``Witness.LocalGuard.coverage, ``Witness.LocalGuard.fresh,
            ``Witness.LocalGuard.outside, ``Witness.LocalGuard.positions,
            ``Witness.Compare.selectedWith, ``LocalGuards.complete,
            ``Witness.LocalGuard.complete,
            ``BoolTail.previous, ``BoolTail.Formula.derive,
            ``BoolTail.Tree.derive, ``BoolTail.Formula.ranges,
            ``BoolTail.Tree.ranges, ``BoolTail.conjunction,
            ``BoolTail.Formula.probe, ``BoolTail.Formula.runs,
            ``BoolTail.Checked.visitDepth, ``BoolTail.atBool,
            ``BoolTail.Formula.translate, ``BoolTail.Checked.translateAt,
            ``LocalGuards.Boolean.previous, ``LocalGuards.Boolean.liftChecked,
            ``LocalGuards.Boolean.liftGuard, ``LocalGuards.Boolean.liftPlan,
            ``LocalGuards.Boolean.Condition.check, ``LocalGuards.Boolean.derive,
            ``LocalGuards.Boolean.Guard.range, ``LocalGuards.Boolean.Plan.range,
            ``LocalGuards.Boolean.block_run, ``LocalGuards.Boolean.Guard.consume,
            ``LocalGuards.Boolean.Plan.run, ``LocalGuards.Boolean.Guard.render,
            ``LocalGuards.Boolean.Plan.render, ``LocalGuards.Recorded.renderFormula,
            ``LocalGuards.Boolean.Plan.advance, ``LocalGuards.Family.advance,
            ``LocalGuards.Family.terms, ``LocalGuards.Boolean.terms,
            ``Witness.BoolGuard.valid, ``Witness.BoolGuard.operand_sort,
            ``Witness.BoolGuard.forms, ``Witness.BoolGuard.coverage,
            ``Witness.BoolGuard.fresh, ``Witness.BoolGuard.outside,
            ``Witness.BoolGuard.positions, ``LocalGuards.Family.complete,
            ``LocalGuards.Boolean.complete, ``Witness.BoolGuard.complete,
            ``FlagTail.Use.depth, ``FlagTail.Suffix.derive,
            ``FlagTail.Tree.derive, ``FlagTail.Use.ranges,
            ``FlagTail.Suffix.ranges, ``FlagTail.Tree.ranges,
            ``FlagTail.Live.push, ``FlagTail.Use.run,
            ``FlagTail.Suffix.visit, ``FlagTail.Checked.visitDepth,
            ``FlagTail.Flags.push, ``FlagTail.Use.translate,
            ``FlagTail.Suffix.translate, ``FlagTail.Checked.translateAt,
            ``LocalGuards.Flags.previous, ``LocalGuards.Flags.liftGuard,
            ``LocalGuards.Flags.liftPlan, ``LocalGuards.Flags.Condition.check,
            ``LocalGuards.Flags.derive, ``LocalGuards.Flags.Guard.range,
            ``LocalGuards.Flags.Plan.range, ``LocalGuards.Flags.block_run,
            ``LocalGuards.Flags.Guard.consume, ``LocalGuards.Flags.Plan.run,
            ``LocalGuards.Flags.Guard.render, ``LocalGuards.Flags.Plan.render,
            ``LocalGuards.Recorded.renderFlags, ``LocalGuards.Flags.Plan.advance,
            ``LocalGuards.Engine.advance, ``LocalGuards.Engine.terms,
            ``LocalGuards.Flags.terms, ``Witness.FlagGuard.direct,
            ``Witness.FlagGuard.valid, ``Witness.FlagGuard.sorts,
            ``Witness.FlagGuard.forms, ``Witness.FlagGuard.coverage,
            ``Witness.FlagGuard.fresh, ``Witness.FlagGuard.outside,
            ``Witness.FlagGuard.positions, ``LocalGuards.Engine.complete,
            ``LocalGuards.Flags.complete, ``Witness.FlagGuard.complete,
            ``ScalarExport.characters, ``ScalarExport.primary_read,
            ``ScalarExport.control_read, ``ScalarExport.decode_of_read,
            ``ScalarExport.exact_export, ``ScalarExport.decode_utf8,
            ``ScalarExport.exact_bytes, ``ScalarExport.graph_eq,
            ``ScalarExport.request_injective, ``ScalarExport.request_iff,
            ``ScalarExport.no_swap, ``ScalarExport.distinct,
            ``ScalarExport.selected,
            ``BoolTail.ByLookup.stop, ``BoolTail.ByLookup.conjunction,
            ``FlagTail.readFlag, ``FlagTail.visitFlag,
            ``LinkTail.Formula.depth, ``LinkTail.Suffix.derive,
            ``LinkTail.Tree.derive, ``LinkTail.Formula.ranges,
            ``LinkTail.Suffix.ranges, ``LinkTail.Tree.ranges,
            ``LinkTail.Formula.probe, ``LinkTail.equality,
            ``LinkTail.Formula.runs, ``LinkTail.Formula.run,
            ``LinkTail.Suffix.visit, ``LinkTail.Checked.visitDepth,
            ``LinkTail.Formula.translate, ``LinkTail.Suffix.translate,
            ``LinkTail.Checked.translateAt, ``LocalGuards.Links.previous,
            ``LocalGuards.Links.liftGuard, ``LocalGuards.Links.liftPlan,
            ``LocalGuards.Links.Condition.check, ``LocalGuards.Links.derive,
            ``LocalGuards.Links.Guard.range, ``LocalGuards.Links.Plan.range,
            ``LocalGuards.Links.block_run, ``LocalGuards.Links.Guard.consume,
            ``LocalGuards.Links.Plan.run, ``LocalGuards.Links.Guard.render,
            ``LocalGuards.Links.Plan.render, ``LocalGuards.Recorded.renderLinks,
            ``LocalGuards.Links.Plan.advance, ``LocalGuards.Driver.advance,
            ``LocalGuards.Driver.terms, ``LocalGuards.Links.terms,
            ``Witness.LinkGuard.valid, ``Witness.LinkGuard.rejected,
            ``Witness.LinkGuard.forms, ``Witness.LinkGuard.cover,
            ``Witness.LinkGuard.coverage, ``Witness.LinkGuard.equalityOrder,
            ``Witness.LinkGuard.groupedInput, ``Witness.LinkGuard.fresh,
            ``Witness.LinkGuard.outside, ``Witness.LinkGuard.positions,
            ``LocalGuards.Driver.complete, ``LocalGuards.Links.complete,
            ``Witness.LinkGuard.complete,
            ``DualTail.push_hit, ``DualTail.number,
            ``DualTail.test, ``DualTail.number_depth,
            ``DualTail.Value.depth, ``DualTail.Chain.derive,
            ``DualTail.Tree.derive, ``DualTail.Value.ranges,
            ``DualTail.Chain.ranges, ``DualTail.Tree.ranges,
            ``DualTail.Live.push, ``DualTail.Live.numbers,
            ``DualTail.Value.boolean, ``DualTail.Chain.visit,
            ``DualTail.Checked.visitDepth, ``DualTail.Env.push,
            ``DualTail.Env.numbers, ``DualTail.Value.translate,
            ``DualTail.Chain.translate, ``DualTail.Checked.translateAt,
            ``LocalGuards.Blend.previous, ``LocalGuards.Blend.liftGuard,
            ``LocalGuards.Blend.liftPlan, ``LocalGuards.Blend.Condition.check,
            ``LocalGuards.Blend.derive, ``LocalGuards.Blend.Guard.range,
            ``LocalGuards.Blend.Plan.range, ``LocalGuards.Blend.block_run,
            ``LocalGuards.Blend.Guard.consume, ``LocalGuards.Blend.Plan.run,
            ``LocalGuards.Blend.Guard.render, ``LocalGuards.Blend.Plan.render,
            ``LocalGuards.Recorded.renderBlend, ``LocalGuards.Blend.Plan.advance,
            ``LocalGuards.Execution.advance, ``LocalGuards.Execution.terms,
            ``LocalGuards.Blend.terms, ``Witness.LinkGuard.unstep,
            ``Witness.LinkGuard.pairMark, ``Witness.BlendGuard.valid,
            ``Witness.BlendGuard.rejected, ``Witness.BlendGuard.forms,
            ``Witness.BlendGuard.cover, ``Witness.BlendGuard.coverage,
            ``Witness.BlendGuard.fresh, ``Witness.BlendGuard.reverseInput,
            ``Witness.BlendGuard.outside, ``Witness.BlendGuard.positions,
            ``LocalGuards.Execution.complete, ``LocalGuards.Blend.complete,
            ``Witness.BlendGuard.complete,
            ``LinkTail.equalityBy, ``Fusion.Formula.lift,
            ``Fusion.Value.lift, ``Fusion.Chain.lift,
            ``Fusion.Formula.depth, ``Fusion.Value.depth,
            ``Fusion.Chain.derive, ``Fusion.Tree.derive,
            ``Fusion.Formula.ranges, ``Fusion.Value.ranges,
            ``Fusion.Chain.ranges, ``Fusion.Tree.ranges,
            ``Fusion.Formula.probes, ``Fusion.Formula.runs,
            ``Fusion.Value.boolean, ``Fusion.Chain.visit,
            ``Fusion.Checked.visitDepth, ``Fusion.Formula.translate,
            ``Fusion.Value.translate, ``Fusion.Chain.translate,
            ``Fusion.Checked.translateAt, ``LocalGuards.Leaves.previous,
            ``LocalGuards.Leaves.liftGuard, ``LocalGuards.Leaves.liftPlan,
            ``LocalGuards.Leaves.Condition.check, ``LocalGuards.Leaves.derive,
            ``LocalGuards.Leaves.Guard.range, ``LocalGuards.Leaves.Plan.range,
            ``LocalGuards.Leaves.block_run, ``LocalGuards.Leaves.Guard.consume,
            ``LocalGuards.Leaves.Plan.run, ``LocalGuards.Leaves.Guard.render,
            ``LocalGuards.Leaves.Plan.render, ``LocalGuards.Recorded.renderLeaves,
            ``LocalGuards.Leaves.Plan.advance, ``LocalGuards.Leaves.terms,
            ``Witness.LeafGuard.valid, ``Witness.LeafGuard.rejected,
            ``Witness.LeafGuard.paired, ``Witness.LeafGuard.forms,
            ``Witness.LeafGuard.cover, ``Witness.LeafGuard.coverage,
            ``Witness.LeafGuard.fresh, ``Witness.LeafGuard.equalityOrder,
            ``Witness.LeafGuard.groupedInput, ``Witness.LeafGuard.outside,
            ``Witness.LeafGuard.positions, ``LocalGuards.Leaves.complete,
            ``Witness.LeafGuard.complete,
            ``Fusion.Side.trace, ``Fusion.Side.depth,
            ``Fusion.Side.ranges, ``Witness.SideGuard.valid,
            ``Witness.SideGuard.rejected, ``Witness.SideGuard.fresh,
            ``Witness.SideGuard.coverage, ``Witness.SideGuard.positions,
            ``Witness.SideGuard.equalityOrder, ``Witness.SideGuard.nestedInput,
            ``Witness.LeafGuard.finish, ``Witness.SideGuard.complete,
            ``Fusion.ungrouped, ``Fusion.Side.unique,
            ``Fusion.Formula.lt_unique, ``Fusion.Side.rangesBoth,
            ``Witness.SideGuard.coverTest, ``Witness.SideGuard.ltMarks,
            ``Witness.SumGuard.valid, ``Witness.SumGuard.rejected,
            ``Witness.SumGuard.fresh, ``Witness.SumGuard.order,
            ``Witness.SumGuard.coverage, ``Witness.SumGuard.positions,
            ``Witness.SumGuard.complete,
            ``Fusion.Side.plain, ``Fusion.Value.numeric,
            ``Fusion.side_of_arithmetic, ``Fusion.lt_of_arithmetic,
            ``Fusion.Chain.prepend, ``Fusion.Chain.of_testAfter,
            ``Witness.LeafGuard.coverNumbers, ``Witness.LeafGuard.oldPrefix,
            ``Witness.LeafGuard.split, ``Witness.LeafGuard.pathMark,
            ``Witness.LeafGuard.prefixMarks, ``Witness.RhsGuard.valid,
            ``Witness.RhsGuard.rejected, ``Witness.RhsGuard.fresh,
            ``Witness.RhsGuard.coverage, ``Witness.RhsGuard.order,
            ``Witness.RhsGuard.positions, ``Witness.RhsGuard.complete,
            ``Fusion.Side.anchor, ``Fusion.Side.context,
            ``Fusion.Side.inner, ``Witness.RhsGuard.arithmeticMarks,
            ``Witness.InnerGuard.valid, ``Witness.InnerGuard.fresh,
            ``Witness.InnerGuard.rejected, ``Witness.InnerGuard.coverage,
            ``Witness.InnerGuard.order, ``Witness.InnerGuard.positions,
            ``Witness.InnerGuard.complete,
            ``Fusion.groupedPair, ``LocalGuards.Leaves.popVisit,
            ``LocalGuards.Leaves.consumeBlock, ``LocalGuards.advanceRecorded,
            ``LocalGuards.Measured.advance, ``LocalGuards.Measured.terms,
            ``LocalGuards.Measured.complete, ``Series.walk_sound,
            ``Series.Spine.size, ``Series.Spine.trace,
            ``Series.Operand.block, ``Series.Operand.pair,
            ``Series.number_sound, ``Series.finish_sound,
            ``Series.inspect_sound, ``Series.Result.size,
            ``Series.Guard.size, ``Series.Result.range,
            ``Series.Spine.range, ``Series.Guard.range,
            ``Series.Result.run, ``Series.Spine.visit,
            ``Series.Result.translate, ``Series.Spine.translate,
            ``Series.derive, ``Series.Plan.range,
            ``Series.Guard.consume, ``Series.Plan.run,
            ``Series.Guard.render, ``Series.Plan.render,
            ``Series.Plan.advance, ``Series.Plan.finish,
            ``Series.conditions, ``Series.Plan.exact,
            ``Witness.SeriesGuard.cover, ``Witness.SeriesGuard.valid,
            ``Witness.SeriesGuard.order, ``Witness.SeriesGuard.missed,
            ``Witness.SeriesGuard.rejected, ``Witness.SeriesGuard.finish,
            ``Witness.SeriesGuard.complete,
            ``Series.Scanner.derive, ``Series.Scanner.Plan.range,
            ``Series.Scanner.Plan.run, ``Series.Scanner.Plan.render,
            ``Series.Scanner.Plan.advance, ``Series.Scanner.Plan.finish,
            ``Series.Scanner.conditions, ``Series.Scanner.Plan.exact,
            ``Series.Plan.shared, ``Series.same_cost,
            ``Sorted.Value.flag, ``Sorted.choose_sound,
            ``Sorted.walk_sound, ``Sorted.Line.range,
            ``Sorted.push_access, ``Sorted.Line.visit,
            ``Sorted.Line.translate, ``Sorted.Line.size,
            ``Sorted.Numeric.direct, ``Sorted.Numeric.probe,
            ``Sorted.Numeric.old, ``Sorted.group_runs,
            ``Sorted.Line.enclosed, ``Sorted.Numeric.block,
            ``Sorted.Numeric.group, ``Sorted.Numeric.pair,
            ``Sorted.number_sound, ``Sorted.comparison,
            ``Sorted.result, ``Sorted.finish_sound,
            ``Sorted.inspect_sound, ``Sorted.Guard.size,
            ``Sorted.Guard.range, ``Sorted.Guard.consume,
            ``Sorted.Guard.render, ``Witness.SortedGuard.cover,
            ``Witness.SortedGuard.valid, ``Witness.SortedGuard.missed,
            ``Witness.SortedGuard.outside, ``Witness.SortedGuard.order,
            ``Witness.SortedGuard.rejected, ``Witness.SortedGuard.finish,
            ``Witness.SortedGuard.complete, ``Witness.SeriesGuard.same_analysis,
            ``Sorted.Initializers.walk_sound, ``Sorted.Initializers.number_sound,
            ``Sorted.Initializers.finish_sound, ``Sorted.Initializers.inspect_sound,
            ``LinkTail.Formula.nodes, ``Sorted.formula_sound,
            ``Sorted.formula_value, ``Sorted.pickFormula_sound,
            ``Sorted.keep_pick, ``Sorted.keep_walk,
            ``Sorted.keep_number, ``Sorted.keep_finish,
            ``Sorted.keep_inspect, ``Sorted.analysis_of,
            ``Sorted.coverage_of, ``Sorted.keep_analysis,
            ``Sorted.keep_coverage, ``Witness.FormulaGuard.valid,
            ``Witness.FormulaGuard.missed, ``Witness.FormulaGuard.outside,
            ``Witness.FormulaGuard.order, ``Witness.FormulaGuard.rejected,
            ``Witness.FormulaGuard.complete,
            ``Sorted.lessThan, ``Sorted.walk_of,
            ``Sorted.number_of, ``Sorted.finish_of,
            ``Sorted.inspect_of, ``Sorted.comparisonInit_sound,
            ``Sorted.pickComparison_sound, ``Sorted.formula_numbers,
            ``Sorted.formula_pick_kept, ``Sorted.layer_pick_kept,
            ``Sorted.comparison_inspect, ``Sorted.comparison_analysis,
            ``Sorted.comparison_coverage, ``Witness.CompareInit.valid,
            ``Witness.CompareInit.missed, ``Witness.CompareInit.outside,
            ``Witness.CompareInit.order, ``Witness.CompareInit.second_layer,
            ``Witness.CompareInit.rejected, ``Witness.CompareInit.complete,
            ``LinkTail.equalityAt, ``LinkTail.negBy,
            ``LinkTail.groupBy, ``Sorted.operand15,
            ``Sorted.formula_pick_of, ``Sorted.Logic.nodes,
            ``Sorted.Logic.ranges, ``Sorted.Logic.probes,
            ``Sorted.Logic.runs, ``Sorted.Logic.translate,
            ``Sorted.Logic.value, ``Sorted.logic_sound,
            ``Sorted.pickLogic_sound, ``Sorted.logical_pick,
            ``Sorted.logical_number, ``Sorted.logical_inspect,
            ``Sorted.logical_analysis, ``Sorted.logical_coverage,
            ``Witness.LogicInit.valid, ``Witness.LogicInit.missed,
            ``Witness.LogicInit.outside, ``Witness.LogicInit.order,
            ``Witness.LogicInit.rejected, ``Witness.LogicInit.complete,
            ``Sorted.compareAt, ``Sorted.compareValue,
            ``Sorted.logicWith_sound, ``Sorted.pickWith_sound,
            ``Sorted.comparison_pick_of, ``Sorted.logic_preserved,
            ``Sorted.Logic.numbers, ``Sorted.equality_pick,
            ``Sorted.equality_number, ``Sorted.equality_inspect,
            ``Sorted.equality_analysis, ``Sorted.equality_coverage,
            ``Witness.EqualityInit.valid, ``Witness.EqualityInit.missed,
            ``Witness.EqualityInit.outside, ``Witness.EqualityInit.order,
            ``Witness.EqualityInit.rejected, ``Witness.EqualityInit.complete,
            ``Sorted.Initializers.inspectWith_sound, ``Sorted.inspectWith_of,
            ``Sorted.Initializers.finalFlag_sound, ``Sorted.Initializers.keep_final,
            ``Sorted.Initializers.final_inspect, ``Sorted.Initializers.final_analysis,
            ``Sorted.Initializers.final_coverage, ``Witness.FinalGuard.valid,
            ``Witness.FinalGuard.missed, ``Witness.FinalGuard.outside,
            ``Witness.FinalGuard.order, ``Witness.FinalGuard.rejected,
            ``Witness.FinalGuard.complete,
            ``Sorted.Line.flagBlock, ``Sorted.LogicTree.nodes,
            ``Sorted.LogicTree.ranges, ``Sorted.LogicTree.probes,
            ``Sorted.LogicTree.runs, ``Sorted.LogicTree.translate,
            ``Sorted.LogicTree.value, ``Sorted.logicAt_sound,
            ``Sorted.Initializers.scopedFlag_sound, ``Sorted.Initializers.scoped_inspect,
            ``Sorted.Initializers.scoped_analysis, ``Sorted.Initializers.scoped_coverage,
            ``Witness.ScopedFlag.valid, ``Witness.ScopedFlag.missed,
            ``Witness.ScopedFlag.outside, ``Witness.ScopedFlag.order,
            ``Witness.ScopedFlag.rejected, ``Witness.ScopedFlag.complete,
            ``Sorted.pickWith_keep, ``Sorted.binding_pick,
            ``Sorted.binding_number, ``Sorted.bindingTail_sound,
            ``Sorted.binding_inspect, ``Sorted.binding_analysis,
            ``Sorted.binding_coverage, ``Witness.ScopedInit.valid,
            ``Witness.ScopedInit.missed, ``Witness.ScopedInit.outside,
            ``Witness.ScopedInit.order, ``Witness.ScopedInit.rejected,
            ``Witness.ScopedInit.complete,
            ``Syntax.SuffixAt.letCons, ``TypedChain.produced_scoped,
            ``LocalGuards.advanceScoped, ``Annotated.shape,
            ``Annotated.scope_write, ``Annotated.resolve,
            ``Annotated.visit_cons, ``Annotated.let_value,
            ``Annotated.location, ``Annotated.scan_step,
            ``Annotated.Line.range, ``Annotated.Line.visit,
            ``Annotated.Line.translate, ``Annotated.Line.size,
            ``Annotated.Guard.size, ``Annotated.Guard.range,
            ``Annotated.Guard.consume, ``Annotated.Guard.render,
            ``Annotated.walk_sound, ``Annotated.sound,
            ``Annotated.walk_keep, ``Annotated.inspect_keep,
            ``Annotated.derive, ``Annotated.Plan.range,
            ``Annotated.Plan.run, ``Annotated.Plan.render,
            ``Annotated.Plan.advance, ``Annotated.Plan.finish,
            ``Annotated.conditions, ``Annotated.Plan.exact,
            ``Annotated.analyze_keep, ``Annotated.coverage_keep,
            ``Annotated.advance, ``Annotated.terms,
            ``Witness.AnnotatedGuard.valid, ``Witness.AnnotatedGuard.missed,
            ``Witness.AnnotatedGuard.outside, ``Witness.AnnotatedGuard.order,
            ``Witness.AnnotatedGuard.rejected, ``Witness.AnnotatedGuard.cover,
            ``Annotated.complete, ``Witness.AnnotatedGuard.finish,
            ``Witness.AnnotatedGuard.complete,
            ``Annotated.ScopedValue.ofValue, ``Annotated.Line.lift,
            ``Annotated.Chain.range, ``Annotated.Chain.visit,
            ``Annotated.Chain.translate, ``Annotated.Chain.size,
            ``Annotated.Guard.lift, ``Annotated.ScopedGuard.size,
            ``Annotated.ScopedGuard.range, ``Annotated.ScopedGuard.consume,
            ``Annotated.ScopedGuard.render, ``Annotated.Chain.block,
            ``Annotated.scan_sound, ``Annotated.leaf_sound,
            ``Annotated.nested_sound, ``Annotated.nested_guard,
            ``Annotated.nested_keep, ``Annotated.analyze_outer,
            ``Annotated.coverage_outer, ``Witness.NestedAnn.valid,
            ``Witness.NestedAnn.missed, ``Witness.NestedAnn.outside,
            ``Witness.NestedAnn.order, ``Witness.NestedAnn.rejected,
            ``Witness.NestedAnn.complete,
            ``BoolTail.ByLookup.Direct.restrict, ``BoolTail.ByLookup.Flat.restrict,
            ``BoolTail.ByLookup.stopIf, ``BoolTail.ByLookup.conjunctionIf,
            ``LinkTail.equalityIf, ``LinkTail.negIf,
            ``LinkTail.groupIf, ``Annotated.Chain.flagBlock,
            ``Annotated.Formula.nodes, ``Annotated.Formula.ranges,
            ``Annotated.Formula.probes, ``Annotated.Formula.runs,
            ``Annotated.Formula.translate, ``Annotated.Formula.value,
            ``Annotated.operators_sound, ``Annotated.formula_sound,
            ``Annotated.formula_guard, ``Annotated.formula_keep,
            ``Annotated.analyze_blocks, ``Annotated.coverage_blocks,
            ``Witness.AnnOps.valid, ``Witness.AnnOps.missed,
            ``Witness.AnnOps.outside, ``Witness.AnnOps.order,
            ``Witness.AnnOps.rejected, ``Witness.AnnOps.complete,
            ``Wrapped.check_pairIf, ``Sorted.Numeric.input,
            ``Sorted.compareAtIf, ``Sorted.translateComparison,
            ``Annotated.Chain.numBlock, ``Annotated.numberAt_sound,
            ``Annotated.compareValue, ``Annotated.numericPair_sound,
            ``Annotated.operatorsWith_sound, ``Annotated.comparison_sound,
            ``Annotated.compare_guard, ``Annotated.compare_keep,
            ``Annotated.analyze_operators, ``Annotated.coverage_operators,
            ``Witness.AnnCmp.valid, ``Witness.AnnCmp.missed,
            ``Witness.AnnCmp.outside, ``Witness.AnnCmp.order,
            ``Witness.AnnCmp.rejected, ``Witness.AnnCmp.complete,
            ``LocalTail.Lookup.more_flatIf, ``LocalTail.Lookup.longerIf,
            ``Wrapped.arithmeticIf, ``Wrapped.first_flatIf,
            ``Sorted.Numeric.restrict, ``Sorted.NumericIf.forget,
            ``Sorted.NumericIf.probe, ``Sorted.group_runsIf,
            ``Sorted.NumericIf.group, ``Sorted.NumericIf.pair,
            ``Annotated.Chain.arithmetic, ``Annotated.arithmetic_operand,
            ``Annotated.arithmetic_sound, ``Annotated.pairBy_sound,
            ``Annotated.operatorsBy_sound, ``Annotated.pickWith_sound,
            ``Annotated.arithmeticPick_sound, ``Annotated.arithmetic_guard,
            ``Annotated.arithmetic_keep, ``Annotated.analyze_comparisons,
            ``Annotated.coverage_comparisons, ``Witness.AnnArith.valid,
            ``Witness.AnnArith.missed, ``Witness.AnnArith.outside,
            ``Witness.AnnArith.order, ``Witness.AnnArith.rejected,
            ``Witness.AnnArith.complete,
            ``Annotated.arithmetic_value, ``Annotated.typedPick_sound,
            ``Annotated.typed_guard, ``Annotated.typed_keep,
            ``Annotated.analyze_arithmetic, ``Annotated.coverage_arithmetic,
            ``Witness.NumInit.valid, ``Witness.NumInit.missed,
            ``Witness.NumInit.outside, ``Witness.NumInit.order,
            ``Witness.NumInit.rejected, ``Witness.NumInit.complete,
            ``Annotated.ScopedGuard.value, ``Annotated.ScopedValue.consume,
            ``Annotated.ScopedValue.render, ``Annotated.root_guard,
            ``Annotated.root_keep, ``Annotated.analyze_typed,
            ``Annotated.coverage_typed, ``Witness.RootFlag.valid,
            ``Witness.RootFlag.missed, ``Witness.RootFlag.outside,
            ``Witness.RootFlag.order, ``Witness.RootFlag.rejected,
            ``Witness.RootFlag.complete,
            ``Annotated.ArithmeticCoverage.Tree.weaken,
            ``Annotated.ArithmeticCoverage.Body.recognized,
            ``Annotated.ArithmeticCoverage.Tree.recognized,
            ``Annotated.ArithmeticCoverage.Tree.checked,
            ``Annotated.ArithmeticCoverage.atom_picks,
            ``Annotated.ArithmeticCoverage.Tree.comparison,
            ``Annotated.ArithmeticCoverage.Tree.operators,
            ``Annotated.ArithmeticCoverage.Tree.picked,
            ``Annotated.ArithmeticCoverage.Example.mixed,
            ``Annotated.ArithmeticCoverage.Example.comparison,
            ``Annotated.ArithmeticCoverage.Example.controls,
            ``Annotated.ArithmeticCoverage.typed_atoms,
            ``Annotated.ArithmeticCoverage.Tree.typedInitializer,
            ``Annotated.ArithmeticCoverage.Tree.typedComparison,
            ``Annotated.ArithmeticCoverage.Example.typedComparison,
            ``Annotated.ArithmeticCoverage.Example.typedScan,
            ``Annotated.ArithmeticCoverage.Example.typedControls,
            ``Witness.ArithmeticLimit.placed,
            ``Witness.ArithmeticLimit.located,
            ``Witness.ArithmeticLimit.operand,
            ``Witness.ArithmeticLimit.recognized,
            ``Witness.ArithmeticLimit.controls,
            ``ReceiverGuards.annotated,
            ``ReceiverGuards.comparisons,
            ``ReceiverGuards.budget_bound,
            ``ReceiverGuards.budget_annotated,
            ``ReceiverGuards.Head.exact,
            ``ReceiverGuards.Plan.exact,
            ``ReceiverGuards.derive,
            ``ReceiverGuards.Head.range,
            ``ReceiverGuards.Head.consume,
            ``ReceiverGuards.Head.render,
            ``ReceiverGuards.Plan.visit,
            ``ReceiverGuards.Plan.advance,
            ``ReceiverGuards.Plan.finish,
            ``ReceiverGuards.advance,
            ``ReceiverGuards.complete,
            ``Witness.ReceiverGuard.valid,
            ``Witness.ReceiverGuard.forms,
            ``Witness.ReceiverGuard.coverage,
            ``Witness.ReceiverGuard.active,
            ``Witness.ReceiverGuard.outside,
            ``Witness.ReceiverGuard.order,
            ``Witness.ReceiverGuard.rejected,
            ``Witness.ReceiverGuard.complete,
            ``ReceiverConjunction.GuardTree.ranges,
            ``ReceiverConjunction.GuardTree.runs,
            ``ReceiverConjunction.GuardTree.render,
            ``ReceiverConjunction.GuardTree.consume,
            ``ReceiverConjunction.GuardTree.visit,
            ``ReceiverConjunction.GuardTree.complete,
            ``Witness.ReceiverConjunction.original,
            ``Witness.ReceiverConjunction.localTree,
            ``Witness.ReceiverConjunction.testTree,
            ``Witness.ReceiverConjunction.tree,
            ``Witness.ReceiverConjunction.valid,
            ``Witness.ReceiverConjunction.active,
            ``Witness.ReceiverConjunction.outside,
            ``Witness.ReceiverConjunction.rejected,
            ``Witness.ReceiverConjunction.recording,
            ``Witness.ReceiverConjunction.complete,
            ``ReceiverConjunction.GuardTree.height,
            ``ReceiverConjunction.Sequence.derive,
            ``ReceiverConjunction.Sequence.bound,
            ``ReceiverConjunction.Sequence.visit,
            ``ReceiverConjunction.Sequence.complete,
            ``Witness.GuardSequence.sequence,
            ``Witness.GuardSequence.valid,
            ``Witness.GuardSequence.outside,
            ``Witness.GuardSequence.rejected,
            ``Witness.GuardSequence.complete,
            ``ReceiverConjunction.suffix_chain,
            ``Witness.GuardSequence.other_headers,
            ``Witness.GuardBinding.sequence,
            ``Witness.GuardBinding.valid,
            ``Witness.GuardBinding.outside,
            ``Witness.GuardBinding.rejected,
            ``Witness.GuardBinding.complete,
            ``ActionScope.Plan.derive,
            ``ActionScope.Plan.range,
            ``ActionScope.analyze_sound,
            ``ActionScope.Plan.check,
            ``ActionScope.Plan.render,
            ``ActionScope.complete,
            ``Witness.ActionLocals.schedule,
            ``Witness.ActionLocals.valid,
            ``Witness.ActionLocals.outside,
            ``Witness.ActionLocals.rejected,
            ``Witness.ActionLocals.complete,
            ``ActionScope.Plan.bind,
            ``ActionScope.Plan.analyzed,
            ``Witness.ActionTypes.schedule,
            ``Witness.ActionTypes.valid,
            ``Witness.ActionTypes.rejected,
            ``Witness.ActionTypes.complete,
            ``ActionScope.derive,
            ``ActionScope.Steps.analyzed,
            ``ActionScope.keep,
            ``Witness.ActionField.schedule,
            ``Witness.ActionField.gain,
            ``Witness.ActionField.valid,
            ``Witness.ActionField.rejected,
            ``Witness.ActionField.complete,
            ``ActionScope.keep_forward,
            ``Witness.ActionField.ordered_schedule,
            ``Witness.ActionField.reverse_gain,
            ``Witness.ActionField.ordered_valid,
            ``Witness.ActionField.ordered_rejected,
            ``Witness.ActionField.ordered_complete,
            ``ActionScope.keep_less,
            ``Witness.ActionField.comparison_schedule,
            ``Witness.ActionField.equality_gain,
            ``Witness.ActionField.comparison_valid,
            ``Witness.ActionField.comparison_rejected,
            ``Witness.ActionField.comparison_complete,
            ``ActionScope.keep_literal,
            ``Witness.ActionField.path_schedule,
            ``Witness.ActionField.path_gain,
            ``Witness.ActionField.path_valid,
            ``Witness.ActionField.path_rejected,
            ``Witness.ActionField.path_hidden,
            ``Witness.ActionField.path_complete,
            ``ActionScope.keep_equality,
            ``Witness.ActionField.pair_schedule,
            ``Witness.ActionField.less_gain,
            ``Witness.ActionField.pair_valid,
            ``Witness.ActionField.pair_rejected,
            ``Witness.ActionField.pair_hidden,
            ``Witness.ActionField.pair_complete,
            ``ActionScope.keep_path,
            ``Witness.ActionField.sum_gain,
            ``Witness.ActionField.sum_schedule,
            ``Witness.ActionField.sum_valid,
            ``Witness.ActionField.sum_rejected,
            ``Witness.ActionField.sum_hidden,
            ``Witness.ActionField.sum_complete,
            ``ActionScope.keep_sum,
            ``Witness.ActionField.receiverSum_gain,
            ``Witness.ActionField.receiverSum_schedule,
            ``Witness.ActionField.receiverSum_valid,
            ``Witness.ActionField.receiverSum_rejected,
            ``Witness.ActionField.receiverSum_hidden,
            ``Witness.ActionField.receiverSum_complete,
            ``ActionScope.keep_ordered,
            ``Witness.ActionField.receiverEq_gain,
            ``Witness.ActionField.receiverOp_schedule,
            ``Witness.ActionField.receiverOp_valid,
            ``Witness.ActionField.receiverOp_rejected,
            ``Witness.ActionField.receiverOp_hidden,
            ``Witness.ActionField.receiverOp_complete,
            ``ActionScope.keep_receiver,
            ``Witness.ActionField.sumEq_gain,
            ``Witness.ActionField.sumOp_schedule,
            ``Witness.ActionField.sumOp_valid,
            ``Witness.ActionField.sumOp_rejected,
            ``Witness.ActionField.sumOp_hidden,
            ``Witness.ActionField.sumOp_complete,
            ``ActionScope.keep_arithmetic,
            ``Witness.ActionField.sums_gain,
            ``Witness.ActionField.sums_schedule,
            ``Witness.ActionField.sums_valid,
            ``Witness.ActionField.sums_rejected,
            ``Witness.ActionField.sums_hidden,
            ``Witness.ActionField.sums_complete,
            ``ActionScope.keep_both,
            ``Witness.ActionField.groups_gain,
            ``Witness.ActionField.groups_schedule,
            ``Witness.ActionField.groups_valid,
            ``Witness.ActionField.groups_rejected,
            ``Witness.ActionField.groups_hidden,
            ``Witness.ActionField.groups_complete,
            ``ActionScope.keep_groups,
            ``Witness.ActionField.innerInt_gain,
            ``Witness.ActionField.innerInt_schedule,
            ``Witness.ActionField.innerInt_valid,
            ``Witness.ActionField.innerInt_rejected,
            ``Witness.ActionField.innerInt_hidden,
            ``Witness.ActionField.innerInt_complete,
            ``ActionScope.keep_inner,
            ``Witness.ActionField.mixedInner_gain,
            ``Witness.ActionField.mixedInner_schedule,
            ``Witness.ActionField.mixedInner_valid,
            ``Witness.ActionField.mixedInner_rejected,
            ``Witness.ActionField.mixedInner_hidden,
            ``Witness.ActionField.mixedInner_complete,
            ``ActionScope.keep_mixed,
            ``Witness.ActionField.nestedTest_gain,
            ``Witness.ActionField.nestedTest_schedule,
            ``Witness.ActionField.nestedTest_valid,
            ``Witness.ActionField.nestedTest_rejected,
            ``Witness.ActionField.nestedTest_hidden,
            ``Witness.ActionField.nestedTest_complete,
            ``ActionScope.keep_field,
            ``Witness.ActionField.negatedTest_gain,
            ``Witness.ActionField.negatedTest_schedule,
            ``Witness.ActionField.negatedTest_valid,
            ``Witness.ActionField.negatedTest_rejected,
            ``Witness.ActionField.negatedTest_hidden,
            ``Witness.ActionField.negatedTest_complete,
            ``ActionScope.keep_neg,
            ``Witness.ActionField.joinedTest_gain,
            ``Witness.ActionField.joinedTest_schedule,
            ``Witness.ActionField.joinedTest_valid,
            ``Witness.ActionField.joinedTest_rejected,
            ``Witness.ActionField.joinedTest_hidden,
            ``Witness.ActionField.joinedTest_complete,
            ``ActionScope.keep_join,
            ``Witness.ActionField.equalTest_gain,
            ``Witness.ActionField.equalTest_schedule,
            ``Witness.ActionField.equalTest_valid,
            ``Witness.ActionField.equalTest_rejected,
            ``Witness.ActionField.equalTest_hidden,
            ``Witness.ActionField.equalTest_complete,
            ``ActionScope.keep_equal,
            ``Witness.ActionField.groupTest_gain,
            ``Witness.ActionField.groupTest_schedule,
            ``Witness.ActionField.groupTest_valid,
            ``Witness.ActionField.groupTest_rejected,
            ``Witness.ActionField.groupTest_hidden,
            ``Witness.ActionField.groupTest_complete,
            ``ActionScope.keep_grouped,
            ``Witness.ActionField.localTest_gain,
            ``Witness.ActionField.localTest_schedule,
            ``Witness.ActionField.localTest_valid,
            ``Witness.ActionField.localTest_rejected,
            ``Witness.ActionField.localTest_hidden,
            ``Witness.ActionField.localTest_complete,
            ``ActionScope.keep_bound,
            ``Witness.ActionField.leafTest_gain,
            ``Witness.ActionField.leafTest_schedule,
            ``Witness.ActionField.leafTest_valid,
            ``Witness.ActionField.leafTest_rejected,
            ``Witness.ActionField.leafTest_hidden,
            ``Witness.ActionField.leafTest_complete,
            ``ActionScope.keep_leaf,
            ``Witness.ActionField.wrapped_gain,
            ``Witness.ActionField.wrapped_schedule,
            ``Witness.ActionField.wrapped_valid,
            ``Witness.ActionField.wrapped_hidden,
            ``Witness.ActionField.wrapped_complete,
            ``ActionScope.keep_operator,
            ``Witness.ActionField.numericBlock_gain,
            ``Witness.ActionField.numericBlock_schedule,
            ``Witness.ActionField.numericBlock_valid,
            ``Witness.ActionField.numericBlock_hidden,
            ``Witness.ActionField.numericBlock_complete,
            ``ActionScope.keep_comparison,
            ``Witness.ActionField.numericInit_gain,
            ``Witness.ActionField.numericInit_schedule,
            ``Witness.ActionField.numericInit_valid,
            ``Witness.ActionField.numericInit_hidden,
            ``Witness.ActionField.numericInit_complete,
            ``ActionScope.keep_nested,
            ``Witness.ActionField.directInit_gain,
            ``Witness.ActionField.directInit_schedule,
            ``Witness.ActionField.directInit_valid,
            ``Witness.ActionField.directInit_hidden,
            ``Witness.ActionField.directInit_complete,
            ``ActionScope.Steps.guard,
            ``ActionScope.keep_guards,
            ``Witness.ActionField.directGuard_gain,
            ``Witness.ActionField.directGuard_schedule,
            ``Witness.ActionField.directGuard_valid,
            ``Witness.ActionField.directGuard_hidden,
            ``Witness.ActionField.directGuard_complete,
            ``ActionScope.keep_roots,
            ``ActionScope.analyze_projection,
            ``Witness.ActionField.projection_gain,
            ``Witness.ActionField.projection_schedule,
            ``Witness.ActionField.projection_wrong,
            ``Witness.ActionField.projection_valid,
            ``Witness.ActionField.projection_complete,
            ``ActionScope.keep_receivers,
            ``Witness.ActionField.adjacent_gain,
            ``Witness.ActionField.adjacent_schedule,
            ``Witness.ActionField.adjacent_wrong,
            ``Witness.ActionField.adjacent_valid,
            ``Witness.ActionField.adjacent_complete,
            ``ActionScope.keep_alias,
            ``ActionScope.analyze_alias,
            ``Witness.ActionField.aliasEq_gain,
            ``Witness.ActionField.aliasEq_schedule,
            ``Witness.ActionField.aliasEq_wrong,
            ``Witness.ActionField.aliasEq_valid,
            ``Witness.ActionField.aliasEq_complete,
            ``ActionScope.keep_literal_alias,
            ``ActionScope.analyze_alias_equality,
            ``Witness.ActionField.flipped_gain,
            ``Witness.ActionField.flipped_schedule,
            ``Witness.ActionField.flipped_wrong,
            ``Witness.ActionField.flipped_valid,
            ``Witness.ActionField.flipped_complete,
            ``ActionScope.keep_grouped_int,
            ``ActionScope.analyze_grouped_int,
            ``Witness.ActionField.groupedInt_gain,
            ``Witness.ActionField.groupedInt_schedule,
            ``Witness.ActionField.groupedInt_wrong,
            ``Witness.ActionField.groupedInt_valid,
            ``Witness.ActionField.groupedInt_complete,
            ``ActionScope.keep_wrapped,
            ``ActionScope.analyze_wrapped,
            ``Witness.ActionField.doubleGroup_gain,
            ``Witness.ActionField.doubleGroup_schedule,
            ``Witness.ActionField.doubleGroup_wrong,
            ``Witness.ActionField.doubleGroup_valid,
            ``Witness.ActionField.doubleGroup_complete,
            ``ActionScope.keep_locals,
            ``ActionScope.analyze_locals,
            ``Witness.ActionField.letGroup_gain,
            ``Witness.ActionField.letGroup_schedule,
            ``Witness.ActionField.letGroup_wrong,
            ``Witness.ActionField.letGroup_valid,
            ``Witness.ActionField.letGroup_complete,
            ``ActionScope.keep_copies,
            ``ActionScope.analyze_copies,
            ``Witness.ActionField.copyGroup_gain,
            ``Witness.ActionField.copyGroup_schedule,
            ``Witness.ActionField.copyGroup_wrong,
            ``Witness.ActionField.copyGroup_valid,
            ``Witness.ActionField.copyGroup_complete,
            ``ActionScope.keep_copyGroups,
            ``ActionScope.analyze_groups,
            ``Witness.ActionField.groupedCopy_gain,
            ``Witness.ActionField.groupedCopy_schedule,
            ``Witness.ActionField.groupedCopy_wrong,
            ``Witness.ActionField.groupedCopy_valid,
            ``Witness.ActionField.groupedCopy_complete,
            ``ActionScope.keep_groupedArithmetic,
            ``Witness.ActionField.sumCopy_gain,
            ``Witness.ActionField.sumCopy_schedule,
            ``Witness.ActionField.sumCopy_wrong,
            ``Witness.ActionField.sumCopy_valid,
            ``Witness.ActionField.sumCopy_complete,
            ``ActionScope.keep_bareArithmetic,
            ``Witness.ActionField.bareSum_gain,
            ``Witness.ActionField.bareSum_schedule,
            ``Witness.ActionField.bareSum_wrong,
            ``Witness.ActionField.bareSum_valid,
            ``Witness.ActionField.bareSum_complete,
            ``ActionScope.keep_fieldArithmetic,
            ``Witness.ActionField.fieldSum_gain,
            ``Witness.ActionField.fieldSum_schedule,
            ``Witness.ActionField.fieldSum_wrong,
            ``Witness.ActionField.fieldSum_valid,
            ``Witness.ActionField.fieldSum_complete,
            ``ActionScope.keep_enclosedFields,
            ``Witness.ActionField.fieldChain_gain,
            ``Witness.ActionField.fieldChain_schedule,
            ``Witness.ActionField.fieldChain_wrong,
            ``Witness.ActionField.fieldChain_valid,
            ``Witness.ActionField.fieldChain_complete,
            ``ActionScope.keep_nestedFields,
            ``Witness.ActionField.fieldLet_gain,
            ``Witness.ActionField.fieldLet_schedule,
            ``Witness.ActionField.fieldLet_wrong,
            ``Witness.ActionField.fieldLet_valid,
            ``Witness.ActionField.fieldLet_complete,
            ``ActionScope.keep_mixedFields,
            ``Witness.ActionField.fieldMixed_gain,
            ``Witness.ActionField.fieldMixed_schedule,
            ``Witness.ActionField.fieldMixed_wrong,
            ``Witness.ActionField.fieldMixed_valid,
            ``Witness.ActionField.fieldMixed_complete,
            ``ActionScope.keep_testedFields,
            ``Witness.ActionField.fieldCompare_gain,
            ``Witness.ActionField.fieldCompare_schedule,
            ``Witness.ActionField.fieldCompare_wrong,
            ``Witness.ActionField.fieldCompare_valid,
            ``Witness.ActionField.fieldCompare_complete,
            ``ActionScope.keep_negatedFields,
            ``Witness.ActionField.fieldNot_gain,
            ``Witness.ActionField.fieldNot_schedule,
            ``Witness.ActionField.fieldNot_wrong,
            ``Witness.ActionField.fieldNot_valid,
            ``Witness.ActionField.fieldNot_complete,
            ``ActionScope.FieldSequence.recognized,
            ``ActionScope.FieldSequence.complete,
            ``Witness.ActionField.siblingSyntax],
      fun () => [``Reuse.selected_headers,
            ``Reuse.layers_bound,
            ``Reuse.Scalar.neg_of_expr,
            ``Reuse.Scalar.group_of_expr,
            ``Reuse.Scalar.conj_of_expr,
            ``Reuse.Scalar.equal_of_expr,
            ``Reuse.operators_neg,
            ``Reuse.operators_group,
            ``Reuse.operators_conj,
            ``Reuse.operators_equal_choice,
            ``Reuse.operators_equal,
            ``Reuse.Scalar.operators,
            ``Reuse.FlagBlock.neg_of_expr,
            ``Reuse.FlagBlock.group_of_expr,
            ``Reuse.FlagBlock.conj_of_expr,
            ``Reuse.FlagBlock.equal_of_expr,
            ``Reuse.Inside.numeric_iff,
            ``Reuse.Inside.picked,
            ``Reuse.numeric_block,
            ``Reuse.numeric_initializer,
            ``Reuse.Sequence.recognized,
            ``Reuse.projection_fields,
            ``Reuse.Sequence.project_of_valid,
            ``Reuse.named_shape,
            ``Reuse.other_headers,
            ``Reuse.fragment_translate,
            ``Reuse.dropped_invariant,
            ``Reuse.Checks.accepted,
            ``Reuse.Checks.boundary],
      fun () => [``Reuse.LiteralLocals.scanned,
            ``Reuse.CopyLocals.scanned,
            ``Reuse.GroupLocals.trees,
            ``Reuse.TreeLocals.scanned,
            ``Reuse.GroupLocals.scanned,
            ``Reuse.FieldTree.info_height,
            ``Reuse.FieldTree.context,
            ``Reuse.FieldTree.combine,
            ``Reuse.FieldLocals.scanned,
            ``Reuse.Sequence.copies_of_valid,
            ``Reuse.Sequence.local_of_valid,
            ``Reuse.LocalTree.height_bound,
            ``Reuse.Sequence.trees_of_valid,
            ``Reuse.Sequence.groups_of_valid,
            ``Reuse.FieldTree.resolved,
            ``Reuse.Sequence.fields_of_valid],
      fun () => [``Reuse.Enclosed.Bounds.original,
            ``Reuse.Enclosed.Bounds.at_limit,
            ``Reuse.Enclosed.Bounds.boundary,
            ``Reuse.Enclosed.Bounds.cost,
            ``Reuse.Enclosed.Layered.original,
            ``Reuse.Enclosed.Layered.distance,
            ``Reuse.Enclosed.Layered.lost_group,
            ``Reuse.Enclosed.Nested.tall_scan,
            ``Reuse.Enclosed.Nested.tall_boundary,
            ``Reuse.Enclosed.Nested.tall_kept,
            ``Reuse.Enclosed.Nested.moved_read,
            ``Reuse.Enclosed.schedule,
            ``Reuse.Enclosed.mixed_kept,
            ``Reuse.Enclosed.mutations,
            ``Reuse.Enclosed.incoming,
            ``Reuse.Enclosed.without_outer,
            ``Reuse.Enclosed.ContextOrder.short_probe,
            ``Reuse.Enclosed.ContextOrder.branch_ok,
            ``Reuse.Enclosed.ContextOrder.bad_writes,
            ``Reuse.Enclosed.schedule_typo,
            ``Reuse.Enclosed.bad_inner,
            ``Reuse.Enclosed.Rename.changed_key,
            ``Reuse.Enclosed.Rename.wrong_key,
            ``Reuse.Enclosed.EarlyReads.rejects,
            ``Reuse.Enclosed.EarlyReads.independent,
            ``Reuse.Enclosed.EarlyReads.lexical,
            ``Reuse.Enclosed.ScopeExit.rejects,
            ``Reuse.Enclosed.ScopeExit.independent,
            ``Reuse.Enclosed.ScopeExit.lexical,
            ``Reuse.Enclosed.WrongKey.rejects,
            ``Reuse.Enclosed.WrongKey.independent],
      fun () => [``Syntax.Located.any_arms,
            ``Reuse.LiteralChoice.advance,
            ``Reuse.LiteralChoice.translate,
            ``Reuse.LiteralChoice.complete,
            ``Reuse.LiteralChoice.sites_of_location,
            ``Reuse.LiteralChoice.sites_of_valid,
            ``Reuse.LiteralChoice.complete_of_valid,
            ``Reuse.LiteralChoice.locations_contract,
            ``Reuse.LiteralChoice.contract,
            ``Reuse.LiteralChoice.Examples.exercise,
            ``Reuse.LiteralChoice.Examples.singleton,
            ``Reuse.LiteralChoice.Examples.ordered,
            ``Reuse.LiteralChoice.Examples.order_control,
            ``Reuse.LiteralChoice.Examples.absent,
            ``Reuse.LiteralChoice.Examples.wrong_label,
            ``Reuse.LiteralChoice.Examples.reversed_sites,
            ``Reuse.LiteralChoice.Examples.reversed_source,
            ``Reuse.LiteralChoice.Examples.wrong_label_well_placed],
      fun () => [``Reuse.LiteralChoice.complete_with_headers,
            ``Reuse.Comparison.residual,
            ``Reuse.Comparison.of_predicate,
            ``Reuse.Comparison.predicate,
            ``Reuse.Comparison.headers,
            ``Reuse.LiteralChoice.complete_with_comparisons,
            ``Reuse.LiteralChoice.comparison_contract,
            ``Reuse.LiteralChoice.PredicateExamples.enumBody,
            ``Reuse.LiteralChoice.PredicateExamples.localBody,
            ``Reuse.LiteralChoice.PredicateExamples.strict_gain,
            ``Reuse.LiteralChoice.PredicateExamples.exercise,
            ``Reuse.LiteralChoice.PredicateExamples.singleton,
            ``Reuse.LiteralChoice.PredicateExamples.ordered,
            ``Reuse.LiteralChoice.PredicateExamples.absent,
            ``Reuse.LiteralChoice.PredicateExamples.wrong_label,
            ``Reuse.LiteralChoice.PredicateExamples.reversed_source,
            ``Reuse.LiteralChoice.PredicateExamples.unbound],
      fun () => [``Reuse.LiteralChoice.Prefix.split,
            ``Reuse.LiteralChoice.Prefix.length_le,
            ``Reuse.LiteralChoice.prefix_of_valid,
            ``Reuse.LiteralChoice.literal_prefix,
            ``Reuse.LiteralChoice.complete_from_lists,
            ``Reuse.LiteralChoice.input_contract,
            ``Reuse.LiteralChoice.endpoint_contract,
            ``Reuse.LiteralChoice.PrefixExamples.derive,
            ``Reuse.LiteralChoice.PrefixExamples.local_arm,
            ``Reuse.LiteralChoice.PrefixExamples.single_guard,
            ``Reuse.LiteralChoice.PrefixExamples.strict_gain,
            ``Reuse.LiteralChoice.PrefixExamples.wrong_annotation,
            ``Reuse.LiteralChoice.PrefixExamples.unbound_guard,
            ``Reuse.LiteralChoice.PrefixExamples.unbound_arm,
            ``Reuse.LiteralChoice.PrefixExamples.wrong_field,
            ``Reuse.LiteralChoice.PrefixExamples.no_arms,
            ``Reuse.LiteralChoice.PrefixExamples.ordered],
      fun () => [``Reuse.LiteralChoice.choice_terminal,
            ``Reuse.LiteralChoice.Guards.bound,
            ``Reuse.LiteralChoice.complete_guarded,
            ``Reuse.LiteralChoice.guarded_contract,
            ``Reuse.LiteralChoice.GuardExamples.exercise,
            ``Reuse.LiteralChoice.GuardExamples.singleton,
            ``Reuse.LiteralChoice.GuardExamples.scoped_guards,
            ``Reuse.LiteralChoice.GuardExamples.dropped_guard,
            ``Reuse.LiteralChoice.GuardExamples.wrong_order,
            ``Reuse.LiteralChoice.GuardExamples.leakage,
            ``Reuse.LiteralChoice.GuardExamples.wrong_field,
            ``Reuse.LiteralChoice.GuardExamples.wrong_sort,
            ``Reuse.LiteralChoice.GuardExamples.wrong_arm,
            ``Reuse.LiteralChoice.GuardExamples.empty_arms],
          fun () => [``Syntax.Visited.pos,
            ``Syntax.Visited.unary,
            ``Syntax.Visited.binary,
            ``Syntax.Visited.tail,
            ``Syntax.SuffixAt.visited,
            ``Reuse.LiteralChoice.complete_guarded_context,
            ``Preservation.Builder.sound,
            ``Preservation.Builder.complete,
            ``Preservation.Builder.preserves,
            ``Preservation.Builder.fromValid_iff,
            ``Preservation.Builder.missing_local,
            ``Preservation.Builder.no_conditional,
            ``Preservation.Builder.no_second_field,
            ``Preservation.Builder.Site.pair,
            ``Preservation.Builder.Site.group,
            ``Preservation.Builder.Site.neg,
            ``Preservation.Builder.number_of_grouped,
            ``Preservation.Builder.guard_of_grouped,
            ``Preservation.Builder.Composed.tree,
            ``Preservation.Builder.Composed.guard,
            ``Preservation.Builder.Requirements.guards,
            ``Preservation.Builder.guarded_composed,
            ``Preservation.Guard.term,
            ``Preservation.Guard.evaluate,
            ``Preservation.Body.scopedGuard,
            ``Preservation.Body.preserves,
            ``Preservation.Body.recombine,
            ``Reuse.LiteralChoice.GuardExamples.exercise_builder,
            ``Reuse.LiteralChoice.GuardExamples.scoped_positive,
            ``Reuse.LiteralChoice.GuardExamples.conjunction_positive,
            ``Reuse.LiteralChoice.GuardExamples.scoped_conjunction,
            ``Syntax.Visited.line,
            ``Syntax.SuffixAt.binding,
            ``Preservation.ValuesAt.extend,
            ``Preservation.GuardAt.term,
            ``Preservation.GuardAt.evaluate,
            ``Preservation.GuardAt.recombine,
            ``Preservation.Builder.LocalsAt.pushName,
            ``Preservation.Builder.scalar_note,
            ``Preservation.Builder.Scanned.step,
            ``Preservation.Builder.Copies.scalar,
            ``Preservation.ScalarAt.translate,
            ``Preservation.ScalarAt.agrees,
            ``Preservation.ScalarAt.recombine,
            ``Preservation.Builder.scalar_ok,
            ``Preservation.Builder.NumericArg.operand,
            ``Preservation.Builder.NumericArg.number,
            ``Preservation.Guard.lit,
            ``Preservation.Builder.Composed.binding,
            ``Reuse.LiteralChoice.GuardExamples.unused_positive,
            ``Reuse.LiteralChoice.GuardExamples.shadow_copy,
            ``Reuse.LiteralChoice.GuardExamples.numeric_positive,
            ``Reuse.LiteralChoice.GuardExamples.numeric_mixed,
            ``Reuse.LiteralChoice.GuardExamples.numeric_shadow,
            ``Preservation.Cases.sibling_guard_error,
            ``Reuse.LiteralChoice.GuardExamples.reject_stale]] do
    for name in n () do auditOne name

-- Exercise the actual picker at the two different arithmetic limits.
-- The mixed initializer has depth four before adding empty groups.
namespace ArithmeticControl
open Annotated ArithmeticCoverage.Example

private def grouped : Nat → Expr
  | 0 => lhs "Int" "t" "y"
  | n+1 => .mk (.block (.mk [] (grouped n) ⟨0,40⟩)) ⟨0,40⟩

private def compareAt (n : Nat) : Expr :=
  .mk (.binary .lt (grouped n) rhs) ⟨0,45⟩

example : (typedPick 16 scope (grouped 12)).map Prod.fst = some .num := rfl
example : typedPick 16 scope (grouped 13) = none := rfl
example : (typedPick 16 scope (compareAt 11)).map Prod.fst = some .flag := rfl
example : typedPick 16 scope (compareAt 12) = none := rfl

-- The older scan misses the typed initializer. An incorrect annotation
-- or a reference to the initializer's inner t must still fail.
private def scanSort (pick : Picker) (ann : String) (op : BinaryOp) (name : String) :=
  (scan pick DualTail.empty (statements ann) (comparisonTail op name)).map Prod.fst

example : scanSort (arithmeticPick 16) "Int" .lt "z" = none := rfl
example : scanSort (typedPick 16) "Int" .lt "z" = some .flag := rfl
example : scanSort (typedPick 16) "Int" .eq "z" = some .flag := rfl
example : scanSort (typedPick 16) "Bool" .eq "z" = none := rfl
example : scanSort (typedPick 16) "Int" .lt "t" = none := rfl

end ArithmeticControl

-- In the pinned comparison the left x comes from outside. The right
-- operand binds its own x and must work even with no incoming locals.
section
open Annotated Witness.ArithmeticLimit

example : (typedPick 16 scope comparison).map Prod.fst = some .flag := rfl
example : typedPick 16 DualTail.empty comparison = none := rfl
example : typedPick 16 (DualTail.push scope "x" .flag) comparison = none := rfl
example : (typedPick 16 DualTail.empty rhs).map Prod.fst = some .num := rfl
example : (arithmetic (typedPick 15) 2 scope rhs).isSome = true := rfl
example : arithmetic (typedPick 15) 1 scope rhs = none := rfl

end

-- The other root conditions alone admit this interface redirection.
-- The fragment starts with an empty dispatch table and preserves it.
namespace DispatchControl

private def selected : Check.St :=
  { units := #[default], model := default, record := true, plain := [("S", "T")] }

private def step : Path := ⟨[⟨"S", default⟩, ⟨"step", default⟩], default⟩

example : selected.cur = 0 ∧ selected.units[0]!.pre = "" ∧ selected.units[0]!.uses = [] ∧
    selected.record = true ∧ selected.inMono = false ∧ selected.synthetic = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example : (Check.qualify step).run selected = .ok ("<T as S>::step", selected) := by
  simp [Check.qualify, Check.scopedPath, Check.scopedPath.go, selected, step,
    Check.implOwner, StateT.run_bind]
  rfl

example : ¬ Capture.Root selected := by
  intro r
  have := r.dispatch
  contradiction

private def ordinaryState : Check.St := {selected with plain := []}

example : (Check.qualify step).run ordinaryState = .ok ("S::step", ordinaryState) :=
  Inventory.qualify_root (st := ordinaryState) (by constructor <;> rfl) step

end DispatchControl

-- Keep these reductions in the kernel. Executable tests alone also passed
-- when nested type equality was opaque.
example : (Check.Ty.bool == Check.Ty.bool) = true := by decide +kernel
example : (Check.Ty.def_ 1 == Check.Ty.def_ 1) = true := by decide +kernel
example : Check.compatible .bool .bool = true := by decide +kernel
example : Check.compatible (.def_ 1) (.def_ 1) = true := by decide +kernel

example : (Check.Ty.def_ 1 == .def_ 2) = false := by decide +kernel
example : (Check.Ty.int == .nat) = false := by decide +kernel
example : Check.compatible .int .nat = true := by decide +kernel
example : Check.compatible (.def_ 1) (.def_ 2) = false := by decide +kernel
example : (Check.Ty.range "0" "4" == .range "1" "4") = false := by decide +kernel
example : (Check.Ty.range "0" "4" == .range "0" "5") = false := by decide +kernel
example : (Check.Ty.bv true 8 == .bv false 8) = false := by decide +kernel
example : (Check.Ty.bv true 8 == .bv true 16) = false := by decide +kernel
example : (Check.Ty.tuple [.int] == .tuple [.int, .bool]) = false := by decide +kernel
example : (Check.Ty.tuple [.int, .bool] == .tuple [.int]) = false := by decide +kernel
example : (Check.Ty.tuple [.option (.seq .nat), .map .int (.set (.tuple [.def_ 3]))] ==
    .tuple [.option (.seq .nat), .map .int (.set (.tuple [.def_ 4]))]) = false := by decide +kernel
example : (Check.Ty.tuple [.int, .nat] == .tuple [.nat, .int]) = false := by decide +kernel
example : (Check.Ty.map (.seq .bool) .nat == .map (.set .bool) .nat) = false := by decide +kernel
example : (Check.Ty.tuple [.tuple [], .option (.bv false 32)] ==
    .tuple [.tuple [], .option (.bv false 32)]) = true := by decide +kernel

private def ensure (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

section
open Witness.ReceiverGuard

-- Pin chronological order separately from the plan. Even in 2 < self.n
-- the checker must record the receiver and field before the literal.
example : (marks false).types.reverse =
    [(⟨127,131⟩,.flag), (⟨133,134⟩,.flag), (⟨120,139⟩,.flag), (⟨119,139⟩,.flag),
     (⟨150,154⟩,.state), (⟨150,156⟩,.number), (⟨160,161⟩,.number),
     (⟨150,161⟩,.flag), (⟨173,178⟩,.flag), (⟨180,184⟩,.state)] := rfl
example : (marks true).types.reverse =
    [(⟨127,131⟩,.flag), (⟨133,134⟩,.flag), (⟨120,139⟩,.flag), (⟨119,139⟩,.flag),
     (⟨155,159⟩,.state), (⟨155,161⟩,.number), (⟨150,151⟩,.number),
     (⟨150,161⟩,.flag), (⟨173,178⟩,.flag), (⟨180,184⟩,.state)] := rfl
example : (marks false).names = [(⟨133,134⟩,"x")] := rfl
example : (marks true).names = [(⟨133,134⟩,"x")] := rfl
example : ReceiverGuards.budget (guards false) = 51 := rfl
example : ReceiverGuards.budget (guards true) = 51 := rfl

private def receiverTest (rev : Bool) : TypedTLA.Expr :=
  if rev then .lt (.intLit 2) (.var "self") else .lt (.var "self") (.intLit 2)

private def localTest := TypedTLA.Expr.letIn "step.x" (.boolLit true) (.var "step.x")

-- Test the actual final recording, then perturb only the receiver type
-- or the scoped reference. Both translation entry points must notice.
private def checkReceiverRecordings (label : String) (g : Graph) (writes : LocalTail.Writes)
    (lo x fuel : Nat) (target : TypedTLA.Action) (absent : List Span := []) : IO Unit := do
  let some src := bounded g "demo" | throw (IO.userError s!"invalid guard {label}")
  let st ← IO.ofExcept (Pipeline.Surface.Front.run g "demo")
  let some (.def_ id) := st.names.get? "S" | throw (IO.userError s!"missing S for {label}")
  let rows := st.typed.toList.filter fun (_,p,_) => 112 ≤ p.lo && p.hi ≤ 233
  let expected := writes.types.reverse.map fun (p,k) => ("capture.spock",p,k.ty id)
  ensure (rows == expected) s!"wrong guard recording order for {label}"
  let cx := Fuel.context st src.next
  for (_,p,t) in expected do
    ensure (cx.tyAtRec 0 p == some t) s!"wrong type at {p.lo}-{p.hi} for {label}"
  for p in absent do
    ensure ((cx.tyAtRec 0 p).isNone && (cx.resAtRec 0 p).isNone)
      s!"unexpected recording at {p.lo}-{p.hi} for {label}"
  let some (.local_ "x") := cx.resAtRec 0 ⟨x,x+1⟩
    | throw (IO.userError s!"missing guard local for {label}")
  ensure (cx.locals.lookup "x").isNone s!"guard local escaped for {label}"
  let step := fun s => Fuel.stepAt s .int src.next 1000
  let action ← IO.ofExcept (Fuel.stepAt st .int src.next fuel)
  let accepted ← IO.ofExcept (accept g "demo")
  ensure (decide (accepted.model.M.next = target ∧ action.a = target))
    s!"wrong translated guard order for {label}"
  let base := (0,lo,lo+4)
  let useX := (0,x,x+1)
  let refused {α : Type} (r : Except String α) (reason : String) : IO Unit := do
    let .error msg := r | throw (IO.userError s!"{label} accepted despite {reason}")
    ensure (msg == reason) s!"{label} expected {reason}, got {msg}"
  for (changed,reason) in [
      ({st with tyAt := st.tyAt.erase base}, s!"translator: no type at {lo}-{lo+4}"),
      ({st with tyAt := st.tyAt.insert base .bool}, "translator: not a struct"),
      ({st with resAt := st.resAt.erase useX}, s!"translator: no resolution at {x}-{x+1}"),
      ({st with resAt := st.resAt.insert useX (.local_ "absent")}, "translator: no local absent")] do
    refused (step changed) reason
    refused (trFull changed) reason

private def receiverRecordings (rev : Bool) : IO Unit := do
  let g := graph rev
  let label := if rev then "2 < self.n" else "self.n < 2"
  let target : TypedTLA.Action :=
    .req (.not localTest) (.req (receiverTest rev) (.req (.boolLit false) (.ret (.var "self"))))
  let lo := if rev then 155 else 150
  checkReceiverRecordings label g (marks rev) lo 133 (ReceiverGuards.budget (guards rev)) target

end

section
open Witness.ReceiverConjunction

-- Flattening skips the intermediate conjunction at 120..145. The outer one
-- at 120..170 survives. The left and right children trade places, but
-- the receiver always precedes the literal in checker order.
private def conjunctionWrites (swap rev : Bool) :=
  ReceiverConjunction.result (marks swap rev) ⟨180,184⟩

example : (conjunctionWrites false false).types.reverse =
    [(⟨127,131⟩,.flag), (⟨133,134⟩,.flag), (⟨120,139⟩,.flag), (⟨141,145⟩,.flag),
     (⟨150,154⟩,.state), (⟨150,156⟩,.number), (⟨160,161⟩,.number), (⟨150,161⟩,.flag),
     (⟨120,170⟩,.flag), (⟨180,184⟩,.state)] := rfl
example : (conjunctionWrites false true).types.reverse =
    [(⟨127,131⟩,.flag), (⟨133,134⟩,.flag), (⟨120,139⟩,.flag), (⟨141,145⟩,.flag),
     (⟨155,159⟩,.state), (⟨155,161⟩,.number), (⟨150,151⟩,.number), (⟨150,161⟩,.flag),
     (⟨120,170⟩,.flag), (⟨180,184⟩,.state)] := rfl
example : (conjunctionWrites true false).types.reverse =
    [(⟨120,124⟩,.state), (⟨120,126⟩,.number), (⟨130,131⟩,.number), (⟨120,131⟩,.flag),
     (⟨141,145⟩,.flag), (⟨157,161⟩,.flag), (⟨163,164⟩,.flag), (⟨150,169⟩,.flag),
     (⟨120,170⟩,.flag), (⟨180,184⟩,.state)] := rfl
example : (conjunctionWrites true true).types.reverse =
    [(⟨125,129⟩,.state), (⟨125,131⟩,.number), (⟨120,121⟩,.number), (⟨120,131⟩,.flag),
     (⟨141,145⟩,.flag), (⟨157,161⟩,.flag), (⟨163,164⟩,.flag), (⟨150,169⟩,.flag),
     (⟨120,170⟩,.flag), (⟨180,184⟩,.state)] := rfl
example (rev : Bool) : (conjunctionWrites false rev).names = [(⟨133,134⟩,"x")] := rfl
example (rev : Bool) : (conjunctionWrites true rev).names = [(⟨163,164⟩,"x")] := rfl

private def conjunctionRecordings (swap rev : Bool) : IO Unit := do
  let (l,r) := if swap then (receiverTest rev,localTest) else (localTest,receiverTest rev)
  let target : TypedTLA.Action := .req (.and (.and l (.boolLit true)) r) (.ret (.var "self"))
  let i := if swap then 120 else 150
  let other := if rev then i else i+5
  checkReceiverRecordings s!"conjunction swap={swap} rev={rev}" (graph swap rev)
    (conjunctionWrites swap rev) (if rev then i+5 else i) (if swap then 163 else 133)
    17 target [⟨120,145⟩,⟨other,other+4⟩]

end

section
open Witness.GuardSequence

-- A repeated spelling has two distinct resolutions. Both guards check
-- the receiver before the literal, despite their opposite source orders.
example (late : Bool) : (marks late).names.reverse = [(⟨128,129⟩,"x"),(⟨172,173⟩,"x")] := by
  cases late <;> rfl

example (late : Bool) : (marks late).types.reverse =
    (if late then [(⟨113,114⟩,.flag)] else []) ++
    [(⟨122,126⟩,.flag),(⟨128,129⟩,.flag),(⟨115,134⟩,.flag),
     (⟨135,139⟩,.state),(⟨135,141⟩,.number),(⟨145,146⟩,.number),
     (⟨135,146⟩,.flag),(⟨115,146⟩,.flag),
     (⟨152,156⟩,.state),(⟨152,158⟩,.number),(⟨147,148⟩,.number),
     (⟨147,158⟩,.flag),(⟨166,170⟩,.flag),(⟨172,173⟩,.flag),
     (⟨159,178⟩,.flag),(⟨147,178⟩,.flag)] ++
    (if late then [] else [(⟨179,180⟩,.flag)]) ++ [(⟨180,184⟩,.state)] := by
  cases late <;> rfl

private def sequenceRecordings (late : Bool) : IO Unit := do
  let a := TypedTLA.Expr.and localTest (receiverTest false)
  let b := TypedTLA.Expr.and (receiverTest true) localTest
  let c := TypedTLA.Expr.boolLit true
  let tail := TypedTLA.Action.ret (.var "self")
  let target : TypedTLA.Action :=
    if late then .req c (.req a (.req b tail)) else .req a (.req b (.req c tail))
  let label := s!"guard sequence late={late}"
  for (base,x) in [(135,128),(152,172)] do
    checkReceiverRecordings label (graph late) (marks late) base x (budget late) target
      [⟨140,144⟩,⟨147,151⟩,if late then ⟨179,180⟩ else ⟨113,114⟩]
  let some src := bounded (graph late) "demo" | throw (IO.userError label)
  let st ← IO.ofExcept (Pipeline.Surface.Front.run (graph late) "demo")
  -- First successes for these graphs only. The theorem gives sufficient fuel.
  let cut := if late then 13 else 12
  let .error "translator: out of fuel" := Fuel.stepAt st .int src.next (cut-1)
    | throw (IO.userError s!"{label} failed to distinguish the suffix cost")
  let atCut ← IO.ofExcept (Fuel.stepAt st .int src.next cut)
  ensure (decide (atCut.a = target)) s!"{label} wrong action at fuel {cut}"
  let bad := Witness.Compare.graphWith (guards late "x")
  ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
    s!"{label} unresolved field"

private def sequenceScope : IO Unit := do
  let [a,b,c] := guards false | throw (IO.userError "expected three guards")
  let leak := Witness.Compare.graphWith [a,b,.require (Witness.ref "x" 179) ⟨179,180⟩]
  ensure (wellFormed leak && (read leak "demo").isNone && (accept leak "demo" matches .error _))
    "guard local leaked into a later statement"
  let reversed := Witness.Compare.graphWith [b,a,c]
  ensure ((read reversed "demo").isSome && !wellFormed reversed && (bounded reversed "demo").isNone)
    "out-of-order sibling spans admitted"

end

section
open Witness.GuardBinding

-- The initializer's inner block pops before the receiver is read. Then
-- the enclosing x appears, and its block pops before the second guard.
example (rev : Bool) : (marks rev).names.reverse = [(⟨133,134⟩,"x"),(⟨172,173⟩,"x")] := by
  cases rev <;> rfl

example (rev : Bool) : (marks rev).types.reverse =
    [(⟨127,131⟩,.flag),(⟨133,134⟩,.flag),(⟨120,139⟩,.flag),(⟨141,145⟩,.flag)] ++
    (if rev then [(⟨155,159⟩,.state),(⟨155,161⟩,.number),(⟨150,151⟩,.number)]
     else [(⟨150,154⟩,.state),(⟨150,156⟩,.number),(⟨160,161⟩,.number)]) ++
    [(⟨150,161⟩,.flag),(⟨120,170⟩,.flag),(⟨172,173⟩,.flag),(⟨113,174⟩,.flag),
     (⟨176,180⟩,.flag),(⟨180,184⟩,.state)] := by
  cases rev <;> rfl

private def bindingRecordings (rev : Bool) : IO Unit := do
  let value := TypedTLA.Expr.and (.and localTest (.boolLit true)) (receiverTest rev)
  let target : TypedTLA.Action := .req (.letIn "step.x" value (.var "step.x"))
    (.req (.boolLit true) (.ret (.var "self")))
  let label := s!"scoped guard initializer rev={rev}"
  let base := if rev then 155 else 150
  let ann := some (Witness.ty "Bool" 115)
  for a in [ann,none] do
    let g := Witness.Compare.graphWith (guards rev "n" a)
    for x in [133,172] do
      checkReceiverRecordings label g (marks rev) base x 20 target
        [⟨114,115⟩,⟨115,119⟩,⟨120,145⟩]
    let some src := bounded g "demo" | throw (IO.userError label)
    let st ← IO.ofExcept (Pipeline.Surface.Front.run g "demo")
    let .error "translator: out of fuel" := Fuel.stepAt st .int src.next 15
      | throw (IO.userError s!"{label} fuel 15")
    let action ← IO.ofExcept (Fuel.stepAt st .int src.next 16)
    ensure (decide (action.a = target)) s!"{label} fuel 16"
  let leak : List SStmt := [.require (guardExpr rev "n" ann) ⟨112,175⟩,
    .require (Witness.ref "x" 176) ⟨175,180⟩]
  let early := {binder rev "n" with value := Witness.ref "x" 120}
  let premature : SExpr := .mk (.block (.mk [Annotated.stmt early ann]
    (Witness.ref "x" 172) ⟨113,174⟩)) ⟨113,174⟩
  for (reason,ss) in [("field collision",guards rev "x"),("leak",leak),
      ("annotation",guards rev "n" (some (Witness.ty "Int" 115))),
      ("self reference",[.require premature ⟨112,175⟩,.require (.mk (.bool true) ⟨176,180⟩) ⟨175,180⟩])] do
    let g := Witness.Compare.graphWith ss
    ensure (wellFormed g && (read g "demo").isNone && (accept g "demo" matches .error _))
      s!"{label} {reason}"

end

section
open Witness.ActionLocals

-- Distinguish the inferred operand from its source position. The last
-- guard must see the Boolean after the inner integer scope has popped.
example : (marks false).types.reverse[4]? = some (⟨135,136⟩,.number) := rfl
example : (marks true).types.reverse[4]? = some (⟨139,140⟩,.number) := rfl
example : (marks true).types.reverse[8]? = some (⟨158,159⟩,.number) := rfl
example : (marks true).types.reverse[12]? = some (⟨171,172⟩,.flag) := rfl
example : (marks false).names =
    [(⟨171,172⟩,"y"),(⟨158,159⟩,"y"),(⟨135,136⟩,"x"),(⟨122,123⟩,"x")] := rfl
example : (marks true).names =
    [(⟨171,172⟩,"x"),(⟨158,159⟩,"x"),(⟨139,140⟩,"x"),(⟨122,123⟩,"x")] := rfl

-- Projection, literal and comparison follow the receiver. None is a local.
example : ((Witness.ActionField.marks true).types.reverse.drop 4).take 4 =
    [(⟨135,139⟩,.state),(⟨135,141⟩,.number),(⟨144,145⟩,.number),(⟨135,145⟩,.flag)] := rfl
example : (Witness.ActionField.marks false).names =
    [(⟨171,172⟩,"y"),(⟨158,159⟩,"y"),(⟨122,123⟩,"x")] := rfl
example : (Witness.ActionField.marks true).names =
    [(⟨171,172⟩,"x"),(⟨158,159⟩,"x"),(⟨122,123⟩,"x")] := rfl

-- A literal on the left defers to the right-hand projection.
example : ((Witness.ActionField.orderedMarks true true).types.reverse.drop 4).take 4 =
    [(⟨139,143⟩,.state),(⟨139,145⟩,.number),(⟨135,136⟩,.number),(⟨135,145⟩,.flag)] := rfl
example (shadow : Bool) : (Witness.ActionField.orderedMarks true shadow).names =
    (Witness.ActionField.marks shadow).names := rfl

private def receiverComparison (equality rev : Bool) : TypedTLA.Expr :=
  if equality then
    if rev then .eq (.intLit 2) (.var "self") else .eq (.var "self") (.intLit 2)
  else receiverTest rev

private def checkActionLocals (shadow : Bool) (g : Graph) (label : String)
    (annotations : List Span) (receiverOrder : Option Bool := none) (equality := false)
    (pathOperand := false) (sumOperand := false) (bothSums := false) (grouped := false)
    (innerInt := false) (mixedInner := false) (nestedTest := false) (negatedTest := false)
    (joinedTest := false) (equalTest := false) (groupTest := false) (localBlock := false)
    (mixedLeaf := false) (wrapper : Option Witness.ActionField.Wrapper := none)
    (numericBlock : Option Bool := none)
    (numericInit : Option Bool := none) (directInit : Option Bool := none)
    (directGuard : Option Bool := none) (projection := false)
    (adjacent : Option Bool := none) (literalAlias := false) (double := false)
    (withLets := false) (withCopies := false) (groupedPath := false) (sumCopy := false) (bareSum := false)
    (fieldSum := false) (fieldChain : Option Bool := none) (nestedChain := false)
    (mixedChain := false) (testedChain := false) (inferredNeg := false) : IO Unit := do
  let testedChain := testedChain || inferredNeg
  let projection := projection || adjacent.isSome
  let paired := joinedTest || equalTest
  let some src := bounded g "demo" | throw (IO.userError label)
  let st ← IO.ofExcept (Pipeline.Surface.Front.run g "demo")
  let some (.def_ id) := st.names.get? "S" | throw (IO.userError label)
  let cx := Fuel.context st src.next
  for p in annotations do
    ensure ((cx.tyAtRec 0 p).isNone && (cx.resAtRec 0 p).isNone)
      s!"{label} unexpected annotation recording at {p.lo}"
  let writes := match receiverOrder with
    | some rev =>
        if inferredNeg then Witness.ActionField.fieldNotMarks shadow rev
        else if testedChain then Witness.ActionField.fieldCompareMarks shadow rev
        else if mixedChain then Witness.ActionField.fieldMixedMarks shadow rev
        else if nestedChain then Witness.ActionField.fieldLetMarks shadow rev
        else if fieldChain.isSome then Witness.ActionField.fieldChainMarks shadow rev
        else if fieldSum then Witness.ActionField.fieldSumMarks shadow
        else if bareSum then Witness.ActionField.bareSumMarks shadow
        else if sumCopy then Witness.ActionField.sumCopyMarks shadow
        else if groupedPath then Witness.ActionField.groupedCopyMarks shadow
        else if withCopies then Witness.ActionField.copyGroupMarks shadow
        else if withLets then Witness.ActionField.letMarks shadow
        else if double then Witness.ActionField.doubleMarks shadow
        else if literalAlias then Witness.ActionField.flippedMarks shadow
        else if let some aliasState := adjacent then Witness.ActionField.adjacentMarks shadow aliasState
        else if projection then Witness.ActionField.projectionMarks shadow
        else if let some later := directGuard then Witness.ActionField.directGuardMarks shadow later
        else if let some copy := directInit then Witness.ActionField.directInitMarks copy shadow
        else if let some copy := numericInit then Witness.ActionField.numericInitMarks copy shadow
        else if let some copy := numericBlock then Witness.ActionField.numericBlockMarks copy shadow
        else if let some op := wrapper then Witness.ActionField.wrappedMarks op shadow
        else if mixedLeaf then Witness.ActionField.leafTestMarks rev shadow
        else if localBlock then Witness.ActionField.localTestMarks rev shadow
        else if groupTest then Witness.ActionField.groupTestMarks rev shadow
        else if paired then Witness.ActionField.joinedTestMarks rev shadow
        else if negatedTest then Witness.ActionField.negatedTestMarks rev shadow
        else if nestedTest then Witness.ActionField.nestedTestMarks rev shadow
        else if mixedInner then Witness.ActionField.mixedInnerMarks shadow
        else if innerInt then Witness.ActionField.innerIntMarks shadow
        else if grouped then Witness.ActionField.groupsMarks shadow
        else if bothSums then Witness.ActionField.sumsMarks shadow
        else if sumOperand then
          if rev then Witness.ActionField.sumMarks shadow else Witness.ActionField.receiverMarks shadow
        else if pathOperand then Witness.ActionField.pathMarks rev shadow
        else Witness.ActionField.orderedMarks rev shadow
    | none => marks shadow
  let rows := st.typed.toList.filter fun (_,p,_) => 112 ≤ p.lo && p.hi ≤ 233
  let expected := writes.types.reverse.map fun (p,k) => ("capture.spock",p,k.ty id)
  ensure (rows == expected) s!"{label} type order"
  for (_,p,t) in expected do
    ensure (cx.tyAtRec 0 p == some t) s!"{label} wrong type at {p.lo}"
  let key := "step." ++ localName shadow
  let first := TypedTLA.Expr.lt (.var "step.x") (.intLit 2)
  let init : TypedTLA.Expr := match receiverOrder with
    | some rev =>
      if testedChain || mixedChain then
        let x := TypedTLA.Expr.var "step.x"
        let self := TypedTLA.Expr.var "self"
        let pair := if rev then TypedTLA.Expr.sub x self else .sub self x
        let flag := if testedChain then TypedTLA.Expr.lt self (.intLit 2) else .boolLit true
        let flag := if inferredNeg then TypedTLA.Expr.not flag else flag
        .letIn "step.x" (.letIn "step.t" flag (.letIn "step.x" x pair)) self
      else if let some sub := fieldChain then
        let op := if sub then TypedTLA.Expr.sub else TypedTLA.Expr.add
        let x := TypedTLA.Expr.var "step.x"
        let self := TypedTLA.Expr.var "self"
        let pair := if rev then op x self else op self x
        let rhs := op pair (.intLit 1)
        .letIn "step.x" (if nestedChain then .letIn "step.t" (.intLit 1) rhs else rhs) self
      else if fieldSum then
        .letIn "step.t" (.add (.var "self") (.intLit 1)) (.var "self")
      else if sumCopy || bareSum then
        .letIn "step.x" (.intLit 5) (.letIn "step.t" (.add (.var "step.x") (.intLit 1)) (.var "self"))
      else if withCopies || groupedPath then .letIn "step.x" (.intLit 5) (.letIn "step.t" (.var "step.x") (.var "self"))
      else if withLets then .letIn "step.t" (.intLit 1) (.var "self")
      else if projection then .var "self"
      else if directGuard.isSome then
        let name := if shadow then "step.x" else "step.t"
        .not (.letIn name (.var "step.x") (.lt (.var "self") (.var name)))
      else if let some copy := directInit.orElse (fun _ => numericInit) then
        let x := TypedTLA.Expr.var "step.x"
        let t := TypedTLA.Expr.var "step.t"
        let rhs := if copy then TypedTLA.Expr.letIn "step.u" x (.var "step.u") else x
        let body := TypedTLA.Expr.letIn "step.t" rhs (.lt (.var "self") t)
        if directInit.isSome then .not body
        else .lt (.letIn "step.b" (if copy then body else .not body) x) x
      else if let some copy := numericBlock then
        let x := TypedTLA.Expr.var "step.x"
        let t := TypedTLA.Expr.var "step.t"
        let rhs := if copy then TypedTLA.Expr.letIn "step.x" t x else t
        let body := TypedTLA.Expr.letIn "step.t" x (.lt (.var "self") rhs)
        .lt (.letIn "step.b" (if copy then body else .not body) x) x
      else if let some op := wrapper then
        let x := TypedTLA.Expr.var "step.x"
        let rhs := TypedTLA.Expr.letIn "step.t" x (.lt (.var "self") (.var "step.t"))
        let value := match op with
          | .neg => TypedTLA.Expr.not rhs
          | .conj => .and (.boolLit true) rhs
          | .equal => .eq (.boolLit true) rhs
        .lt (.letIn "step.b" value x) x
      else if mixedLeaf then
        let x := TypedTLA.Expr.var "step.x"
        let t := TypedTLA.Expr.var "step.t"
        let test := TypedTLA.Expr.lt (.var "self") (.intLit 2)
        let (l,r) := if rev then (test,t) else (t,test)
        let value := if equality then TypedTLA.Expr.eq l r else .and l r
        .lt (.letIn "step.b" (.letIn "step.t" (.boolLit true) value) x) x
      else if localBlock then
        let x := TypedTLA.Expr.var "step.x"
        let t := TypedTLA.Expr.var "step.t"
        let state := TypedTLA.Expr.var "self"
        let (l,r) := if rev then (t,state) else (state,t)
        let test := if equality then TypedTLA.Expr.eq l r else .lt l r
        .lt (.letIn "step.b" (.letIn "step.t" x test) x) x
      else if groupTest then
        let x := TypedTLA.Expr.var "step.x"
        .lt (.letIn "step.b" (receiverComparison equality rev) x) x
      else if paired then
        let x := TypedTLA.Expr.var "step.x"
        let flag := receiverComparison equality false
        let pair := if equalTest then TypedTLA.Expr.eq else TypedTLA.Expr.and
        let value := if rev then pair flag (.boolLit true) else pair (.boolLit true) flag
        .lt (.letIn "step.b" value x) x
      else if nestedTest || negatedTest then
        let x := TypedTLA.Expr.var "step.x"
        let flag := receiverComparison equality rev
        let value := if negatedTest then TypedTLA.Expr.not flag else flag
        .lt (.letIn "step.b" value (.letIn "step.x" x x)) x
      else if mixedInner then
        let x := TypedTLA.Expr.var "step.x"
        let lhs := TypedTLA.Expr.letIn "step.x" (.var "self") (.letIn "step.b" (.boolLit true) x)
        if equality then .eq lhs x else .lt lhs x
      else if innerInt then
        let x := TypedTLA.Expr.var "step.x"
        let nested := TypedTLA.Expr.letIn "step.x" (.var "self") x
        let lhs := TypedTLA.Expr.sub nested x
        if equality then .eq lhs x else .lt lhs x
      else if pathOperand then
        let x := TypedTLA.Expr.var "step.x"
        let operand := if sumOperand then TypedTLA.Expr.add x (.intLit 1) else x
        let state := TypedTLA.Expr.var "self"
        let receiver := if bothSums then TypedTLA.Expr.add state (.intLit 1) else state
        let (lhs,rhs) := if rev then (operand,receiver) else (receiver,operand)
        if equality then .eq lhs rhs else .lt lhs rhs
      else receiverComparison equality rev
    | none => if shadow then TypedTLA.Expr.lt (.intLit 2) (.var "step.x") else first
  let inner := TypedTLA.Expr.letIn key (.intLit 1) (.lt (.var key) (.intLit 2))
  let tailAction := TypedTLA.Action.ret (.var "self")
  let rest : TypedTLA.Action := match directGuard with
    | some later => .req init (if later then .req first tailAction else tailAction)
    | none => if projection then
        let cmp := if equality then TypedTLA.Expr.eq else TypedTLA.Expr.lt
        let test := if literalAlias then cmp (.intLit 2) (.var key) else cmp (.var key) (.intLit 2)
        .letAct key init (.req test tailAction)
        else .letAct key init (.req inner (.req (.var key) tailAction))
  let target := TypedTLA.Action.letAct "step.x" (.intLit 1) (.req first rest)
  let accepted ← IO.ofExcept (accept g "demo")
  ensure (decide (accepted.model.M.next = target)) s!"{label} accepted action"
  let short := if equalTest then
      (if equality then 19 else 20) - (if receiverOrder == some true then 1 else 0)
    else if joinedTest then (if equality then 19 else 20)
    else if inferredNeg then 21
    else if testedChain || mixedChain then (if receiverOrder == some true then 20 else 19)
    else if let some sub := fieldChain then
      let base := if sub then (if receiverOrder == some true then 20 else 19) else 21
      if nestedChain then base+1 else base
    else if fieldSum || bareSum then 16
    else if sumCopy then 18
    else if groupedPath then 15
    else if withCopies then 13
    else if withLets then 11
    else if double then 12
    else if literalAlias then 13
    else if adjacent == some true then (if equality then 12 else 13)
    else if projection then 11
    else if directGuard.isSome then 15
    else if directInit.isSome then 16
    else if let some copy := numericInit then (if copy then 20 else 22)
    else if let some copy := numericBlock then (if copy then 22 else 23)
    else if let some op := wrapper then (match op with | .neg => 22 | _ => 23)
    else if mixedLeaf then (if equality && receiverOrder == some true then 22 else 23)
    else if localBlock then (if equality && receiverOrder == some false then 19 else 20)
    else if negatedTest || groupTest then (if equality && receiverOrder == some false then 18 else 19)
    else if nestedTest then (if equality && receiverOrder == some false then 16 else 17)
    else if innerInt then (if equality then 15 else 16) else if grouped then 16 else 14
  let .error "translator: out of fuel" := Fuel.stepAt st .int src.next short
    | throw (IO.userError s!"{label} fuel {short}")
  let probes : List Nat :=
    if testedChain || mixedChain || nestedChain then [short+1,32]
    else if fieldChain.isSome then [short+1,29]
    else if fieldSum then [short+1,23]
    else if bareSum then [short+1,22]
    else if sumCopy then [short+1,25]
    else if groupedPath then [short+1,22]
    else if withCopies then [short+1,19]
    else if double || withLets then [short+1,17]
    else if let some aliasState := adjacent then [short+1,Witness.ActionField.adjacentBudget aliasState]
    else if projection then [short+1,13]
    else if directGuard.isSome then [short+1,23]
    else if directInit.isSome then [short+1,24]
    else if let some copy := numericInit then [short+1,Witness.ActionField.numericInitBudget copy]
      else if mixedLeaf || wrapper.isSome || numericBlock.isSome then [short+1,33]
    else if localBlock then [short+1,30]
    else if negatedTest || paired || groupTest then [short+1,27]
    else if nestedTest then [short+1,24] else if mixedInner then [15,21] else if innerInt then [short+1,24] else if grouped then [17,21] else [15,19]
  for k in probes do
    let step ← IO.ofExcept (Fuel.stepAt st .int src.next k)
    ensure (decide (step.a = target)) s!"{label} fuel {k}"
  let refused {α : Type} (r : Except String α) (reason : String) : IO Unit := do
    let .error msg := r | throw (IO.userError s!"{label} accepted despite {reason}")
    ensure (msg == reason) s!"{label} expected {reason}, got {msg}"
  if let some rev := receiverOrder then
    let lo := if literalAlias then 163
      else if let some aliasState := adjacent then (if aliasState then 158 else 135)
      else if projection || directGuard.isSome || directInit.isSome || numericInit.isSome then 136
      else if numericBlock.isSome then 135
      else if wrapper.isSome then 137
      else if mixedLeaf then (if rev then 134 else 137)
      else if paired then (if rev then 138 else 139)
      else if negatedTest || groupTest || localBlock then (if rev then 139 else 138)
      else if nestedTest then (if rev then 134 else 133) else if rev then 139 else 135
    let hi := if testedChain then 165 else if mixedChain || fieldChain.isSome || fieldSum || sumCopy || bareSum then 154 else if groupedPath then 153 else if withCopies then 151 else if withLets then 144 else if double then 143 else if literalAlias then 164
      else if let some aliasState := adjacent then (if aliasState then 159 else 141) else lo + 4
    let base := (0,lo,hi)
    let other : Span := if rev then ⟨135,136⟩ else ⟨144,145⟩
    let roots : List Span :=
      if projection then [⟨131,132⟩,⟨158,163⟩]
      else if let some later := directGuard then
        [⟨131,132⟩,⟨132,135⟩,⟨136,143⟩,⟨131,146⟩,⟨130,146⟩] ++
          (if later then [⟨158,163⟩] else [])
      else if let some copy := directInit then
        [⟨128,129⟩,⟨131,132⟩,⟨136,143⟩,⟨131,146⟩,⟨130,146⟩] ++
          (if copy then [⟨132,133⟩,⟨132,136⟩] else [⟨132,135⟩])
      else if let some copy := numericInit then
        [⟨129,130⟩,⟨131,132⟩,⟨136,143⟩,⟨130,146⟩,⟨129,149⟩,⟨129,150⟩] ++
          (if copy then [⟨132,133⟩,⟨132,136⟩] else [⟨132,135⟩,⟨131,146⟩])
      else if let some copy := numericBlock then
        [⟨129,130⟩,⟨131,132⟩,⟨130,146⟩,⟨129,149⟩,⟨129,150⟩] ++
          (if copy then [⟨141,142⟩,⟨141,145⟩,⟨135,145⟩] else [⟨141,144⟩,⟨135,144⟩,⟨131,146⟩])
      else if wrapper.isSome then [⟨129,130⟩,⟨130,131⟩,⟨131,132⟩,⟨137,144⟩,
        ⟨131,146⟩,⟨130,146⟩,⟨129,149⟩,⟨129,150⟩]
      else if mixedLeaf then [⟨129,130⟩,⟨130,131⟩,⟨131,132⟩,⟨lo+6,lo+7⟩,⟨lo,lo+7⟩,
        ⟨134,145⟩,⟨130,146⟩,⟨129,149⟩,⟨129,150⟩]
      else if localBlock then [⟨129,130⟩,⟨135,136⟩,⟨138,145⟩,⟨134,146⟩,⟨129,149⟩,⟨129,150⟩]
      else if groupTest then [⟨129,130⟩,⟨138,145⟩,⟨137,146⟩,⟨129,149⟩,⟨129,150⟩,
        if rev then ⟨138,139⟩ else ⟨144,145⟩]
      else if paired then [⟨129,130⟩,⟨lo+6,lo+7⟩,⟨lo,lo+7⟩,⟨138,146⟩,⟨129,149⟩,⟨129,150⟩,
        if rev then ⟨145,146⟩ else ⟨138,139⟩]
      else if negatedTest then [⟨132,133⟩,⟨145,146⟩,⟨138,145⟩,⟨137,145⟩,⟨132,149⟩,⟨132,150⟩,
        if rev then ⟨138,139⟩ else ⟨144,145⟩]
      else if nestedTest then [⟨132,133⟩,⟨140,141⟩,⟨133,140⟩,⟨132,148⟩,⟨132,149⟩,
        if rev then ⟨133,134⟩ else ⟨139,140⟩]
      else if mixedInner then [⟨135,136⟩,⟨145,146⟩,⟨146,147⟩,⟨135,149⟩,⟨135,150⟩]
      else if innerInt then [⟨135,136⟩,⟨135,147⟩,⟨135,148⟩,⟨135,149⟩]
      else if grouped then [⟨146,147⟩,⟨139,147⟩,⟨138,148⟩,⟨135,148⟩]
      else if bothSums then [⟨146,147⟩,⟨139,147⟩,⟨135,147⟩] else [⟨135,145⟩]
    let bare : List Span :=
      if testedChain then
        (if inferredNeg then [⟨141,150⟩] else []) ++
        [⟨131,132⟩,⟨136,137⟩,⟨137,138⟩,⟨142,146⟩,⟨142,148⟩,⟨142,150⟩,⟨147,148⟩,⟨149,150⟩,
         ⟨150,151⟩,⟨137,160⟩,⟨152,159⟩,⟨160,164⟩,⟨135,165⟩,⟨135,167⟩,⟨166,167⟩,⟨169,174⟩] ++
          (if rev then [⟨153,157⟩,⟨153,159⟩,⟨158,159⟩] else [⟨152,156⟩,⟨152,158⟩,⟨157,158⟩])
      else if mixedChain then
        [⟨131,132⟩,⟨136,137⟩,⟨137,138⟩,⟨138,139⟩,⟨139,140⟩,⟨137,149⟩,⟨141,148⟩,
         ⟨149,153⟩,⟨135,154⟩,⟨135,156⟩,⟨155,156⟩,⟨158,163⟩] ++
          (if rev then [⟨142,146⟩,⟨142,148⟩,⟨147,148⟩] else [⟨141,145⟩,⟨141,147⟩,⟨146,147⟩])
      else if nestedChain then
        [⟨131,132⟩,⟨136,137⟩,⟨137,138⟩,⟨138,139⟩,⟨137,149⟩,⟨139,146⟩,⟨147,148⟩,⟨139,148⟩,
         ⟨149,153⟩,⟨135,154⟩,⟨135,156⟩,⟨155,156⟩,⟨158,163⟩] ++
          (if rev then [⟨140,144⟩,⟨140,146⟩,⟨145,146⟩] else [⟨139,143⟩,⟨139,145⟩,⟨144,145⟩])
      else if fieldChain.isSome then
        [⟨131,132⟩,⟨136,137⟩,⟨137,149⟩,⟨138,146⟩,⟨147,148⟩,⟨138,148⟩,⟨149,153⟩,
         ⟨135,154⟩,⟨135,156⟩,⟨155,156⟩,⟨158,163⟩] ++
          (if rev then [⟨140,144⟩,⟨140,146⟩,⟨145,146⟩] else [⟨138,142⟩,⟨138,144⟩,⟨143,144⟩])
      else if fieldSum then [⟨131,132⟩,⟨136,137⟩,⟨140,144⟩,⟨140,146⟩,⟨145,146⟩,⟨147,148⟩,
          ⟨140,148⟩,⟨149,153⟩,⟨135,154⟩,⟨135,156⟩,⟨155,156⟩,⟨158,163⟩]
      else if sumCopy || bareSum then [⟨131,132⟩,⟨136,137⟩,⟨141,142⟩,⟨143,144⟩,⟨147,148⟩,⟨145,148⟩,
          ⟨144,149⟩,⟨149,153⟩,⟨135,154⟩,⟨135,156⟩,⟨155,156⟩,⟨158,163⟩]
      else if groupedPath then [⟨131,132⟩,⟨136,137⟩,⟨141,142⟩,⟨143,144⟩,⟨144,147⟩,⟨148,152⟩,⟨135,153⟩,⟨135,155⟩,⟨154,155⟩,⟨158,163⟩]
      else if withCopies then [⟨131,132⟩,⟨136,137⟩,⟨141,142⟩,⟨143,144⟩,⟨146,150⟩,⟨135,151⟩,⟨135,153⟩,⟨152,153⟩,⟨158,163⟩]
      else if withLets then [⟨131,132⟩,⟨136,137⟩,⟨137,138⟩,⟨139,143⟩,⟨135,144⟩,⟨135,146⟩,⟨145,146⟩,⟨158,163⟩]
      else if double then [⟨131,132⟩,⟨137,141⟩,⟨136,142⟩,⟨135,143⟩,⟨135,145⟩,⟨144,145⟩,⟨158,163⟩]
      else if literalAlias then [⟨131,132⟩,⟨136,140⟩,⟨158,159⟩,⟨163,166⟩,⟨165,166⟩,⟨158,166⟩]
      else if let some aliasState := adjacent then
        [⟨131,132⟩,⟨136,140⟩] ++ (if aliasState then [⟨158,161⟩,⟨160,161⟩,⟨158,164⟩]
          else [⟨135,141⟩,⟨135,143⟩,⟨142,143⟩,⟨158,163⟩])
      else ⟨lo,lo+4⟩ :: ⟨lo,lo+6⟩ :: roots
    let noNames := if sumOperand then
        if rev then ⟨137,138⟩ :: ⟨135,138⟩ :: bare else ⟨144,145⟩ :: ⟨142,145⟩ :: bare
      else if pathOperand || innerInt || mixedInner || nestedTest || negatedTest || paired || groupTest || localBlock || mixedLeaf || wrapper.isSome || numericBlock.isSome || numericInit.isSome || directInit.isSome || directGuard.isSome || projection then bare else other :: bare
    for p in noNames do
      ensure (cx.resAtRec 0 p).isNone s!"{label} unexpected resolution at {p.lo}-{p.hi}"
    for (changed,reason) in [
        ({st with tyAt := st.tyAt.erase base}, s!"translator: no type at {lo}-{hi}"),
        ({st with tyAt := st.tyAt.insert base .bool}, "translator: not a struct")] do
      refused (Fuel.stepAt changed .int src.next 1000) reason
      refused (trFull changed) reason
    if fieldChain.isSome then
      let pair := if nestedChain then 139 else 138
      ensure (cx.tyAtRec 0 ⟨pair,146⟩).isNone s!"{label} unexpected flattened pair"
    if testedChain || mixedChain || fieldSum || fieldChain.isSome then
      let operand := if testedChain then (if rev then 153 else 152)
        else if mixedChain then (if rev then 142 else 141)
        else if fieldSum || rev then 140 else if nestedChain then 139 else 138
      for start in (if testedChain then [142,operand] else [operand]) do
        let innerBase := (0,start,start+4)
        for (changed,reason) in [
            ({st with tyAt := st.tyAt.erase innerBase}, s!"translator: no type at {start}-{start+4}"),
            ({st with tyAt := st.tyAt.insert innerBase .bool}, "translator: not a struct")] do
          refused (Fuel.stepAt changed .int src.next 1000) reason
          refused (trFull changed) reason
  for (p,x) in writes.names do
    let some (.local_ name) := cx.resAtRec 0 p | throw (IO.userError s!"{label} local at {p.lo}")
    ensure (name == x && (cx.locals.lookup x).isNone) s!"{label} local scope at {p.lo}"
    let slot := (0,p.lo,p.hi)
    for (changed,reason) in [
        ({st with resAt := st.resAt.erase slot}, s!"translator: no resolution at {p.lo}-{p.hi}"),
        ({st with resAt := st.resAt.insert slot (.local_ "absent")}, "translator: no local absent")] do
      refused (Fuel.stepAt changed .int src.next 1000) reason
      refused (trFull changed) reason

private def actionRecordings (shadow : Bool) : IO Unit := do
  let label := s!"action locals shadow={shadow}"
  checkActionLocals shadow (graph shadow) label []
  for both in [false,true] do
    let ss := Witness.ActionTypes.body shadow both
    let spans : List Span := if both then [⟨115,118⟩,⟨131,135⟩] else [⟨115,118⟩]
    checkActionLocals shadow (Witness.Compare.graphWith ss) s!"{label} annotated both={both}" spans
  for equality in [false,true] do
    let op : _root_.Surface.BinaryOp := if equality then .eq else .lt
    for rev in [false,true] do
      let body := @Witness.ActionField.comparisonBody op rev shadow
      let field := Witness.Compare.graphWith (body "n" "Bool")
      let context := s!"{label} receiver equality={equality} rev={rev}"
      checkActionLocals shadow field context [⟨115,118⟩,⟨131,135⟩] (some rev) equality
      for ss in [body "x" "Bool", body "n" "Int"] do
        let bad := Witness.Compare.graphWith ss
        ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
          s!"{context} invalid receiver initializer"
      let path := @Witness.ActionField.pathComparison op rev shadow
      checkActionLocals shadow (Witness.Compare.graphWith (path "n" "Bool" "x"))
        s!"{context} local operand" [⟨115,118⟩,⟨131,135⟩] (some rev) equality true
      for ss in [path "x" "Bool" "x",path "n" "Int" "x",path "n" "Bool" "y"] do
        let bad := Witness.Compare.graphWith ss
        ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
          s!"{context} invalid path initializer"
  for (equality,rev) in [(false,false),(false,true),(true,false),(true,true)] do
    let op : _root_.Surface.BinaryOp := if equality then .eq else .lt
    let sum (field ann name : String) :=
      if rev then Witness.ActionField.sumOp op shadow field ann name
      else Witness.ActionField.receiverOp op shadow field ann name
    checkActionLocals shadow (Witness.Compare.graphWith (sum "n" "Bool" "x"))
      s!"{label} sum first={rev} equality={equality}" [⟨115,118⟩,⟨131,135⟩] (some rev) equality true true
    for ss in [sum "x" "Bool" "x",sum "n" "Int" "x",sum "n" "Bool" "y"] do
      let bad := Witness.Compare.graphWith ss
      ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
        s!"{label} invalid sum initializer first={rev} equality={equality}"
  for equality in [false,true] do
    let op : _root_.Surface.BinaryOp := if equality then .eq else .lt
    let sums (field ann name : String) := Witness.ActionField.sums op shadow field ann name
    checkActionLocals shadow (Witness.Compare.graphWith (sums "n" "Bool" "x"))
      s!"{label} two sums equality={equality}" [⟨115,118⟩,⟨131,135⟩] (some true) equality true true true
    for ss in [sums "x" "Bool" "x",sums "n" "Int" "x",sums "n" "Bool" "y"] do
      let bad := Witness.Compare.graphWith ss
      ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
        s!"{label} invalid two-sum initializer equality={equality}"
  for equality in [false,true] do
    let op : _root_.Surface.BinaryOp := if equality then .eq else .lt
    let groups (field ann name : String) := Witness.ActionField.groups op shadow field ann name
    checkActionLocals shadow (Witness.Compare.graphWith (groups "n" "Bool" "x"))
      s!"{label} grouped sum equality={equality}" [⟨115,118⟩,⟨131,135⟩] (some true) equality true true true true
    for ss in [groups "x" "Bool" "x",groups "n" "Int" "x",groups "n" "Bool" "y"] do
      let bad := Witness.Compare.graphWith ss
      ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
        s!"{label} invalid grouped initializer equality={equality}"
    let localBlock := Witness.ActionField.innerInt op shadow
    checkActionLocals shadow (Witness.Compare.graphWith localBlock)
      s!"{label} nested Int equality={equality}" [⟨115,118⟩,⟨131,135⟩,⟨136,139⟩]
      (some true) equality (innerInt := true)
    for ss in [Witness.ActionField.innerInt op shadow "x" "x" "Int" "x",
        Witness.ActionField.innerInt op shadow "x" "x" "Bool",
        Witness.ActionField.innerInt op shadow "t" "t"] do
      let bad := Witness.Compare.graphWith ss
      ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
        s!"{label} invalid nested Int equality={equality}"
    let mixedBlock := Witness.ActionField.mixedInner op shadow
    checkActionLocals shadow (Witness.Compare.graphWith mixedBlock)
      s!"{label} mixed block equality={equality}" [⟨115,118⟩,⟨131,135⟩,⟨136,139⟩]
      (some true) equality (mixedInner := true)
    for ss in [Witness.ActionField.mixedInner op shadow "x",
        Witness.ActionField.mixedInner op shadow "b" "b",
        Witness.ActionField.mixedInner op shadow "b" "x" "b",
        Witness.ActionField.mixedInner op shadow "b" "x" "x" "x"] do
      let bad := Witness.Compare.graphWith ss
      ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
        s!"{label} invalid mixed block equality={equality}"
    for rev in [false,true] do
      let nested b t u f := Witness.ActionField.nestedTest op rev shadow b t u f
      let tag := s!"{label} inner receiver equality={equality} reversed={rev}"
      checkActionLocals shadow (Witness.Compare.graphWith (nested "b" "x" "x" "n"))
        tag [⟨115,118⟩] (some rev) equality (nestedTest := true)
      for ss in [nested "x" "x" "x" "n",nested "b" "b" "x" "n",
          nested "b" "x" "b" "n",nested "b" "x" "x" "x"] do
        let bad := Witness.Compare.graphWith ss
        ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
          s!"{tag} admitted invalid block"
      let negated b t u f ann := Witness.ActionField.negatedTest op rev shadow b t u f ann
      checkActionLocals shadow (Witness.Compare.graphWith (negated "b" "x" "x" "n" "Bool"))
        s!"{tag} negated" [⟨115,118⟩,⟨133,137⟩] (some rev) equality (negatedTest := true)
      for ss in [negated "x" "x" "x" "n" "Bool",negated "b" "b" "x" "n" "Bool",
          negated "b" "x" "b" "n" "Bool",negated "b" "x" "x" "x" "Bool",
          negated "b" "x" "x" "n" "Int"] do
        let bad := Witness.Compare.graphWith ss
        ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
          s!"{tag} admitted invalid negated block"
      let joined b t u f ann := Witness.ActionField.joinedTest op rev shadow b t u f ann
      checkActionLocals shadow (Witness.Compare.graphWith (joined "b" "x" "x" "n" "Bool"))
        s!"{tag} joined" [⟨115,118⟩,⟨130,134⟩] (some rev) equality (joinedTest := true)
      for ss in [joined "x" "x" "x" "n" "Bool",joined "b" "b" "x" "n" "Bool",
          joined "b" "x" "b" "n" "Bool",joined "b" "x" "x" "x" "Bool",
          joined "b" "x" "x" "n" "Int"] do
        let bad := Witness.Compare.graphWith ss
        ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
          s!"{tag} admitted invalid joined block"
      let equal b t u f ann := Witness.ActionField.equalTest op rev shadow b t u f ann false
      checkActionLocals shadow (Witness.Compare.graphWith (equal "b" "x" "x" "n" "Bool"))
        s!"{tag} Boolean equality" [⟨115,118⟩,⟨130,134⟩] (some rev) equality (equalTest := true)
      for ss in [equal "x" "x" "x" "n" "Bool",equal "b" "b" "x" "n" "Bool",
          equal "b" "x" "b" "n" "Bool",equal "b" "x" "x" "x" "Bool",
          equal "b" "x" "x" "n" "Int",Witness.ActionField.equalTest op rev shadow (mixed := true)] do
        let bad := Witness.Compare.graphWith ss
        ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
          s!"{tag} admitted invalid Boolean equality"
      let group b t u f ann := Witness.ActionField.groupTest op rev shadow b t u f ann
      checkActionLocals shadow (Witness.Compare.graphWith (group "b" "x" "x" "n" "Bool"))
        s!"{tag} grouped comparison" [⟨115,118⟩,⟨130,134⟩] (some rev) equality (groupTest := true)
      for ss in [group "x" "x" "x" "n" "Bool",group "b" "b" "x" "n" "Bool",
          group "b" "x" "b" "n" "Bool",group "b" "x" "x" "x" "Bool",
          group "b" "x" "x" "n" "Int"] do
        let bad := Witness.Compare.graphWith ss
        ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
          s!"{tag} admitted invalid grouped comparison"
      let scopeCase b t u f ann x := Witness.ActionField.localTest op rev shadow b t u f ann x
      checkActionLocals shadow (Witness.Compare.graphWith (scopeCase "b" "x" "x" "n" "Bool" "x"))
        s!"{tag} scoped comparison" [⟨115,118⟩,⟨130,134⟩] (some rev) equality (localBlock := true)
      for ss in [scopeCase "x" "x" "x" "n" "Bool" "x",scopeCase "b" "b" "x" "n" "Bool" "x",
          scopeCase "b" "x" "b" "n" "Bool" "x",scopeCase "b" "x" "x" "x" "Bool" "x",
          scopeCase "b" "x" "x" "n" "Int" "x",scopeCase "b" "x" "x" "n" "Bool" "t",
          scopeCase "b" "t" "x" "n" "Bool" "x",scopeCase "b" "x" "t" "n" "Bool" "x"] do
        let bad := Witness.Compare.graphWith ss
        ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
          s!"{tag} admitted invalid scoped comparison"
      let logicOp : _root_.Surface.BinaryOp := if equality then .eq else .and
      let leaf b t u f name early := Witness.ActionField.leafTest logicOp rev shadow b t u f name early
      checkActionLocals shadow (Witness.Compare.graphWith (leaf "b" "x" "x" "n" "t" false))
        s!"{tag} mixed Boolean leaf" [⟨115,118⟩] (some rev) equality (mixedLeaf := true)
      for ss in [leaf "x" "x" "x" "n" "t" false,leaf "b" "b" "x" "n" "t" false,
          leaf "b" "x" "b" "n" "t" false,leaf "b" "x" "x" "x" "t" false,
          leaf "b" "x" "x" "n" "x" false,leaf "b" "x" "x" "n" "t" true,
          leaf "b" "t" "x" "n" "t" false,leaf "b" "x" "t" "n" "t" false] do
        let bad := Witness.Compare.graphWith ss
        ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
          s!"{tag} admitted invalid mixed Boolean leaf"
  for op in [Witness.ActionField.Wrapper.neg,.conj,.equal] do
    let wrap b last other fieldName initial wrong :=
      Witness.ActionField.wrapped op shadow b last other fieldName initial wrong
    checkActionLocals shadow (Witness.Compare.graphWith (Witness.ActionField.wrapped op shadow))
      s!"{label} scoped operand" [⟨115,118⟩] (some false) (wrapper := some op)
    for ss in [wrap "x" "x" "x" "n" "x" false,wrap "b" "b" "x" "n" "x" false,
        wrap "b" "x" "b" "n" "x" false,wrap "b" "x" "x" "x" "x" false,
        wrap "b" "x" "x" "n" "t" false,wrap "b" "t" "x" "n" "x" false,
        wrap "b" "x" "t" "n" "x" false,wrap "b" "x" "x" "n" "x" true] do
      let bad := Witness.Compare.graphWith ss
      ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
        s!"{label} admitted invalid scoped operand"
  for copy in [false,true] do
    let block b last other fieldName initial wrong useName :=
      Witness.ActionField.numericBlock copy shadow b last other fieldName initial wrong useName
    let tag := s!"{label} scoped numeric operand copy={copy}"
    checkActionLocals shadow (Witness.Compare.graphWith (block "b" "x" "x" "n" "x" false "t"))
      tag [⟨115,118⟩] (some false) (numericBlock := some copy)
    for ss in [block "x" "x" "x" "n" "x" false "t",block "b" "b" "x" "n" "x" false "t",
        block "b" "x" "b" "n" "x" false "t",block "b" "x" "x" "x" "x" false "t",
        block "b" "x" "x" "n" "t" false "t",block "b" "t" "x" "n" "x" false "t",
        block "b" "x" "t" "n" "x" false "t",block "b" "x" "x" "n" "x" true "t",
        block "b" "x" "x" "n" "x" false "b"] do
      let bad := Witness.Compare.graphWith ss
      ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
        s!"{tag} admitted invalid numeric operand"
  for copy in [false,true] do
    let block b last other fieldName initial wrong useName :=
      Witness.ActionField.numericInit copy shadow b last other fieldName initial wrong useName
    let tag := s!"{label} grouped numeric initializer copy={copy}"
    checkActionLocals shadow (Witness.Compare.graphWith (block "b" "x" "x" "n" "x" false "t"))
      tag [⟨115,118⟩] (some false) (numericInit := some copy)
    for ss in [block "x" "x" "x" "n" "x" false "t",block "b" "b" "x" "n" "x" false "t",
        block "b" "x" "b" "n" "x" false "t",block "b" "x" "x" "x" "x" false "t",
        block "b" "x" "x" "n" "t" false "t",block "b" "t" "x" "n" "x" false "t",
        block "b" "x" "t" "n" "x" false "t",block "b" "x" "x" "n" "x" true "t",
        block "b" "x" "x" "n" "x" false "b",block "b" "x" "x" "n" "u" false "t",
        block "b" "x" "x" "n" "x" false "u"] do
      let bad := Witness.Compare.graphWith ss
      ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
        s!"{tag} admitted invalid grouped numeric initializer"
  for copy in [false,true] do
    let block f x wrong useName last := Witness.ActionField.directInit copy shadow f x wrong useName last
    let tag := s!"{label} direct initializer copy={copy}"
    checkActionLocals shadow (Witness.Compare.graphWith (Witness.ActionField.directInit copy shadow))
      tag [⟨115,118⟩] (some false) (directInit := some copy)
    for ss in [block "z" "x" false "t" none,block "n" "t" false "t" none,
        block "n" "u" false "t" none,block "n" "x" true "t" none,
        block "n" "x" false "u" none,block "n" "x" false "z" none,
        block "n" "x" false "t" (some "t"),block "n" "x" false "t" (some "u")] do
      let bad := Witness.Compare.graphWith ss
      ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
        s!"{tag} admitted invalid direct initializer"
  for later in [false,true] do
    let tag := s!"{label} direct guard later={later}"
    checkActionLocals shadow (Witness.Compare.graphWith (Witness.ActionField.directGuard shadow later))
      tag [⟨115,118⟩] (some false) (directGuard := some later)
    let bad f x wrong rhs := Witness.ActionField.directGuard shadow later f x wrong rhs none
    for ss in [bad "z" "x" false none, bad "n" "t" false none, bad "n" "z" false none,
        bad "n" "x" true none, bad "n" "x" false (some "z")] ++
        (if later then [Witness.ActionField.directGuard shadow true (last := some "t")] else []) do
      let g := Witness.Compare.graphWith ss
      ensure (wellFormed g && (read g "demo").isNone && (accept g "demo" matches .error _))
        s!"{tag} admitted invalid guard"
  for annotated in [false,true] do
    let tag := s!"{label} field binding annotated={annotated}"
    let spans : List Span := if annotated then [⟨115,118⟩,⟨132,135⟩] else [⟨115,118⟩]
    let ss := Witness.ActionField.projectionBody shadow annotated
    checkActionLocals shadow (Witness.Compare.graphWith ss) tag spans (some false) (projection := true)
    let ann := if annotated then some "Int" else none
    let wrong := Witness.ActionField.projectionBody shadow annotated "z"
    ensure ((ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong).map Prod.snd == some 13)
      s!"{tag} wrong field escaped the resolution control"
    for bad in [wrong, Witness.ActionField.projected shadow "n" ann (some "z")] do
      let g := Witness.Compare.graphWith bad
      ensure (wellFormed g && (read g "demo").isNone && (accept g "demo" matches .error _))
        s!"{tag} admitted an unresolved field or local"
  let mismatch := Witness.ActionField.projected shadow "n" (some "Bool")
  let g := Witness.Compare.graphWith mismatch
  ensure (wellFormed g && (ActionScope.analyze ⟨180,184⟩ DualTail.empty mismatch).isNone &&
    (read g "demo").isNone && (accept g "demo" matches .error _))
    s!"{label} admitted Boolean annotation on integer field"
  for annotated in [false,true] do
    let binding := @Witness.ActionField.doubleGroup shadow annotated
    let tag := s!"{label} double group annotated={annotated}"
    let spans := if annotated then [⟨115,118⟩,⟨132,135⟩] else [⟨115,118⟩]
    let ss := binding "n" none "Int"
    checkActionLocals shadow (Witness.Compare.graphWith ss) tag spans (some false)
      (adjacent := some false) (double := true)
    let wrong := binding "z" none "Int"
    let missing := binding "n" (some "z") "Int"
    ensure ((ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong).map Prod.snd == some 17 &&
      (ActionScope.analyze ⟨180,184⟩ DualTail.empty missing).isNone)
      s!"{tag} field and local resolution"
    for bad in [wrong,missing] ++ (if annotated then [binding "n" none "Bool"] else []) do
      let g := Witness.Compare.graphWith bad
      ensure (wellFormed g && (read g "demo").isNone && (accept g "demo" matches .error _))
        s!"{tag} admitted wrong field, annotation or local"
  for annotated in [false,true] do
    let binding := @Witness.ActionField.letGroup shadow annotated
    let tag := s!"{label} receiver let annotated={annotated}"
    let spans := if annotated then [⟨115,118⟩,⟨132,135⟩] else [⟨115,118⟩]
    let ss := binding "n" none "Int"
    checkActionLocals shadow (Witness.Compare.graphWith ss) tag spans (some false)
      (adjacent := some false) (withLets := true)
    let wrong := binding "z" none "Int"
    let missing := binding "n" (some "t") "Int"
    ensure ((ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong).map Prod.snd == some 17 &&
      (ActionScope.analyze ⟨180,184⟩ DualTail.empty missing).isNone)
      s!"{tag} field and local resolution"
    for bad in [wrong,missing] ++ (if annotated then [binding "n" none "Bool"] else []) do
      let g := Witness.Compare.graphWith bad
      ensure (wellFormed g && (read g "demo").isNone && (accept g "demo" matches .error _))
        s!"{tag} admitted wrong field, annotation or local"
  for annotated in [false,true] do
    let binding := @Witness.ActionField.copyGroup shadow annotated
    let tag := s!"{label} receiver copy annotated={annotated}"
    let spans := if annotated then [⟨115,118⟩,⟨132,135⟩,⟨137,140⟩] else [⟨115,118⟩,⟨137,140⟩]
    let ss := binding "n" none "Int" "x"
    checkActionLocals shadow (Witness.Compare.graphWith ss) tag spans (some false)
      (adjacent := some false) (withCopies := true)
    let wrong := binding "z" none "Int" "x"
    ensure ((ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong).map Prod.snd == some 19)
      s!"{tag} field eligibility"
    let invalid := [binding "n" (some "t") "Int" "x",binding "n" none "Int" "t",
        binding "n" none "Int" "z",binding "n" none "Bool" "x"]
    for bad in invalid do
      ensure (ActionScope.analyze ⟨180,184⟩ DualTail.empty bad).isNone s!"{tag} invalid copy scan"
    for bad in wrong :: invalid do
      let g := Witness.Compare.graphWith bad
      ensure (wellFormed g && (read g "demo").isNone && (accept g "demo" matches .error _))
        s!"{tag} admitted invalid scope, annotation or field"
  for annotated in [false,true] do
    let binding := @Witness.ActionField.groupedCopy shadow annotated
    let tag := s!"{label} grouped receiver copy annotated={annotated}"
    let spans := if annotated then [⟨115,118⟩,⟨132,135⟩,⟨137,140⟩] else [⟨115,118⟩,⟨137,140⟩]
    let ss := binding "n" none "Int" "x"
    checkActionLocals shadow (Witness.Compare.graphWith ss) tag spans (some false)
      (adjacent := some false) (groupedPath := true)
    let wrong := binding "z" none "Int" "x"
    ensure ((ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong).map Prod.snd == some 22)
      s!"{tag} field eligibility"
    let invalid := [binding "n" (some "t") "Int" "x",binding "n" none "Int" "t",
        binding "n" none "Int" "z",binding "n" none "Bool" "x"]
    for bad in invalid do
      ensure (ActionScope.analyze ⟨180,184⟩ DualTail.empty bad).isNone s!"{tag} invalid copy scan"
    for bad in wrong :: invalid do
      let g := Witness.Compare.graphWith bad
      ensure (wellFormed g && (read g "demo").isNone && (accept g "demo" matches .error _))
        s!"{tag} admitted invalid scope, annotation or field"
  for annotated in [false,true] do
    for bare in [false,true] do
      let binding := fun f last sort name =>
        if bare then Witness.ActionField.bareSum shadow annotated f last sort name
        else Witness.ActionField.sumCopy shadow annotated f last sort name
      let tag := s!"{label} receiver arithmetic bare={bare} annotated={annotated}"
      let spans := if annotated then [⟨115,118⟩,⟨132,135⟩,⟨137,140⟩] else [⟨115,118⟩,⟨137,140⟩]
      let ss := binding "n" none "Int" "x"
      checkActionLocals shadow (Witness.Compare.graphWith ss) tag spans (some false)
        (adjacent := some false) (sumCopy := !bare) (bareSum := bare)
      let wrong := binding "z" none "Int" "x"
      ensure ((ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong).map Prod.snd == some (if bare then 22 else 25))
        s!"{tag} field eligibility"
      let invalid := [binding "n" (some "t") "Int" "x",binding "n" none "Int" "t",
          binding "n" none "Int" "z",binding "n" none "Bool" "x"]
      for bad in invalid do
        ensure (ActionScope.analyze ⟨180,184⟩ DualTail.empty bad).isNone s!"{tag} invalid arithmetic scan"
      for bad in wrong :: invalid do
        let g := Witness.Compare.graphWith bad
        ensure (wellFormed g && (read g "demo").isNone && (accept g "demo" matches .error _))
          s!"{tag} admitted invalid scope, annotation or field"
  for annotated in [false,true] do
    let binding := @Witness.ActionField.fieldSum shadow annotated
    let tag := s!"{label} receiver field sum annotated={annotated}"
    let spans := if annotated then [⟨115,118⟩,⟨132,135⟩,⟨137,140⟩] else [⟨115,118⟩,⟨137,140⟩]
    let ss := binding "n" none "Int" "n"
    checkActionLocals shadow (Witness.Compare.graphWith ss) tag spans (some false)
      (adjacent := some false) (fieldSum := true)
    let unknown := binding "z" none "Int" "z"
    ensure ((ActionScope.analyze ⟨180,184⟩ DualTail.empty unknown).map Prod.snd == some 23)
      s!"{tag} field agreement alone must leave schema checking to independent inference"
    let invalid := [binding "n" (some "t") "Int" "n",binding "z" none "Int" "n",
        binding "n" none "Int" "z"]
    for bad in invalid do
      ensure (ActionScope.analyze ⟨180,184⟩ DualTail.empty bad).isNone s!"{tag} invalid field or scope"
    for bad in unknown :: invalid do
      let g := Witness.Compare.graphWith bad
      ensure (wellFormed g && (read g "demo").isNone && (accept g "demo" matches .error _))
        s!"{tag} admitted invalid receiver arithmetic"
  for nested in [false,true] do
    for annotated in [false,true] do
      for sub in [false,true] do
        for rev in [false,true] do
          let binding (label name : String) (last : Option String) (outer : String) :=
            if nested then Witness.ActionField.fieldLet shadow annotated sub rev label name last outer
            else Witness.ActionField.fieldChain shadow annotated sub rev label name last outer
          let tag := s!"{label} grouped receiver chain nested={nested} annotated={annotated} sub={sub} localFirst={rev}"
          let spans := if annotated then [⟨115,118⟩,⟨132,135⟩] else [⟨115,118⟩]
          let ss := binding "n" "x" none "n"
          checkActionLocals shadow (Witness.Compare.graphWith ss) tag spans (some rev)
            (adjacent := some false) (fieldChain := some sub) (nestedChain := nested)
          let unknown := binding "z" "x" none "z"
          ensure ((ActionScope.analyze ⟨180,184⟩ DualTail.empty unknown).map Prod.snd == some (if nested then 32 else 29))
            s!"{tag} missing independent field check"
          let invalid := [binding "n" (if nested then "u" else "t") none "n",binding "z" "x" none "n",
            binding "n" "x" none "z",binding "n" "x" (some "t") "n"]
          for bad in invalid do
            ensure (ActionScope.analyze ⟨180,184⟩ DualTail.empty bad).isNone s!"{tag} invalid field or name"
          for bad in unknown :: invalid do
            let g := Witness.Compare.graphWith bad
            ensure (wellFormed g && (read g "demo").isNone && (accept g "demo" matches .error _))
              s!"{tag} admitted invalid receiver chain"
  for annotated in [false,true] do
    for rev in [false,true] do
      let binding := @Witness.ActionField.fieldMixed shadow annotated rev
      let tag := s!"{label} mixed receiver block annotated={annotated} localFirst={rev}"
      let spans := if annotated then [⟨115,118⟩,⟨132,135⟩] else [⟨115,118⟩]
      checkActionLocals shadow (Witness.Compare.graphWith (binding "n" "x" none "n")) tag spans
        (some rev) (adjacent := some false) (mixedChain := true)
      let unknown := binding "z" "x" none "z"
      ensure ((ActionScope.analyze ⟨180,184⟩ DualTail.empty unknown).map Prod.snd == some 32)
        s!"{tag} missing independent field check"
      let invalid := [binding "n" "u" none "n",binding "n" "t" none "n",binding "z" "x" none "n",
        binding "n" "x" none "z",binding "n" "x" (some "t") "n"]
      for bad in invalid do
        ensure (ActionScope.analyze ⟨180,184⟩ DualTail.empty bad).isNone s!"{tag} invalid field or local"
      for bad in unknown :: invalid do
        let g := Witness.Compare.graphWith bad
        ensure (wellFormed g && (read g "demo").isNone && (accept g "demo" matches .error _))
          s!"{tag} admitted invalid mixed receiver block"
  for neg in [false,true] do
    for annotated in [false,true] do
      for rev in [false,true] do
        let binding (label name : String) (last : Option String) (outer : String) :=
          if neg then Witness.ActionField.fieldNot shadow annotated rev label name last outer
          else Witness.ActionField.fieldCompare shadow annotated rev label name last outer
        let tag := s!"{label} receiver comparison negated={neg} annotated={annotated} localFirst={rev}"
        let spans : List Span := if annotated then [⟨115,118⟩,⟨132,135⟩] else [⟨115,118⟩]
        let spans : List Span := if neg then spans else spans ++ [⟨138,142⟩]
        checkActionLocals shadow (Witness.Compare.graphWith (binding "n" "x" none "n")) tag spans
          (some rev) (adjacent := some false) (testedChain := true) (inferredNeg := neg)
        let unknown := binding "z" "x" none "z"
        ensure ((ActionScope.analyze ⟨180,184⟩ DualTail.empty unknown).map Prod.snd == some 32)
          s!"{tag} missing independent field check"
        let invalid := [binding "n" "u" none "n",binding "n" "t" none "n",binding "z" "x" none "n",
          binding "n" "x" none "z",binding "n" "x" (some "t") "n",
          if neg then Witness.ActionField.fieldNot shadow annotated rev "n" "x" none "n" true
          else Witness.ActionField.fieldCompare shadow annotated rev "n" "x" none "n" "Int"]
        for bad in invalid do
          ensure (ActionScope.analyze ⟨180,184⟩ DualTail.empty bad).isNone s!"{tag} invalid field, local or sort"
        for bad in unknown :: invalid do
          let g := Witness.Compare.graphWith bad
          ensure (wellFormed g && (read g "demo").isNone && (accept g "demo" matches .error _))
            s!"{tag} admitted invalid receiver comparison"
  let grouped := @Witness.ActionField.groupedInt shadow
  let tag := s!"{label} annotated grouped projection"
  let ss := grouped "n" none "Int"
  checkActionLocals shadow (Witness.Compare.graphWith ss) tag [⟨115,118⟩,⟨132,135⟩]
    (some false) (adjacent := some false)
  let wrong := grouped "z" none "Int"
  ensure ((ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong).map Prod.snd == some 15)
    s!"{tag} skipped independent field resolution"
  let mismatch := grouped "n" none "Bool"
  let missing := grouped "n" (some "z") "Int"
  for bad in [mismatch,missing] do
    ensure (ActionScope.analyze ⟨180,184⟩ DualTail.empty bad).isNone
      s!"{tag} scheduled wrong annotation or missing local"
  for bad in [wrong,mismatch,missing] do
    let g := Witness.Compare.graphWith bad
    ensure (wellFormed g && (read g "demo").isNone && (accept g "demo" matches .error _))
      s!"{tag} admitted wrong field, annotation or local"
  for (aliasState,eq,rev) in [(false,false,false),(true,false,false),(true,true,false),(true,true,true)] do
    let tag := s!"{label} receiver alias={aliasState} equality={eq} literal-first={rev}"
    let body := fun f last => if rev then Witness.ActionField.flipAlias shadow f last
      else if eq then Witness.ActionField.aliasEquality shadow f last
      else Witness.ActionField.adjacent shadow aliasState f last
    let ss := body "n" none
    checkActionLocals shadow (Witness.Compare.graphWith ss) tag [⟨115,118⟩] (some false)
      (equality := eq) (adjacent := some aliasState) (literalAlias := rev)
    let wrong := body "z" none
    ensure ((ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong).map Prod.snd ==
      some (Witness.ActionField.adjacentBudget aliasState)) s!"{tag} skipped field resolution"
    let missing := body "n" (some "z")
    let stale := body "n" (some (Witness.ActionLocals.localName (!shadow)))
    for bad in (if aliasState then [wrong,missing,stale] else [wrong,missing]) do
      let g := Witness.Compare.graphWith bad
      ensure (wellFormed g && (read g "demo").isNone && (accept g "demo" matches .error _))
        s!"{tag} admitted wrong field, missing local or non-state receiver"
    if aliasState then
      for bad in [missing,stale] do
        ensure (ActionScope.analyze ⟨180,184⟩ DualTail.empty bad).isNone
          s!"{tag} matched the wrong receiver binder"
  for ss in [Witness.ActionTypes.statements shadow (some "Int"),
      Witness.ActionTypes.statements shadow (some "Bool") "y"] do
    let bad := Witness.Compare.graphWith ss
    ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
      s!"{label} invalid annotated binding"
  for ss in [guards false "y", guards false "x" (some "x"), guards true "x" (some "y")] do
    let bad := Witness.Compare.graphWith ss
    ensure (wellFormed bad && (read bad "demo").isNone && (accept bad "demo" matches .error _))
      s!"{label} invalid local use"

end

private def parsed (exporter file : String) : IO Graph := do
  let out ← IO.Process.output { cmd := exporter, args := #[file] }
  ensure (out.exitCode == 0) out.stderr
  IO.ofExcept (Lean.Json.parse out.stdout >>= decodeGraph)

/-- #387. Exercise the checked source and the actual action evaluator. -/
private def checkSeven (exporter file : String) (fair : Bool) : IO Unit := do
  let graph ← parsed exporter s!"scripts/{file}.spock"
  let st ← IO.ofExcept (Pipeline.Surface.Front.run graph "mc")
  let t ← IO.ofExcept (trModel st)
  let ([init], false) := TypedTLA.evalActionM t.M.cfg (fun _ => none) t.M.init
    | throw (IO.userError "expected a single initial state")
  let ev := TypedTLA.evalActionM t.M.cfg (TypedTLA.ValEnv.extend (fun _ => none) "self" init)
  let next := ev t.M.next
  let ([.int 7], false) := next | throw (IO.userError s!"expected next to step to 7, got {repr next}")
  if fair then
    let [f] := t.M.fairness | throw (IO.userError "expected exactly one fairness action")
    ensure (!f.strong) "expected weak fairness"
    let actual := ev f.act
    let ([.int 7], false) := actual
      | throw (IO.userError s!"expected fairness to step to 7, got {repr actual}")
    pure ()

private def checkCallerCapture (exporter : String) : IO Unit := do
  let mut failures := #[]
  for (file, fair, message) in [
      ("capture", true, "Verified fair(1, x) preserves the quantified value 7"),
      ("capture-relay", true, "Verified the suspended caller reads 7 after relay"),
      ("capture-recursive", false, "Verified down(1, 7) returns 7 with formal __args")] do
    try
      checkSeven exporter file fair
      IO.println message
    catch err =>
      failures := failures.push s!"{file}: {err}"
  ensure failures.isEmpty (String.intercalate "\n" failures.toList)

open TypedTLA in
private def checkEffectCapture (exporter : String) : IO Unit := do
  let g ← parsed exporter "scripts/capture-effect.spock"
  let expected : Val := .pair
    (.map [(.int 0, .bool false), (.int 1, .bool false), (.int 2, .bool false)])
    (.set [.pair (.int 1) (.bool false)])
  for fx in [false, true] do
    let r ← IO.ofExcept (trReading fx g "bag")
    let m := r.model
    let ([init], false) := evalActionM m.cfg (fun _ => none) m.init
      | throw (IO.userError "expected one initial token-ring state")
    let step := evalActionM m.cfg (ValEnv.extend (fun _ => none) "self" init) m.next
    let placed ← IO.ofExcept (r.place expected)
    ensure (step == ([placed], false)) s!"effect={fx}: expected {repr placed}, got {repr step}"
  -- Typing alone does not exclude handler names. Exercise both reading
  -- guards directly, bypassing the translator's choice of fresh names.
  let (st, file) ← IO.ofExcept (Pipeline.Surface.Tr.front g "bag")
  let t ← IO.ofExcept (trFx st (← IO.ofExcept file) "bag")
  let bad : Pipeline.FAct := .letAct Pipeline.hV (.boolLit true) (.any [])
  have typed : Pipeline.FActTyped t.O .empty (Pipeline.Model.selfTy t.W) bad t.W :=
    .letAct .boolLit .anyNil
  let stepCollision : TFx := { t with
    F := { t.F with next := bad }
    ok := ⟨t.ok.ops, t.ok.init, typed, t.ok.invs, t.ok.hinvs, t.ok.fairness, t.ok.assumes⟩ }
  let fairCollision : TFx := { t with
    F := { t.F with fairness := [(false, bad)] }
    ok := ⟨t.ok.ops, t.ok.init, t.ok.next, t.ok.invs, t.ok.hinvs, by
      intro f hf
      rcases List.mem_singleton.mp hf with rfl
      exact typed, t.ok.assumes⟩ }
  ensure (!stepCollision.F.wfB && stepCollision.F.fwfB &&
    fairCollision.F.wfB && !fairCollision.F.fwfB) "expected independent handler collisions"
  for invalid in [stepCollision, fairCollision] do
    ensure (Reading.ofTrFx st invalid matches .error _) "unsafe substitution exposed as a reading"
  IO.println "Verified send clears node 0 while the handler sends to node 1"

private def edit (g : Graph) (change : Item → Item) : Graph :=
  { g with files := g.files.map fun f => { f with ast := ⟨f.ast.items.map change⟩ } }

private def body (g : Graph) (name : String) (change : Expr → Expr) : Graph :=
  edit g fun
    | .impl i => .impl { i with items := i.items.map fun f =>
        let .mk stmts e sp := f.body
        if f.name.text == name then { f with body := .mk stmts (change e) sp } else f }
    | i => i

private def neg (e : Expr) : Expr := .mk (.unary .not e) default

private def request (g : Graph) (key : String) (inSpec : Bool := false)
    (values : List Expr := []) : Graph :=
  let extra := ModelEntry.set (Witness.ident key 0) (.mk (.seq values) default) default
  edit g fun
    | .spec s => .spec { s with entries := if inSpec then extra :: s.entries else s.entries }
    | .model m => .model { m with entries := if inSpec then m.entries else extra :: m.entries }
    | i => i

private def invalid (name : String) (g : Graph) : IO Unit := do
  -- Synthetic neighbors may also lack faithful spans. Check the original
  -- rejection independently so a malformed range cannot hide a typing bug.
  if let some src := read g "demo" then
    ensure (src.size.nodes > 256 || src.size.depth > 16) s!"admitted {name} before span check"
  ensure (bounded g "demo").isNone s!"accepted {name}"
  IO.println s!"rejected {name}"

private def controls (g limit : Graph) : IO Unit := do
  for rev in [false, true] do receiverRecordings rev
  for swap in [false, true] do
    for rev in [false, true] do conjunctionRecordings swap rev
  for late in [false,true] do sequenceRecordings late
  sequenceScope
  for rev in [false,true] do bindingRecordings rev
  for rev in [false,true] do actionRecordings rev
  let extra := body limit "allowed" neg
  let deep := body g "safe" fun e => Nat.repeat neg 10 e
  ensure ((read extra "demo").map (·.size) == some ⟨257,16⟩) "wrong node neighbor"
  ensure ((read deep "demo").map (·.size) == some ⟨69,17⟩) "wrong depth neighbor"
  invalid "257 nodes" extra
  invalid "depth 17" deep
  invalid "33 bytes" (Witness.graph (String.ofList (List.replicate 33 'x')))
  invalid "non-ASCII" (Witness.graph "é")
  let tag := fun (n : Nat) => CtorDecl.mk (Witness.ident s!"More{n}" 0) .none default
  let tags : List CtorDecl := ⟨Witness.ident "A" 0, .none, default⟩ :: (List.range 8).map tag
  invalid "9 tags" (edit g fun
    | .type t => .type { t with def_ := .variant tags }
    | i => i)
  let enums := (List.range 8).map fun n =>
    Item.type ⟨Witness.ident s!"T{n}" 0, [], .variant [tag n], default⟩
  invalid "9 enum types" { g with files := g.files.map fun f =>
    { f with ast := ⟨enums ++ f.ast.items⟩ } }
  let names := "n" :: (List.range 8).map fun n => s!"field{n}"
  let nine := edit g fun
    | .struct r => .struct { r with fields := names.map fun x =>
        ⟨Witness.ident x 0, Witness.ty "Int" 0, default⟩ }
    | i => i
  let ret : Expr → Expr := fun _ => .mk (.struct (Witness.path "S" 0) []
    (names.map fun x => (Witness.ident x 0, some (.mk (.int 0) default))) none) default
  invalid "9 fields" (body (body nine "start" ret) "step" ret)
  for n in [0, 9] do
    invalid s!"{n} alternatives" (body g "start" fun e =>
      .mk (.any [] (.arms (List.replicate n e))) default)
  for n in [(-9223372036854775809 : Int), 9223372036854775808] do
    invalid s!"literal {n}" (body g "start" fun _ => Witness.ret 72 82 (.mk (.int n) default))
  invalid "unresolved variable" (body g "safe" fun _ => Witness.ref "missing" 0)
  invalid "open init" (body g "start" fun _ => .mk .selfValue default)
  invalid "non-Boolean predicate" (body g "safe" fun _ => Witness.field 0)
  invalid "missing field" (body g "start" fun _ =>
    .mk (.struct (Witness.path "S" 0) [] [] none) default)
  invalid "wrong field type" (body g "start" fun _ => Witness.ret 72 82 (.mk (.bool true) default))
  invalid "missing wildcard" (body g "step" fun
    | .mk (.match_ e arms) sp => .mk (.match_ e arms.dropLast) sp
    | e => e)
  invalid "deadlock off" (edit g fun
    | .model m => .model { m with entries := m.entries.map fun
        | .set k (.mk (.bool _) s) sp => .set k (.mk (.bool false) s) sp
        | e => e }
    | i => i)
  for key in ["fairness", "properties", "view", "terminal", "symmetry", "invariants",
              "step_properties", "step_constraints", "constraints", "contracts"] do
    invalid key (request g key)
  invalid "spec fairness" (request g "fairness" true)
  invalid "spec properties" (request g "properties" true)
  for fair in ["weakly_fair", "strongly_fair"] do
    let condition := Expr.mk (.call (Witness.ref fair 0)
      [.mk none (Witness.methodRef "step" 0 7)]) default
    invalid fair (request g "fairness" true [condition])
  invalid "extra property" (request g "properties" false [Witness.methodRef "safe" 0 7])
  invalid "missing invariant" (edit g fun
    | .model m => .model { m with entries := m.entries.filter fun
        | .set k _ _ => k.text != "invariants"
        | _ => true }
    | i => i)
  invalid "multiple invariants" (edit g fun
    | .model m => .model { m with entries := m.entries.map fun
        | .set k v sp => if k.text == "invariants" then
            .set k (.mk (.seq [Witness.methodRef "safe" 0 7, Witness.methodRef "allowed" 8 18])
              default) sp
          else .set k v sp
        | e => e }
    | i => i)

-- The record sits between the two enums, refers forward to Other, and
-- separates the two writes to the same constructor key.
private def orderedTypes (st : Check.St) : IO Unit := do
  let #[.mk "E" (.variant left), .mk "S" (.struct fields), .mk "Other" (.variant right)] :=
      st.types | throw (IO.userError "unexpected declaration order")
  ensure (left.map (·.name) == ["First", "Shared", "Last"] &&
    right.map (·.name) == ["Shared", "End"] &&
    (left ++ right).all (·.fields.isEmpty)) "unexpected nullary layout"
  ensure (fields.map (fun f => (f.name, f.ty)) == [("e", .def_ 0), ("other", .def_ 2)])
    "record lost a field or a declared type"
  ensure (st.ctors.get? "Shared" == some [(0, 1), (2, 0)] &&
    st.ctors.get? "First" == some [(0, 0)] && st.ctors.get? "Last" == some [(0, 2)] &&
    st.ctors.get? "End" == some [(2, 1)] && (st.ctors.get? "Missing").isNone)
    "unexpected constructor owners or indices"
  IO.println "ordered-types E, S, Other with Shared at (0,1) and (2,0)"

private def verify (label : String) (g : Graph) (size : Size) (sameType := false) : IO Bool := do
  let some src := bounded g "demo" | throw (IO.userError s!"invalid source {label}")
  ensure (src.size == size) s!"{label} size {repr src.size}"
  IO.println s!"{label} valid {repr src.size}"
  let st ← IO.ofExcept (Pipeline.Surface.Front.run g "demo")
  if label == "ordered-types" then orderedTypes st
  match accept g "demo" with
  | .error e =>
    IO.println s!"{label} Front.run ok, accept refused: {e}"
    return false
  | .ok t =>
    let S := t.model.S
    let i ← IO.ofExcept (stepActOf st S src.init.resolved (fun _ => none) false)
    let n ← IO.ofExcept (stepActOf st S src.next.resolved (Pipeline.Model.selfTy S) true)
    let c ← IO.ofExcept (statePredFn st S (fun _ => none) src.constraint.resolved)
    let v ← IO.ofExcept (statePredFn st S (fun _ => none) src.invariant.resolved)
    let expected : Pipeline.Model :=
      { init := i.a, next := n.a, constraints := [c.e], invs := [v.e]
        deadlock := true, cfg := Pipeline.Surface.elabCfg }
    ensure (decide (t.model.M = expected) && !t.assumptionsOnly && t.state == "S" &&
      t.state == src.layout.state &&
      t.invNames == ["safe"] && t.constraintNames == ["allowed"] &&
      t.stepConstraintNames.isEmpty && t.stepPropNames.isEmpty && t.terminalName.isNone &&
      t.props.isEmpty && t.propErrs.isEmpty && t.ignored.isEmpty && t.stabs.isEmpty &&
      t.leads.isEmpty && (t.inductiveInv matches some []) && (t.rankings matches .ok []))
      s!"{label} did not retain exactly the requested model"
    if sameType then
      ensure (src.layout.enums == [("E", ["A", "B"])]) s!"{label} changed source order"
      let some (Check.TypeDef.mk "E" (.variant [a, b])) := st.types[0]?
        | throw (IO.userError s!"{label} missing two-constructor E")
      ensure (a.name == "A" && b.name == "B" && a.fields.isEmpty && b.fields.isEmpty &&
        st.ctors.get? "A" == some [(0, 0)] && st.ctors.get? "B" == some [(0, 1)])
        s!"{label} changed constructor order, fields or indices"
      let M := t.model.M
      let b := TypedTLA.Val.inr (.bool false)
      ensure (decide (M.evA (fun _ => none) M.init = ([b], false))) "expected initial B"
      ensure (decide (M.evA (Pipeline.Model.env b) M.next = ([b], false)))
        "same-type capture changed B under match A"
      IO.println s!"{label} E[0] A=0 B=1, init B, next B"
    IO.println s!"{label} accept ok, all four bodies and settings retained"
    return true

private def namedStep : Graph :=
  let i := Witness.methods "val"
  let field := Expr.mk (.field (Witness.ref "s" 135) (Witness.ident "n" 137)) ⟨135,138⟩
  Witness.withMethods { i with items := i.items.map fun f =>
    if f.name.text != "step" then f else
      let .mk stmts e sp := f.body
      let body := Block.mk (stmts.map fun
        | .let_ pat t _ loc => .let_ pat t field loc
        | other => other) e sp
      { f with selfParam := none, params := [.mk (Witness.ident "s" 101)
          (Witness.ty "S" 104) ⟨101,105⟩], body } }

private def fixture (exporter label : String) (expected : Option Graph := none) : IO Graph := do
  let g ← parsed exporter s!"scripts/fragment-{label}.spock"
  if let some witness := expected then
    let [f] := g.files | throw (IO.userError "missing entry")
    let [w] := witness.files | throw (IO.userError "missing witness")
    ensure (encFile f.ast == encFile w.ast) s!"{label} differs from kernel fixture"
  return g

-- Keep models in separate files. Rust checks handle-bearing signatures
-- throughout a file, even when the selected model does not use them.
private def effectCases (exporter : String) : IO (List String) := do
  let mut failures := []
  for (m, reason) in [("named", "named state parameter"), ("freeNext", "named state parameter"),
      ("predicate", "named state parameter"), ("freeInit", "free init"),
      ("receiver", "Net moved"), ("threaded", "")] do
    let g ← fixture exporter (if m == "named" then "effect" else s!"effect-{m}")
    let [file] := g.files | throw (IO.userError s!"{m} missing effect entry")
    ensure ((bounded g m).isNone) s!"effect model {m} entered the fragment"
    let st ← IO.ofExcept (Pipeline.Surface.Front.run g m)
    ensure (!st.effects.isEmpty) s!"{m} lost its effect"
    let erased ← IO.ofExcept (SurfaceErase.file file.ast)
    let check {α : Type} (path : String) (r : Except String α) : IO Bool := do
      match r with
      | .ok _ =>
        IO.println s!"effect {m} {path} ok"
        return reason.isEmpty
      | .error msg =>
        IO.println s!"effect {m} {path} refused: {msg}"
        return !reason.isEmpty && msg.contains reason
    unless ← check "accept" (accept g m) do failures := s!"{m} accept" :: failures
    unless ← check "trFx" (trFx st erased m) do failures := s!"{m} trFx" :: failures
  return failures

-- Vary only the declaration of A. Check the exported payload before
-- testing the schema so a parser normalization cannot mask a missing case.
private def sameTypeCase (exporter label : String) : IO Bool := do
  let g ← fixture exporter label
  let [file] := g.files | throw (IO.userError s!"{label} missing entry")
  let .type t :: .struct r :: _ := file.ast.items
    | throw (IO.userError s!"{label} missing declarations")
  let .variant [a, b] := t.def_ | throw (IO.userError s!"{label} missing constructors")
  ensure (wellFormed g && a.name.text == "A" && b.name.text == "B") s!"malformed {label}"
  let nullary ← match label, a.payload with
    | "same-type", .none
    | "same-type-empty-named", .named []
    | "same-type-empty-positional", .positional [] => pure true
    | "same-type-named-field", .named [_]
    | "same-type-positional-field", .positional [_] => pure false
    | _, _ => throw (IO.userError s!"{label} unexpected payload")
  if nullary then
    return ← verify label g ⟨57,8⟩ true
  -- A bare use of A also fails later with a field. Isolate the declaration.
  ensure (schema r [t]).isNone s!"{label} admitted by schema"
  invalid label g
  return true

private def regressions (exporter : String) (control capture : Graph) : IO Unit := do
  let collision := body control "allowed" fun _ => .mk (.bool true) ⟨79,80⟩
  let empty := body control "allowed" fun _ => .mk (.bool true) ⟨265,265⟩
  let mut failures ← effectCases exporter
  for label in ["same-type", "same-type-empty-named", "same-type-empty-positional",
      "same-type-named-field", "same-type-positional-field"] do
    try
      unless ← sameTypeCase exporter label do failures := label :: failures
    catch e =>
      IO.println s!"{label} failed: {e}"
      failures := label :: failures
  -- In a type expression, contextual spellings win even if the same
  -- name is present in the declaration table.
  for x in ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "Self"] do
    let s : Schema := ⟨"S", [(x, ["A"])], []⟩
    let ty := Witness.ty x 0
    let inside := if x == "Self" then some SortTy.state else none
    unless (s.resolve false ty).isNone && s.resolve true ty == inside do
      failures := s!"contextual type {x}" :: failures
  for spelling in ["u8", "Self"] do
    let label := spelling ++ "-annotation"
    let g ← fixture exporter label
    ensure (wellFormed g) s!"malformed {label} fixture"
    let .error msg := Pipeline.Surface.Front.run g "demo"
      | throw (IO.userError s!"checker accepted {label}")
    IO.println s!"{label} Front.run refused: {msg}"
    if (read g "demo").isSome || (bounded g "demo").isSome then
      IO.println s!"source unexpectedly accepted {label}"
      failures := label :: failures
    else IO.println s!"rejected {label}"
  for (label, g) in [("conflicting span", collision), ("empty span", empty),
      ("invalid identifier", Witness.graph "a.b"), ("keyword", Witness.graph "let"),
      ("bare None", ← fixture exporter "bare-None"), ("bare Some", ← fixture exporter "bare-Some")] do
    if label == "conflicting span" || label.startsWith "bare " then
      let .error msg := Pipeline.Surface.Front.run g "demo"
        | throw (IO.userError s!"checker unexpectedly accepted {label}")
      IO.println s!"{label} Front.run refused: {msg}"
    if (bounded g "demo").isSome then
      IO.println s!"source unexpectedly accepted {label}"
      failures := label :: failures
    else IO.println s!"rejected {label}"
  for (label, expected, size) in ([
      ("capture", none, ⟨59,8⟩), ("u8", none, ⟨59,8⟩), ("Self", none, ⟨59,8⟩),
      ("free-next", none, ⟨44,7⟩),
      ("named", some Witness.named, ⟨60,8⟩), ("named-step", some namedStep, ⟨60,8⟩),
      ("free", none, ⟨43,7⟩), ("ordered-types", none, ⟨55,7⟩),
      ("self-let", none, ⟨63,8⟩), ("context", none, ⟨71,8⟩),
      ("shorthand", none, ⟨71,8⟩)] : List (String × Option Graph × Size)) do
    let g ← if label == "capture" then pure capture else fixture exporter label expected
    try
      unless ← verify label g size do failures := label :: failures
    catch e =>
      IO.println s!"{label} failed: {e}"
      failures := label :: failures
  ensure failures.isEmpty s!"failed regressions: {failures.reverse}"

def main (args : List String) : IO Unit := do
  let ["--experimental-fragment", exporter, mode] := args
    | throw (IO.userError "expected --experimental-fragment EXPORTER complete|controls")
  ensure (["controls", "complete"].contains mode) "expected controls or complete"
  checkCallerCapture exporter
  checkEffectCapture exporter
  let capture ← fixture exporter "capture" (some (Witness.graph "__s"))
  let limit ← fixture exporter "bounds"
  let control := Witness.graph "val"
  controls control limit
  ensure (← verify "renamed" control ⟨59,8⟩) "renamed control refused"
  ensure (← verify "bounds" limit ⟨256,16⟩) "boundary control refused"
  if mode == "complete" then regressions exporter control capture
