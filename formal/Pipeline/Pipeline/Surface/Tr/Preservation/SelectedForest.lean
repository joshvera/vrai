import Pipeline.Surface.Tr.Preservation.ChoiceForest
import Pipeline.Surface.Tr.Preservation.ChoiceBounds

/-! # Experimental F0019 / #249, guarded forests on the selected method

The grammar reads the same request as Valid. The scalar schema, empty ordinary
parameter list and companion syntax are source restrictions. The caller
supplies no file order, arm list, span budget, checker state or translation.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.ForestSelection
open _root_.Surface

/-- The outer spans are unconstrained. Only the selected syntax matters. -/
def Selected (src : Source) (es : List _root_.Surface.Expr) : Prop :=
  ∃ sp outer, src.next.decl.body = .mk [] (.mk (.any [] (.arms es)) sp) outer

private def readArms : _root_.Surface.Block → Option (List _root_.Surface.Expr)
  | .mk [] (.mk (.any [] (.arms es)) _) _ => some es
  | _ => none

theorem unique {src : Source} {xs ys} (left : Selected src xs) (right : Selected src ys) :
    xs = ys := by
  obtain ⟨_,_,a⟩ := left
  obtain ⟨_,_,b⟩ := right
  have same : some xs = some ys := congrArg readArms (a.symm.trans b)
  exact Option.some.inj same

/-- The predicate sees the exact alternatives in the selected block.
There is no independently supplied arm list or constraint on the two spans. -/
inductive AtBody (P : List _root_.Surface.Expr → Prop) : _root_.Surface.Block → Prop where
  | choice {es sp outer} (arms : P es) :
      AtBody P (.mk [] (.mk (.any [] (.arms es)) sp) outer)

def OnNext (g : Graph) (m : String) (P : List _root_.Surface.Expr → Prop) : Prop :=
  match Fragment.read g m with
  | none => False
  | some src => AtBody P src.next.decl.body

variable {g : Graph} {m : String} {src : Source} {P : List _root_.Surface.Expr → Prop}

theorem body_iff (b : _root_.Surface.Block) :
    AtBody P b ↔ ∃ es, (∃ sp outer, b = .mk [] (.mk (.any [] (.arms es)) sp) outer) ∧ P es := by
  constructor
  · intro hit
    cases hit with
    | choice arms => exact ⟨_,⟨_,_,rfl⟩,arms⟩
  · rintro ⟨es,⟨sp,outer,rfl⟩,arms⟩
    exact .choice arms

/-- Both directions use the actual source returned by the independent reader. -/
theorem onNext_iff (valid : Valid g m src) :
    OnNext g m P ↔ ∃ es, Selected src es ∧ P es := by
  unfold OnNext
  rw [valid.1]
  exact body_iff (P := P) src.next.decl.body

theorem selected_iff {es} (valid : Valid g m src) (sel : Selected src es) :
    OnNext g m P ↔ P es := by
  rw [onNext_iff valid]
  constructor
  · rintro ⟨xs,selected,ok⟩
    rw [← unique selected sel]
    exact ok
  · exact fun ok => ⟨es,sel,ok⟩

theorem duplicate_control (e : _root_.Surface.Expr) (sp outer : Span) :
    AtBody (fun es => es = [e,e]) (.mk [] (.mk (.any [] (.arms [e,e])) sp) outer) ∧
    ¬ AtBody (fun es => es = [e]) (.mk [] (.mk (.any [] (.arms [e,e])) sp) outer) := by
  refine ⟨.choice rfl,?_⟩
  intro hit
  cases hit with
  | choice eq => cases eq

end Pipeline.Surface.Tr.Fragment.Preservation.ForestSelection

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.ChoiceOutcomes
open _root_.Surface TypedTLA ChoiceList ForestSelection
open GuardedChoiceEvents (LabelTree Event layers)

variable {g : Graph} {m : String} {src : Source} {f : Labels} {D K : Nat}
  {s : Schema} {h : Header} {es : List SExpr} {ps : TypeWrites} {sp outer : Span}

/-- Syntax only. Classify.Form covers the other selected bodies, including
a shared predicate. The header owners are recovered from validity. -/
structure ReceiverFile (src : Source) : Prop where
  state : src.layout.state = "S"
  fields : src.layout.fields = [("n",.int)]
  args : src.next.decl.params = []
  init : ∀ o, Classify.Form (o,src.init.decl)
  allow : ∀ o, Classify.Form (o,src.constraint.decl)
  safe : ∀ o, Classify.Form (o,src.invariant.decl)

def SelectedForest (g : Graph) (m : String) (f : Labels) (D K : Nat) : Prop :=
  OnNext g m (fun xs => Forest xs f D K) ∧
    match Fragment.read g m with
    | none => False
    | some selected => ReceiverFile selected

theorem selected_arms (v : Valid g m src) :
    SelectedForest g m f D K ↔ ReceiverFile src ∧ ∃ es, Selected src es ∧ Forest es f D K := by
  unfold SelectedForest
  rw [onNext_iff v,v.1]
  exact and_comm

/-- Distinct init and next requests force a state input. With no ordinary
parameters the only independently accepted input is a moved receiver. -/
theorem selected_receiver {file : SourceFile} {o : Option Ident}
    (v : Valid g m src) (hf : g.files = [file])
    (mem : (o,src.next.decl) ∈ file.ast.items.flatMap headers)
    (args : src.next.decl.params = []) :
    ∃ p, src.next.decl.selfParam = some ⟨.move,p⟩ := by
  obtain ⟨_,_,model,spec,_⟩ := request_paths v hf
  have t := Inventory.targets v hf model spec
  have arity := t.next.arity 0
  rw [ite_eq_right (mt beq_iff_eq.mp t.kinds.distinct)] at arity
  have params : Params src.layout o.isSome src.next.decl :=
    ((signature_inputs v hf).typed _ mem).2.2
  cases self : src.next.decl.selfParam with
  | none =>
    rw [parameterTypes,self,args] at arity
    change ([] : List Check.Ty) = [.def_ 0] at arity
    cases arity
  | some b =>
    obtain ⟨mode,p⟩ := b
    cases mode with
    | move => exact ⟨p,rfl⟩
    | borrow =>
      rw [Params,self,args] at params
      exact False.elim params

/-- Retain the charge for the function when extracting its body depth. -/
private theorem moved_size {q method fn sz p}
    (hit : functionSize s q method fn = some sz)
    (recv : fn.selfParam = some ⟨.move,p⟩) (args : fn.params = []) (act : fn.kind = .action) :
    method = true ∧
      ∃ t, block s true (expr s true 16) [("self",.state)] true (some .state) fn.body = some t ∧
        t.size.depth < sz.depth := by
  simp only [functionSize,recv,args,act,Option.bind_eq_bind,Option.bind_eq_some_iff,
    pure,Option.some.injEq] at hit
  cases method
  · simp [guard, failure] at hit
  · obtain ⟨_,_,_,_,_,_,_,rfl,_,_,t,run,_,_,rfl⟩ := hit
    exact ⟨rfl,t,run,child_depth (xs := [leaf,t.size,leaf]) (.tail _ (.head _))⟩

private theorem method_input {file : SourceFile} {p}
    (v : Valid g m src) (hf : g.files = [file]) (mem : h ∈ file.ast.items.flatMap headers)
    (recv : h.2.selfParam = some ⟨.move,p⟩) (args : h.2.params = []) (act : h.2.kind = .action) :
    (headerPath h).length = 2 ∧
    ∃ t, block src.layout true (expr src.layout true 16) [("self",.state)] true (some .state)
      h.2.body = some t ∧ t.size.depth + 3 ≤ 16 := by
  obtain ⟨run,_,_,depth⟩ := v
  unfold read at run
  rw [hf] at run
  dsimp only at run
  split at run <;> try contradiction
  split at run <;> try contradiction
  split at run <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,_,_,_,_,_,_,_,_,parts,rfl⟩ := run
  obtain ⟨item,inside,member⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,hit,up⟩ := sized_member parts item inside
  cases item <;> simp only [headers,List.mem_nil_iff,List.mem_singleton] at member <;>
    try contradiction
  · obtain ⟨fn,there,rfl⟩ := List.mem_map.mp member
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
    obtain ⟨_,_,_,methods,rfl⟩ := hit
    obtain ⟨_,checked,inner⟩ := sized_member methods fn there
    obtain ⟨_,t,body,below⟩ := moved_size checked recv args act
    dsimp only at depth up
    exact ⟨rfl,t,body,by omega⟩
  · subst h
    have absurd := (moved_size hit recv args act).1
    cases absurd

section
open _root_.Surface.Check Mixed CoveredBody Variant Inventory TypedChain

/-- Thread the exact receiver writes through the callable loop. The range
discharges freshness against earlier headers and stability across later ones. -/
private theorem advance_choice (name : s.state = "S") (fields : s.fields = [("n",.int)])
    (act : h.2.kind = .action) (shape : h.2.body = .mk [] (anyAt sp es) outer)
    (range : Mixed.Range h.2.span ps)
    (visit : ∀ {id st}, Recording.Slots s h id st ps →
      (Check.stepBlock (.mk [] (anyAt sp es) outer) (.def_ id)).run st =
        .ok ((),Mixed.save id (headerKey h) st ps)) :
    Advance s h (After h (CompareGuards.Recorded s h ps)) := by
  intro id st hs ready scalar _ ds
  obtain ⟨_,_,sig,hit,_⟩ := ready.inputs h (.head _)
  let start := enterBody id h st
  have slots : Mixed.Ready s h id start ps :=
    ⟨⟨scalar.layout,scalar.concrete⟩,fun has => .self has (by simp [start,enterBody,bodyContext,has]),
      range.unique,fun w m => ready.fresh (.head _) (range.inside w m)⟩
  have checked : (checkBody id h.2).run start =
      .ok ((),Mixed.save id (headerKey h) start ps) := by
    rw [checkBody,act,shape]
    have plain := ready.scope.plain
    have owner := ready.scope.hit
    rw [name] at owner
    exact visit ⟨slots,⟨plain.cur,plain.root,plain.subs,plain.structs,plain.types⟩,owner,fields⟩
  have loop (ds) : (bodyLoop (h :: hs) ds).run st =
      (bodyLoop hs ds).run (finishParams ps [] id h st) := by
    rw [bodyLoop_cons ready.scope sig hit,checked]
    rfl
  have stable : Unchanged st (finishParams ps [] id h st) := by
    have u := CompareGuards.preserve id (headerKey h) start ps
    exact ⟨u.names,u.ctors,u.consts⟩
  refine ⟨_,loop ds,written_suffix ready range.inside (by simp),rfl,
    (Mixed.frame id (headerKey h) start ps).2.2.2.1,
    fun _ i => written_keeps range.inside (by simp) id st i,stable,?_⟩
  intro last body tables
  have owner : last.names.get? s.state = some (.def_ id) := by
    rw [(stable.trans tables).names,ready.scope.hit]
  obtain ⟨reads,miss⟩ := written_types range ready body
  have unit : (NamedLt.bound h last).unit = 0 := (Witness.Action.context_frame true h last).2
  rw [unit] at miss
  exact ⟨id,st,hs,ready,owner,checked,loop,body,range,reads,miss⟩

private theorem selected_front {file : SourceFile}
    (v : Valid g m src) (syntaxOk : ReceiverFile src)
    (hf : g.files = [file]) (mem : h ∈ file.ast.items.flatMap headers)
    (path : headerPath h = src.next.path)
    (others : ∀ j ∈ file.ast.items.flatMap headers, Classify.Form j ∨ j = h)
    (step : Advance src.layout h (After h (CompareGuards.Recorded src.layout h ps))) :
    ∃ last id, Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      ChoiceBridge.Layout (ChoiceBridge.context src.next last) id ∧
      Mixed.Reads id (ChoiceBridge.context src.next last) ps := by
  let post := fun j last => j = h → CompareGuards.Recorded src.layout h ps last
  let test := fun j => j = h ∨ Scoped.Shape j ∨ ¬ Branch.Prior j
  have steps : ∀ {f}, g.files = [f] → ∀ j ∈ f.ast.items.flatMap headers,
      Advance src.layout j (fun i t => After j (post j) i t ∧
        (¬ test j → Saved src.layout i j t)) := by
    intro f eq j hj id st hs ready scalar basis ds
    have same := List.singleton_inj.mp (eq.symm.trans hf)
    subst f
    by_cases key : j = h
    · subst j
      obtain ⟨mid,loop,tail,mode,units,keep,tables,read⟩ := step ready scalar basis ds
      exact ⟨mid,loop,tail,mode,units,keep,tables,
        fun last body stable _ => read last body stable,fun no => (no (.inl rfl)).elim⟩
    · have prior : Guarded.Prior j :=
        .inl (.inl (.inl (.inl ((others j hj).resolve_right key))))
      obtain ⟨mid,loop,tail,mode,units,keep,tables,_,saved⟩ :=
        Branch.structural_step v hf syntaxOk.fields hj prior ready scalar basis ds
      exact ⟨mid,loop,tail,mode,units,keep,tables,
        fun _ _ _ same => (key same).elim,fun no => saved (fun old => no (.inr old))⟩
  obtain ⟨f,_,_,_,_,_,id,_,_,last,r,tables,scalar,_,read⟩ :=
    produced_for (test := test) (reads := post) v syntaxOk.fields steps
  have same := List.singleton_inj.mp (r.prepared.file.symm.trans hf)
  subst f
  obtain ⟨j,_,_,_,key,_,_,_,_,reads,_⟩ := (read h mem).1 rfl
  have owner : last.names.get? src.layout.state = some (.def_ id) := by
    rw [tables.names,r.prepared.start.owner.hit]
  have sameId : j = id := by
    have eq := Option.some.inj (key.symm.trans owner)
    injection eq
  subst j
  obtain ⟨label,fields,slot⟩ := scalar.layout
  have labelEq := (Prod.mk.inj (List.cons.inj (fields.symm.trans syntaxOk.fields)).1).1
  rw [syntaxOk.state,labelEq] at slot
  refine ⟨last,id,r.front,r.lower.result.state,⟨⟨r.plain,slot⟩,rfl⟩,?_⟩
  have keyEq : String.intercalate "::" src.next.path = headerKey h := by
    rw [← path]
    obtain ⟨_|o,_⟩ := h <;> simp [headerPath,headerKey]
  intro w found
  have seen := reads w found
  change (Witness.Action.context true h last).tyAtRec
    (Witness.Action.context true h last).unit w.1 = _ at seen
  simp only [Cx.tyAtRec,context_key,(Witness.Action.context_frame true h last).1,
    (Witness.Action.context_frame true h last).2] at seen
  simp only [Cx.tyAtRec,ChoiceBridge.context,keyEq]
  exact seen

end

/-- The block rule only needs the result of its tail inference. Keep the
recursive reader opaque while removing the empty statement list. -/
private theorem empty_tail {infer : Infer} {e : SExpr} {t : Typed}
    (hit : block s true infer [("self",.state)] true (some .state) (.mk [] e outer) = some t)
    (size : t.size.depth + 3 ≤ 16) :
    ∃ u, infer [("self",.state)] true (some .state) e = some u ∧ u.size.depth ≤ 12 := by
  simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.some.injEq] at hit
  obtain ⟨u,run,rfl⟩ := hit
  have smaller := child_depth (x := u.size) (.head [])
  change (node [u.size]).depth + 3 ≤ 16 at size
  exact ⟨u,run,by omega⟩

private theorem choice_inputs {d : Nat} {t : Typed}
    (hit : block s true (expr s true (d+1)) [("self",.state)] true (some .state)
      (.mk [] (anyAt sp es) outer) = some t)
    (size : t.size.depth + 3 ≤ 16) :
    1 ≤ es.length ∧ es.length ≤ 8 ∧ ∀ e ∈ es, InputIn s [("self",.state)] 0 d e := by
  obtain ⟨_,tail,bound⟩ := empty_tail hit size
  exact choice_children (r := 0) tail bound

/-- Expose exactly one evaluator equation before specializing the depth.
The child actions stay under the ordered fold. -/
private theorem choice_fold (d : Nat) (ρ : Locals) :
    action s true (d+1) ρ (.mk (.any [] (.arms es)) sp) =
      es.foldr (fun a r => combine (action s true d ρ a) r) ([],false) := by
  rw [action]

private theorem selected_fold (two : src.next.path.length = 2)
    (args : src.next.decl.params = [])
    (shape : src.next.decl.body = .mk [] (.mk (.any [] (.arms es)) sp) outer) (n : Int) :
    successors src (row "n" n) =
      es.foldr (fun a r => combine (action src.layout true 15 (receiver "n" n) a) r)
        ([],false) := by
  simp only [successors,run,two,entry,args,shape,statements]
  exact choice_fold (s := src.layout) (es := es) (sp := sp) 15 (receiver "n" n)

/-- Finish the source and checker traversal before introducing the production
translator. The same writes supply the arm derivation and the same labels
describe the uncollapsed source events and the successor fold. -/
private theorem selected_walk (v : Valid g m src) (fileForm : ReceiverFile src)
    (shape : src.next.decl.body = .mk [] (.mk (.any [] (.arms es)) sp) outer)
    (branches : Forest es f D K) :
    src.next.decl.selfParam.isSome = true ∧
    ∃ (last : Check.St) (id : Nat) (tree : LabelTree),
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      ChoiceBridge.Layout (ChoiceBridge.context src.next last) id ∧
      ChoiceBridge.Arms (ChoiceBridge.context src.next last) id es tree ∧
      (∀ n, tree.labels n = f n) ∧
      ∀ n, sourceEvents src.layout n 15 es = (f n).map Order.raw ∧
        successors src (row "n" n) = ((outputs (f n)).1.map (row "n"),(outputs (f n)).2) := by
  obtain ⟨file,i,o,c,a,hf,mem,path,kinds,all⟩ := Reuse.selected_headers v
  let header : Header := (o,src.next.decl)
  have args := fileForm.args
  obtain ⟨p,moved⟩ := selected_receiver v hf mem args
  have recv : src.next.decl.selfParam.isSome = true := by rw [moved] <;> rfl
  obtain ⟨method,t,blockOk,size⟩ :=
    method_input (h := header) v hf mem moved args kinds.next
  have two : src.next.path.length = 2 := by rw [← path] <;> exact method
  have body : header.2.body = .mk [] (anyAt sp es) outer := shape
  rw [body] at blockOk
  obtain ⟨pos,_,inputs⟩ := choice_inputs (d := 15) blockOk size
  have loc : Syntax.Located header.2.span (anyAt sp es) :=
    ((header_ranges v.2.1 hf).1 header mem).tail shape
  obtain ⟨ps,checked,plan⟩ := branches.plan (choice_ranges loc)
  obtain ⟨range,visit,source⟩ :=
    checked.method_walk (h := header) fileForm.fields inputs loc recv
  have others : ∀ j ∈ file.ast.items.flatMap headers, Classify.Form j ∨ j = header := by
    intro j member
    rcases all j member with rfl | rfl | rfl | rfl
    · exact .inl (fileForm.init i)
    · exact .inr rfl
    · exact .inl (fileForm.allow c)
    · exact .inl (fileForm.safe a)
  have step : Variant.Advance src.layout header
      (TypedChain.After header (CompareGuards.Recorded src.layout header ps)) := by
    intro id st hs ready scalar basis ds
    exact advance_choice (h := header) (sp := sp) (es := es) (outer := outer)
      fileForm.state fileForm.fields kinds.next shape range (visit outer) ready scalar basis ds
  obtain ⟨last,id,front,state,layout,reads⟩ :=
    selected_front (h := header) (ps := ps) v fileForm hf mem path others step
  rcases plan.derive reads with ⟨empty,_⟩ | ⟨tree,form,_,_,labels⟩
  · rw [empty] at pos
    exact (Nat.not_succ_le_zero 0 pos).elim
  refine ⟨recv,last,id,tree,front,state,layout,form,labels,?_⟩
  intro n
  obtain ⟨each,rows⟩ := source n
  exact ⟨each,(selected_fold two args shape n).trans rows⟩

/-- One selected forest and one valid input determine a checked state and
a translated action for every checked64 receiver. The two event lists
keep failed occurrences before either fold collapses errors to a bit. -/
theorem translate_preserves_of_selected_forest
    (forest : SelectedForest g m f D K) (v : Valid g m src) :
    ∃ (es : List SExpr) (last : Check.St) (id : Nat) (a : ChoiceBridge.Step) (tree : LabelTree),
      Selected src es ∧ Forest es f D K ∧
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      stepActOf last .int src.next.resolved ChoiceBridge.env true = .ok a ∧
      a.a = .any tree.arms ∧ tree.height ≤ 6 ∧
      ∀ (cfg : Cfg), cfg.ints = .checked64 → ∀ (n : Int) (below : Nat → List Action → List Event),
        let events := layers cfg (Model.env (.int n)) below 7 15 tree.arms
        let result := evalActionM cfg (Model.env (.int n)) a.a
        tree.labels n = f n ∧ sourceEvents src.layout n 15 es = (f n).map Order.raw ∧
        events = (f n).map Order.typed ∧ GuardedChoiceEvents.collect events = result ∧
        Same "n" (successors src (row "n" n)) result := by
  obtain ⟨fileForm,es,⟨sp,outer,shape⟩,branches⟩ := (selected_arms v).mp forest
  obtain ⟨recv,last,id,tree,front,state,layout,form,labels,source⟩ :=
    selected_walk v fileForm shape branches
  obtain ⟨act,translated,body,observe⟩ :=
    ChoiceBridge.translate_preserves_of_valid v recv shape layout form
  refine ⟨es,last,id,act,tree,⟨sp,outer,shape⟩,branches,front,state,translated,body,
    (form.valid_bounds v shape).2,?_⟩
  intro cfg mode n below
  obtain ⟨each,rows⟩ := source n
  obtain ⟨ordered,fold,result⟩ := observe cfg mode n below
  rw [labels n] at ordered result
  refine ⟨labels n,each,ordered,fold,?_⟩
  rw [rows,result]
  exact ⟨(f n).filter i64,rfl,rfl,rfl⟩

private theorem demo_file (v : Valid (graph [] (choice liftSteps)) "demo" src) :
    ReceiverFile src := by
  have sel := Witness.select_methods (i := implementation [] (choice liftSteps)) v
  have companion (b : Binding) (member : b.decl ∈ (implementation [] (choice liftSteps)).items)
      (other : b.decl.name.text ≠ "step") (o : Option Ident) : Classify.Form (o,b.decl) := by
    change b.decl ∈ [_,_,_,_] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with eq | eq | eq | eq
    · rw [eq]
      exact .inl ⟨.literal Capture.init rfl (sp := ⟨70,84⟩) rfl⟩
    · exact (other (by rw [eq] <;> rfl)).elim
    · rw [eq]
      exact .inl ⟨.visit (.predicate rfl (outer := ⟨263,271⟩) (nest := .lit true ⟨265,269⟩) rfl)⟩
    · rw [eq]
      exact .inr ⟨rfl,rfl⟩
  refine ⟨sel.state,sel.fields,?_,
    companion src.init sel.roles.init.mem ?_,companion src.constraint sel.roles.allow.mem ?_,
    companion src.invariant sel.roles.safe.mem ?_⟩
  · rw [next_decl (ss := []) (e := choice liftSteps) v] <;> rfl
  · rw [sel.roles.init.label]; decide
  · rw [sel.roles.allow.label]; decide
  · rw [sel.roles.safe.label]; decide

/-- A singleton sibling is itself a valid forest. Substituting its labels
on the same selected graph would give the same source trace two lengths. -/
theorem selected_control :
    (∃ src, Valid (graph [] (choice liftSteps)) "demo" src ∧
      Selected src liftSteps ∧ ¬ Selected src [result 185 7]) ∧
    SelectedForest (graph [] (choice liftSteps)) "demo"
      (fun n => gate n 1 1 [n+2] ++ [7,7]) 7 19 ∧
    Forest [result 185 7] (fun _ => [7]) 3 9 ∧
    ¬ SelectedForest (graph [] (choice liftSteps)) "demo" (fun _ => [7]) 3 9 := by
  obtain ⟨src,_,_,v,_⟩ := forestControl
  have selected : Selected src liftSteps := by
    refine ⟨⟨114,230⟩,⟨112,233⟩,?_⟩
    rw [next_decl (ss := []) (e := choice liftSteps) v] <;> rfl
  have full : SelectedForest (graph [] (choice liftSteps)) "demo"
      (fun n => gate n 1 1 [n+2] ++ [7,7]) 7 19 := by
    refine (selected_arms v).mpr ⟨demo_file v,liftSteps,selected,?_⟩
    have child := Forest.shift 158 2 (by decide) .nil
    have rest := Forest.lit 185 7 (by decide) (.lit 206 7 (by decide) .nil)
    exact Forest.guarded 115 180 1 1 (by decide) (by decide) (by simp) child rest
  refine ⟨⟨src,v,selected,?_⟩,full,.lit 185 7 (by decide) .nil,?_⟩
  · intro other
    have size : (3 : Nat) = 1 := congrArg List.length (ForestSelection.unique selected other)
    cases size
  · intro wrong
    obtain ⟨xs,_,_,_,_,left,_,_,_,_,_,_,seen⟩ := translate_preserves_of_selected_forest full v
    obtain ⟨ys,_,_,_,_,right,_,_,_,_,_,_,bad⟩ := translate_preserves_of_selected_forest wrong v
    have same := ForestSelection.unique left right
    let cfg : Cfg := { ints := .checked64 }
    have real := (seen cfg rfl (-1) (fun _ _ => [])).2.1
    have fake := (bad cfg rfl (-1) (fun _ _ => [])).2.1
    rw [same] at real
    have size := congrArg List.length (real.symm.trans fake)
    change (3 : Nat) = 1 at size
    cases size

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.ChoiceOutcomes
