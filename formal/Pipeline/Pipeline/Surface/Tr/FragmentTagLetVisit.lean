import Pipeline.Surface.Tr.FragmentTagLetTr

/-! # Experimental F0019 / #248, scoped variant lets in the callable traversal -/

namespace Pipeline.Surface.Tr.Fragment.TagLet
open _root_.Surface _root_.Surface.Check Syntax Variant CoveredBody Inventory
open IntLet (inScope)

variable {s : Schema} {h : Header} {c : Copy} {st t z last : St}
  {eid d n : Nat} {owner : String} {g : Graph} {m : String} {src : Source}

theorem block (init : (exprAt (d+3) c.binding.value none).run (inScope [] st) =
      .ok ({ty := .def_ eid},inScope [] t))
    (tail : (exprAt (d+3) c.test (some .bool)).run (push c.binding.binder.text eid t) =
      .ok ({ty := .bool},push c.binding.binder.text eid z)) :
    (blockAt (d+4) (.mk [c.binding.stmt] c.test c.outer) (some .bool)).run st =
      .ok ({ty := .bool},z) := by
  have ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
      (Except.ok x >>= k) = k x := rfl
  apply Nested.pop (sc := [(c.binding.binder.text,.def_ eid,.none)])
  simp only [Sequential.visitAt,Sequential.Binding.stmt,List.forIn_cons,List.forIn_nil,
    StateT.run_bind,Option.mapM_none,StateT.run_pure,pure_bind,ok_bind,init]
  rw [letPatternAt]
  simp only [List.length_singleton,beq_self_eq_true,↓reduceIte,pathText,List.map_cons,
    List.map_nil,String.intercalate_singleton,Check.bind,StateT.run_modify,pure_bind]
  change ((exprAt (d+3) c.test (some .bool)).run (push c.binding.binder.text eid t) >>= _) = _
  rw [tail]
  rfl

def Final (h : Header) (c : Copy) (last : St) : Prop :=
  ∃ owner eid, Recorded h last owner eid (Deep.leafAt 16 c.binding.value) ∧
    (∀ cx : Cx, cx.key = headerKey h →
      {cx with st := last}.tyAtRec 0 c.binding.value.sp = some (.def_ eid)) ∧
    ReadsLocal h last eid c.left ∧ ReadsLocal h last eid c.right

def Post (s : Schema) (h : Header) (last : St) : Prop :=
  Result h last (Deep.focus (Classify.site s h)) ∧ ∀ c, Shape h c → Final h c last

theorem visit (u : Shape h c) (tree : Deep.Tree s h [] owner false 16 c.binding.value n)
    (lim : n ≤ 272) : VisitWith s h (Post s h) := by
  intro id st hs ready scalar basis ds
  obtain ⟨placed,_,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨p,sub,loc⟩ := placed.suffix u.body
  obtain ⟨first,q,qsub,sep,rest⟩ := Sequential.binding_at (b := c.binding) loc
  have input := Deep.enter_input u.kind sub ready scalar basis
  have l := Mixed.within first
  have r : Inside p c.sp := qsub.trans rest.nil.span
  have apart : Variant.Apart c.sp c.binding.value.sp := by
    have i : Inside q c.sp := rest.nil.span
    intro _ a b
    unfold Inside at *
    omega
  obtain ⟨_,eid,init,_,_,f,b,keep⟩ := tree.one first
    (Deep.input_scope (input.restrict l)) (d := 99992) (by omega)
  obtain ⟨t,rfl,frame,base⟩ := Deep.strip f b
  obtain ⟨z,tail,after,final,left,right⟩ := compare u rest.nil
    ((input.restrict r).after frame base apart) eid 99986
  have run := block (c := c) (d := 99996) init tail
  have whole := (frame.widen (sub.trans l)).trans (after.widen (sub.trans r))
  obtain ⟨next,prior⟩ := Deep.suffix whole ready final.plain
  let mid := {leaveBody st z with cur := 0}
  have reg : Deep.Region (enterBody id h st) (inScope [] (enterBody id h st)) (inScope [] t)
      mid c.binding.value.sp := by
    refine ⟨rfl,rfl,fun _ _ => ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩,after.types,?_⟩
    intro w i
    obtain ⟨a,b,c,d⟩ := after.outside w (fun j => apart w j i)
    exact ⟨a,b,c,d⟩
  have locals {last} (body : Positions.BodyAt h mid last) :
      ReadsLocal h last eid c.left ∧ ReadsLocal h last eid c.right := by
    obtain ⟨x,y,_⟩ := children rest.nil
    have move {a : LocalRef} (pos : Located c.sp a.name) (saved : ReadsLocal h z eid a) :
        ReadsLocal h last eid a := by
      have site := (sub.trans r).trans pos.span
      intro cx key
      exact ⟨(body.res (site.trans pos.tight.pathSpan) cx).trans (saved cx key).1,
        (body.ty site cx).trans (saved cx key).2⟩
    exact ⟨move x left,move y right⟩
  refine ⟨mid,?_,next,rfl,whole.typeUnits,prior,⟨whole.names,whole.ctors,whole.consts⟩,?_,?_⟩
  · rw [bodyLoop_cons ready.scope sig hit]
    simp only [checkBody,u.kind,Check.block,u.body,StateT.run_bind]
    change (blockAt checkDepth _ (some .bool)).run _ = _ at run
    rw [run]
    rfl
  · intro last body plain layout
    constructor
    · intro _ act
      cases act.act.symm.trans u.kind
    intro _ arity
    obtain ⟨state,unit⟩ := Witness.Action.context_frame true h last
    have key := Inventory.context_key true h last
    obtain ⟨_,⟨ctors,slot,rfl⟩,i,ok⟩ := (keep ready (sub.trans l) reg body).2 (Scope.origin h last)
      state unit key plain layout 997 (by omega)
    obtain ⟨x,y⟩ := locals body
    exact ⟨_,Deep.predicate sig u.body plain arity (render u x y state unit key plain slot 992 ok)⟩
  intro last body
  constructor
  · have miss : Classify.residual h.2.body ≠ [] := fun eq => u.excludes (.inr ⟨u.kind,eq⟩)
    simp [Classify.site,u.kind,miss,Deep.focus,Variant.Result]
  intro a shape
  obtain rfl := u.unique shape
  obtain ⟨x,y⟩ := (keep ready (sub.trans l) reg body).1
  exact ⟨owner,eid,x,y,locals body⟩

def Coverage (g : Graph) : Prop :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Classify.Form h ∨ ∃ c, Shape h c

theorem previous (old : Classify.Coverage g) : Coverage g :=
  fun f hf h mem => .inl (old f hf h mem)

/-- The negative scan in Shape just separates the proof branches.
A caller covering a copy need only establish the positive syntax. -/
theorem cover (kind : h.2.kind = .fn)
    (body : h.2.body = .mk [c.binding.stmt] c.test c.outer)
    (left : c.left.use.text = c.binding.binder.text)
    (right : c.right.use.text = c.binding.binder.text)
    (seen : Deep.gaps 16 [] c.binding.value = []) :
    Classify.Form h ∨ ∃ a, Shape h a := by
  by_cases num : Inference.gaps 16 [] c.binding.value = []
  · refine .inl (.inr ⟨kind,?_⟩)
    rw [body]
    have single (r : LocalRef) : Classify.side 15 [c.binding.binder.text] r.name = [] :=
      Classify.side_iff.mpr (.inr rfl)
    exact List.append_eq_nil_iff.mpr ⟨num,List.append_eq_nil_iff.mpr ⟨single _,single _⟩⟩
  exact .inr ⟨c,kind,body,left,right,seen,num⟩

theorem visits (v : Valid g m src) (cases : Coverage g) :
    ∃ file label, g.files = [file] ∧ src.layout.fields = [(label,.int)] ∧
      ∀ h ∈ file.ast.items.flatMap headers, VisitWith src.layout h (Post src.layout h) := by
  obtain ⟨file,hf,_⟩ := wellFormed_file v.2.1
  have actions : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers,
      h.2.kind = .action → Nonempty (CoveredBody h) := by
    intro f hf h mem act
    rcases cases f hf h mem with (old | ⟨fn,_⟩) | ⟨c,u⟩
    · exact old
    · cases fn.symm.trans act
    · cases u.kind.symm.trans act
  obtain ⟨label,fields⟩ := Classify.fields_of_actions v actions
  refine ⟨file,label,hf,fields,?_⟩
  intro h mem
  rcases cases file (by rw [hf]; simp) h mem with old | ⟨c,u⟩
  · have source := Classify.source v hf fields mem old
    intro id st hs ready scalar basis ds
    obtain ⟨mid,run,tail,mode,units,prior,tables,saved,reads⟩ :=
      Deep.visit v hf fields mem source ready scalar basis ds
    exact ⟨mid,run,tail,mode,units,prior,tables,saved,fun last body =>
      ⟨reads last body,fun _ shape => (shape.excludes old).elim⟩⟩
  obtain ⟨_,_,tree,lim⟩ := derive v hf mem fields u
  exact visit u tree lim

end Pipeline.Surface.Tr.Fragment.TagLet
