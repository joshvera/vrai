import Pipeline.Surface.Tr.FragmentVariantLoop

/-! # Experimental F0019 / #248, numeric prefixes with a typed continuation -/

namespace Pipeline.Surface.Tr.Fragment.Variant.Deep
open _root_.Surface _root_.Surface.Check Syntax LocalTail CoveredBody TypedTLA
open Sequential (binding_at visitAt visitAt_cons)
open IntLet (inScope)
open Mixed (within)

/-- Shared by a variant-valued operand and the Boolean predicate. The
owner id is determined by checking, then used by both read contracts. -/
structure Target where
  owner : String
  want : Nat → Option Check.Ty
  result : Nat → Check.Ty
  observed : Nat → St → Prop
  layout : Nat → St → TypedTLA.Ty → Prop

abbrev Render := Nat → (Γ : TyEnv) → Cx → E (STm .empty Γ)
def term (e : SExpr) : Render := fun d Γ cx => tr d .empty Γ cx e
def blockTerm (ss : List SStmt) (e : SExpr) : Render := fun d Γ cx => trBlock d .empty Γ cx ss e

def Rendered (s : Schema) (h : Header) (ns : List String) (id n : Nat)
    (target : Target) (eid : Nat) (last : St) (render : Render) :=
  ∀ {Γ cx}, Scope.VisibleAt h ns Γ cx → cx.st = last → cx.unit = 0 → cx.key = headerKey h →
    NamedLt.Plain last → Scalar s id last → ∀ fuel, n ≤ fuel →
      ∃ τ, target.layout eid last τ ∧ ∃ t : Tm .empty Γ τ, render fuel Γ cx = .ok ⟨τ,t⟩

/-- Relate only this region to declaration entry and body exit. The
intermediate states need not agree elsewhere, even within the header. -/
structure Region (base st t mid : St) (p : Span) : Prop where
  cur : st.cur = base.cur
  mode : st.synthetic = base.synthetic
  before : ∀ q, Inside p q → SameAt base st q
  types : mid.types = t.types
  after : ∀ q, Inside p q → SameAt t mid q

def Keeps (s : Schema) (h : Header) (ns : List String) (id n : Nat)
    (target : Target) (render : Render) (p : Span) (st t : St) (eid : Nat) :=
  ∀ {base hs mid last}, LoopReady s id (h :: hs) base → Inside h.2.span p →
    Region (enterBody id h base) st t mid p → Positions.BodyAt h mid last →
    target.observed eid last ∧ Rendered s h ns id n target eid last render

def TailRun (s : Schema) (h : Header) (ns : List String) (id n : Nat)
    (target : Target) (e : SExpr) :=
  ∀ {p st d}, Located p e → Input s h ns id e.sp st → 6*n ≤ d →
    ∃ t eid, (exprAt (d+7) e (target.want eid)).run st = .ok ({ty := target.result eid},t) ∧
      st.names.get? target.owner = some (.def_ eid) ∧ Frame e.sp st t ∧ Basis s t ∧
      Keeps s h ns id (3*n) target (term e) e.sp st t eid

/-- Charge each statement once. The terminal judgment determines the
remaining fuel under the final lexical environment. -/
inductive Chain (s : Schema) (h : Header) (depth : Nat) (K : List String → Nat → Prop) :
    List String → List SStmt → Nat → Prop where
  | done {ns n} (endpt : K ns n) : Chain s h depth K ns [] n
  | step (b : Sequential.Binding) {ns ss w a n}
      (init : Grouped.Trace s h .value ns depth b.value w ⟨[],[]⟩ a)
      (tail : Chain s h depth K (b.binder.text :: ns) ss n) :
      Chain s h depth K ns (b.stmt :: ss) (max a n + 1)

variable {s : Schema} {h : Header} {hs : List Header} {ns : List String} {ss : List SStmt}
  {base st t z mid last : St} {p q : Span} {id eid n a d depth k : Nat} {e : SExpr}
  {w : Writes} {target : Target} {render : Render} {K : List String → Nat → Prop}
  {sc : List (String × Check.Ty × Check.Opaque)}

theorem Keeps.move (keep : Keeps s h ns id n target render p st t eid)
    (cur : st.cur = base.cur) (mode : st.synthetic = base.synthetic)
    (before : ∀ q, Inside p q → SameAt base st q) (types : z.types = t.types)
    (after : ∀ q, Inside p q → SameAt t z q) : Keeps s h ns id n target render p base z eid := by
  intro orig hs mid last ready sub r body
  exact keep ready sub ⟨cur.trans r.cur,mode.trans r.mode,
    fun q i => (r.before _ i).trans (before q i),r.types.trans types,
    fun q i => (after q i).trans (r.after _ i)⟩ body

theorem Region.restrict (r : Region base st t mid p) (sub : Inside p q) :
    Region base st t mid q :=
  ⟨r.cur,r.mode,fun _ i => r.before _ (sub.trans i),r.types,fun _ i => r.after _ (sub.trans i)⟩

theorem Region.numeric (r : Region (enterBody id h base) st (finish id h st w) mid p)
    (fit : Fits p w) (sub : Inside h.2.span p)
    (ready : LoopReady s id (h :: hs) base) (body : Positions.BodyAt h mid last)
    {cx : Cx} (state : cx.st = last) (unit : cx.unit = 0) (key : cx.key = headerKey h)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last) :
    Scope.Seen id cx w ∧ ∀ q, Inside p q → bvAt cx q = none := by
  have init (q) (pos : Inside p q) (_ : q.hi ≤ p.hi) :
      SameAt (finish id h (enterBody id h base) w) mid q :=
    ((r.before q pos).replay r.cur r.mode _ _ _ _).trans (r.after q pos)
  obtain ⟨⟨types,names⟩,safe⟩ := numeric_prefix fit (fun z m => (fit.1.inside z m).2.2)
    (fun z m => (fit.2.1 z m).2.2) sub ready scalar body plain init
  have u : (NamedLt.bound h last).unit = 0 := (Witness.Action.context_frame true h last).2
  have b : (NamedLt.bound h last).st = last := (Witness.Action.context_frame true h last).1
  have k : (NamedLt.bound h last).key = headerKey h := Inventory.context_key true h last
  refine ⟨⟨fun z m => ?_,fun z m => ?_⟩,fun q pos => ?_⟩
  · simpa only [Cx.tyAtRec,state,unit,key,b,u,k] using types z m
  · simpa only [Cx.resAtRec,state,unit,key,b,u,k] using names z m
  · simpa only [bvAt,Cx.tyAtRec,state,unit,key,b,u,k] using safe q pos pos.2.2

theorem Keeps.cons (b : Sequential.Binding)
    (init : Grouped.Trace s h .value ns depth b.value w ⟨[],[]⟩ a)
    (loc : SuffixAt k p (b.stmt :: ss) e) (sub : Inside p q) (sep : b.value.sp.hi ≤ q.lo)
    (f : Frame b.value.sp st (finish id h st w)) (g : Frame q (finish id h st w) t)
    (keep : Keeps s h (b.binder.text :: ns) id (3*n+1) target (blockTerm ss e)
      q (finish id h st w) t eid) :
    Keeps s h ns id (3*(max a n + 1)+1) target (blockTerm (b.stmt :: ss) e) p st t eid := by
  intro orig hs mid last ready placed r body
  have l := (binding_at (b := b) loc).1
  have x := within l
  have tail : Region (enterBody id h orig) (finish id h st w) t mid q :=
    ⟨f.cur.trans r.cur,f.synthetic.trans r.mode,fun z pos => (r.before _ (sub.trans pos)).trans
      (f.outside z (fun bad => by unfold Inside at *; omega)),r.types,fun _ pos => r.after _ (sub.trans pos)⟩
  obtain ⟨obs,translate⟩ := keep ready (placed.trans sub) tail body
  refine ⟨obs,?_⟩
  intro Γ cx env state unit key plain scalar fuel lim
  have first : Region (enterBody id h orig) st (finish id h st w) mid b.value.sp :=
    ⟨r.cur,r.mode,fun _ pos => r.before _ (x.trans pos),r.types.trans g.types,fun z pos =>
      (g.outside z (fun bad => by unfold Inside at *; omega)).trans (r.after _ (x.trans pos))⟩
  obtain ⟨saved,safe⟩ := first.numeric (init.ranges l) (placed.trans x) ready body state unit key plain scalar
  obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
  have tight : Located b.value.sp b.value := by
    generalize b.value = e at l ⊢
    cases e
    exact l.tight
  obtain ⟨i,run⟩ := init.translate env (by rw [state]; exact plain) (by rw [state]; exact scalar)
    tight safe saved d (by omega)
  obtain ⟨τ,layout,tm,rest⟩ := translate (env.push b.binder.text) state unit key plain scalar (d+1) (by omega)
  refine ⟨τ,layout,Tm.letIn (cx.name b.binder.text) i tm,?_⟩
  unfold blockTerm at *
  rw [trBlock.eq_def]
  simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,rest]
  rfl

theorem input_scope (a : Input s h ns id p st) :
    Input s h ns id p (inScope [] st) := by
  refine ⟨a.basis.scope _,a.ctx,a.live,a.free,⟨a.scalar.layout,a.scalar.concrete⟩,?_,?_,a.empty⟩
  · intro has
    cases a.self has with | self pres ty => exact .self pres ty
  · intro q i
    obtain ⟨a,b,c,d,e⟩ := a.fresh q i
    exact ⟨a,b,c,d,e⟩

theorem input_push (input : Input s h ns id p (inScope sc st))
    (f : Frame q st (finish id h st w)) {r} (sub : Inside p r) (sep : q.hi ≤ r.lo) (x : String) :
    Input s h (x :: ns) id r (inScope ((x,.int,.none) :: sc) (finish id h st w)) := by
  have basis : Basis s st := by
    have b := input.basis
    exact ⟨b.tables.transfer rfl rfl rfl,⟨b.plain.cur,b.plain.root,b.plain.subs,
      b.plain.structs,b.plain.types⟩,b.uses,b.empty⟩
  have live : Scope.Live h id ns sc st := input.live
  have b := basis.write id (headerKey h) w.types w.names
  have scalar : Scalar s id st := ⟨input.scalar.layout,input.scalar.concrete⟩
  have layout := scalar.transfer f.toStable
  have out (z) (i : Inside r z) := f.outside z (fun bad => by unfold Inside at *; omega)
  refine ⟨b.scope _,?_,live.push _ _ _ _,input.free.push _ _ _ _ _,
    ⟨layout.layout,layout.concrete⟩,?_,?_,fun z i => ((out z i).monoRes _).trans (input.empty _ (sub.trans i))⟩
  · change (finish id h st w).body.ctx = _
    rw [f.body]
    exact input.ctx
  · intro has
    cases input.self has with
    | self present ty =>
      refine .self ?_ ?_ <;> simp only [inScope,f.body] <;> first | exact present | exact ty
  · intro z i
    have fresh := input.fresh z (sub.trans i)
    have eq := out z i
    have cur : (finish id h st w).cur = 0 := b.plain.cur
    refine ⟨f.record.trans fresh.record,f.inMono.trans fresh.mono,f.withinKey.trans fresh.within,?_,?_⟩
    · simp only [inScope,cur,eq.ty]
      simpa only [inScope,basis.plain.cur] using fresh.span
    · simp only [inScope,cur,eq.monoTy]
      simpa only [inScope,basis.plain.cur] using fresh.instanceKey

theorem strip (f : Frame p (inScope sc st) t) (basis : Basis s t) :
    ∃ z, t = inScope sc z ∧ Frame p st z ∧ Basis s z := by
  let z := {t with body := st.body}
  have stable : Stable st z :=
    ⟨f.units,f.model,f.specs,f.calls,f.defs,f.types,f.effects,f.opaqueTys,f.wants,f.mono,
      f.refs,f.pending,f.record,f.inMono,f.dispatch,f.fields⟩
  have b := basis.plain
  refine ⟨z,?_,⟨stable,f.names,f.ctors,f.consts,f.typeUnits,f.cur,f.withinKey,f.synthetic,rfl,?_⟩,
    ⟨basis.tables.transfer rfl rfl rfl,⟨b.cur,b.root,b.subs,b.structs,b.types⟩,basis.uses,basis.empty⟩⟩
  · change t = {t with body := (inScope sc st).body}
    rw [← f.body]
  · intro q ne
    obtain ⟨a,b,c,d⟩ := f.outside _ ne
    exact ⟨a,b,c,d⟩

theorem Chain.visit (chain : Chain s h depth K ns ss n)
    (lim : depth ≤ 16) (loc : SuffixAt k p ss e)
    (input : Input s h ns id p (inScope sc st)) (fuel : 6*n ≤ d)
    (tail : ∀ {ys i}, K ys i → TailRun s h ys id i target e) :
    ∃ t out eid,
      (visitAt (d+7) (target.want eid) ss e).run (inScope sc st) =
        .ok ({ty := target.result eid},inScope out t) ∧
      (ss = [] → (exprAt (d+7) e (target.want eid)).run (inScope sc st) =
        .ok ({ty := target.result eid},inScope out t)) ∧
      st.names.get? target.owner = some (.def_ eid) ∧ Frame p st t ∧ Basis s t ∧
      Keeps s h ns id (3*n+1) target (blockTerm ss e) p st t eid := by
  induction chain generalizing p sc st with
  | done endpt =>
    have pos := within loc.nil
    obtain ⟨t,eid,run,named,f,b,keep⟩ := tail endpt loc.nil (input.restrict pos) fuel
    obtain ⟨z,rfl,g,basis⟩ := strip f b
    refine ⟨z,sc,eid,?_,fun _ => run,named,g.widen pos,basis,?_⟩
    · simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
      rfl
    intro base hs mid last ready sub region body
    have localReg : Region (enterBody id h base) (inScope sc st) (inScope sc z) mid e.sp := by
      have a := region.restrict pos
      refine ⟨a.cur,a.mode,?_,a.types,?_⟩
      · intro q i
        obtain ⟨a,b,c,d⟩ := a.before q i
        exact ⟨a,b,c,d⟩
      · intro q i
        obtain ⟨a,b,c,d⟩ := a.after q i
        exact ⟨a,b,c,d⟩
    obtain ⟨obs,trm⟩ := keep ready (sub.trans pos) localReg body
    refine ⟨obs,?_⟩
    intro Γ cx env state unit key plain scalar fuel small
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨τ,ok,tm,run⟩ := trm env state unit key plain scalar j (by omega)
    refine ⟨τ,ok,tm,?_⟩
    rw [blockTerm,trBlock.eq_def]
    exact run
  | @step b ns ss w a n init rest ih =>
    obtain ⟨l,r,sub,sep,loc'⟩ := binding_at (b := b) loc
    have fit := init.ranges l
    have pos := within l
    have frame := write_frame fit.1.inside fit.2.1 st id (headerKey h)
    have slots : Lookup.Slots (Scope.access h ns) s h id (inScope sc st) w :=
      ⟨⟨input.scalar,input.self,fit.1.unique,fun z m => input.fresh _ (pos.trans (fit.1.inside z m))⟩,
        fun z _ => input.live z.2⟩
    obtain ⟨_,_,check,_⟩ := init.initializer lim l slots (d := d+4) (by omega) (.inl rfl)
    rw [IntLet.write_under] at check
    obtain ⟨t,out,eid,run,_,named,f,basis,keep⟩ :=
      ih loc' (input_push input frame sub sep b.binder.text) (by omega)
    rw [show (finish id h st w).names = st.names from frame.names] at named
    exact ⟨t,out,eid,visitAt_cons b check run,by simp,named,(frame.widen pos).trans (f.widen sub),
      basis,keep.cons b init loc sub sep frame f⟩

theorem Chain.block (chain : Chain s h depth K ns ss n)
    (lim : depth ≤ 16) (loc : SuffixAt k p ss e) (input : Input s h ns id p st)
    (fuel : 6*n ≤ d) (tail : ∀ {ys i}, K ys i → TailRun s h ys id i target e) (outer : Span) :
    ∃ t eid, (blockAt (d+8) (.mk ss e outer) (target.want eid)).run st =
      .ok ({ty := target.result eid},t) ∧
      st.names.get? target.owner = some (.def_ eid) ∧ Frame p st t ∧ Basis s t ∧
      Keeps s h ns id (3*n+1) target (blockTerm ss e) p st t eid := by
  obtain ⟨t,out,eid,run,empty,keep⟩ := chain.visit lim loc (input_scope input) fuel tail
  refine ⟨t,eid,?_,keep⟩
  cases ss with
  | cons => exact Nested.pop run
  | nil =>
    have expr := empty rfl
    have catch_run {act : Check.M V} {k : Check.Diag → Check.M V} {z : St} :
        (tryCatch act k).run z = tryCatch (act.run z) (fun diag => (k diag).run z) := rfl
    unfold inScope at expr
    rw [blockAt]
    simp only [scope,Check.enter,leave,StateT.run_bind,StateT.run_modify,pure_bind,catch_run,
      List.forIn_nil,StateT.run_pure]
    rw [expr]
    rfl

end Pipeline.Surface.Tr.Fragment.Variant.Deep
