import Pipeline.Surface.Tr.FragmentVariantBind

/-! # Experimental F0019 / #248, recursive variant tails -/

namespace Pipeline.Surface.Tr.Fragment.Variant.Deep
open _root_.Surface _root_.Surface.Check Syntax LocalTail CoveredBody TypedTLA

/-- The actual constructor site, separate from the span read by trBinary. -/
def leafAt : Nat → SExpr → SExpr
  | d+1, .mk (.block (.mk _ e _)) _ => leafAt d e
  | _, e => e

def tag (h : Header) (owner : String) (sel : Bool) (endpoint e : SExpr) : Target :=
  ⟨owner,fun eid => expect sel (.def_ eid),fun eid => .def_ eid,
    fun eid last => Recorded h last owner eid endpoint ∧
      ∀ cx : Cx, cx.key = headerKey h → {cx with st := last}.tyAtRec 0 e.sp = some (.def_ eid),
    fun eid last τ => ∃ ds, last.types[eid]? = some ⟨owner,.variant (tagLayout ds)⟩ ∧
      τ = Front.sumTy (payloads ds)⟩

structure Tree (s : Schema) (h : Header) (ns : List String) (owner : String)
    (sel : Bool) (depth : Nat) (e : SExpr) (n : Nat) : Prop where
  probe : ∀ {st k}, Basis s st → depth ≤ k →
    (needsContextAt k e).run st = .ok (Fragment.needsContext depth e,st) ∧ untypedLiteral e = false
  one : ∀ {id p st d}, Located p e → Input s h ns id e.sp st → 6*n ≤ d →
    ∃ t eid, (exprAt (d+7) e (expect sel (.def_ eid))).run st = .ok ({ty := .def_ eid},t) ∧
      (exprInnerAt (d+6) e (expect sel (.def_ eid))).run st = .ok ({ty := .def_ eid},t) ∧
      st.names.get? owner = some (.def_ eid) ∧ Frame e.sp st t ∧ Basis s t ∧
      Keeps s h ns id (3*n) (tag h owner sel (leafAt depth e) e) (term e) e.sp st t eid

variable {s : Schema} {h : Header} {ns : List String} {owner : String} {sel : Bool}
  {depth n id : Nat} {e : SExpr} {base st t mid : St} {sp p : Span} {ty : Check.Ty}

theorem Tree.side (tree : Tree s h ns owner sel 15 e n) (id) :
    Side s h ns owner id sel e n
      (Keeps s h ns id (3*n) (tag h owner sel (leafAt 15 e) e) (term e) e.sp) :=
  ⟨fun b => tree.probe b (by decide),fun loc a lim => tree.one loc a lim,fun k => k.move⟩

theorem Tree.run (tree : Tree s h ns owner sel depth e n) :
    TailRun s h ns id n (tag h owner sel (leafAt depth e) e) e := by
  intro p st d loc input bound
  obtain ⟨t,eid,run,_,rest⟩ := tree.one loc input bound
  exact ⟨t,eid,run,rest⟩

theorem direct {path} (leaf : Trace s (Sequential.locals h ns) owner sel path) :
    Tree s h ns owner sel (depth+1) (.mk (.path path) sp) 1 := by
  constructor
  · intro st k b bound
    cases k with
    | zero => omega
    | succ k => exact ⟨path_probe leaf b depth k,rfl⟩
  intro id p st d loc input bound
  have tree : Operand s h ns owner sel 15 (.mk (.path path) sp) ⟨[],[]⟩ 1 := .direct leaf
  obtain ⟨t,eid,run,inner,named,f,b,hist⟩ := tree.one loc input bound
  refine ⟨t,eid,run,inner,named,f,b,?_⟩
  intro base hs mid last ready sub reg body
  obtain ⟨_,_,_,i,eq,x,y,hit,root,_⟩ := hist.transfer reg.cur reg.mode reg.before reg.types reg.after
  cases eq
  have read := hit.transfer body (sub.trans x) (sub.trans y)
  refine ⟨⟨⟨_,_,_,i,rfl,read,read.ty⟩,read.ty⟩,?_⟩
  intro Γ cx env state unit key plain scalar fuel lim
  obtain ⟨j,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
  have saved : Reads cx.st cx.key owner path sp eid i := by rw [state,key]; exact read
  have clear : NamedLt.Plain cx.st := by rw [state]; exact plain
  obtain ⟨ds,slot,_,tm,_,_,trm⟩ := saved.translate unit (clear.want _) .empty Γ j
  rw [state] at slot
  exact ⟨_,⟨ds,slot,rfl⟩,tm,trm⟩

theorem fresh (a : Input s h ns id sp st) (own : Inside sp sp)
    (f : Frame sp st t) (b : Basis s t) (root : SameAt st t sp) :
    FreshType t (headerKey h) sp := by
  have old := a.fresh _ own
  refine ⟨f.record.trans old.record,f.inMono.trans old.mono,f.withinKey.trans old.within,?_,?_⟩
  · rw [b.plain.cur,root.ty,← a.basis.plain.cur,old.span]
  · rw [b.plain.cur,root.monoTy,← a.basis.plain.cur,old.instanceKey]

theorem saved (b : Basis s t) (slot : FreshType t (headerKey h) sp) (ty : Check.Ty) :
    Basis s (saveType t (headerKey h) sp ty) ∧
    ∀ cx : Cx, cx.key = headerKey h →
      {cx with st := saveType t (headerKey h) sp ty}.tyAtRec 0 sp = some ty := by
  have mono := slot.instanceKey
  rw [b.plain.cur,Std.HashMap.get?_eq_getElem?] at mono
  have c := b.plain
  unfold saveType
  split <;> refine ⟨⟨b.tables.transfer rfl rfl rfl,⟨c.cur,c.root,c.subs,c.structs,c.types⟩,
    b.uses,b.empty⟩,?_⟩ <;> intro cx k <;> simp [Cx.tyAtRec,c.cur,k,mono]

theorem Region.inner (r : Region base st (saveType t (headerKey h) sp ty) mid sp)
    (own : Inside sp sp) (sub : Inside sp p) (sep : ∀ z, Inside p z → z ≠ sp) :
    Region base st t mid p :=
  ⟨r.cur,r.mode,fun _ i => r.before _ (sub.trans i),
    r.types.trans (type_frame t own (headerKey h) ty).types,fun z i =>
      (SameAt.type_other t (sep z i) _ _).trans (r.after _ (sub.trans i))⟩

theorem wrap {ss outer}
    (chain : Chain s h depth (fun ys i => Tree s h ys owner sel depth e i) ns ss n)
    (lim : depth ≤ 16) :
    Tree s h ns owner sel (depth+1) (.mk (.block (.mk ss e outer)) sp) (n+1) := by
  constructor
  · intro st k basis bound
    cases k with
    | zero => omega
    | succ k =>
      cases chain with
      | done endpt => exact ⟨(endpt.probe basis (Nat.le_of_succ_le_succ bound)).1,rfl⟩
      | step => exact ⟨rfl,rfl⟩
  intro id p st d loc input fuel
  obtain ⟨j,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
  obtain ⟨_,q,sub,lt,site⟩ := loc.suffix
  obtain ⟨t,eid,run,named,f,b,keep⟩ := chain.block lim site (input.restrict sub)
    (target := tag h owner sel (leafAt depth e) e) (d := j) (by omega) (fun x => x.run) outer
  have own : Inside sp sp := ⟨Nat.le_refl _,loc.span.2.1,Nat.le_refl _⟩
  have slot := fresh input own (f.widen sub) b (f.outside sp (fun bad => Nat.not_le_of_gt lt bad.2.2))
  have both := record (d := j+9) (e := .mk (.block (.mk ss e outer)) sp)
    (st := st) (selected := sel) (id := eid) slot (by simp [Expr.k]) (by
      rw [exprBodyAt] <;> try solve | cases sel <;> simp [expect]
      simp only [Expr.k]
      exact run)
  obtain ⟨basis,read⟩ := saved b slot (.def_ eid)
  refine ⟨_,eid,both.1,both.2,named,(f.widen sub).trans (type_frame t own _ _),basis,?_⟩
  intro base hs mid last ready pos reg body
  have inner := reg.inner own sub (by rintro _ i rfl; exact Nat.not_le_of_gt lt i.2.2)
  obtain ⟨⟨hit,_⟩,trm⟩ := keep ready (pos.trans sub) inner body
  refine ⟨⟨hit,fun cx k => (body.ty pos cx).trans (((reg.after sp own).typed cx).trans (read cx k))⟩,?_⟩
  intro Γ cx env state unit key plain scalar fuel lim
  obtain ⟨i,rfl⟩ : ∃ i, fuel = i+1 := ⟨fuel-1,by omega⟩
  obtain ⟨τ,layout,tm,ok⟩ := trm env state unit key plain scalar i (by omega)
  have clear : NamedLt.Plain cx.st := by rw [state]; exact plain
  refine ⟨τ,layout,tm,?_⟩
  rw [term,tr,clear.want]
  exact ok

end Pipeline.Surface.Tr.Fragment.Variant.Deep
