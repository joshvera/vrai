import Pipeline.Surface.Tr.FragmentVariantBody
import Pipeline.Surface.Tr.FragmentExtendedLoop

/-! # Experimental F0019 / #248, reading both operands after the declaration suffix -/

namespace Pipeline.Surface.Tr.Fragment.Variant
open _root_.Surface _root_.Surface.Check Syntax LocalTail CoveredBody TypedTLA
open Mixed (within finishParams)
open Scope (Seen VisibleAt)

variable {s : Schema} {h : Header} {hs : List Header} {id eid i n depth k : Nat}
  {st mid last : St} {ns : List String} {ss : List SStmt} {p sp : Span}
  {path : _root_.Surface.Path} {sel : Bool} {owner : String} {w : Writes}
  {Γ : TyEnv} {cx : Cx} {e : SExpr}

theorem Tail.before (tree : Tail s h depth owner sel path sp ns ss w n)
    (loc : SuffixAt k p ss (.mk (.path path) sp)) : ∀ z ∈ w.names, z.1.hi ≤ sp.lo := by
  induction tree generalizing k p with
  | last => simp
  | step b init tail ih =>
    obtain ⟨l,_,_,sep,r⟩ := Sequential.binding_at (b := b) loc
    exact List.forall_mem_append.mpr ⟨ih r,fun z mem =>
      Nat.le_trans ((init.ranges l).2.1 z mem).2.2 (Nat.le_trans sep (tail.bounds r).2.1.1)⟩

theorem numeric_prefix {stop : Nat} (fit : Fits p w)
    (types : ∀ z ∈ w.types, z.1.hi ≤ stop) (names : ∀ z ∈ w.names, z.1.hi ≤ stop)
    (sub : Inside h.2.span p)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id last)
    (body : Positions.BodyAt h mid last) (plain : NamedLt.Plain last)
    (init : ∀ q, Inside p q → q.hi ≤ stop → SameAt (finish id h (enterBody id h st) w) mid q) :
    let cx := NamedLt.bound h last
    Seen id cx w ∧ ∀ q, Inside p q → q.hi ≤ stop → bvAt cx q = none := by
  have ranges : Fits h.2.span w := ⟨⟨fun z mem => sub.trans (fit.1.inside z mem),fit.1.unique⟩,
    fun z mem => sub.trans (fit.2.1 z mem),fit.2.2⟩
  let base := finishParams w.types w.names id h st
  have same : Positions.BodyAt h base base :=
    ⟨(Earlier.refl 0 base).toStable,fun _ _ => rfl,fun _ _ => rfl⟩
  let bound := NamedLt.bound h last
  let tmp := NamedLt.bound h base
  have ctx : bound.st = last ∧ bound.unit = 0 := Witness.Action.context_frame true h last
  have other : tmp.st = base ∧ tmp.unit = 0 := Witness.Action.context_frame true h base
  have key : tmp.key = bound.key :=
    (Inventory.context_key true h base).trans (Inventory.context_key true h last).symm
  have ty (q) (pos : Inside p q) (le : q.hi ≤ stop) :
      bound.tyAtRec bound.unit q = tmp.tyAtRec tmp.unit q := by
    have eq := (body.ty (sub.trans pos) bound).trans ((init q pos le).typed bound)
    rw [show {bound with st := last} = bound by rw [← ctx.1]] at eq
    rw [ctx.2,eq]
    simp only [Cx.tyAtRec,other.1,other.2,key,base,finishParams,leaveBody,finish]
  obtain ⟨hits,miss⟩ := Mixed.written_types ranges.1 ready same
  have reads : Mixed.Reads id bound w.types := fun z mem =>
    (ty _ (fit.1.inside z mem) (types z mem)).trans (hits _ mem)
  refine ⟨⟨reads,?_⟩,?_⟩
  · intro z mem
    have pos := fit.2.1 z mem
    have eq := (body.res (sub.trans pos) bound).trans ((init _ pos (names z mem)).resolved bound)
    rw [show {bound with st := last} = bound by rw [← ctx.1]] at eq
    rw [ctx.2,eq]
    refine Eq.trans ?_ ((Mixed.written_names ranges.2 ready same).1 z mem)
    change _ = tmp.resAtRec tmp.unit z.1
    simp only [Cx.resAtRec,other.1,other.2,key,base,finishParams,leaveBody,finish]
  · intro q pos le
    by_cases mem : ∃ k, (q,k) ∈ w.types
    · obtain ⟨k,m⟩ := mem
      have eq : bound.tyAtRec bound.unit q = some (k.ty id) := reads _ m
      rw [bvAt,eq]
      cases k with
      | flag | number => rfl
      | state =>
        obtain ⟨_,_,slot⟩ := scalar.layout
        have lay : Front.lay last Front.layDepth (.def_ id) = some .int :=
          Witness.Action.lay_field plain.clear slot (Front.layDepth - 3)
        simp only [TypeMark.ty,Option.bind_eq_bind,Option.bind_some,
          show (NamedLt.bound h last).st = last from ctx.1,lay]
    · have sep : ∀ z ∈ w.types, q ≠ z.1 := by
        rintro ⟨_,k⟩ m rfl
        exact mem ⟨k,m⟩
      rw [bvAt,ty q pos le,miss q (sub.trans pos) sep]
      rfl

/-- Use the numeric recorder only on the prefix before the terminal path.
The final state can also contain the constructor and either sibling. -/
theorem Tail.prefix (tree : Tail s h depth owner sel path sp ns ss w n)
    (loc : SuffixAt k p ss (.mk (.path path) sp)) (sub : Inside h.2.span p)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id last)
    (body : Positions.BodyAt h mid last) (plain : NamedLt.Plain last)
    (init : ∀ q, Inside p q → q.hi ≤ sp.lo → SameAt (finish id h (enterBody id h st) w) mid q) :
    let cx := NamedLt.bound h last
    Seen id cx w ∧ ∀ q, Inside p q → q.hi ≤ sp.lo → bvAt cx q = none := by
  obtain ⟨fit,_,_,types,_⟩ := tree.bounds loc
  exact numeric_prefix fit types (tree.before loc) sub ready scalar body plain init

theorem Tail.translate (tree : Tail s h depth owner sel path sp ns ss w n)
    (loc : SuffixAt k p ss (.mk (.path path) sp))
    (env : VisibleAt h ns Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (seen : Seen id cx w) (safe : ∀ q, Inside p q → q.hi ≤ sp.lo → bvAt cx q = none)
    (hit : Reads cx.st cx.key owner path sp eid i) (unit : cx.unit = 0)
    (fuel : Nat) (lim : 3*n + 1 ≤ fuel) :
    ∃ ds, cx.st.types[eid]? = some ⟨owner,.variant (tagLayout ds)⟩ ∧
      ∃ tm : Tm .empty Γ (Front.sumTy (payloads ds)),
        trBlock fuel .empty Γ cx ss (.mk (.path path) sp) = .ok ⟨_,tm⟩ := by
  induction tree generalizing Γ cx k p fuel with
  | last =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨ds,slot,_,tm,_,_,run⟩ := hit.translate unit (plain.want _) .empty Γ d
    refine ⟨ds,slot,tm,?_⟩
    rw [trBlock.eq_def]
    exact run
  | step b init tail ih =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,_,sub,sep,r⟩ := Sequential.binding_at (b := b) loc
    have le := Nat.le_trans sep (tail.bounds r).2.1.1
    have tight : Located b.value.sp b.value := by
      generalize b.value = e at l ⊢
      cases e
      exact l.tight
    obtain ⟨v,run⟩ := init.translate env plain scalar tight
      (fun q pos => safe _ ((within l).trans pos) (Nat.le_trans pos.2.2 le))
      seen.seq.1 d (by omega)
    obtain ⟨ds,slot,tm,rest⟩ := ih r (env.push b.binder.text) plain scalar seen.seq.2
      (fun q pos => safe _ (sub.trans pos)) hit unit (d+1) (by omega)
    refine ⟨ds,slot,Tm.letIn (cx.name b.binder.text) v tm,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,rest]
    rfl

private theorem ctors {ds : List _root_.Surface.CtorDecl} {xs d}
    (run : Front.layCtors st d (tagLayout ds) = some xs) : xs = payloads ds := by
  induction ds generalizing xs d with
  | nil =>
    cases d <;> simp [Front.layCtors,tagLayout,payloads] at *
    exact run
  | cons c cs ih =>
    cases d with
    | zero => simp [Front.layCtors] at run
    | succ d =>
      change Front.layCtors st (d+1) (⟨c.name.text,[]⟩ :: tagLayout cs) = some xs at run
      rw [Front.layCtors] at run
      cases d with
      | zero => simp [Front.layAll] at run
      | succ d =>
        simp only [List.map_nil,Front.layAll,Option.bind_eq_bind,Option.bind_some,
          Option.bind_eq_some_iff,pure,Option.some.injEq] at run
        obtain ⟨ys,eq,rfl⟩ := run
        rw [ih eq]
        rfl

theorem variant_not_bv {ds : List _root_.Surface.CtorDecl}
    (slot : cx.st.types[eid]? = some ⟨owner,.variant (tagLayout ds)⟩)
    (clear : cx.st.opaqueTys = [])
    (ty : cx.tyAtRec cx.unit sp = some (.def_ eid)) : bvAt cx sp = none := by
  rw [bvAt,ty]
  change (match Front.lay cx.st (999+1) (.def_ eid) with
          | some (.bv s w) => some (s,w) | _ => none) = _
  rw [Front.lay]
  simp only [clear,List.contains_nil,Bool.false_eq_true,↓reduceIte,slot,Option.bind_eq_bind,
    Option.bind_some]
  cases run : Front.layCtors cx.st 999 (tagLayout ds) with
  | none => rfl
  | some xs =>
    rw [ctors run]
    cases ds with
    | nil => rfl
    | cons c cs => cases cs <;> rfl

theorem Operand.translate {fuel}
    (tree : Operand s h [] owner sel depth e w n)
    (loc : Located h.2.span e) (ready : LoopReady s id (h :: hs) st)
    (hist : History (enterBody id h st) mid h id owner eid e w)
    (body : Positions.BodyAt h mid last) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (lim : 3*n ≤ fuel) :
    let cx := NamedLt.bound h last
    bvAt cx e.sp = none ∧
      ∃ ds, last.types[eid]? = some ⟨owner,.variant (tagLayout ds)⟩ ∧
        ∃ tm : Tm .empty (Pipeline.Model.selfTy .int) (Front.sumTy (payloads ds)),
          tr fuel .empty (Pipeline.Model.selfTy .int) cx e = .ok ⟨_,tm⟩ := by
  let cx := NamedLt.bound h last
  have state : cx.st = last := (Witness.Action.context_frame true h last).1
  have unit : cx.unit = 0 := (Witness.Action.context_frame true h last).2
  have key : cx.key = headerKey h := Inventory.context_key true h last
  have clear : NamedLt.Plain cx.st := state.symm ▸ plain
  have layout : Scalar s id cx.st := by rw [state]; exact scalar
  obtain ⟨path,sp,outer,i,endpt,l,r,hit,root,init⟩ := hist
  have read : Reads cx.st cx.key owner path sp eid i := by
    rw [state,key]
    exact hit.transfer body ((within loc).trans l) ((within loc).trans r)
  constructor
  · obtain ⟨ds,slot,_⟩ := read.layout
    apply variant_not_bv slot clear.clear
    have eq := (body.ty (within loc) cx).trans (root cx key)
    rw [show {cx with st := last} = cx by rw [← state]] at eq
    rw [unit,eq]
  cases tree with
  | direct =>
    cases endpt
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨ds,slot,_,tm,_,_,run⟩ := read.translate unit (clear.want _) .empty
      (Pipeline.Model.selfTy .int) d
    rw [state] at slot
    exact ⟨ds,slot,tm,run⟩
  | enclosed tail =>
    cases endpt
    obtain ⟨_,_,sub,_,site⟩ := loc.suffix
    obtain ⟨seen,safe⟩ := tail.prefix site ((within loc).trans sub) ready scalar body plain
      (fun _ pos => init _ (sub.trans pos))
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨ds,slot,tm,run⟩ := tail.translate site (Scope.origin h last) clear layout seen safe
      read unit d (by omega)
    rw [show (NamedLt.bound h last).st = last from state] at slot
    refine ⟨ds,slot,tm,?_⟩
    rw [tr,show (NamedLt.bound h last).wantAtRec (NamedLt.bound h last).unit _ = none from clear.want _]
    exact run

theorem at_sum {ds : List _root_.Surface.CtorDecl} {d}
    {tm : Tm .empty Γ (Front.sumTy (payloads ds))}
    (run : tr d .empty Γ cx e = .ok ⟨_,tm⟩) :
    trAt (d+1) .empty Γ cx (Front.sumTy (payloads ds)) e = .ok tm := by
  rw [trAt.eq_def]
  have get : ∀ {τ : TypedTLA.Ty} (v : Tm .empty Γ τ),
      STm.at ⟨_,v⟩ τ "an expression" = .ok v := by
    intro τ v
    simp only [STm.at,Tm.at?,↓reduceDIte]
    rfl
  suffices (do let v ← tr d .empty Γ cx e; v.at (Front.sumTy (payloads ds)) "an expression") =
      .ok tm by
    cases ds with
    | nil => exact this
    | cons c cs => cases cs <;> exact this
  rw [run]
  exact get tm

theorem Equality.saved {l r outer u v a b} (eq : Equality s h owner l r sp outer u v a b)
    (ready : LoopReady s id (h :: hs) st)
    (left : History (enterBody id h st) mid h id owner eid l u)
    (right : History (enterBody id h st) mid h id owner eid r v) :
    Inventory.Saved s id h mid := by
  intro last body plain scalar
  constructor
  · intro _ act
    cases act.act.symm.trans eq.kind
  intro _ arity
  obtain ⟨placed,_,sig,_⟩ := ready.inputs h (.head _)
  have loc := placed.tail eq.shape
  obtain ⟨ll,rr,_,_⟩ := children loc
  have lim := eq.lim
  obtain ⟨x,ds,sx,i,lhs⟩ := eq.left.translate (Sequential.raiseLoc loc.span ll) ready
    left body plain scalar (fuel := 996) (by omega)
  obtain ⟨y,cs,sy,j,rhs⟩ := eq.right.translate (Sequential.raiseLoc loc.span rr) ready
    right body plain scalar (fuel := 995) (by omega)
  have same : tagLayout cs = tagLayout ds := by
    have slot := sy.symm.trans sx
    simpa using slot
  have names : payloads cs = payloads ds := by
    have sizes := congrArg List.length same
    simp only [tagLayout,List.length_map] at sizes
    simp [payloads,List.map_const',sizes]
  generalize payloads cs = ys at j rhs names
  subst ys
  refine ⟨Tm.eq i j,BoolTree.predicate_of_term sig eq.shape plain arity ?_⟩
  let cx := NamedLt.bound h last
  have clear : NamedLt.Plain cx.st := by rw [show cx.st = last from
    (Witness.Action.context_frame true h last).1]; exact plain
  rw [tr,clear.want]
  change trBinary 997 .empty (Pipeline.Model.selfTy .int) cx .eq l r = _
  unfold cx
  rw [trBinary]
  simp only [x,y,lhs,Bind.bind,Except.bind,at_sum rhs]
  rfl

end Pipeline.Surface.Tr.Fragment.Variant
