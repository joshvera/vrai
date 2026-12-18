import Pipeline.Surface.Tr.Whole.Records.BodyRecordRowChecks
import Pipeline.Surface.Tr.Whole.Records.BodyRecordStorage

/-! F0019, #440. Save the checker slot of a selected subexpression.
A successful occurrence walk leaves no second write at its span,
including at enclosing expressions and in later match arms. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (M St V)
open BodyHistory (bindRun)
open BodyHistory.Slots
open BodyLimits.Occurrence

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {x e : SExpr} {d n : Nat} {b u z : St} {w : Option Check.Ty} {s : Span}
  {k : Focus} {v : V}

/-- The selected expression finishes in u. Follow that write through
the enclosing expression, starting from the actual checker input. -/
structure ValueSlot (x : SExpr) (u : St) (d : Nat) (b : St) (e : SExpr)
    (w : Option Check.Ty) : Prop where
  cost : ∀ n, Cost x.sp (visit n (.expr e)) 1
  protect : ∀ {mode n v z}, let k := focus mode x.sp
    State k b → b.record = true → Room x.sp (visit n (.expr e)) 1 →
    (Check.exprAt d e w).run b = .ok (v,z) → State (save k u) z ∧ Recorded k x u

theorem ValueSlot.here (expr : (Check.exprAt d x w).run b = .ok (v,u)) :
    ValueSlot x u d b x w := by
  refine ⟨fun n => costRoot n x,?_⟩
  intro mode n result after k initial active room run
  rw [expr] at run
  cases run
  have saved : Recorded k x u :=
    ⟨atExpression initial ⟨rfl,rfl⟩ rfl rfl room
      (fun h => (BodyExpr.expectedResult h).1) expr,d,w,b,v,active,.inl expr⟩
  exact ⟨saved.atNode,saved⟩

private theorem keepRest {xv : V} {a : St} {r : M V} {f : V → M V}
    (run : (r >>= f).run b = .ok (v,z))
    (head : r.run b = .ok (xv,a)) (initial : State k a)
    (safe : ∀ val, BodyHistory.Slots.Safe k (f val)) : State k z := by
  obtain ⟨_,_,expr,rest⟩ := bindRun run
  rw [head] at expr
  cases expr
  exact (safe _ initial rest).1

-- Only the span of the enclosing node is needed for the two writes
-- after exprBodyAt. Its descendants include the slot being protected.
private theorem afterBody {raw result : V} {mid : St}
    (trace : BodyExpr.Trace d b e w raw mid result z)
    (clear : k.clear e.sp) (h : State k mid) : State k z := by
  obtain ⟨_,inner,meet,_⟩ := trace.continuation
  refine (Safe.expectedV _ _ _ clear ?_ meet).1
  rw [Check.exprInnerAt] at inner
  refine keepRest inner trace.body h ?_
  intro val
  checker_slots

private theorem enclose {kind : ExprKind} {sites : Nat → Collect}
    (walk : ∀ i, visit (i+1) (.expr (.mk kind s)) = (do add .expression s; sites i))
    (cost : ∀ i, Cost x.sp (sites i) 1)
    (inside : ∀ {mode i v t}, let k := focus mode x.sp
      State k b → b.record = true → Room x.sp (sites i) 1 →
      (Check.exprBodyAt d (.mk kind s) w).run b = .ok (v,t) →
        State (save k u) t ∧ Recorded k x u) :
    ValueSlot x u (d+2) b (.mk kind s) w := by
  constructor
  · rintro (_|i)
    · intro _ _ bad; contradiction
    rw [walk]
    exact Cost.seq growsAdd (cost i)
  intro mode n v z k initial active room run
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ i =>
    rw [walk] at room
    obtain ⟨first,more⟩ := room.split growsAdd (cost i)
    obtain ⟨a,_,_,eq,trace⟩ := BodyExpr.traceExpr run
    have same : a = d := by omega
    subst a
    obtain ⟨h,saved⟩ := inside initial active more trace.body
    exact ⟨afterBody trace (fun _ => (first.none growsAdd).add) h,saved⟩

private theorem keepTail {r : M V} (initial : State k b) (run : r.run b = .ok (v,z))
    (safe : BodyHistory.Slots.Safe k r) : State k z := (safe initial run).1

theorem ValueSlot.scrutinee {xs : Arms} (slot : ValueSlot x u d b e none) :
    ValueSlot x u (d+3) b (.mk (.match_ e xs) s) w := by
  refine enclose (d := d+1) (sites := fun n => do
      visit n (.expr e)
      xs.forM fun a => visit n (.arm a)) (by intro n; rw [visit.eq_def])
      (fun n => Cost.seq (slot.cost n) (growsList fun _ => growsVisit)) ?_
  intro mode n v z k initial active room run
  have arms := growsList (sp := x.sp) (l := xs) (f := fun a => visit n (.arm a))
    (fun _ => growsVisit)
  obtain ⟨one,rest⟩ := room.split (slot.cost n) arms
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  obtain ⟨r,m,expr,tail⟩ := bindRun run
  obtain ⟨h,saved⟩ := slot.protect initial active one expr
  refine ⟨keepTail h tail ?_,saved⟩
  have good : Good (save k u) xs := fun arm mem =>
    child.arm (fun _ => (rest.none arms).each (fun _ => growsVisit) arm mem)
  have _ih := step d
  checker_slots

theorem ValueSlot.field {f : Ident} (slot : ValueSlot x u d b e none) :
    ValueSlot x u (d+3) b (.mk (.field e f) s) w := by
  refine enclose (d := d+1) (sites := fun n => do
      visit n (.expr e)
      add .resolution f.span) (by intro n; rw [visit.eq_def])
      (fun n => Cost.seq (slot.cost n) growsAdd) ?_
  intro mode n v z k initial active room run
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  obtain ⟨_,_,expr,tail⟩ := bindRun run
  obtain ⟨h,saved⟩ := slot.protect initial active (room.split (slot.cost n) growsAdd).1 expr
  exact ⟨keepTail h tail (by checker_slots),saved⟩

theorem ValueSlot.component {j : Nat} {pos : Span} (slot : ValueSlot x u d b e none) :
    ValueSlot x u (d+3) b (.mk (.component e j pos) s) w := by
  refine enclose (d := d+1) (sites := fun n => visit n (.expr e))
    (by intro n; rw [visit.eq_def]) slot.cost ?_
  intro mode n v z k initial active room run
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  obtain ⟨_,_,expr,tail⟩ := bindRun run
  obtain ⟨h,saved⟩ := slot.protect initial active room expr
  exact ⟨keepTail h tail (by checker_slots),saved⟩

private abbrev components (n : Nat) (ps : List (SExpr × Option Check.Ty)) : Collect :=
  (ps.map Prod.fst).forM fun e => visit n (.expr e)

private theorem componentGrowth {ps : List (SExpr × Option Check.Ty)} :
    Grows x.sp (components n ps) := growsList fun _ => growsVisit

private theorem otherComponents {ps : List (SExpr × Option Check.Ty)}
    (room : Room k.key.span (components n ps) 0) :
    BodyHistory.Slots.Safe k (ps.mapM fun p => Check.exprAt d p.1 p.2) := by
  apply mapMembers
  intro p mem
  have apart := room.none (growsList fun _ => growsVisit)
  exact (step d).exprAt _ _ (child.expr (fun _ =>
    apart.each (fun _ => growsVisit) p.1 (List.mem_map_of_mem mem)))

theorem tupleElementRun {val : V} {y : St} {xs : List SExpr} {a : Option Check.Ty} {vs : List V}
    {pre rest : List (SExpr × Option Check.Ty)}
    (position : componentChecks xs w = pre ++ (e,a)::rest)
    (earlier : (pre.mapM fun p => Check.exprAt d p.1 p.2).run b = .ok (vs,z))
    (run : (Check.exprBodyAt (d+1) (.mk (.tuple xs) s) w).run b = .ok (val,y)) :
    ∃ v m tail, (Check.exprAt d e a).run z = .ok (v,m) ∧
      (rest.mapM fun p => Check.exprAt d p.1 p.2).run m = .ok (tail,y) := by
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  obtain ⟨vals,_,loop,last⟩ := bindRun run
  cases last
  change ((componentChecks xs w).mapM fun p => Check.exprAt d p.1 p.2).run b = _ at loop
  rw [position,List.mapM_append] at loop
  obtain ⟨_,_,first,after⟩ := bindRun loop
  rw [earlier] at first
  cases first
  obtain ⟨_,_,check,finish⟩ := bindRun after
  cases finish
  rw [List.mapM_cons] at check
  obtain ⟨_,_,expr,more⟩ := bindRun check
  obtain ⟨_,_,tail,done⟩ := bindRun more
  cases done
  exact ⟨_,_,_,expr,tail⟩

theorem ValueSlot.element {xs : List SExpr} {a : Option Check.Ty} {vs : List V}
    {pre rest : List (SExpr × Option Check.Ty)}
    (slot : ValueSlot x u d z e a)
    (position : componentChecks xs w = pre ++ (e,a)::rest)
    (earlier : (pre.mapM fun p => Check.exprAt d p.1 p.2).run b = .ok (vs,z)) :
    ValueSlot x u (d+3) b (.mk (.tuple xs) s) w := by
  have all : (componentChecks xs w).map Prod.fst = xs := by
    unfold componentChecks
    apply List.map_fst_zip
    split
    · split <;> simp_all
    · simp
  rw [position,List.map_append,List.map_cons] at all
  refine enclose (d := d+1) (sites := fun n => do
    components n pre
    visit n (.expr e)
    components n rest) ?_ (fun n =>
      Cost.seq componentGrowth (Cost.seq (slot.cost n) componentGrowth)) ?_
  · intro n
    rw [visit.eq_def]
    dsimp only
    rw [← all]
    exact congrArg (fun p : Collect => do add .expression s; p)
      (List.forM_append (l₁ := pre.map Prod.fst) (l₂ := e :: rest.map Prod.fst)
        (f := fun v => visit n (.expr v)))
  intro mode n v y k initial active room run
  obtain ⟨prior,more⟩ := room.split componentGrowth (Cost.seq (slot.cost n) componentGrowth)
  obtain ⟨one,later⟩ := more.split (slot.cost n) componentGrowth
  have start := (otherComponents prior initial earlier).1
  have effects : BodyHistory.Pass.Safe (pre.mapM fun p => Check.exprAt d p.1 p.2) :=
    fun flag r => BodyHistory.Pass.listMap fun p _ =>
      (BodyHistory.Pass.step d).exprAt _ _ flag r
  have record := (effects.run (b := true) earlier).record.trans active
  obtain ⟨_,_,_,expr,tail⟩ := tupleElementRun position earlier run
  obtain ⟨h,saved⟩ := slot.protect start record one expr
  exact ⟨(otherComponents later h tail).1,saved⟩

private def rowSites (n : Nat) : Ident × Option Expr → Collect
  | (_,some e) => visit n (.expr e)
  | (id,none) => do add .resolution id.span; add .expression id.span

private theorem rowGrowth {sp : Span} : ∀ row, Grows sp (rowSites n row) := by
  rintro ⟨_,_|_⟩
  · exact Grows.seq growsAdd growsAdd
  · exact growsVisit

theorem firstFieldRun {val : V} {y : St} {owner : _root_.Surface.Path} {f : Ident}
    {fs : List (Ident × Option SExpr)} {id : Nat} {name : String}
    {decls : List Check.Field} {field : Check.Field}
    (record : b.types[id]? = some ⟨name,.struct decls⟩)
    (resolved :
      (∃ x, owner.segments = [x] ∧ x.text = "Self" ∧ b.body.owner = some (.def_ id)) ∨
      (∃ u x, (Check.scopedPath owner).run b = .ok ((u,[x]),b) ∧
        x.text ≠ "Self" ∧ b.genericStructs.contains (b.units[u]!.pre ++ x.text) = false ∧
        b.names.get? (b.units[u]!.pre ++ x.text) = some (.def_ id)))
    (lookup : decls.find? (·.name == f.text) = some field)
    (run : (Check.exprBodyAt (d+2) (.mk (.struct owner [] ((f,some e)::fs) none) s) w).run b =
      .ok (val,y)) :
    ∃ v m, ∃ rest : M V, (Check.exprAt d e (some field.ty)).run b = .ok (v,m) ∧
      rest.run m = .ok (val,y) ∧ BodyHistory.Pass.Safe rest ∧
      ∀ {k : Focus}, Good k fs → BodyHistory.Slots.Safe k rest := by
  have defn : (Check.defOf id).run b = .ok (⟨name,.struct decls⟩,b) := by
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp record
    change Except.ok (b.types[id]!,b) = _
    rw [getElem!_pos b.types id lt,eq]
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  rw [Check.structExprAt.eq_def] at run
  dsimp only at run
  rcases resolved with ⟨i,path,text,own⟩ | ⟨j,i,scopeEq,text,generic,key⟩
  case' inl =>
    simp only [path,text,beq_self_eq_true,↓reduceIte] at run
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    simp only [own,pure_bind] at run
  case' inr =>
    split at run
    · rename_i a eq
      split at eq
      · rename_i t path
        have runOne : (Check.scopedPath owner).run b = .ok ((b.cur,[t]),b) := by
          simp [Check.scopedPath,path,Check.scopedPath.go]
          rfl
        rw [runOne] at scopeEq
        cases scopeEq
        simp [text] at eq
      · contradiction
    simp only [pure_bind] at run
    rw [StateT.run_bind,scopeEq,BodyHistory.okBind] at run
    dsimp only at run
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    simp only [generic,Bool.false_eq_true,↓reduceIte,List.isEmpty_nil] at run
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    simp only [key] at run
  all_goals
    have body := run
    rw [StateT.run_bind,defn,BodyHistory.okBind] at body
    dsimp only at body
    rw [List.forIn_cons,lookup] at body
    simp only [List.contains_nil,Bool.false_eq_true,↓reduceIte,pure_bind,bind_assoc] at body
    obtain ⟨_,_,expr,tail⟩ := bindRun body
    refine ⟨_,_,_,expr,tail,?_,?_⟩
    · have _ih := BodyHistory.Pass.step d
      checker_effect
    intro k good
    have _ih := step d
    checker_slots

theorem ValueSlot.firstField {owner : _root_.Surface.Path} {f : Ident}
    {fs : List (Ident × Option SExpr)} {id : Nat} {name : String}
    {decls : List Check.Field} {field : Check.Field}
    (slot : ValueSlot x u d b e (some field.ty))
    (record : b.types[id]? = some ⟨name,.struct decls⟩)
    (resolved :
      (∃ x, owner.segments = [x] ∧ x.text = "Self" ∧ b.body.owner = some (.def_ id)) ∨
      (∃ u x, (Check.scopedPath owner).run b = .ok ((u,[x]),b) ∧
        x.text ≠ "Self" ∧ b.genericStructs.contains (b.units[u]!.pre ++ x.text) = false ∧
        b.names.get? (b.units[u]!.pre ++ x.text) = some (.def_ id)))
    (lookup : decls.find? (·.name == f.text) = some field) :
    ValueSlot x u (d+4) b (.mk (.struct owner [] ((f,some e)::fs) none) s) w := by
  refine enclose (d := d+2) (sites := fun n => do
    add .resolution owner.span
    visit n (.expr e)
    fs.forM (rowSites n)) ?_ (fun n =>
      Cost.seq growsAdd (Cost.seq (slot.cost n) (growsList rowGrowth))) ?_
  · intro n
    rw [visit.eq_def]
    dsimp only
    rw [loop (g := rowSites n) (by rintro ⟨i,_|a⟩ <;> simp only [rowSites,bind_assoc])]
    simp only [show List.forM ([] : List TypeExpr) (fun t => visit n (.ty t)) =
        (pure () : Collect) from rfl, pure_bind,
      show Option.forM (none : Option SExpr) (fun a => visit n (.expr a)) =
        (pure () : Collect) from rfl,
      show ∀ p : Collect, (do p; pure ()) = p from fun p => bind_pure p]
    rfl
  intro mode n v y k initial active room run
  have after := (room.split growsAdd (Cost.seq (slot.cost n) (growsList rowGrowth))).2
  obtain ⟨one,rest⟩ := after.split (slot.cost n) (growsList rowGrowth)
  have good : Good (save k u) fs := by
    rintro ⟨i,value⟩ mem
    refine ⟨by cases value <;> trivial,?_⟩
    rintro a rfl
    exact child.expr (d := n) (fun _ =>
      (rest.none (growsList rowGrowth)).each rowGrowth _ mem)
  obtain ⟨_,_,_,expr,tail,_,safe⟩ := firstFieldRun record resolved lookup run
  obtain ⟨h,saved⟩ := slot.protect initial active one expr
  exact ⟨keepTail h tail (safe good),saved⟩

private theorem otherFields {fs gs} (rows : RowChecks d fs b gs z)
    (apart : Apart k.key.span (gs.forM (rowSites n))) (initial : State k b) : State k z := by
  induction rows with
  | nil => exact initial
  | @cons b x rhs f m rest z _ checked _ ih =>
    obtain ⟨head,tail⟩ := apart.seq (rowGrowth (x,rhs)) (growsList rowGrowth)
    apply ih tail
    cases checked with
    | explicit expr =>
      exact ((step d).exprAt _ _ (child.expr (d := n) (fun _ => head)) initial expr).1
    | shorthand path _ => exact ((step d).pathExprAt (k := k) _ _ trivial initial path).1

/-- The occurrence walk charges one visit for the selected expression.
Earlier fields protect its input. Later fields and the optional spread
protect its recorded result, including through instantiation. -/
theorem ValueSlot.written {p args gs base key g}
    (slot : ValueSlot x u d z e (some g.ty))
    (field : WrittenField d b p args gs base s w z key e g) :
    ValueSlot x u (d+4) b (.mk (.struct p args gs base) s) w := by
  obtain @⟨pre,rest,a,fs,val,v,m,mid,raw,id,body,_,route,rfl,earlier,_,expr,later⟩ := field
  refine enclose (d := d+2) (sites := fun n => do
    add .resolution p.span
    args.forM fun t => visit n (.ty t)
    pre.forM (rowSites n)
    visit n (.expr e)
    rest.forM (rowSites n)
    base.forM fun e => visit n (.expr e)) ?_ (fun n =>
      Cost.seq growsAdd (Cost.seq (growsList fun _ => growsVisit)
        (Cost.seq (growsList rowGrowth) (Cost.seq (slot.cost n)
          (Grows.seq (growsList rowGrowth) (growsOpt fun _ => growsVisit)))))) ?_
  · intro n
    rw [visit.eq_def]
    dsimp only
    rw [loop (g := rowSites n) (by rintro ⟨i,_|a⟩ <;> simp only [rowSites,bind_assoc])]
    have splitRows : List.forM (pre ++ (key,some e)::rest) (rowSites n) = (do
        pre.forM (rowSites n)
        visit n (.expr e)
        rest.forM (rowSites n)) :=
      List.forM_append (l₁ := pre) (l₂ := (key,some e)::rest) (f := rowSites n)
    rw [splitRows]
    simp only [bind_assoc]
  intro mode n result y k initial active room run
  rw [body] at run
  cases run
  have tail := growsList (sp := x.sp) (l := rest) (f := rowSites n) rowGrowth
  have spread := growsOpt (sp := x.sp) (o := base) (f := fun a => visit n (.expr a))
    (fun _ => growsVisit)
  have cost := Cost.seq (slot.cost n) (Grows.seq tail spread)
  have front := growsList (sp := x.sp) (l := pre) (f := rowSites n) rowGrowth
  have types := growsList (sp := x.sp) (l := args) (f := fun t => visit n (.ty t))
    (fun _ => growsVisit)
  have more := (room.split growsAdd (Cost.seq types (Cost.seq front cost))).2
  obtain ⟨params,fields⟩ := more.split types (Cost.seq front cost)
  obtain ⟨prior,fields⟩ := fields.split front cost
  obtain ⟨one,post⟩ := fields.split (slot.cost n) (Grows.seq tail spread)
  have beginRow : ∀ {q}, RowStart d p args b q → State k q := by
    intro q start
    rcases start with rfl | ⟨_,_,_,_,_,_,inst⟩
    · exact initial
    have good : Good k args := fun t mem => child.ty (d := n) (fun _ =>
      (params.none types).each (fun _ => growsVisit) t mem)
    exact ((step d).instGenericAt _ _ _ good initial inst).1
  have atRow : State k a := by
    cases route with
    | record start => exact beginRow start
    | named start ctor => exact ((step d).resolveCtorAt _ _ (beginRow start) ctor).1
  have first := otherFields earlier (prior.none front) atRow
  have record := (route.before.1.trans earlier.progress).record.trans active
  obtain ⟨h,saved⟩ := slot.protect first record one expr
  obtain ⟨last,baseRoom⟩ := post.split tail spread
  have after := otherFields later (last.none tail) h
  refine ⟨?_,saved⟩
  cases route with
  | named _ _ _ _ note => exact (Safe.noteRes (k := save k u) _ _ trivial after note).1
  | record _ _ finish =>
    cases finish with
    | whole => exact after
    | update check =>
      exact ((step d).exprAt (k := save k u) _ _ (child.expr (d := n) (fun _ =>
        (baseRoom.none spread).opt _ rfl)) after check).1

/-- The enclosing wrappers follow the checked base immediately.
Instantiation and all earlier explicit and shorthand writes must
preserve the input slot before the spread runs. -/
theorem ValueSlot.spread {p args gs id}
    (slot : ValueSlot x u d z e (some (.def_ id)))
    (last : CheckedSpread d b p args gs s w z e id) :
    ValueSlot x u (d+4) b (.mk (.struct p args gs (some e)) s) w := by
  obtain @⟨a,fs,raw,mid,v,body,_,start,_,rows,expr⟩ := last
  refine enclose (d := d+2) (sites := fun n => do
    add .resolution p.span
    args.forM fun t => visit n (.ty t)
    gs.forM (rowSites n)
    visit n (.expr e)) ?_ (fun n =>
      Cost.seq growsAdd (Cost.seq (growsList fun _ => growsVisit)
        (Cost.seq (growsList rowGrowth) (slot.cost n)))) ?_
  · intro n
    rw [visit.eq_def]
    dsimp only
    rw [loop (g := rowSites n) (by rintro ⟨i,_|a⟩ <;> simp only [rowSites,bind_assoc])]
    rfl
  intro mode n result y k initial active room run
  rw [body] at run
  cases run
  have types := growsList (sp := x.sp) (l := args) (f := fun t => visit n (.ty t))
    (fun _ => growsVisit)
  have front := growsList (sp := x.sp) (l := gs) (f := rowSites n) rowGrowth
  have cost := Cost.seq front (slot.cost n)
  obtain ⟨params,rest⟩ := (room.split growsAdd (Cost.seq types cost)).2.split types cost
  obtain ⟨prior,one⟩ := rest.split front (slot.cost n)
  have atRow : State k a := by
    rcases start with rfl | ⟨_,_,_,_,_,_,inst⟩
    · exact initial
    have good : Good k args := fun t mem => child.ty (d := n) (fun _ =>
      (params.none types).each (fun _ => growsVisit) t mem)
    exact ((step d).instGenericAt _ _ _ good initial inst).1
  exact slot.protect (otherFields rows (prior.none front) atRow)
    ((start.progress.trans rows.progress).record.trans active) one expr

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
