import Pipeline.Surface.Tr.FragmentReuse
import Pipeline.Surface.Tr.Preservation.GuardedChoiceLabels

/-! # Experimental F0019 / #248 and #249, from scalar source choices to checked events

The existing coverage theorem ends in self. Work at the action translator
boundary instead, with explicit structural facts about its input type table.
No use of translation results in the grammar.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.ChoiceBridge
open _root_.Surface TypedTLA
open Cases.ReceiverSafety.Flat.Recursive.GuardedChoiceEvents

theorem choice_excluded {src : Source} {ss : List SStmt} {arms : List SExpr} {sp outer : Span}
    (shape : src.next.decl.body = .mk ss (.mk (.any [] (.arms arms)) sp) outer) :
    ¬ Reuse.Supported src := by
  intro s
  obtain ⟨_,_,_,h,_⟩ := s.next
  rw [shape] at h
  cases h

abbrev env := Model.selfTy .int
abbrev Step := Ta .empty env .int

def lit (v : Int) (p : Span) : SExpr := .mk (.int v) p

def plus (lo : Nat) (q : Int) (p a : Span) : SExpr :=
  .mk (.binary .add (Witness.field lo) (lit q p)) a

def gatedArm (e : SExpr) (cs : List SExpr) (r i j : Span) : SExpr :=
  .mk (.block (.mk [.require e r] (.mk (.any [] (.arms cs)) i) j)) j

variable {cx : Cx} {id : Nat}

structure Layout (cx : Cx) (id : Nat) : Prop extends Witness.Action.Layout id cx where
  receiver : cx.self = some "self"

def NumberAt (cx : Cx) (p : Span) : Prop := cx.tyAtRec cx.unit p = some .int
def StateAt (cx : Cx) (id : Nat) (p : Span) : Prop := cx.tyAtRec cx.unit p = some (.def_ id)

structure AddSlots (cx : Cx) (id lo : Nat) (p : Span) : Prop where
  base : StateAt cx id ⟨lo,lo+4⟩
  proj : NumberAt cx ⟨lo,lo+6⟩
  rhs : NumberAt cx p

/-- Source syntax determines every label, branch and sibling in the index.
The only table tests are type reads at input spans. -/
inductive Arms (cx : Cx) (id : Nat) : List SExpr → LabelTree → Prop where
  | literal (v : Int) {l h p} (recTy : StateAt cx id ⟨l,h⟩) (valTy : NumberAt cx p) :
      Arms cx id [Witness.ret l h (lit v p)] (.leaves [.literal v])
  | shift (q : Int) {l h lo p a} (recTy : StateAt cx id ⟨l,h⟩) (reads : AddSlots cx id lo p) :
      Arms cx id [Witness.ret l h (plus lo q p a)] (.leaves [.shift q])
  | guard (q b : Int) {lo p a z t r i j cs u} (reads : AddSlots cx id lo p)
      (sum : NumberAt cx a) (bound : NumberAt cx z) (child : Arms cx id cs u) :
      Arms cx id [gatedArm (.mk (.binary .lt (plus lo q p a) (lit b z)) t) cs r i j]
        (.guard q b u)
  | siblings {xs ys u v} (left : Arms cx id xs u) (right : Arms cx id ys v) :
      Arms cx id (xs ++ ys) (.siblings u v)

def shifted (q : Int) : Tm .empty env .int := Tm.add Capture.selfTerm (Tm.intLit q)

private theorem noBV {p} (read : NumberAt cx p) : bvAt cx p = none := by
  unfold NumberAt at read
  rw [bvAt,read]
  rfl

theorem add_term (layout : Layout cx id) (n : Nat) (q : Int) {lo p} (a : Span)
    (slots : AddSlots cx id lo p) :
    tr (n+6) .empty env cx (plus lo q p a) = .ok ⟨.int,shifted q⟩ := by
  have self : tr (n+1) .empty env cx (.mk .selfValue ⟨lo,lo+4⟩) =
      .ok ⟨.int,Capture.selfTerm⟩ := by
    rw [tr,layout.plain.want]
    simp only [layout.receiver]
    rfl
  have field : tr (n+3) .empty env cx (Witness.field lo) = .ok ⟨.int,Capture.selfTerm⟩ :=
    Witness.Action.projection (n+1) _ (field := Witness.ident "n" (lo+5))
      layout.toLayout rfl slots.base self
  have l : bvAt cx (Witness.field lo).sp = none := noBV slots.proj
  have r : bvAt cx (lit q p).sp = none := noBV slots.rhs
  have left := Capture.at_int (n+3) field
  have right : trAt (n+4) .empty env cx .int (lit q p) = .ok (Tm.intLit q) :=
    Capture.at_int (n+3) (Witness.Action.literal (n+2) q layout.plain slots.rhs)
  rw [plus,tr,layout.plain.want]
  change trBinary (n+5) .empty env cx .add (Witness.field lo) (lit q p) = _
  rw [trBinary]
  simp only [l,r,left,right]
  rfl

theorem check_term (layout : Layout cx id) (n : Nat) (q b : Int) {lo p a z} (t : Span)
    (slots : AddSlots cx id lo p) (sum : NumberAt cx a) (bound : NumberAt cx z) :
    trAt (n+10) .empty env cx .bool (.mk (.binary .lt (plus lo q p a) (lit b z)) t) =
      .ok (Tm.lt (shifted q) (Tm.intLit b)) := by
  have l : bvAt cx (plus lo q p a).sp = none := noBV sum
  have r : bvAt cx (lit b z).sp = none := noBV bound
  have left := Capture.at_int (n+6) (add_term layout n q a slots)
  have right : trAt (n+7) .empty env cx .int (lit b z) = .ok (Tm.intLit b) :=
    Capture.at_int (n+6) (Witness.Action.literal (n+5) b layout.plain bound)
  let test : SExpr := .mk (.binary .lt (plus lo q p a) (lit b z)) t
  have ok : tr (n+9) .empty env cx test = .ok ⟨.bool,Tm.lt (shifted q) (Tm.intLit b)⟩ := by
    unfold test
    rw [tr,layout.plain.want]
    change trBinary (n+8) .empty env cx .lt (plus lo q p a) (lit b z) = _
    rw [trBinary]
    simp only [l,r,left,right]
    rfl
  rw [trAt.eq_def]
  change (do let v ← tr (n+9) .empty env cx test; v.at .bool "an expression") = _
  rw [ok]
  rfl

def arm (cx : Cx) (k : Nat) : SExpr → E Step :=
  trA k .empty env cx _ (Alg.act .empty .int) (Out.top .int)

theorem wrap (k : Nat) (i : Span) {cs : List SExpr} {as : List Step}
    (body : cs.mapM (arm cx k) = .ok as) :
    arm cx (k+2) (.mk (.any [] (.arms cs)) i) = .ok (Ta.any as) := by
  unfold arm at *
  rw [trA.eq_def]
  change trAny (k+1) .empty env cx _ (Alg.act .empty .int) (Out.top .int) [] (.arms cs) = _
  rw [trAny.eq_def]
  simp only [body]
  rfl

private theorem branch_list (xs : List Step) : (Ta.branches xs).1 = xs.map Ta.a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.a :: (Ta.branches xs).1 = x.a :: xs.map Ta.a
    rw [ih]

theorem gate_arm (layout : Layout cx id) (n : Nat) (q b : Int) {lo p a z} (t r i j : Span)
    (slots : AddSlots cx id lo p) (sum : NumberAt cx a) (bound : NumberAt cx z)
    {cs : List SExpr} {as : List Step} (body : cs.mapM (arm cx (n+7)) = .ok as) :
    arm cx (n+12) (gatedArm (.mk (.binary .lt (plus lo q p a) (lit b z)) t) cs r i j) =
      .ok (Ta.req (Tm.lt (shifted q) (Tm.intLit b)) (Ta.any as)) := by
  let test : SExpr := .mk (.binary .lt (plus lo q p a) (lit b z)) t
  let tail : SExpr := .mk (.any [] (.arms cs)) i
  have guardOk := check_term layout n q b t slots sum bound
  have tailOk : trBlockA (n+10) .empty env cx _ (Alg.act .empty .int) (Out.top .int)
      [] tail = .ok (Ta.any as) := by
    rw [trBlockA.eq_def]
    exact wrap _ i body
  unfold arm gatedArm
  rw [trA.eq_def]
  change trBlockA (n+11) .empty env cx _ (Alg.act .empty .int) (Out.top .int)
    [.require test r] tail = _
  rw [trBlockA.eq_def]
  unfold test
  simp only [guardOk,tailOk]
  rfl

/-- All siblings receive the same budget. Descending through a guarded
choice spends five calls, including the two action-block calls. -/
theorem Arms.render {xs tree} (form : Arms cx id xs tree) (layout : Layout cx id)
    (k : Nat) (room : 12 + 5 * tree.height ≤ k) :
    ∃ as : List Step, xs.mapM (arm cx k) = .ok as ∧ as.map Ta.a = tree.arms := by
  induction form generalizing k with
  | @literal v l h p recTy valTy =>
    obtain ⟨n,rfl⟩ : ∃ n, k = n+6 := ⟨k-6,by omega⟩
    have value : tr (n+1) .empty env cx (lit v p) = .ok ⟨.int,Tm.intLit v⟩ :=
      Witness.Action.literal n v layout.plain valTy
    have hit : arm cx (n+6) (Witness.ret l h (lit v p)) = .ok (Ta.ret (Tm.intLit v)) :=
      Capture.return_record (n+5) l h (cx := cx) (Capture.tr_record (n+1) l h
        (layout.plain.want _) recTy layout.plain.clear layout.slot value)
    refine ⟨[Ta.ret (Tm.intLit v)],?_,rfl⟩
    rw [List.mapM_cons,hit]
    rfl
  | @shift q l h lo p a recTy slots =>
    obtain ⟨n,rfl⟩ : ∃ n, k = n+11 := ⟨k-11,by omega⟩
    have hit : arm cx (n+11) (Witness.ret l h (plus lo q p a)) = .ok (Ta.ret (shifted q)) :=
      Capture.return_record (n+10) l h (cx := cx) (Capture.tr_record (n+6) l h
        (layout.plain.want _) recTy layout.plain.clear layout.slot (add_term layout n q a slots))
    refine ⟨[Ta.ret (shifted q)],?_,rfl⟩
    rw [List.mapM_cons,hit]
    rfl
  | @guard q b lo p a z t r i j cs u slots sum bound _ ih =>
    rw [LabelTree.height] at room
    obtain ⟨n,rfl⟩ : ∃ n, k = n+12 := ⟨k-12,by omega⟩
    obtain ⟨as,ok,eq⟩ := ih (n+7) (by omega)
    refine ⟨[Ta.req (Tm.lt (shifted q) (Tm.intLit b)) (Ta.any as)],?_,?_⟩
    · rw [List.mapM_cons,gate_arm layout n q b t r i j slots sum bound ok]
      rfl
    · change [Action.req (testExpr q b) (.any (Ta.branches as).1)] = _
      rw [branch_list,eq]
      rfl
  | siblings _ _ left right =>
    rw [LabelTree.height] at room
    obtain ⟨ls,l,hl⟩ := left k (by omega)
    obtain ⟨rs,r,hr⟩ := right k (by omega)
    refine ⟨ls ++ rs,?_,?_⟩
    · rw [List.mapM_append,l,r]
      rfl
    · rw [List.map_append,hl,hr]
      rfl

def context (s : Binding) (st : Check.St) : Cx :=
  { st, unit := 0, key := "::".intercalate s.path, fn := s.decl.name.text,
    stack := [s.decl.name.text], self := some "self" }

/-- After the receiver check, a block sees exactly the checked context.
No restriction on the fuel, body, or result of translating the block. -/
theorem receiver_bind_block (fuel : Nat) (S : TypedTLA.Ty) (Γ : TyEnv)
    {base bound : Cx} {f : SFn} (ss : List SStmt) (tail : SExpr)
    (receiver : base.checkedState f = .ok bound) :
    (do
      let c ← base.checkedState f
      trBlockA fuel .empty Γ c _ (Alg.act .empty S) (Out.top S) ss tail : E (Ta .empty Γ S)) =
    trBlockA fuel .empty Γ bound _ (Alg.act .empty S) (Out.top S) ss tail := by
  simp only [receiver, Bind.bind, Except.bind]

/-- Expose the resolved action body. Abstract the production budget on both
sides before rewriting the bind, so the block translator stays symbolic. -/
theorem stepActOf_receiver_block (S : TypedTLA.Ty) (Γ : TyEnv)
    {st : Check.St} {f : SFn} {u : Nat} {key : String} {bound : Cx}
    {ss : List SStmt} {tail : SExpr} {outer : Span}
    (receiver : Cx.checkedState
      { st, unit := u, key, fn := f.name.text, stack := [f.name.text] } f = .ok bound)
    (shape : f.body = .mk ss tail outer) :
    stepActOf st S (f, u, key) Γ true =
      trBlockA 1000 .empty Γ bound _ (Alg.act .empty S) (Out.top S) ss tail := by
  unfold stepActOf stepIn
  generalize (1000 : Nat) = fuel
  simp only [↓reduceIte, shape, Steps.act]
  rw [receiver_bind_block fuel S Γ ss tail receiver]

/-- A nonempty let followed by a match. Keep the entire result, including
errors, without any premise about the translation of the body. -/
theorem capture_step_block (x : String) (S : TypedTLA.Ty) (Γ : TyEnv)
    {st : Check.St} (plain : st.effects = []) :
    stepActOf st S (Capture.actionBehavior x).next Γ true =
      trBlockA 1000 .empty Γ (Capture.stepCx st) _ (Alg.act .empty S) (Out.top S)
        [Capture.binding x] (Capture.choice x) := by
  have shape : (Witness.step x).body =
      .mk [Capture.binding x] (Capture.choice x) ⟨112,233⟩ := rfl
  have receiver : Cx.checkedState
      { st, unit := 0, key := "S::step", fn := (Witness.step x).name.text,
        stack := [(Witness.step x).name.text] } (Witness.step x) = .ok (Capture.stepCx st) := by
    simp only [Cx.checkedState, plain]
    rfl
  simp only [Capture.actionBehavior, stepActOf_receiver_block S Γ
    (st := st) (u := 0) (key := "S::step") receiver shape]

private theorem choice_budget : 1000 = 997 + 3 := by omega

/-- Check the empty-block equation with symbolic fuel. At the call site
the explicit budget equality is just arithmetic on natural numbers. -/
private theorem wrap_block (fuel k : Nat) (budget : fuel = k + 3) (i : Span)
    {cs : List SExpr} {as : List Step} (body : cs.mapM (arm cx k) = .ok as) :
    trBlockA fuel .empty env cx _ (Alg.act .empty .int) (Out.top .int)
      [] (.mk (.any [] (.arms cs)) i) = .ok (Ta.any as) := by
  subst fuel
  rw [trBlockA.eq_def]
  exact wrap k i body

/-- Invoke the production step translator on the resolved source binding.
This needs the input slots, never an assumed action or translation. -/
theorem translate {s : Binding} {st : Check.St} {xs tree sp outer}
    (recv : s.decl.selfParam.isSome = true)
    (shape : s.decl.body = .mk [] (.mk (.any [] (.arms xs)) sp) outer)
    (layout : Layout (context s st) id) (form : Arms (context s st) id xs tree)
    (room : 12 + 5 * tree.height ≤ 997) :
    ∃ a : Step, stepActOf st .int s.resolved env true = .ok a ∧ a.a = .any tree.arms := by
  obtain ⟨as,run,eq⟩ := form.render layout 997 room
  refine ⟨Ta.any as,?_,?_⟩
  · have plain : st.effects = [] := layout.plain.effects
    obtain ⟨x,has⟩ := Option.isSome_iff_exists.mp recv
    have receiver : Cx.checkedState
        { st, unit := 0, key := "::".intercalate s.path, fn := s.decl.name.text,
          stack := [s.decl.name.text] } s.decl = .ok (context s st) := by
      simp only [Cx.checkedState, plain, Cx.bindState, has]
      rfl
    simp only [Binding.resolved, stepActOf_receiver_block .int env
      (st := st) (u := 0) (key := "::".intercalate s.path) receiver shape]
    exact wrap_block (cx := context s st) 1000 997 choice_budget sp run
  · change Action.any (Ta.branches as).1 = _
    rw [branch_list,eq]

/-- The same translated action works for every checked receiver and sufficient
observation budget. Ordered events retain each failed arm before folding. -/
theorem translate_preserves {s : Binding} {st : Check.St} {xs tree sp outer}
    (recv : s.decl.selfParam.isSome = true)
    (shape : s.decl.body = .mk [] (.mk (.any [] (.arms xs)) sp) outer)
    (layout : Layout (context s st) id) (form : Arms (context s st) id xs tree)
    (room : 12 + 5 * tree.height ≤ 997) (fit : tree.Fits) :
    ∃ a : Step, stepActOf st .int s.resolved env true = .ok a ∧ a.a = .any tree.arms ∧
      ∀ (c : Cfg), c.ints = .checked64 → ∀ (n : Int) (below : Nat → List Action → List Event)
        (k d : Nat), tree.height ≤ k → 2 * tree.height ≤ d →
        let ρ := Model.env (.int n)
        let xs := tree.labels n
        let events := layers c ρ below (k+1) d tree.arms
        let result := evalActionM c ρ a.a
        events = xs.map mark ∧ collect events = result ∧
        result = ((xs.filter inI64b).map Val.int, xs.any fun i => !inI64b i) := by
  obtain ⟨a, hit, body⟩ := translate recv shape layout form room
  refine ⟨a, hit, body, ?_⟩
  intro c mode n below k d enough depth
  rw [body]
  exact tree.preserves fit mode n below enough depth

end Pipeline.Surface.Tr.Fragment.Preservation.ChoiceBridge
