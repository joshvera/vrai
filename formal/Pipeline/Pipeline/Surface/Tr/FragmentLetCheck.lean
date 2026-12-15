import Pipeline.Surface.Tr.FragmentLetInput

/-! # Experimental F0019 / #248, literal deferral and local integer paths -/

namespace Pipeline.Surface.Tr.Fragment.LocalRef
open _root_.Surface _root_.Surface.Check Mixed

variable (r : LocalRef) {st : St} {key : String}

def Found (st : St) : Prop :=
  (st.body.scopes.findSome? fun sc => sc.lookup r.use.text) = some (.int,.none)

theorem context (found : r.Found st) :
    (Check.needsContext r.name).run st = .ok (r.use.text == "None",st) := by
  unfold Found at found
  unfold Check.needsContext name
  rw [show checkDepth = 99999 + 1 from rfl,needsContextAt]
  simp [Expr.k,pathText,usedCtorPath,usedCtor,Check.lookup,StateT.run_bind,found]
  rfl

theorem after_note {p} (fr : FreshType st key p) :
    FreshType (saveLocal st key r.path r.use.text) key p := by
  unfold saveLocal
  split <;> exact ⟨fr.record,fr.mono,fr.within,fr.span,fr.instanceKey⟩

theorem read_int (d : Nat) {want} (found : r.Found st) (fr : FreshType st key r.ref)
    (ctx : want = none ∨ want = some Check.Ty.int) :
    let t := saveType (saveLocal st key r.path r.use.text) key r.ref .int
    (exprAt (d+4) r.name want).run st = .ok ({ty := .int},t) ∧
    (exprInnerAt (d+3) r.name want).run st = .ok ({ty := .int},t) := by
  unfold Found at found
  refine fresh_int_step (r.after_note fr) (by simp [name,Expr.k]) ctx ?_
  unfold name
  rw [exprBodyAt.eq_def]
  simp only [Expr.k]
  rw [pathExprAt]
  simp only [Check.lookup,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind,found]
  cases syn : st.synthetic <;>
    simp only [noteRes,StateT.run_bind,StateT.run_get,pure_bind,fr.record,fr.mono,syn,
      fr.within,saveLocal] <;> rfl

end Pipeline.Surface.Tr.Fragment.LocalRef

namespace Pipeline.Surface.Tr.Fragment.IntLet
open _root_.Surface _root_.Surface.Check Mixed

variable (r : IntLet) {s : Schema} {h : Header} {id : Nat} {st : St} {key : String}

def Found (st : St) : Prop :=
  (st.body.scopes.findSome? fun sc => sc.lookup r.use.text) = some (.int,.none)

theorem context (found : r.Found st) :
    (Check.needsContext r.name).run st = .ok (r.use.text == "None",st) :=
  r.occurrence.context found

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem after_note {p} (fr : FreshType st key p) :
    FreshType (saveLocal st key r.path r.use.text) key p :=
  r.occurrence.after_note fr

theorem read_int (d : Nat) {want} (found : r.Found st) (fr : FreshType st key r.ref)
    (ctx : want = none ∨ want = some Check.Ty.int) :
    let t := saveType (saveLocal st key r.path r.use.text) key r.ref .int
    (exprAt (d+4) r.name want).run st = .ok ({ty := .int},t) ∧
    (exprInnerAt (d+3) r.name want).run st = .ok ({ty := .int},t) :=
  r.occurrence.read_int d found fr ctx

private theorem read_lit (d : Nat) (fr : FreshType st key r.lit) :
    (exprAt (d+4) r.number none).run st =
      .ok ({ty := .int,lit := some r.num},saveType st key r.lit .int) := by
  refine (fresh_int_step fr (by simp [number,Expr.k]) (.inl rfl) ?_).1
  unfold number
  rw [exprBodyAt] <;> try simp
  rfl

private theorem checked {a b : Option Int} {sp} :
    (pairCheckedV {ty := .int,lit := a} {ty := .int,lit := b} sp).run st =
      .ok (({ty := .int,lit := a},{ty := .int,lit := b}),st) := by
  have sib : siblingTy .int = .int := by rw [siblingTy.eq_def]
  have no : needsCoerce .int .int = false := by rw [needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]
  simp only [pairCheckedV,sib,expectTy,compatible_self,no,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  rfl

private theorem commute_type (st : St) (key : String) (p : Span) :
    saveLocal (saveType st key p .int) key r.path r.use.text =
      saveType (saveLocal st key r.path r.use.text) key p .int := by
  cases syn : st.synthetic <;> simp [saveLocal,saveType,syn]

/-- A right-hand local defers a left literal. A left-hand local
is checked before the literal under the usual sibling rule. -/
private theorem first_name (d : Nat) (found : r.Found st) (slots : Ready s h id st r.pair)
    (ordinary : (r.use.text == "None") = false) :
    let t := write id (headerKey h) st r.pair r.names
    (pairAt (d+5) r.name r.number).run st =
      .ok (({ty := .int},{ty := .int,lit := some r.num}),t) ∧
    (pairAt (d+5) r.number r.name).run st =
      .ok (({ty := .int,lit := some r.num},{ty := .int}),t) := by
  simp only [pair,ordinary,Bool.false_eq_true,↓reduceIte] at slots ⊢
  let key := headerKey h
  let u := saveType (saveLocal st key r.path r.use.text) key r.ref .int
  have fresh : FreshType u key r.lit := by
    have fr : FreshType (saveType st key r.ref .int) key r.lit := slots.cons.1
    have m := r.after_note fr
    unfold u
    rw [← r.commute_type]
    exact m
  have path := (r.read_int d found slots.cons.2.cons.1 (.inl rfl)).1
  have numberCtx : (Check.needsContext r.number).run st = .ok (false,st) := rfl
  have left : untypedLiteral r.name = false := rfl
  have right : untypedLiteral r.number = true := rfl
  have rhs : (pairRhsAt (d+4) {ty := .int} r.number).run u =
      .ok (({ty := .int},{ty := .int,lit := some r.num}),saveType u key r.lit .int) :=
    int_pair_rhs (d+1) r.num fresh
  have lit := r.read_lit d fresh
  simp only [key,u] at rhs lit
  have probe := r.context found
  unfold Check.needsContext at numberCtx probe
  constructor <;> rw [pairAt] <;>
    simp only [left,right,Check.needsContext,StateT.run_bind,probe,numberCtx,
      ok_bind,ordinary, Bool.false_and,Bool.not_false,Bool.and_true,Bool.true_and,
      Bool.false_eq_true,↓reduceIte,path,rhs,isBv,lit,checked] <;> rfl

/-- For a local named None, the probe requests context
on the left and inhibits literal deferral on the right. -/
private theorem first_literal (d : Nat) (found : r.Found st) (slots : Ready s h id st r.pair)
    (special : (r.use.text == "None") = true) :
    let t := write id (headerKey h) st r.pair r.names
    (pairAt (d+5) r.name r.number).run st =
      .ok (({ty := .int},{ty := .int,lit := some r.num}),t) ∧
    (pairAt (d+5) r.number r.name).run st =
      .ok (({ty := .int,lit := some r.num},{ty := .int}),t) := by
  simp only [pair,special,↓reduceIte] at slots ⊢
  let key := headerKey h
  let u := saveType st key r.lit .int
  have fresh : FreshType u key r.ref := slots.cons.1
  have inner : r.Found u := by
    unfold Found u saveType
    split <;> exact found
  have lit := r.read_lit (st := st) d slots.cons.2.cons.1
  have path := r.read_int d inner fresh (.inr rfl)
  have numberCtx : (Check.needsContext r.number).run st = .ok (false,st) := rfl
  have left : untypedLiteral r.name = false := rfl
  have right : untypedLiteral r.number = true := rfl
  have probe := r.context found
  have sib : siblingTy .int = .int := by rw [siblingTy.eq_def]
  unfold Check.needsContext at numberCtx probe
  simp only [u,key,commute_type] at path
  constructor <;> rw [pairAt] <;>
    simp only [left,right,Check.needsContext,StateT.run_bind,probe,numberCtx,ok_bind,special,
      Bool.false_and,Bool.not_false,Bool.not_true,Bool.and_true,Bool.true_and,
      Bool.false_eq_true,↓reduceIte,lit,path.1]
  · rfl
  · rw [pairRhsAt]
    simp only [sib,StateT.run_bind,path.2,ok_bind,checked]
    rfl

theorem check_tail (d : Nat) (found : r.Found st) (slots : Ready s h id st r.marks) :
    (exprAt (d+10) r.test (some .bool)).run st =
      .ok ({ty := .bool},write id (headerKey h) st r.marks r.names) := by
  have fresh : FreshType (write id (headerKey h) st r.pair r.names) (headerKey h) r.root := by
    rw [← commute]
    exact r.after_note slots.cons.1
  refine (fresh_bool_step fresh (by simp [test,Expr.k]; split <;> simp) (.inr rfl) ?_).1
  have visits := match h₁ : r.use.text == "None" with
    | true => r.first_literal d found slots.cons.2 h₁
    | false => r.first_name d found slots.cons.2 h₁
  unfold test op
  cases left : r.literalLeft <;> cases cmp : r.equality <;> rw [exprBodyAt.eq_def] <;>
    simp only [Expr.k,Bool.false_eq_true,↓reduceIte] <;> rw [binaryAt,defaultBinaryAt] <;>
    try solve | simp
  all_goals
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte,StateT.run_bind,visits.1,visits.2,ok_bind]
    rw [binaryValuesAt]
    rfl

end Pipeline.Surface.Tr.Fragment.IntLet
