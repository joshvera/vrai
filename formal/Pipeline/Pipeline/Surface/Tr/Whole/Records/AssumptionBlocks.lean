import Pipeline.Surface.Tr.Whole.Records.AssumptionSemantics

/-! First preservation grammar. Integer equality, optionally with a quotient
on the left. The source interpreter reads literal bindings in the selected
model. Checked i64 overflow and division by zero are observations. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Assumptions.Scalar
open _root_.Surface TypedTLA

def number (es : Whole2.Entries) : SExpr → Option Int
  | .mk (.int n) _ => some n
  | .mk (.path ⟨[x],_⟩) _ => do
    let vals : List SExpr := es.filterMap fun
      | .const k e _ => if k.text == x.text then some e else none
      | _ => none
    let [.mk (.int n) _] := vals | none
    some n
  | _ => none

def integer (n : Int) : EvalRes := if inI64b n then .ok (.int n) else .err

def quotient (a b : EvalRes) : EvalRes :=
  match a,b with
  | .ok (.int x),.ok (.int y) => if y = 0 then .err else integer (Int.tdiv x y)
  | _,_ => .err

def compareInts (a b : EvalRes) : EvalRes :=
  match a,b with
  | .ok x,.ok y => .ok (.bool (decide (x = y)))
  | _,_ => .err

def operand (es : Whole2.Entries) : SExpr → Option EvalRes
  | .mk (.binary .div x y) _ => do
    return quotient (integer (← number es x)) (integer (← number es y))
  | x => (number es x).map integer

def observe : Observer
  | _,_,.mk [] (.mk (.bool b) _) _ => some (.ok (.bool b))
  | _,es,.mk [] (.mk (.binary .eq x y) _) _ => do
    return compareInts (← operand es x) (integer (← number es y))
  | _,_,_ => none

/-- Two independent readings of a leaf. The first traverses the recorded
slots. The second selects the source integer without the checker. -/
structure Leaf (ds : List Atoms.Binding) (cs : List Constants.Binding)
    (cx : Cx) (k : Nat) (x : SExpr) (n : Int) (xs : List Constants.Site) : Prop where
  site : Constants.Source ds cs cx k x (.number n) xs
  value : number cx.st.model.entries x = some n
  type : cx.tyAtRec cx.unit x.sp = some .int

inductive Left (ds : List Atoms.Binding) (cs : List Constants.Binding) (cx : Cx) :
    SExpr → List Constants.Site → Prop where
  | leaf (h : Leaf ds cs cx 996 x n xs) : Left ds cs cx x xs
  | div (l : Leaf ds cs cx 993 x n xs) (r : Leaf ds cs cx 993 y m ys)
      (type : cx.tyAtRec cx.unit sp = some .int) :
      Left ds cs cx (.mk (.binary .div x y) sp) (xs ++ ys)

inductive Formula (ds : List Atoms.Binding) (cs : List Constants.Binding) (cx : Cx) :
    SExpr → List Constants.Site → Prop where
  | flag (type : cx.tyAtRec cx.unit sp = some .bool) :
      Formula ds cs cx (.mk (.bool b) sp) []
  | eq (l : Left ds cs cx x xs) (r : Leaf ds cs cx 995 y m ys)
      (type : cx.tyAtRec cx.unit sp = some .bool) :
      Formula ds cs cx (.mk (.binary .eq x y) sp) (xs ++ ys)

def Blocks : ClosedGrammar := fun ds cs st r xs =>
  ∃ e sp, r.decl.body = .mk [] e sp ∧ Formula ds cs (r.cx st) e xs

abbrev IntTerm := Tm .empty (fun _ => none) .int

variable {ds : List Atoms.Binding} {cs : List Constants.Binding} {cx : Cx}
  {k : Nat} {x : SExpr} {xs : List Constants.Site} {n : Int}

theorem Leaf.translate (h : Leaf ds cs cx k x n xs)
    (plain : NamedLt.Plain cx.st) (tables : Atoms.Tables cx.st ds)
    (slots : ∀ b ∈ cs, Constants.Slot cx.st b) :
    ConstantReads cx.st cs xs ∧
    tr k .empty (fun _ => none) cx x = .ok ⟨.int,Tm.intLit n⟩ := by
  obtain ⟨t,reads⟩ := h.site.sound plain tables slots
  exact ⟨reads,t _ _⟩

theorem Left.translate (h : Left ds cs cx x xs)
    (plain : NamedLt.Plain cx.st) (tables : Atoms.Tables cx.st ds)
    (slots : ∀ b ∈ cs, Constants.Slot cx.st b) :
    ConstantReads cx.st cs xs ∧ cx.tyAtRec cx.unit x.sp = some .int ∧
    ∃ t : IntTerm, tr 996 .empty (fun _ => none) cx x = .ok ⟨.int,t⟩ ∧
      operand cx.st.model.entries x = some (evalM elabCfg .empty (fun _ => none) t.e) := by
  cases h with
  | leaf h =>
    obtain ⟨reads,trm⟩ := h.translate plain tables slots
    refine ⟨reads,h.type,_,trm,?_⟩
    have v := h.value
    cases h.site <;> simp only [operand,Constants.pathAt] at v ⊢ <;> rw [v] <;> rfl
  | @div x n xs y m ys sp l r ty =>
    obtain ⟨lx,lt⟩ := l.translate plain tables slots
    obtain ⟨rx,rt⟩ := r.translate plain tables slots
    refine ⟨Constants.append lx rx,ty,Tm.div (Tm.intLit n) (Tm.intLit m),?_,?_⟩
    · rw [tr.eq_def]
      simp only [plain.want]
      rw [trBinary.eq_def]
      simp only [bvAt,l.type,r.type,trAt,lt,rt]
      rfl
    · simp only [operand,l.value,r.value]
      rfl

theorem Formula.translate (h : Formula ds cs cx x xs)
    (plain : NamedLt.Plain cx.st) (tables : Atoms.Tables cx.st ds)
    (slots : ∀ b ∈ cs, Constants.Slot cx.st b) :
    ConstantReads cx.st cs xs ∧
    ∃ t : ClosedTest, tr 998 .empty (fun _ => none) cx x = .ok ⟨.bool,t⟩ ∧
      ∀ file sp, observe file cx.st.model.entries (.mk [] x sp) =
        some (evalM elabCfg .empty (fun _ => none) t.e) := by
  cases h with
  | @flag sp b ty =>
    refine ⟨by simp [ConstantReads],Tm.boolLit b,?_,by intros; rfl⟩
    rw [tr.eq_def]; simp only [plain.want]; rfl
  | @eq x xs y m ys sp l r _ =>
    obtain ⟨lx,ty,t,lt,ev⟩ := l.translate plain tables slots
    obtain ⟨rx,rt⟩ := r.translate plain tables slots
    refine ⟨Constants.append lx rx,Tm.eq t (Tm.intLit m),?_,?_⟩
    · rw [tr.eq_def]
      simp only [plain.want]
      rw [trBinary.eq_def]
      simp only [bvAt,ty,r.type,trAt,lt,rt,Bind.bind,Except.bind]
      rfl
    · intro file sp
      simp only [observe,ev,r.value]
      rfl

theorem preserves : ClosedPreserves Blocks observe := by
  constructor
  intro ds cs st r xs h plain tables slots
  obtain ⟨e,sp,body,form⟩ := h
  obtain ⟨reads,t,term,ev⟩ := form.translate plain tables slots
  refine ⟨reads,t,?_,?_⟩
  · rw [body]
    simp only [trBlockAt,trBlock,term,Bind.bind,Except.bind]
    rfl
  · intro file _
    rw [body]
    exact ev file sp

end Pipeline.Surface.Tr.Fragment.Whole.Records.Assumptions.Scalar
