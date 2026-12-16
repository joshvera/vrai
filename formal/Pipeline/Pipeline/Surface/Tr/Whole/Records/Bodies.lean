import Pipeline.Surface.Tr.Whole.Records.Layout
import Pipeline.Surface.Tr.Families.Records
import Pipeline.Surface.Tr.Families.Match
import Pipeline.Surface.Tr.Preservation.ChoiceBridge

/-! Body instances for the multi-predicate control. The initializer writes
the fields in reverse order. Use the common record and match rules. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface TypedTLA
open Preservation
open Whole2 (Ref)

def writes (x y : Ident) (n b : Span) (flag : Bool) : Families.Records.Entries :=
  [(y,some (.mk (.bool flag) b)),(x,some (.mk (.int 0) n))]

def Initialize (p : Input) : Prop :=
  ∃ owner path x y n b flag sp outer,
    p.S = PairTy ∧ Counter p.st p.id p.init.unit owner x.text y.text ∧
    NamedLt.Plain p.st ∧ x.text ≠ y.text ∧
    p.init.decl.selfParam = none ∧ p.init.decl.params = [] ∧
    p.init.decl.body = .mk [] (.mk (.struct path [] (writes x y n b flag) none) sp) outer ∧
    (p.init.cx p.st).tyAtRec p.init.unit sp = some (.def_ p.id) ∧
    (p.init.cx p.st).tyAtRec p.init.unit n = some .nat

def Receiver (r : Ref) (e : SExpr) :=
  ∃ self outer, r.decl.selfParam = some ⟨.move,self⟩ ∧ r.decl.params = [] ∧
    r.decl.body = .mk [] e outer

def Stay (p : Input) : Prop :=
  NamedLt.Plain p.st ∧ ∃ sp, Receiver p.next (.mk .selfValue sp)

inductive Boolean (cx : Cx) : SExpr → Prop where
  | literal (b : Bool) (sp : Span) : Boolean cx (.mk (.bool b) sp)
  | wildcard (a b : Bool) (s t pat arm sp : Span)
      (scrut : cx.tyAtRec cx.unit s = some .bool) (result : cx.tyAtRec cx.unit sp = some .bool) :
      Boolean cx (.mk (.match_ (.mk (.bool a) s) [.mk (.mk .wild pat) (.mk (.bool b) t) arm]) sp)

def Test (p : Input) (r : Ref) : Prop :=
  NamedLt.Plain p.st ∧ ∃ e, Receiver r e ∧ Boolean (r.caller p.st) e

variable {p : Input} {r : Ref} {st : Check.St} {e : SExpr}

theorem Initialize.sound (h : Initialize p) : ∃ a, First p a := by
  obtain ⟨owner,path,x,y,n,b,flag,sp,outer,shape,l,plain,ne,_,_,body,ty,num⟩ := h
  let cx := p.init.cx p.st
  let Δ : TyEnv := fun _ => none
  have layout : Families.Records.Layout cx sp p.id owner [⟨x.text,.nat⟩,⟨y.text,.bool⟩] [.int,.bool] :=
    ⟨plain.want _,by rw [Cx.checkTy]; erw [ty]; rfl,by unfold Cx.lay; erw [l.lay]; rfl,l.slot,rfl⟩
  have zero : trDest 996 .empty Δ cx .nat .int (.mk (.int 0) n) = .ok (Tm.intLit 0) := by
    have bv : bvAt cx n = none := by rw [bvAt]; erw [num]; rfl
    simp only [trDest,plain.want (c := cx),trAt,tr,bv]
    rfl
  have bit : trDest 996 .empty Δ cx .bool .bool (.mk (.bool flag) b) = .ok (Tm.boolLit flag) := by
    rw [trDest]
    erw [plain.want (c := cx) b]
    change trAt 995 .empty Δ cx .bool (.mk (.bool flag) b) = _
    rw [trAt.eq_def]
    simp only [tr,plain.want (c := cx)]
    rfl
  have hit := Families.Records.construct (gs := writes x y n b flag) layout
    (.cons (.explicit (x := x) (by simp [writes,Ne.symm ne]) zero)
      (.cons (.explicit (x := y) (by simp [writes]) bit) .nil)) path []
  unfold First
  rw [shape]
  refine ⟨Ta.ret (Tm.pair (Tm.intLit 0) (Tm.boolLit flag)),?_⟩
  simp only [stepActOf,stepIn,Ref.resolved,Bool.false_eq_true,↓reduceIte,pure,Except.pure,
    Bind.bind,Except.bind,body]
  change trBlockA 1000 .empty Δ cx _ (Alg.act .empty PairTy) (Out.top PairTy) [] _ = _
  rw [trBlockA.eq_def]
  change trA 999 .empty Δ cx _ (Alg.act .empty PairTy) (Out.top PairTy) _ = _
  rw [trA.eq_def]
  dsimp only
  erw [hit]
  rfl

theorem Receiver.checked (h : Receiver r e) (plain : NamedLt.Plain st) :
    (r.cx st).checkedState r.decl = .ok (r.caller st) := by
  obtain ⟨_,_,self,params,_⟩ := h
  simp only [Ref.cx,Cx.checkedState,plain.effects,Cx.bindState,self,params]
  rfl

theorem Stay.sound (h : Stay p) : ∃ b, Later p b := by
  obtain ⟨plain,sp,recvr⟩ := h
  have checked := recvr.checked plain
  obtain ⟨_,_,_,_,body⟩ := recvr
  let cx := p.next.caller p.st
  have bound : Model.selfTy p.S "self" = some p.S := by simp [Model.selfTy,TyEnv.extend]
  refine ⟨Ta.ret ⟨.var "self",.var bound⟩,?_⟩
  have read : tr 998 .empty (Model.selfTy p.S) cx (.mk .selfValue sp) =
      .ok ⟨p.S,⟨.var "self",.var bound⟩⟩ := by
    rw [tr,plain.want (c := cx)]
    exact IntLayout.variable_term bound
  rw [Later,Ref.resolved,ChoiceBridge.stepActOf_receiver_block _ _ checked body,trBlockA.eq_def]
  change trA 999 .empty (Model.selfTy p.S) cx _ (Alg.act .empty p.S) (Out.top p.S) _ = _
  rw [trA.eq_def]
  simp [read,Out.top,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

theorem Boolean.sound {cx : Cx} (plain : NamedLt.Plain cx.st) (h : Boolean cx e) (Δ : TyEnv) :
    ∃ t, tr 998 .empty Δ cx e = .ok ⟨.bool,t⟩ := by
  cases h with
  | literal b sp =>
    refine ⟨Tm.boolLit b,?_⟩
    rw [tr,plain.want]; rfl
  | wildcard a b s t pat arm sp scrut result =>
    have arg : tr 997 .empty Δ cx (.mk (.bool a) s) = .ok ⟨.bool,Tm.boolLit a⟩ := by
      rw [tr,plain.want]; rfl
    have branch : trAt 996 .empty (Δ.extend (cx.temp "ms") .bool) cx.deeper .bool
        (.mk (.bool b) t) = .ok (Tm.boolLit b) := by
      rw [trAt.eq_def]; simp only [tr,plain.want (c := cx.deeper)]; rfl
    exact ⟨_,Families.Matching.sequential (plain.want sp)
      (by rw [Cx.tyAt,Cx.checkTy,result]; rfl) (c := .bool)
      (by change cx.checkTy s = _; rw [Cx.checkTy,scrut]; rfl)
      arg (msg := "translator: not a variant") rfl (by decide)
      (Families.Matching.wildcard branch pat arm)⟩

theorem Test.sound (h : Test p r) :
    ∃ t, statePredFn p.st p.S (fun _ => none) r.resolved = .ok t := by
  obtain ⟨plain,e,recvr,cert⟩ := h
  have checked := recvr.checked plain
  obtain ⟨_,_,self,params,body⟩ := recvr
  obtain ⟨t,hit⟩ := cert.sound plain (Model.selfTy p.S)
  refine ⟨t,?_⟩
  unfold Ref.cx at checked
  simp only [statePredFn,Ref.resolved,self,params,body,checked]
  change trBlockAt 1000 .empty (Model.selfTy p.S) (r.caller p.st) .bool [] e = _
  rw [trBlockAt.eq_def]
  change (do let u ← trBlock 999 .empty (Model.selfTy p.S) (r.caller p.st) [] e
             u.at .bool "a block") = _
  rw [trBlock.eq_def]
  change (do let u ← tr 998 .empty (Model.selfTy p.S) (r.caller p.st) e
             u.at .bool "a block") = _
  rw [hit]; rfl

def counters : Grammar := ⟨Layout,Initialize,Stay,Test⟩
theorem countersSound : Sound counters :=
  ⟨Layout.sound,Initialize.sound,Stay.sound,Test.sound⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records
