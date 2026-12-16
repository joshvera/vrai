import Pipeline.Surface.Tr.RangeState.Terms

/-! Exact source bodies and their typed images. All sites have independent
spans. The optional relation uses the second state, including its resolution. -/

namespace Pipeline.Surface.Tr.RangeState
open _root_.Surface TypedTLA

structure Tick where
  owner : Span
  field : Span
  record : Span
  test : Site
  limit : Span
  cond : Span
  value : Site
  one : Span
  add : Span
  yes : Span
  reset : Span
  no : Span
  ite : Span

def Tick.body (t : Tick) (b : Bounds) :=
  branch (bin .ne (t.test.now b) (lit b.hi t.limit) t.cond)
    (bin .add (t.value.now b) (lit 1 t.one) t.add)
    (.mk (.block (.mk [] (lit b.lo t.reset) t.no)) t.no) t.yes t.ite

def Tick.expr (t : Tick) (b : Bounds) := make b t.owner t.field t.record (some (t.body b))

def tick (b : Bounds) : T Γ .int :=
  Tm.ite (Tm.not (Tm.eq current (Tm.intLit b.hi))) (Tm.add current (Tm.intLit 1)) (Tm.intLit b.lo)

structure TickReads (st : Check.St) (b : Bounds) (id : Nat) (t : Tick) : Prop where
  record : lookupTy st t.record = some (.def_ id)
  test : lookupTy st t.test.base = some (.def_ id)
  lhs : lookupTy st t.test.outer = some b.range
  limit : lookupTy st t.limit = some .int
  value : lookupTy st t.value.base = some (.def_ id)
  hr : lookupTy st t.value.outer = some b.range
  one : lookupTy st t.one = some .int
  reset : lookupTy st t.reset = some .int
  ite : lookupTy st t.ite = some .int

structure Relation where
  param : String
  next : Site
  now : Site
  modulus : Span
  rem : Span
  increment : Span
  add : Span
  eq : Span

def Relation.expr (a : Relation) (b : Bounds) :=
  bin .eq (a.next.after b a.param)
    (bin .add (bin .rem (a.now.now b) (lit b.hi a.modulus) a.rem) (lit 1 a.increment) a.add) a.eq

def binary (b : Bounds) : T Δ .bool :=
  Tm.eq future (Tm.add (Tm.mod present (Tm.intLit b.hi)) (Tm.intLit 1))

structure RelationReads (cx : Cx) (b : Bounds) (id : Nat) (a : Relation) : Prop where
  param : cx.resAtRec 0 a.next.base = some (.local_ a.param)
  next : lookupTy cx.st a.next.base = some (.def_ id)
  future : lookupTy cx.st a.next.outer = some b.range
  now : lookupTy cx.st a.now.base = some (.def_ id)
  hr : lookupTy cx.st a.now.outer = some b.range
  modulus : lookupTy cx.st a.modulus = some .int
  rem : lookupTy cx.st a.rem = some .int
  increment : lookupTy cx.st a.increment = some .int
  add : lookupTy cx.st a.add = some .int

variable {cx : Cx} {b : Bounds} {id : Nat} {t : Tick} {a : Relation}

theorem tickBody (h : Layout cx.st b id) (u : cx.unit = 0) (recv : cx.self = some "self")
    (r : TickReads cx.st b id t) : tr 994 .empty Γ cx (t.body b) = .ok ⟨.int,tick b⟩ := by
  have test := now (env := Γ) (k := 987) (s := t.test) h u recv rfl r.test
  have limit := literal (env := Γ) (k := 988) (n := b.hi) (sp := t.limit) h u r.limit
  have cond := compareInt true t.cond h (l := t.test.now b) (r := lit b.hi t.limit)
    (noBits h u r.lhs (.inl rfl)) (noBits h u r.limit (.inr rfl)) test limit
  have value := now (env := Γ) (k := 985) (s := t.value) h u recv rfl r.value
  have one := literal (env := Γ) (k := 987) (n := 1) (sp := t.one) h u r.one
  have yes := arithmetic false t.add h (l := t.value.now b) (r := lit 1 t.one)
    (noBits h u r.hr (.inl rfl)) (noBits h u r.one (.inr rfl)) (asInt value) one
  have no : trAt 993 .empty Γ cx .int (.mk (.block (.mk [] (lit b.lo t.reset) t.no)) t.no) =
      .ok (Tm.intLit b.lo) := by
    have hit : tr 990 .empty Γ cx (lit b.lo t.reset) = .ok ⟨.int,Tm.intLit b.lo⟩ := by
      have bv := noBits h u r.reset (.inr rfl)
      simp only [lit,tr,h.wantAt cx rfl,bv]
      rfl
    apply asInt
    rw [tr.eq_def]
    simp only [h.wantAt cx rfl,trBlock,hit]
  exact conditional t.yes h u r.ite (asBool cond) (block yes) no

theorem successor (h : Layout cx.st b id) (u : cx.unit = 0) (recv : cx.self = some "self")
    (r : TickReads cx.st b id t) :
    trBlockA 1000 .empty Γ cx _ (Alg.act .empty .int) (Out.top .int) [] (t.expr b) =
      .ok (Ta.ret (tick b)) := by
  have dest : trDest 996 .empty Γ cx b.range .int (t.body b) = .ok (tick b) := by
    rw [trDest]
    simp only [h.wantAt cx rfl,asInt (tickBody h u recv r)]
    rfl
  have built : trFields 997 .empty Γ cx [⟨b.field,b.range⟩] [.int]
      [(ident b.field t.field,some (t.body b))] none = .ok [⟨.int,tick b⟩] := by
    rw [trFields]
    simp only [List.zip_cons_cons,List.zip_nil_left,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil,List.find?_cons,ident,beq_self_eq_true,dest]
    rfl
  have term := record (owner := t.owner) h u r.record built
  rw [trBlockA.eq_def]
  change trA 999 .empty Γ cx _ (Alg.act .empty .int) (Out.top .int) (t.expr b) = _
  rw [trA.eq_def]
  change (do let v ← tr 998 .empty Γ cx (make b t.owner t.field t.record (some (t.body b)))
             (Out.top (Φ := .empty) .int).k Γ v) = _
  rw [term]; rfl

theorem relation (h : Layout cx.st b id) (u : cx.unit = 0) (recv : cx.self = some "self")
    (localVar : cx.locals.lookup a.param = some "next") (r : RelationReads cx b id a) :
    trBlockAt 1000 .empty Δ cx .bool [] (a.expr b) = .ok (binary b) := by
  have lhs := after (s := a.next) (k := 992) h u r.next r.param localVar
  have value := now (env := Δ) (s := a.now) (k := 986) h u recv rfl r.now
  have modulus := literal (env := Δ) (k := 988) (n := b.hi) (sp := a.modulus) h u r.modulus
  have rem := arithmetic true a.rem h (l := a.now.now b) (r := lit b.hi a.modulus)
    (noBits h u r.hr (.inl rfl)) (noBits h u r.modulus (.inr rfl)) (asInt value) modulus
  have one := literal (env := Δ) (k := 991) (n := 1) (sp := a.increment) h u r.increment
  have add := arithmetic false a.add h
    (l := bin .rem (a.now.now b) (lit b.hi a.modulus) a.rem) (r := lit 1 a.increment)
    (noBits h u r.rem (.inr rfl)) (noBits h u r.increment (.inr rfl)) (asInt rem) one
  exact block (compareInt false a.eq h (l := a.next.after b a.param)
    (r := bin .add (bin .rem (a.now.now b) (lit b.hi a.modulus) a.rem) (lit 1 a.increment) a.add)
    (noBits h u r.future (.inl rfl)) (noBits h u r.add (.inr rfl)) lhs (asInt add))

end Pipeline.Surface.Tr.RangeState
