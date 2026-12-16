import Pipeline.Surface.Tr.FragmentBoolTail

/-! # Experimental F0019 / #248, Boolean checking with lexical local reads -/

namespace Pipeline.Surface.Tr.Fragment.BoolTail
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential
open BoolFormula (scan rest rest_cons equality_of_checks)
open Scope (access Live)
open IntLet (inScope under write_under)

variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt} {e l r : SExpr}
  {w f u v : Writes} {n a b id d : Nat} {p : Span} {st : St}
  {sc : List (String × Check.Ty × Check.Opaque)}

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

namespace ByLookup
variable {req : Lookup.Requirement}

def Direct (s : Schema) (h : Header) (req : Lookup.Requirement) (e : SExpr) (w : Writes) (n : Nat) :=
  ∀ {st id d want}, Lookup.Slots req s h id st w → 6 * n ≤ d →
    (want = none ∨ want = some Check.Ty.bool) →
    (exprAt (d+3) e want).run st =
      .ok ({ty := .bool},write id (headerKey h) st w.types w.names) ∧
    (exprInnerAt (d+2) e want).run st =
      .ok ({ty := .bool},write id (headerKey h) st w.types w.names)

def Flat (s : Schema) (h : Header) (req : Lookup.Requirement) (e : SExpr) (w : Writes) (n : Nat) :=
  ∀ {st id d}, Lookup.Slots req s h id st w → 6 * n ≤ d → ∀ tail,
    (scan (d+3) (chain.go .and e tail)).run st =
      (rest (d+3) tail).run (write id (headerKey h) st w.types w.names)

/-- Carry a checker invariant through both ordinary and flattened
visits. In particular, an annotated block needs the type scope even
when the block records no lexical reads. -/
def DirectIf (P : St → Prop) (s : Schema) (h : Header) (req : Lookup.Requirement)
    (e : SExpr) (w : Writes) (n : Nat) :=
  ∀ {st id d want}, Lookup.Slots req s h id st w → P st → 6 * n ≤ d →
    (want = none ∨ want = some Check.Ty.bool) →
    (exprAt (d+3) e want).run st =
      .ok ({ty := .bool},write id (headerKey h) st w.types w.names) ∧
    (exprInnerAt (d+2) e want).run st =
      .ok ({ty := .bool},write id (headerKey h) st w.types w.names)

def FlatIf (P : St → Prop) (s : Schema) (h : Header) (req : Lookup.Requirement)
    (e : SExpr) (w : Writes) (n : Nat) :=
  ∀ {st id d}, Lookup.Slots req s h id st w → P st → 6 * n ≤ d → ∀ tail,
    (scan (d+3) (chain.go .and e tail)).run st =
      (rest (d+3) tail).run (write id (headerKey h) st w.types w.names)

def KeptByWrite (P : St → Prop) := ∀ {st}, P st → ∀ id key ps xs, P (write id key st ps xs)

variable {P : St → Prop}

theorem Direct.restrict (direct : Direct s h req e w n) (P : St → Prop) : DirectIf P s h req e w n :=
  fun slots _ => direct slots

theorem Flat.restrict (flat : Flat s h req e w n) (P : St → Prop) : FlatIf P s h req e w n :=
  fun slots _ => flat slots

theorem stopIf (last : ∀ tail, chain.go .and e tail = (e,tail))
    (direct : DirectIf P s h req e w n) : DirectIf P s h req e w n ∧ FlatIf P s h req e w n := by
  refine ⟨direct,?_⟩
  intro st id d slots inv fuel tail
  rw [last,scan,StateT.run_bind,(direct slots inv fuel (.inr rfl)).1,ok_bind]

theorem conjunctionIf (frame : KeptByWrite P) (sp : Span)
    (left : FlatIf P s h req l u a) (right : DirectIf P s h req r v b) :
    DirectIf P s h req (.mk (.binary .and l r) sp) ((u.thenWrite v).mark sp .flag) (max a b+1) ∧
    FlatIf P s h req (.mk (.binary .and l r) sp) (u.thenWrite v) (max a b+1) := by
  have chainRun {st id d} (slots : Lookup.Slots req s h id st (u.thenWrite v))
      (inv : P st) (fuel : 6 * max a b ≤ d) (tail : BoolFormula.Operands) :
      (scan (d+3) (chain.go .and (.mk (.binary .and l r) sp) tail)).run st =
        (rest (d+3) tail).run (write id (headerKey h) st (u.thenWrite v).types (u.thenWrite v).names) := by
    obtain ⟨sl,sr⟩ := slots.seq
    have run := (right (d := d) sr (frame inv _ _ _ _) (by omega) (.inr rfl)).1
    rw [chain.go.eq_def]
    change (scan (d+3) (chain.go .and l ((r,sp)::tail))).run st = _
    rw [left sl inv (by omega),rest_cons sp tail run]
    simp only [Writes.thenWrite,write_append]
  refine ⟨?_,fun slots inv fuel => chainRun slots inv (by omega)⟩
  intro st id d want slots inv fuel ctx
  obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
  have run := chainRun (d := d) slots.mark.2 inv (by omega) []
  rw [chain.go.eq_def] at run
  apply fresh_bool_step slots.mark.1 (by simp [Expr.k]) ctx
  rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
  simp only [Expr.k]
  rw [binaryAt] <;> try solve | simp
  exact run

theorem stop (last : ∀ tail, chain.go .and e tail = (e,tail))
    (direct : Direct s h req e w n) : Direct s h req e w n ∧ Flat s h req e w n := by
  have ok := stopIf (s := s) (h := h) (req := req)
    (w := w) (n := n) (P := fun _ => True) last (direct.restrict (fun _ => True))
  exact ⟨fun slots => ok.1 slots trivial,fun slots => ok.2 slots trivial⟩

theorem conjunction (sp : Span) (left : Flat s h req l u a) (right : Direct s h req r v b) :
    Direct s h req (.mk (.binary .and l r) sp) ((u.thenWrite v).mark sp .flag) (max a b+1) ∧
    Flat s h req (.mk (.binary .and l r) sp) (u.thenWrite v) (max a b+1) := by
  have ok := conjunctionIf (s := s) (h := h) (req := req)
    (a := a) (b := b) (u := u) (v := v) (P := fun _ => True) (fun _ _ _ _ _ => trivial) sp
    (left.restrict (fun _ => True)) (right.restrict (fun _ => True))
  exact ⟨fun slots => ok.1 slots trivial,fun slots => ok.2 slots trivial⟩

end ByLookup

def Direct (s : Schema) (h : Header) (ns : List String) (e : SExpr) (w : Writes) (n : Nat) :=
  ByLookup.Direct s h (access h ns) e w n

def Flat (s : Schema) (h : Header) (ns : List String) (e : SExpr) (w : Writes) (n : Nat) :=
  ByLookup.Flat s h (access h ns) e w n

private theorem stop (last : ∀ tail, chain.go .and e tail = (e,tail))
    (direct : Direct s h ns e w n) : Direct s h ns e w n ∧ Flat s h ns e w n :=
  ByLookup.stop last direct

theorem conjunction (sp : Span) (left : Flat s h ns l u a) (right : Direct s h ns r v b) :
    Direct s h ns (.mk (.binary .and l r) sp) ((u.thenWrite v).mark sp .flag) (max a b+1) ∧
    Flat s h ns (.mk (.binary .and l r) sp) (u.thenWrite v) (max a b+1) :=
  ByLookup.conjunction sp left right

/-- These Boolean roots never defer. Numeric leaves still use both
context probes and both actual orders in Lookup.check_pair. -/
theorem Formula.probe {rule} (tree : Formula ns rule e w f n) (st : St) :
    untypedLiteral e = false ∧
    ∀ d ≥ n, (needsContextAt d e).run st = .ok (false,st) := by
  induction tree with
  | test cmp => cases cmp; exact ⟨rfl,fun d h => by cases d <;> first | contradiction | rfl⟩
  | group _ _ _ ih =>
    refine ⟨rfl,?_⟩
    intro d depth
    cases d with
    | zero => contradiction
    | succ k => exact ih.2 k (by omega)
  | _ => exact ⟨rfl,fun d h => by cases d <;> first | contradiction | rfl⟩

theorem Formula.runs (tree : Formula ns (Scope.resolved s h ns) e w f n)
    (small : n ≤ 16) (loc : Syntax.Located p e) :
    Direct s h ns e w n ∧ Flat s h ns e f n := by
  induction tree with
  | test cmp =>
    cases cmp with
    | compare sp op left right =>
      obtain ⟨l,r⟩ := operands loc
      apply stop (by intro tail; rcases op with rfl | ⟨rfl,_⟩ <;> rw [chain.go.eq_def] <;> rfl)
      intro st id d want slots fuel ctx
      obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
      obtain ⟨_,_,_,_,pair⟩ := Lookup.check_pair (d := d) left.probe right.probe
        (left.runs l).1 (right.runs r).1 slots.mark.2 (by omega)
      apply fresh_bool_step slots.mark.1 (by simp [Expr.k]) ctx
      rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
      simp only [Expr.k]
      rcases op with rfl | ⟨rfl,_⟩ <;> simp only [binaryAt.eq_def, defaultBinaryAt.eq_def]
      all_goals
        simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte,StateT.run_bind,pair,ok_bind]
        rw [binaryValuesAt]
        rfl
  | lit b sp =>
    apply stop (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel ctx
    refine Mixed.step (xs := []) (ps := []) (sp := sp) (id := id) (st := st)
      slots.1.cons.1 (by simp) ctx ?_
    rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
    rfl
  | neg sp _ ih =>
    apply stop (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel ctx
    obtain ⟨d,rfl⟩ : ∃ j, d = j+3 := ⟨d-3,by omega⟩
    obtain ⟨here,inside⟩ := slots.mark
    have sub := ((ih (by omega) loc.unary).1 (d := d) inside (by omega) (.inl rfl)).1
    apply fresh_bool_step here (by simp [Expr.k]) ctx
    rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
    simp only [Expr.k,show (_root_.Surface.UnaryOp.not == .neg) = false by decide,
      Bool.false_eq_true,↓reduceIte,StateT.run_bind,sub,ok_bind,expectTy,bool_refl.2,isBv]
    rfl
  | group sp body _ ih =>
    apply stop (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel ctx
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
    obtain ⟨here,inside⟩ := slots.mark
    have sub := ((ih (by omega) loc.group).1 (st := inScope [] st) (d := d)
      ⟨under inside.1 _,inside.2⟩ (by omega) ctx).1
    rw [write_under] at sub
    apply fresh_bool_step here (by simp [Expr.k]) ctx
    rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
    simp only [Expr.k]
    have catch_run {act : Check.M V} {k : Check.Diag → Check.M V} {t : St} :
        (tryCatch act k).run t = tryCatch (act.run t) (fun diag => (k diag).run t) := rfl
    rw [blockAt]
    simp only [scope,enter,leave,StateT.run_bind,StateT.run_modify,pure_bind,catch_run,
      List.forIn_nil,StateT.run_pure]
    unfold inScope at sub
    rw [sub]
    rfl
  | equal sp left right il ir =>
    obtain ⟨l,r⟩ := operands loc
    apply stop (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel ctx
    obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
    obtain ⟨here,inside⟩ := slots.mark
    obtain ⟨sl,sr⟩ := inside.seq
    have first := ((il (by omega) l).1 (d := d) sl (by omega) (.inl rfl)).1
    have second := ((ir (by omega) r).1 (d := d) sr (by omega) (.inr rfl)).2
    apply fresh_bool_step here (by simp [Expr.k]) ctx
    have run := equality_of_checks sp ctx (left.probe st).1
      ((left.probe st).2 checkDepth (by unfold checkDepth; omega))
      ((right.probe st).2 checkDepth (by unfold checkDepth; omega)) first second
    rw [← write_append] at run
    exact run
  | conj sp _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    exact conjunction sp (il (by omega) l).2 (ir (by omega) r).1

theorem Checked.visitDepth {level : Nat} (ok : Checked s h ns ss e w) (loc : Syntax.SuffixAt level p ss e)
    (live : Live h id ns sc st) (ready : Ready s h id st w.types) (fuel : 6 * 16 ≤ d) :
    ∃ out, (visitAt (d+3) (some .bool) ss e).run (inScope sc st) =
      .ok ({ty := .bool},inScope out (write id (headerKey h) st w.types w.names)) := by
  induction ok generalizing st sc p with
  | done test small =>
    have run := ((test.runs small loc.nil).1 (live.slots ready) (d := d) (by omega) (.inr rfl)).1
    rw [write_under] at run
    refine ⟨sc,?_⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b ns ss e u v flat n tree small _ ih =>
    obtain ⟨l,_,_,_,r⟩ := binding_at (b := b) loc
    have fresh : Ready s h id st (v.types ++ u.types) := ready
    obtain ⟨_,_,run,_⟩ := (tree.runs l).1 (live.slots fresh.append.1) (d := d) (by omega) (.inl rfl)
    rw [write_under] at run
    obtain ⟨out,rest⟩ := ih r (live.push _ _ _ _) ((fresh.locals u.names).append.2)
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    exact visitAt_cons b run rest

end Pipeline.Surface.Tr.Fragment.BoolTail
