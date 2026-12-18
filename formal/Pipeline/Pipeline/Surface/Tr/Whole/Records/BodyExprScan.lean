import Pipeline.Surface.Tr.Whole.Records.BodyExprReach
import Pipeline.Surface.Tr.Whole.Records.BodyExprPaths
import Pipeline.Surface.Tr.Whole.Records.BodyExprDigits

/-! F0019, #440. Recover the node tests and translator fuel from
the shared scanner. Keep the walk depth separate from that fuel. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St)

variable {st : St} {rs : BodyLimits.RequestRoots st} {c : Cx}

/-- The successful walk checked conversion depth before descending
to an uncoerced RHS. Its diagnostic context is the block's, before
the translator extended its locals for the preceding names. -/
def NatStep (c : Cx) (e : SExpr) (t : Check.Ty) : Prop :=
  natNested t = true → c.wantAtRec c.unit e.sp = none →
  ∀ src, c.tyAtRec c.unit e.sp = some src →
    ∃ base, BodyLimits.conversion base e.sp 64 src t = .ok ()

/-- Every annotated name passed both the declaration check and the
replay comparison. Neither result is inferred from the RHS recording. -/
def NameReads (c : Cx) (ss : List SStmt) : Prop :=
  ∀ {p te e s}, Stmt.let_ p (some te) e s ∈ ss →
    ∃ t, BodyLimits.AtDeclaration c te t ∧ BodyLimits.PlainReplay c te e t ∧ NatStep c e t

/-- The first binder is always visited. Later binders may follow an
empty enumeration and have no corresponding translator read. -/
def SeqHead (c : Cx) (b : Binder) : Prop :=
  ∃ id ps p dom sp u t, b = .mk (.mk (.path ⟨[id],ps⟩) p) dom sp ∧
    c.patTyRec c.unit p = some u ∧ c.lay u = .ok t

def LiteralDomain (c : Cx) (b : Binder) (es : List SExpr) : Prop :=
  ∃ pat p s t, b = .mk pat (.in_ (.mk (.seq es) p)) s ∧
    BodyLimits.typed c p = some (.seq t)

/-- Only the first binder is unconditional. A recorded nonempty literal
sequence supplies all its element visits and advances the scan. -/
def SeqPrefix (c : Cx) (visit : Nat → SExpr → Prop) : Nat → List Binder → Prop
  | _, [] => True
  | n, b :: bs => 0 < n ∧ SeqHead c b ∧
    ∀ x xs, LiteralDomain c b (x::xs) →
      (∀ e ∈ x::xs, visit (n-2) e) ∧ SeqPrefix c visit (n-1) bs

/-- Pair the scan with each check in the literal's actual schedule.
The scanner uses one fuel value for all indices, even for a later seed.
Agreement of the final type read with the checker write is separate. -/
theorem SeqPrefix.literal {visit n pat es p s bs d b t z u}
    (steps : SeqPrefix c visit n (.mk pat (.in_ (.mk (.seq es) p)) s :: bs))
    (run : (seqDomainCheck d (.in_ (.mk (.seq es) p))).run b = .ok (t,z))
    (read : BodyLimits.typed c p = some (.seq u)) :
    ∃ i, d = i+5 ∧ SeqPrefix c visit (n-1) bs ∧
      ∀ j, j < es.length → visit (n-2) es[j]! ∧
        ∃ a w y m, ListPosition i es b none j a w ∧
          (Check.exprAt i es[j]! w).run a = .ok (y,m) ∧ LayoutEq y.ty t := by
  obtain ⟨x,xs,i,_,_,rfl,rfl,_,_,schedule⟩ := seqLiteralDomainRun run
  obtain ⟨each,rest⟩ := steps.2.2 x xs ⟨pat,p,s,u,rfl,read⟩
  refine ⟨i,rfl,rest,fun j lt => ⟨each _ ?_,schedule.element j lt⟩⟩
  rw [getElem!_pos (x::xs) j lt]
  exact List.getElem_mem lt

/-- A value conditional scans the guard and else expression at their
expected types. The then block consumes one more unit for trBlockAt. -/
structure IfScan (d : Nat) (c : Cx) (n : Nat) (test : SExpr) (yes : Block) (other : SExpr) : Prop where
  room : 0 < n
  guard : BodyLimits.AtTypeScan d c n test
  branch : BodyLimits.Scanned d c (n-1) (.block false yes)
  tail : BodyLimits.AtTypeScan d c n other

def ExplicitReads (d : Nat) (c : Cx) (n : Nat) (fs : List Check.Field)
    (gs : List (Ident × Option Expr)) (base : Option Expr) : Prop :=
  (∀ x e, (x,some e) ∈ gs → ∃ f, fs.find? (·.name == x.text) = some f ∧
    NatStep c e f.ty ∧ BodyLimits.AtTypeScan d c (n-3) e) ∧
  (∀ e, base = some e → BodyLimits.AtTypeScan d c (n-1) e)

/-- Both record syntaxes require trFields fuel, even with no fields.
The effective type names either a struct or a variant declaration. -/
def RecordScan (c : Cx) (s : Span) (n : Nat)
    (gs : List (Ident × Option Expr)) (base : Option Expr) : Prop :=
  1 < n ∧ ∃ id name, c.tyAtRec c.unit s = some (.def_ id) ∧
    ((∃ fs, c.st.types[id]? = some ⟨name,.struct fs⟩ ∧
      (c.wantAtRec c.unit s = none → (∀ x, (x,none) ∉ gs) → ∃ d, ExplicitReads d c n fs gs base)) ∨
     ∃ cs, c.st.types[id]? = some ⟨name,.variant cs⟩)

/-- The constructor-specific tests in the selected expression scan.
The not guard observes only the final lookup, before any reasoning about
the operand's checker run. -/
def NodeChecks (c : Cx) (sp : Span) (n : Nat) : ExprKind → Prop
  | .if_ test yes tail => ∃ other, tail = some other ∧
      (c.wantAtRec c.unit sp = none → ∃ d, IfScan d c (n-1) test yes other)
  | .struct _ _ gs base => RecordScan c sp n gs base
  | .guardedMatch .. => False
  | .setOf _ bs _ => bs ≠ []
  | .mapOf key _ bs => bs ≠ [] ∧ BodyLimits.keyMatches key bs = true
  | .seqOf _ [] _ => 2 < n
  | .seqOf _ (b :: bs) _ => 1 < n ∧ SeqHead c b ∧ (c.wantAtRec c.unit sp = none →
      ∃ d, SeqPrefix c (fun j e => BodyLimits.Scanned d c j (.value e)) (n-1) (b::bs))
  | .block (.mk ss _ _) => NamedLets c ss → NameReads c ss
  | .match_ x arms => c.wantAtRec c.unit sp = none → ∀ k t, n = k+2 →
      c.checkTy x.sp = .ok t → ArmScan c t k arms
  | .binary .in_ _ (.mk (.set (x::xs)) _) => (x::xs).length + 1 < n-2
  | .bitVec raw => BodyLimits.validLiteral c sp (.bitVec raw) = true
  | .int i => BodyLimits.validLiteral c sp (.int i) = true
  | .unary .neg (.mk (.int i) p) => BodyLimits.validLiteral c sp (.unary .neg (.mk (.int i) p)) = true
  | .unary .not x => (BodyLimits.typed c x.sp).any Check.isBv = false
  | .tuple xs => xs.length + 1 < n
  | .map xs => xs.length + 1 < n
  | .seq xs => xs.length + 1 < n ∧
      (xs = [] → ∀ τ, c.tyAt sp = .ok τ → ∃ t, τ = .seq t)
  | .set xs => xs.length + 1 < n ∧
      (xs = [] → ∀ τ, c.tyAt sp = .ok τ → (∃ t, τ = .set t) ∨ ∃ k v, τ = .map k v)
  | _ => True

/-- The shared scan projection still needed for visited subexpressions.
The extra path step pays for trPath. Subtraction on child edges saturates
at zero, so no positive budget is built into the syntax of a path. -/
def PathBudget (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop :=
  ∀ {actual i b x w n}, VisitPath rs c actual i b x w n →
    BodyLimits.site c x.sp = .ok () ∧ 0 < n ∧
    (∀ p, PathForm p x.k → 1 < n) ∧
    NodeChecks c x.sp n x.k

inductive ScanLiteral : ExprKind → Prop where
  | pos {i} : ScanLiteral (.int i)
  | neg {i s} : ScanLiteral (.unary .neg (.mk (.int i) s))

/-- An expected-type visit can stop at a fixed-width integer. Only
that shortcut needs a separate lower bound on the value fuel. -/
inductive VisitScan (c : Cx) (n : Nat) (e : SExpr) : Prop where
  | value {d} (ok : BodyLimits.Scanned d c n (.value e))
  | expected {d} (ok : BodyLimits.AtTypeScan d c (n+1) e)
      (literal : ScanLiteral e.k → 0 < n)

/-- Two remaining scan correspondences. The first follows the selected
walk to an occurrence. The second identifies the arm queue after a
successful scrutinee scan, including any retry after a flat refusal. -/
structure ScanTrace (rs : BodyLimits.RequestRoots st) (c : Cx) : Prop where
  visits : ∀ {actual i b x w n}, VisitPath rs c actual i b x w n → VisitScan c n x
  branches : ∀ {actual i b x arms s w k t d},
    VisitPath rs c actual i b (.mk (.match_ x arms) s) w (k+2) →
    c.wantAtRec c.unit s = none →
    BodyLimits.Scanned (d+1) c (k+2) (.value (.mk (.match_ x arms) s)) →
    BodyLimits.Scanned d c (k+1) (.value x) → BodyLimits.typed c x.sp = some t →
    ArmScan c t k arms

namespace ScanTrace
open BodyLimits
variable {n d : Nat} {e : Expr}
variable {s : Span}

private def left (c : Cx) (s : Span) (n : Nat) :=
  n - (if (c.wantAtRec c.unit s).isSome then 1 else 0)

private theorem splitOK {α β : Type} {x : Except Problem α} {f : α → Except Problem β} {y}
    (h : (x >>= f) = .ok y) : ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x with
  | error _ => contradiction
  | ok _ => exact ⟨_,rfl,h⟩

/-- ICR #8 charges every recorded destination that goes through natMeet,
including an Option destination with no Nat below it. -/
theorem recordedConversion {src dst : Check.Ty}
    (ok : site c s = .ok ()) (source : c.tyAtRec c.unit s = some src)
    (want : c.wantAtRec c.unit s = some dst) (other : ¬ (dst == .nat) = true) :
    conversion c s 64 src dst = .ok () := by
  have diff : (dst != .nat) = true := by simp [bne,other]
  have clash := siteNoClash ok
  unfold site at ok
  obtain ⟨_,_,tail⟩ := splitOK ok
  obtain ⟨_,_,tail⟩ := splitOK tail
  simp only [typed,source,want,diff,clash,Bool.false_eq_true,↓reduceIte] at tail
  exact (splitOK tail).choose_spec.2

private theorem enough {what} (h : budget c s n what = .ok ()) : 0 < n := by
  cases n with
  | zero => contradiction
  | succ n => exact Nat.succ_pos _

theorem atTypeRoom (ok : AtTypeScan d c n e) : 0 < n := by
  change (budget c e.sp n "expected type" >>= _) = .ok () at ok
  exact enough (splitOK ok).choose_spec.1

private theorem literalOwner {t recd j decl}
    (ordinary : ∀ u, t ≠ Check.Ty.option u)
    (hit : c.literalCtor t recd = some (j,decl)) :
    ∃ id name cs, t = .def_ id ∧ c.st.types[id]? = some ⟨name,.variant cs⟩ := by
  have found : ∃ cs, c.ctorInfo t = .ok cs := by
    unfold Cx.literalCtor at hit
    split at hit <;> try contradiction
    cases ok : c.ctorInfo t with
    | ok => exact ⟨_,rfl⟩
    | error =>
      rename_i owner _ _
      rw [ok] at hit
      cases h : (owner == t) <;> rw [h] at hit <;> contradiction
  obtain ⟨cs,ok⟩ := found
  unfold Cx.ctorInfo at ok
  split at ok
  · split at ok
    · exact ⟨_,_,_,rfl,by assumption⟩
    · contradiction
  · exact False.elim (ordinary _ rfl)
  · contradiction

private theorem fieldsOwner {t p decl}
    (ordinary : ∀ u, t ≠ Check.Ty.option u)
    (checked : fields c t p = .ok decl) :
    ∃ id name, t = .def_ id ∧
      (c.st.types[id]? = some ⟨name,.struct decl⟩ ∨
       ∃ cs, c.st.types[id]? = some ⟨name,.variant cs⟩) := by
  unfold fields at checked
  split at checked
  case' h_1 =>
    split at checked
    · cases checked
      exact ⟨_,_,rfl,.inl (by assumption)⟩
  all_goals
    obtain ⟨_,_,ctor⟩ := splitOK checked
    split at ctor <;> try contradiction
    rename_i hit
    obtain ⟨id,name,cs,ty,kind⟩ := literalOwner ordinary hit
    exact ⟨id,name,ty,.inr ⟨cs,kind⟩⟩

private theorem explicitLoop {gs : List (Ident × Option Expr)} {out : PUnit.{1}}
    {step : Ident × Option Expr → PUnit → Except Problem (ForInStep PUnit)}
    {goal : Ident → Expr → Prop}
    (full : ∀ x, (x,none) ∉ gs) (loop : forIn gs PUnit.unit step = .ok out)
    (one : ∀ x e a, step (x,some e) PUnit.unit = .ok a → a = .yield PUnit.unit ∧ goal x e) :
    ∀ x e, (x,some e) ∈ gs → goal x e := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨id,_ | val⟩ := g
    · exact False.elim (full id List.mem_cons_self)
    rw [List.forIn_cons] at loop
    obtain ⟨a,run,rest⟩ := splitOK loop
    obtain ⟨rfl,hit⟩ := one id val a run
    intro x e mem
    rcases List.mem_cons.mp mem with eq | later
    · cases eq; exact hit
    · exact ih (fun y m => full y (List.mem_cons_of_mem _ m)) rest x e later

theorem recordRoom {p args gs base}
    (ok : Scanned (d+1) c n (.value (.mk (.struct p args gs base) s))) :
    RecordScan c s n gs base := by
  change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= _) = .ok () at ok
  obtain ⟨_,_,flow⟩ := splitOK ok
  obtain ⟨_,_,body⟩ := splitOK flow
  change (do
    let some t := typed c s | missing c s "record type"
    if let .option _ := t then stop c s .optionStruct (Check.pathText p)
    let decl ← fields c t p
    budget c s (left c s n - 1) "record fields"
    forIn gs PUnit.unit (_ : Ident × Option Expr → PUnit → Except Problem (ForInStep PUnit)) >>= _
    ) = .ok () at body
  split at body
  · rename_i t h
    dsimp only at body
    split at body
    · contradiction
    · rename_i other
      obtain ⟨decl,checked,rest⟩ := splitOK body
      obtain ⟨_,cost,rest⟩ := splitOK rest
      have pos := enough cost
      unfold left at pos
      obtain ⟨id,name,rfl,kind⟩ := fieldsOwner other checked
      refine ⟨by omega,id,name,h,kind.imp_left ?_⟩
      intro structDecl
      refine ⟨_,structDecl,?_⟩
      intro plain full
      refine ⟨d,?_⟩
      obtain ⟨_,loop,spread⟩ := splitOK rest
      constructor
      · refine explicitLoop full loop ?_
        intro x e a head
        dsimp only at head
        split at head <;> try contradiction
        rename_i f lookup
        obtain ⟨_,dest,ret⟩ := splitOK head
        cases ret
        refine ⟨rfl,f,lookup,?_⟩
        change (if natNested f.ty && (c.wantAtRec c.unit e.sp).isNone then _ else _ : Result) = .ok _ at dest
        constructor
        · intro nested absent src hit
          rw [ite_eq_left (by simp [nested,absent])] at dest
          split at dest
          · rename_i u found
            change c.tyAtRec c.unit e.sp = some u at found
            cases found.symm.trans hit
            obtain ⟨_,checked,_⟩ := splitOK dest
            exact ⟨c,checked⟩
          · rename_i miss
            exact False.elim (miss src hit)
        · rw [show n-3 = left c s n - 1 - 1 - 1 by simp [left,plain]; omega]
          split at dest
          · split at dest
            · exact (splitOK dest).choose_spec.2
            · exact dest
          · exact dest
      · rintro e rfl
        change AtTypeScan d c (left c s n - 1) e at spread
        simpa [left,plain] using spread
  · contradiction

theorem valueBranches {test yes tail}
    (ok : Scanned (d+1) c n (.value (.mk (.if_ test yes tail) s))) :
    ∃ other, tail = some other ∧
      (c.wantAtRec c.unit s = none → IfScan d c (n-1) test yes other) := by
  cases tail with
  | none =>
    change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= _) = .ok () at ok
    obtain ⟨_,_,flow⟩ := splitOK ok
    obtain ⟨_,_,bad⟩ := splitOK flow
    contradiction
  | some other =>
    change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= fun _ =>
      (_ : Result) >>= fun _ => (_ : Result) >>= _) = .ok () at ok
    obtain ⟨_,_,flow⟩ := splitOK ok
    obtain ⟨_,_,tail⟩ := splitOK flow
    obtain ⟨_,guard,tail⟩ := splitOK tail
    obtain ⟨_,branch,rest⟩ := splitOK tail
    have guardScan : AtTypeScan d c (left c s n - 1) test := guard
    have yesScan : Scanned d c (left c s n - 1 - 1) (.block false yes) := branch
    have noScan : AtTypeScan d c (left c s n - 1) other := rest
    refine ⟨other,rfl,fun plain => ?_⟩
    simp only [left,plain,Option.isSome_none,Bool.false_eq_true,ite_false,Nat.sub_zero]
      at guardScan yesScan noScan
    refine ⟨?_,guardScan,yesScan,noScan⟩
    change (budget c test.sp (n-1) "expected type" >>= _) = .ok () at guardScan
    obtain ⟨_,cost,_⟩ := splitOK guardScan
    exact enough cost

private theorem room (h : Scanned d c n (.value e)) : site c e.sp = .ok () ∧ 0 < n := by
  cases d with
  | zero => contradiction
  | succ d =>
    change (site c e.sp >>= fun _ => budget c e.sp (left c e.sp n) "expression" >>= _) = .ok () at h
    obtain ⟨_,ok,tail⟩ := splitOK h
    obtain ⟨_,cost,_⟩ := splitOK tail
    exact ⟨ok,Nat.lt_of_lt_of_le (enough cost) (Nat.sub_le ..)⟩

private theorem path (p : _root_.Surface.Path) (h : Scanned (d+1) c n (.value (.mk (.path p) s))) :
    1 < n := by
  change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= fun _ =>
    budget c p.span (left c s n - 1) "path" >>= _) = .ok () at h
  obtain ⟨_,_,flow⟩ := splitOK h
  obtain ⟨_,_,tail⟩ := splitOK flow
  obtain ⟨_,cost,_⟩ := splitOK tail
  have := enough cost
  unfold left at this
  omega


private theorem member (p : _root_.Surface.Path) {args m} (h : Scanned (d+1) c n (.value (.mk (.genericPath p args (some m)) s))) :
    1 < n := by
  change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= fun _ =>
    budget c p.span (left c s n - 1) "path" >>= _) = .ok () at h
  obtain ⟨_,_,flow⟩ := splitOK h
  obtain ⟨_,_,tail⟩ := splitOK flow
  obtain ⟨_,cost,_⟩ := splitOK tail
  have := enough cost
  unfold left at this
  omega


private theorem mapRoom {xs} (h : Scanned (d+1) c n (.value (.mk (.map xs) s))) :
    xs.length + 1 < n := by
  change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= fun _ =>
    (_ : Except Problem PUnit) >>= fun _ => budget c s (left c s n - 1 - xs.length) "map entries") = .ok () at h
  obtain ⟨_,_,flow⟩ := splitOK h
  obtain ⟨_,_,tail⟩ := splitOK flow
  obtain ⟨_,_,cost⟩ := splitOK tail
  have := enough cost
  unfold left at this
  omega


private def literal (c : Cx) (s : Span) (seq : Bool) : Result := do
  let some t := typed c s | missing c s "empty literal"
  match seq, Front.lay c.st Front.layDepth t with
  | true, some (.seq _) | false, some (.set _) | false, some (.map ..) => pure ()
  | _, _ => stop c s .emptyLiteralType (if seq then "[]" else "{}")

private theorem listCost {xs : List Expr} {tuple seq : Bool} {loop : Except Problem PUnit}
    (h : (let done := loop >>= fun _ => budget c s (left c s n - 1 - xs.length) "literal list"
          if xs.isEmpty && !tuple then literal c s seq >>= fun _ => done else done) = .ok ()) :
    xs.length + 1 < n ∧ (xs = [] → tuple = false → literal c s seq = .ok ()) := by
  have cost (ok : (loop >>= fun _ => budget c s (left c s n - 1 - xs.length) "literal list") = .ok ()) :
      xs.length + 1 < n := by
    obtain ⟨_,_,last⟩ := splitOK ok
    have := enough last
    unfold left at this
    omega
  dsimp only at h
  split at h
  · obtain ⟨_,empty,rest⟩ := splitOK h
    exact ⟨cost rest,fun _ _ => empty⟩
  · rename_i ne
    exact ⟨cost h,fun eq t => False.elim (ne (by simp [eq,t]))⟩

private theorem emptyOK {seq : Bool} {τ : TypedTLA.Ty}
    (empty : literal c s seq = .ok ()) (read : c.tyAt s = .ok τ) :
    if seq then ∃ t, τ = .seq t else (∃ t, τ = .set t) ∨ ∃ k v, τ = .map k v := by
  unfold literal typed at empty
  unfold Cx.tyAt Cx.checkTy at read
  cases h : c.tyAtRec c.unit s with
  | none => rw [h] at read; contradiction
  | some t =>
    rw [h] at empty read
    change c.lay t = .ok τ at read
    unfold Cx.lay at read
    split at read <;> try contradiction
    rename_i _ eq
    cases read
    simp only [eq] at empty
    cases seq <;> cases τ <;> first | contradiction | simp

private theorem listRoom {xs : List Expr} {tuple seq : Bool} {loop : Unit → Unit → Except Problem PUnit}
    (h : (site c s >>= fun a => budget c s (left c s n) "expression" >>= fun b =>
          let done := loop a b >>= fun _ => budget c s (left c s n - 1 - xs.length) "literal list"
          if xs.isEmpty && !tuple then literal c s seq >>= fun _ => done else done) = .ok ()) :
    xs.length + 1 < n ∧ (xs = [] → tuple = false → literal c s seq = .ok ()) := by
  obtain ⟨_,_,flow⟩ := splitOK h
  obtain ⟨_,_,tail⟩ := splitOK flow
  exact listCost tail

private theorem seqRoom {xs} (h : Scanned (d+1) c n (.value (.mk (.seq xs) s))) :
    xs.length + 1 < n ∧ (xs = [] → ∀ τ, c.tyAt s = .ok τ → ∃ t, τ = .seq t) := by
  have := listRoom (c := c) (s := s) (n := n) (xs := xs) (tuple := false) (seq := true) (loop := fun _ _ => _) h
  exact ⟨this.1,fun eq _ read => emptyOK (this.2 eq rfl) read⟩

private theorem setRoom {xs} (h : Scanned (d+1) c n (.value (.mk (.set xs) s))) :
    xs.length + 1 < n ∧ (xs = [] → ∀ τ, c.tyAt s = .ok τ → (∃ t, τ = .set t) ∨ ∃ k v, τ = .map k v) := by
  have := listRoom (c := c) (s := s) (n := n) (xs := xs) (tuple := false) (seq := false) (loop := fun _ _ => _) h
  exact ⟨this.1,fun eq _ read => emptyOK (this.2 eq rfl) read⟩

/-- Both scans pay for the terminator. A nonempty bit-vector set
goes straight to trListAt with the same budget as the ordinary set. -/
private theorem memberRoom {l : Expr} {x : Expr} {xs : List Expr} {sp : Span}
    (h : Scanned (d+1) c n (.value (.mk (.binary .in_ l (.mk (.set (x::xs)) sp)) s))) :
    (x::xs).length + 1 < n-2 := by
  change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= _) = .ok () at h
  obtain ⟨_,_,flow⟩ := splitOK h
  obtain ⟨_,_,tail⟩ := splitOK flow
  obtain ⟨_,_,right⟩ := splitOK tail
  let k := left c s n - 1 - 1
  have limit : k ≤ n-2 := by unfold k left; omega
  change (if (_ : Bool) then (_ : Result) else (_ : Result)) = .ok () at right
  split at right
  · change (budget c sp k "expected type" >>= fun _ => site c sp >>= fun _ =>
      (_ : Except Problem PUnit) >>= fun _ =>
        budget c sp (k-1-(x::xs).length) "literal list") = .ok () at right
    obtain ⟨_,_,ok⟩ := splitOK right
    obtain ⟨_,_,ok⟩ := splitOK ok
    obtain ⟨_,_,last⟩ := splitOK ok
    have := enough last
    omega
  · change Scanned d c k (.value (.mk (.set (x::xs)) sp)) at right
    cases d with
    | zero => contradiction
    | succ d => exact Nat.lt_of_lt_of_le (setRoom right).1 limit

private theorem tupleRoom {xs} (h : Scanned (d+1) c n (.value (.mk (.tuple xs) s))) :
    xs.length + 1 < n := by
  exact (listRoom (c := c) (s := s) (n := n) (xs := xs) (tuple := true) (seq := false) (loop := fun _ _ => _) h).1

private theorem digits {kind} (h : literalCheck c s kind = .ok ()) :
    validLiteral c s kind = true := by
  unfold literalCheck at h
  cases ok : validLiteral c s kind
  · rw [ok] at h
    contradiction
  · rfl

private theorem literalFlow {kind}
    (h : (site c s >>= fun _ => budget c s (left c s n) "expression" >>= fun _ =>
      literalCheck c s kind) = .ok ()) : validLiteral c s kind = true := by
  obtain ⟨_,_,flow⟩ := splitOK h
  obtain ⟨_,_,tail⟩ := splitOK flow
  exact digits tail

private theorem immediate {e : SExpr} (h : immediateCheck c e = .ok ()) :
    site c e.sp = .ok () ∧ validLiteral c e.sp e.k = true := by
  unfold immediateCheck at h
  obtain ⟨_,check,tail⟩ := splitOK h
  exact ⟨check,digits tail⟩

private theorem negation {x} (h : Scanned (d+1) c n (.value (.mk (.unary .not x) s))) :
    (typed c x.sp).any Check.isBv = false := by
  change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= fun _ =>
    if (typed c x.sp).any Check.isBv then stop c s .bitNot "bit-vector not" else (_ : Result)) = .ok () at h
  obtain ⟨_,_,flow⟩ := splitOK h
  obtain ⟨_,_,tail⟩ := splitOK flow
  split at tail <;> first | contradiction | exact Bool.eq_false_iff.mpr ‹_›

private theorem typedVisit {n} (h : AtTypeScan d c (n+1) e) :
    Scanned d c n (.value e) ∨
      site c e.sp = .ok () ∧ ScanLiteral e.k ∧ validLiteral c e.sp e.k = true := by
  change (budget c e.sp (n+1) "expected type" >>= fun _ =>
    match typed c e.sp, e.k with
    | some (.bv ..), .int _ | some (.bv ..), .unary .neg (.mk (.int _) _) => immediateCheck c e
    | _, _ => (_ : Result)) = .ok () at h
  obtain ⟨_,_,tail⟩ := splitOK h
  split at tail
  · exact .inr ⟨(immediate tail).1,by rw [‹e.k = _›]; exact .pos,(immediate tail).2⟩
  · exact .inr ⟨(immediate tail).1,by rw [‹e.k = _›]; exact .neg,(immediate tail).2⟩
  · exact .inl tail

/-- An expected-type visit may stop before spending any value fuel.
In either branch the scanner checked the same signed magnitude. -/
theorem literalAt {τ} (lit : BVLiteral τ e) (ok : AtTypeScan d c n e) :
    validLiteral c e.sp e.k = true := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (atTypeRoom ok))
  rcases typedVisit ok with value | ⟨_,_,digits⟩
  · cases d with
    | zero => contradiction
    | succ d =>
      cases lit with
      | @pos _ _ i sp =>
        exact literalFlow (c := c) (s := sp) (n := n) (kind := .int i) value
      | @neg _ _ i sp p =>
        exact literalFlow (c := c) (s := sp) (n := n)
          (kind := .unary .neg (.mk (.int i) p)) value
  · exact digits

private theorem scrutinee {x arms k} (plain : c.wantAtRec c.unit s = none)
    (h : Scanned (d+1) c (k+2) (.value (.mk (.match_ x arms) s))) :
    Scanned d c (k+1) (.value x) := by
  change (site c s >>= fun _ => budget c s (left c s (k+2)) "expression" >>= fun _ =>
    (_ : Result) >>= _) = .ok () at h
  obtain ⟨_,_,flow⟩ := splitOK h
  obtain ⟨_,_,tail⟩ := splitOK flow
  obtain ⟨_,run,_⟩ := splitOK tail
  change Scanned d c (left c s (k+2) - 1) (.value x) at run
  simp only [left,plain,Option.isSome_none,Bool.false_eq_true,ite_false,Nat.sub_zero] at run
  exact run

private theorem nameLoop {ss j}
    {f : Stmt → Nat → Except Problem (ForInStep Nat)}
    (names : NamedLets c ss) (loop : forIn ss n f = .ok j)
    (step : ∀ {x : Ident} {q p ann e s i a},
      f (.let_ (.mk (.path ⟨[x],q⟩) p) ann e s) i = .ok a →
      a = .yield (i-1) ∧ ∀ te, ann = some te →
        ∃ t, AtDeclaration c te t ∧ PlainReplay c te e t ∧ NatStep c e t) :
    NameReads c ss := by
  induction names generalizing n with
  | nil => intro _ _ _ _ mem; contradiction
  | @cons c x q p ann e s ss _ _ _ ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨_,head,rest⟩ := splitOK loop
    obtain ⟨rfl,read⟩ := step head
    intro pat te v sp mem
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq; exact read te rfl
    · exact ih rest (fun hit => step hit) mem

/-- A then block and a standalone value block replay the same names.
Keep the actual walk depth and fuel at entry to the block. -/
theorem valueBlockReads {ss tail p} (block : Scanned d c n (.block false (.mk ss tail p)))
    (names : NamedLets c ss) : NameReads c ss := by
  cases d with
  | zero => contradiction
  | succ d =>
    change (budget c p n "block" >>= fun _ =>
      (forIn ss n (_ : Stmt → Nat → Except Problem (ForInStep Nat))) >>= _) = .ok () at block
    obtain ⟨_,_,rest⟩ := splitOK block
    obtain ⟨_,loop,_⟩ := splitOK rest
    apply nameLoop names loop
    intro x q pat ann e sp i a head
    change ((_ : Except Problem (Option Check.Ty)) >>= _) = .ok a at head
    obtain ⟨w,read,next⟩ := splitOK head
    constructor
    · cases w <;> simp only [simple,Option.isNone_some,Bool.false_eq_true,↓reduceIte] at next
      all_goals try split at next
      all_goals
        obtain ⟨_,_,finish⟩ := splitOK next
        cases finish
        rfl
    · rintro te rfl
      conv at read => lhs; whnf
      split at read <;> try contradiction
      split at read <;> try contradiction
      rename_i source found _ ty z checked
      simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte] at read
      split at read
      · rename_i same
        refine ⟨ty,⟨source,z,found,checked⟩,eq_of_beq same,?_⟩
        cases read
        intro nested plain src hit
        have nat := (Bool.and_eq_true_iff.mp nested).2
        simp only [nat,↓reduceIte] at next
        obtain ⟨_,dest,_⟩ := splitOK next
        change (if natNested ty && (c.wantAtRec c.unit e.sp).isNone then _ else _ : Result) = .ok _ at dest
        rw [ite_eq_left (by simp [nested,plain])] at dest
        split at dest
        · rename_i u found
          change c.tyAtRec c.unit e.sp = some u at found
          cases found.symm.trans hit
          obtain ⟨_,checked,_⟩ := splitOK dest
          exact ⟨c,checked⟩
        · rename_i miss
          exact False.elim (miss src hit)
      · obtain ⟨_,bad,_⟩ := splitOK read
        contradiction

/-- The nested block has its own walk depth. Peel its loop at that
depth instead of applying the root-only BlockScan (walk 1000). -/
theorem blockReads {ss tail p}
    (ok : Scanned (d+1) c n (.value (.mk (.block (.mk ss tail p)) s)))
    (names : NamedLets c ss) : NameReads c ss := by
  change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= _) = .ok () at ok
  obtain ⟨_,_,flow⟩ := splitOK ok
  obtain ⟨_,_,block⟩ := splitOK flow
  change Scanned d c (left c s n - 1) (.block false (.mk ss tail p)) at block
  exact valueBlockReads block names

theorem setBinders {x bs filter}
    (h : Scanned (d+1) c n (.value (.mk (.setOf x bs filter) s))) : bs ≠ [] := by
  rintro rfl
  change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= _) = .ok () at h
  obtain ⟨_,_,flow⟩ := splitOK h
  obtain ⟨_,_,tail⟩ := splitOK flow
  simp only [_root_.Surface.Expr.k,List.isEmpty_nil,Bool.not_false,Bool.true_and,↓reduceIte] at tail
  obtain ⟨_,bad,_⟩ := splitOK tail
  contradiction

theorem keyBinders (key : SExpr) : keyMatches key [] = false := by
  obtain ⟨kind,s⟩ := key
  cases kind <;> try rfl
  case path p =>
    obtain ⟨xs,_⟩ := p
    cases xs with
    | nil => rfl
    | cons _ xs => cases xs <;> rfl

theorem mapBinders {key x bs}
    (h : Scanned (d+1) c n (.value (.mk (.mapOf key x bs) s))) :
    bs ≠ [] ∧ keyMatches key bs = true := by
  change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= _) = .ok () at h
  obtain ⟨_,_,flow⟩ := splitOK h
  obtain ⟨_,_,tail⟩ := splitOK flow
  cases eq : keyMatches key bs
  · simp only [_root_.Surface.Expr.k,eq] at tail
    obtain ⟨_,bad,_⟩ := splitOK tail
    contradiction
  · refine ⟨?_,rfl⟩
    rintro rfl
    rw [keyBinders] at eq
    contradiction

private theorem seqPattern (pat : Pattern)
    (h : ¬(Mode.sequence == Mode.sequence && (simple pat).isNone) = true) :
    ∃ id ps p, pat = .mk (.path ⟨[id],ps⟩) p := by
  obtain ⟨k,p⟩ := pat
  cases k <;> try exact False.elim (h rfl)
  rename_i q
  obtain ⟨xs,s⟩ := q
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons id xs =>
    cases xs with
    | nil => exact ⟨id,s,p,rfl⟩
    | cons => exact False.elim (h rfl)

private theorem seqBinderLayout {p u a} (ok : layout c p u = .ok a) :
    ∃ t, c.lay u = .ok t := by
  unfold layout at ok
  cases h : Front.lay c.st Front.layDepth u with
  | none =>
    rw [h] at ok
    obtain ⟨_,_,bad⟩ := splitOK ok
    contradiction
  | some t => exact ⟨t,by rw [Cx.lay,h]; rfl⟩

private abbrev Flag := Option Bool × Unit

private theorem readPrefix {visit : Nat → SExpr → Prop} {i : Nat} {out : Flag} {bs : List Binder}
    {f : Binder × Nat → Flag → Except Problem (ForInStep Flag)}
    (loop : forIn (bs.zipIdx i) (none,()) f = .ok out)
    (pass : ∀ b j r, f (b,j) (none,()) = .ok r →
       0 < n-j ∧ SeqHead c b ∧ ∀ x xs, LiteralDomain c b (x::xs) →
         (∀ e ∈ x::xs, visit (n-j-2) e) ∧ r = .yield (none,())) :
    SeqPrefix c visit (n-i) bs := by
  induction bs generalizing i with
  | nil => trivial
  | cons b bs ih =>
    rw [List.zipIdx_cons,List.forIn_cons] at loop
    obtain ⟨_,head,rest⟩ := splitOK loop
    obtain ⟨pos,shape,next⟩ := pass b i _ head
    refine ⟨pos,shape,?_⟩
    intro x xs literal
    obtain ⟨reads,yield⟩ := next x xs literal
    rw [yield] at rest
    refine ⟨reads,?_⟩
    rw [Nat.sub_sub]
    exact ih rest

private theorem visitElements {xs : List SExpr} {u : PUnit} {f : SExpr → Result}
    (loop : forIn xs PUnit.unit (fun x _ => do f x; pure (.yield PUnit.unit)) = .ok u) :
    ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => intro x mem; contradiction
  | cons x xs ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨_,step,rest⟩ := splitOK loop
    obtain ⟨_,read,done⟩ := splitOK step
    cases done
    intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact read
    · exact ih rest e mem

theorem seqHeads {visit : ValueVisit} {sc : ScanCx} {bs out}
    (h : domains visit sc n .sequence bs = .ok out) :
    SeqPrefix sc.toCx (fun j e => visit sc j e = .ok ()) n bs := by
  rw [domains] at h
  obtain ⟨out,loop,done⟩ := splitOK h
  apply readPrefix (n := n) loop
  intro b j r head
  obtain ⟨pat,dom,s⟩ := b
  obtain ⟨_,cost,rest⟩ := splitOK head
  refine ⟨enough cost,?_⟩
  by_cases simplePat : (Mode.sequence == Mode.sequence && (simple pat).isNone) = true
  · rw [ite_eq_left simplePat] at rest
    obtain ⟨_,bad,_⟩ := splitOK rest
    contradiction
  rw [ite_eq_right simplePat] at rest
  obtain ⟨_,_,typedStep⟩ := splitOK rest
  split at typedStep
  · rename_i u hit
    obtain ⟨_,lay,last⟩ := splitOK typedStep
    obtain ⟨t,read⟩ := seqBinderLayout lay
    obtain ⟨id,ps,p,rfl⟩ := seqPattern pat simplePat
    refine ⟨⟨id,ps,p,dom,s,u,t,rfl,hit,read⟩,?_⟩
    rintro x xs ⟨pat,sp,_,y,eq,ty⟩
    cases eq
    simp only [simple,Option.isNone_some,Bool.false_eq_true,↓reduceIte,
      _root_.Surface.Expr.sp,ty,_root_.Surface.Expr.k,List.isEmpty_cons] at last
    rw [ite_eq_right (by decide),ite_eq_left (by decide)] at last
    obtain ⟨_,elements,finish⟩ := splitOK last
    cases finish
    exact ⟨visitElements elements,rfl⟩
  · contradiction

/-- Retain the scan depth for each literal element. The binder loop uses
one unit per binder and the element visit starts two units below it. -/
theorem firstSequence {x b bs f}
    (h : Scanned (d+1) c n (.value (.mk (.seqOf x (b :: bs) f) s))) :
    1 < n ∧ SeqHead c b ∧ (c.wantAtRec c.unit s = none →
      SeqPrefix c (fun j e => Scanned d c j (.value e)) (n-1) (b::bs)) := by
  obtain ⟨pat,dom,sp⟩ := b
  change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= _) = .ok () at h
  obtain ⟨_,_,flow⟩ := splitOK h
  obtain ⟨_,_,tail⟩ := splitOK flow
  simp only [_root_.Surface.Expr.k,List.isEmpty_cons,Bool.not_true,Bool.false_and,
    Bool.false_eq_true,↓reduceIte] at tail
  obtain ⟨_,reached,_⟩ := splitOK tail
  have checked : SeqPrefix c (fun j e => Scanned d c j (.value e))
      (left c s n - 1) (.mk pat dom sp :: bs) := seqHeads reached
  have pos := checked.1
  have first := checked.2.1
  refine ⟨by unfold left at pos; omega,first,?_⟩
  intro plain
  unfold left at checked
  simpa only [plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero] using checked

/-- The expected-type shortcut cannot consume a parent with children. -/
theorem composite {actual i b w kind} (trace : ScanTrace rs c)
    (path : VisitPath rs c actual i b (.mk kind s) w n) (other : ¬ ScanLiteral kind) :
    ∃ j, Scanned (j+1) c n (.value (.mk kind s)) := by
  have seen : ∃ j, Scanned j c n (.value (.mk kind s)) := by
    cases trace.visits path with
    | value ok => exact ⟨_,ok⟩
    | expected ok _ =>
      rcases typedVisit ok with value | ⟨_,lit,_⟩
      · exact ⟨_,value⟩
      · exact (other lit).elim
  obtain ⟨_|j,ok⟩ := seen
  · contradiction
  exact ⟨_,ok⟩

theorem indexScan {x key} (h : Scanned (d+1) c n (.value (.mk (.index x key) s))) :
    ∃ fuel, AtTypeScan d c fuel key := by
  change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= _) = .ok () at h
  obtain ⟨_,_,flow⟩ := splitOK h
  obtain ⟨_,_,pair⟩ := splitOK flow
  obtain ⟨_,_,arg⟩ := splitOK pair
  exact ⟨left c s n - 1,arg⟩

theorem seqLeafScan {x filter}
    (h : Scanned (d+1) c n (.value (.mk (.seqOf x [] filter) s))) :
    ∃ fuel, fuel ≤ n-2 ∧ AtTypeScan d c fuel x := by
  change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= _) = .ok () at h
  obtain ⟨_,_,flow⟩ := splitOK h
  obtain ⟨_,_,tail⟩ := splitOK flow
  simp only [_root_.Surface.Expr.k,List.isEmpty_nil,Bool.not_true,Bool.false_and,
    Bool.false_eq_true,↓reduceIte] at tail
  obtain ⟨_,reached,body⟩ := splitOK tail
  cases reached
  change ((budget c x.sp (left c s n - 1 - 1) "expected type" >>= _) >>= _) = Except.ok () at body
  obtain ⟨_,check,_⟩ := splitOK body
  exact ⟨left c s n - 1 - 1,by unfold left; omega,check⟩

private theorem nodes {actual i b kind w} (trace : ScanTrace rs c)
    (reach : VisitPath rs c actual i b (.mk kind s) w n)
    (ok : Scanned (d+1) c n (.value (.mk kind s))) : NodeChecks c s n kind := by
  cases kind <;> try exact True.intro
  case binary op l r =>
    cases op <;> try exact True.intro
    obtain ⟨k,t⟩ := r
    cases k <;> try exact True.intro
    rename_i xs
    cases xs
    · exact True.intro
    · exact memberRoom ok
  case if_ =>
    obtain ⟨other,found,visits⟩ := valueBranches ok
    exact ⟨other,found,fun plain => ⟨d,visits plain⟩⟩
  case struct => exact recordRoom ok
  case guardedMatch => exact ok.notGuarded.elim
  case setOf => exact setBinders ok
  case mapOf => exact mapBinders ok
  case seqOf _ bs _ =>
    cases bs
    · obtain ⟨_,le,check⟩ := seqLeafScan ok
      have := atTypeRoom check
      change 2 < n
      omega
    · obtain ⟨room,first,steps⟩ := firstSequence ok
      exact ⟨room,first,fun plain => ⟨d,steps plain⟩⟩
  case block b => cases b; exact blockReads ok
  case bitVec raw => exact literalFlow (kind := .bitVec raw) (c := c) (s := s) (n := n) ok
  case int j => exact literalFlow (kind := .int j) (c := c) (s := s) (n := n) ok
  case seq => exact seqRoom ok
  case set => exact setRoom ok
  case tuple => exact tupleRoom ok
  case map => exact mapRoom ok
  case unary op x =>
    cases op with
    | not => exact negation ok
    | neg =>
      obtain ⟨k,p⟩ := x
      cases k <;> try exact True.intro
      rename_i j
      exact literalFlow (kind := .unary .neg (.mk (.int j) p)) (c := c) (s := s) (n := n) ok
  case match_ x arms =>
    intro plain k t fuel read
    subst n
    apply trace.branches reach plain ok (scrutinee plain ok)
    unfold Cx.checkTy at read
    split at read <;> try contradiction
    cases read
    assumption

/-- Both the local induction and family composition use these checks.
In particular the scanner charges the path lookup and the list terminator
in addition to the expression itself. -/
theorem budgetAt (trace : ScanTrace rs c) : PathBudget rs c := by
  intro actual i b e w n reach
  have direct : (∃ d, Scanned d c n (.value e)) ∨
      (site c e.sp = .ok () ∧ 0 < n ∧ ScanLiteral e.k ∧ validLiteral c e.sp e.k = true) := by
    cases trace.visits reach with
    | value h => exact .inl ⟨_,h⟩
    | expected h pos =>
      rcases typedVisit h with value | ⟨check,form,valid⟩
      · exact .inl ⟨_,value⟩
      exact .inr ⟨check,pos form,form,valid⟩
  rcases direct with ⟨d,h⟩ | ⟨check,pos,lit,valid⟩
  · obtain ⟨check,pos⟩ := room h
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨kind,s⟩ := e
      refine ⟨check,pos,?_,trace.nodes reach h⟩
      intro p form
      change PathForm p kind at form
      cases form
      · exact path p h
      · exact member p h
  · obtain ⟨kind,s⟩ := e
    change ScanLiteral kind at lit
    cases lit <;> exact ⟨check,pos,(fun _ form => nomatch form),valid⟩

/-- The scanner checks the table selected by the final name lookup.
The path span may be smaller than the enclosing expression span. -/
def CleanName (c : Cx) (sp : Span) : Prop :=
  let owner := if c.st.monoRes.contains (c.key,c.unit,sp.lo,sp.hi) then some c.key else none
  c.st.resClash.contains (owner,c.unit,sp.lo,sp.hi) = false

theorem pathValue {actual i b w kind p} (trace : ScanTrace rs c)
    (form : PathForm p kind) (reach : VisitPath rs c actual i b (.mk kind s) w n) :
    ∃ j, Scanned j c n (.value (.mk kind s)) := by
  cases trace.visits reach with
  | value ok => exact ⟨_,ok⟩
  | expected ok _ =>
    rcases typedVisit ok with value | ⟨_,lit,_⟩
    · exact ⟨_,value⟩
    change ScanLiteral kind at lit
    cases form <;> cases lit

theorem pathClean {actual i b w kind p} (trace : ScanTrace rs c)
    (form : PathForm p kind) (reach : VisitPath rs c actual i b (.mk kind s) w n) :
    CleanName c p.span := by
  obtain ⟨_|j,h⟩ := trace.pathValue form reach
  · contradiction
  cases form <;>
    change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= fun _ =>
      budget c p.span (left c s n - 1) "path" >>= fun _ => resolution c p.span >>= _) = .ok () at h
  all_goals
    obtain ⟨_,_,h⟩ := splitOK h
    obtain ⟨_,_,h⟩ := splitOK h
    obtain ⟨_,_,h⟩ := splitOK h
    obtain ⟨_,read,_⟩ := splitOK h
    unfold CleanName
    apply Bool.eq_false_iff.mpr
    intro clash
    simp only [resolution,clash,↓reduceIte] at read
    contradiction

theorem fieldValue {actual i b w x f} (trace : ScanTrace rs c)
    (reach : VisitPath rs c actual i b (.mk (.field x f) s) w n) :
    ∃ j, Scanned j c n (.value (.mk (.field x f) s)) := by
  cases trace.visits reach with
  | value ok => exact ⟨_,ok⟩
  | expected ok _ =>
    rcases typedVisit ok with value | ⟨_,lit,_⟩
    · exact ⟨_,value⟩
    change ScanLiteral (.field x f) at lit
    cases lit

/-- Field dispatch tests the identifier span even if the field turns
out to be stored. The expected-type literal shortcut cannot apply. -/
theorem fieldClean {actual i b w x f} (trace : ScanTrace rs c)
    (reach : VisitPath rs c actual i b (.mk (.field x f) s) w n) :
    CleanName c f.span := by
  obtain ⟨_|j,h⟩ := trace.fieldValue reach
  · contradiction
  change (site c s >>= fun _ => budget c s (left c s n) "expression" >>= fun _ =>
    (resolution c f.span >>= _) >>= _) = .ok () at h
  obtain ⟨_,_,h⟩ := splitOK h
  obtain ⟨_,_,h⟩ := splitOK h
  obtain ⟨_,dispatch,_⟩ := splitOK h
  obtain ⟨_,read,_⟩ := splitOK dispatch
  unfold CleanName
  apply Bool.eq_false_iff.mpr
  intro clash
  simp only [resolution,clash,↓reduceIte] at read
  contradiction

end ScanTrace
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
