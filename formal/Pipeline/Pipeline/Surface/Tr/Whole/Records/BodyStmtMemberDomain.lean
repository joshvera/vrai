import Pipeline.Surface.Tr.Whole.Records.BodyStmtTypedTerms
import Pipeline.Surface.Tr.Whole.Records.BodyQuantProbe
import Pipeline.Surface.Tr.Whole.Records.BodyMembership

/-! F0019, #440. Membership can enter a fixed-width set directly.
The statement scan drops locals and the conversion marker. Translation
uses both, including at each child of a nonempty set. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary.Member
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx splitRun)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands MemberVisit
open BodyQuant (ProbeRun ProbeOrder RangeVisit)
open Front (lay layDepth)

variable {st b z u start m : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {depth d n i : Nat}
  {v y p : V} {σ τ : Ty} {w hint : Option Check.Ty} {t : Check.Ty} {s : Span}
  {x l r lo hi : SExpr} {mark : Option (Nat × Nat × Nat)}

private theorem afterTest {test}
    (run : (Check.needsContext r).run b = .ok (test,z)) : BodyExpr.Preserves b z := by
  have lex := (BodyExpr.Lexical.Safe.needsContext _).run run
  have eff := (BodyHistory.Pass.Safe.needsContext _).run (b := true) run
  exact ⟨lex.1,eff.cur,lex.2,eff.record,eff.staticOnly⟩

theorem domainFrame (order : ProbeOrder d b l r z p m t start hint y u)
    (frame : BodyExpr.Frame c.st b Γ c) : BodyExpr.Frame c.st start Γ c := by
  cases order with
  | known _ test _ _ _ => exact frame.transport (afterTest test)
  | infer _ test left _ =>
    exact (frame.transport (afterTest test)).transport (BodyExpr.exprPreserves left)
  | literal _ left width _ =>
    have mid := frame.transport (BodyExpr.innerPreserves left)
    rcases BodyQuant.literalProbe width with ⟨_,_,rfl⟩ | ⟨_,_,_,run⟩
    · exact mid
    · have lex := (BodyExpr.Lexical.Safe.expectedV _ _ _).run run
      have eff := (BodyHistory.Pass.Safe.expectedV _ _ _).run (b := true) run
      exact mid.transport ⟨lex.1,eff.cur,lex.2,eff.record,eff.staticOnly⟩

def BitScan (depth : Nat) (q : ScanCx) (n : Nat) (r : SExpr) : Prop :=
  match r.k with
  | .set (x::xs) => (Right.literal r.sp x xs).run depth q n = .ok ()
  | _ => expected depth q n r = .ok ()

theorem bitSite (scan : BitScan depth q n r) : BodyLimits.site q r.sp = .ok () := by
  unfold BitScan at scan
  split at scan
  · rw [Right.run] at scan
    exact (splitRun (splitRun scan).choose_spec.2).choose_spec.1
  · exact expectedSite scan

def BitChild (depth : Nat) (c : Cx) (Γ : TyEnv) (n d : Nat) (start : St) (r : SExpr)
    (hint : Option Check.Ty) : Prop :=
  match r.k with
  | .set (x::xs) => ListChildren depth { c with met := none } Γ c.met (d-4)
      start (x::xs) (BodyExpr.setWant hint) (n-1)
  | _ => EntryChild c Γ n d start r hint depth

/-- The fixed-width set shortcut visits each element at its own
position. A caller supplies the element translations for that exact
checker schedule, including any contextual seed. -/
theorem bitLiteral {sign width x xs pos}
    (run : (Check.exprAt d (.mk (.set (x::xs)) pos) hint).run start = .ok (y,u))
    (layout : lay c.st layDepth y.ty = some (.set (.bv sign width)))
    (scan : (Right.literal pos x xs).run depth q n = .ok ())
    (items : ∀ {i ty raw mid}, d = i+4 →
      (Check.exprBodyAt (i+2) (.mk (.set (x::xs)) pos) hint).run start = .ok (raw,mid) →
      BodyExpr.Schedule i (x::xs) start ty mid (BodyExpr.setWant hint) →
      (x::xs).length < n-1 →
      (∀ {a j}, (a,j) ∈ (x::xs).zipIdx → expected depth q (n-1-1-j) a = .ok ()) →
      lay c.st layDepth ty = some (.bv sign width) →
      ∃ ts, trListAt (n-1) .empty Γ c (.bv sign width) (x::xs) = .ok ts) :
    ∃ a, trAt n .empty Γ c (.set (.bv sign width)) (.mk (.set (x::xs)) pos) = .ok a := by
  rw [Right.run] at scan
  obtain ⟨_,_,done⟩ := splitRun (splitRun scan).choose_spec.2
  have room : (x::xs).length < n-1 := Nat.lt_of_not_ge fun h =>
    (CollectionLiteral.Issue.spent (a := .values .set (x::xs)) h).excludes done
  obtain ⟨j,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases j with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ j =>
    obtain ⟨_,_,rfl,ty,schedule⟩ := BodyExpr.setRun body
    rw [ty] at intrinsic
    obtain ⟨_,eq,elem⟩ := BodyExpr.setLayout intrinsic
    cases eq
    obtain ⟨_,terms⟩ := items rfl body schedule room
      (fun mem => (CollectionLiteral.Entry.item mem).checked done) elem
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Nat.add_sub_cancel] at terms
      simp [trAt.eq_def,terms,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

theorem bitTerm {sign width} (frame : BodyExpr.Frame c.st start Γ c)
    (run : (Check.exprAt d r hint).run start = .ok (y,u))
    (layout : lay c.st layDepth y.ty = some (.set (.bv sign width)))
    (scanner : q.toCx = scanCx { c with met := none }) (scan : BitScan depth q n r)
    (child : BitChild depth c Γ n d start r hint) :
    ∃ a, trAt n .empty Γ c (.set (.bv sign width)) r = .ok a := by
  unfold BitChild at child
  split at child
  · rename_i x xs shape
    obtain ⟨k,pos⟩ := r
    change k = _ at shape
    subst k
    refine bitLiteral (depth := depth) (q := q) run layout scan ?_
    intro i ty raw mid eq _ schedule room seen elem
    subst d
    have base : BodyExpr.Frame c.st start Γ { c with met := none } :=
      ⟨⟨frame.scope.receiver,frame.scope.visible⟩,rfl,frame.unit,frame.owner,
        frame.recording,frame.ordinary⟩
    obtain ⟨ts,terms⟩ := listTerms schedule base room scanner seen elem child
    exact ⟨ts,terms⟩
  · rename_i no
    unfold BitScan at scan
    split at scan
    · exact (no _ _ (by assumption)).elim
    · exact child frame run scanner scan layout

def DomainScan (depth : Nat) (q : ScanCx) (n : Nat) (r : SExpr) (width : Option (Signedness × IntWidth)) : Prop :=
  match width with
  | none => BodyLimits.Failure.visit depth q n (.value r) = Except.ok ()
  | some _ => BitScan depth q n r

theorem domainScan {outer} (ordinary : ∀ lo hi inc, r.k ≠ .range lo hi inc)
    (scanner : q.toCx = scanCx { c with met := outer })
    (ok : (MemberVisit.right q l r).run depth q n = .ok ()) :
    DomainScan depth q n r (bvAt c l.sp <|> bvAt c r.sp) := by
  unfold MemberVisit.right at ok
  split at ok
  · exact (ordinary _ _ _ (by assumption)).elim
  have plain : ({ q with met := none } : ScanCx).toCx = scanCx { c with met := none } := by
    change { q.toCx with met := none } = _
    rw [scanner]
    rfl
  have choice : bits q l r = (bvAt c l.sp <|> bvAt c r.sp).isSome :=
    scanBits (q := { q with met := none }) (c := c) (l := l) (r := r) plain
  rw [choice] at ok
  cases hit : (bvAt c l.sp <|> bvAt c r.sp) <;> rw [hit] at ok
  · exact ok
  · simp only [Option.isSome_some,↓reduceIte] at ok
    change BitScan depth q n r
    unfold BitScan
    split at ok
    · rw [show r.k = _ by assumption]
      exact ok
    · rename_i no
      split
      · exact (no _ _ (by assumption)).elim
      · exact ok

theorem memberLayouts {width outer}
    (order : ProbeOrder d b l r z p m t start hint y u)
    (record : b.record = true) (domain : TypeWrite.Survives c u r.sp)
    (scanner : q.toCx = scanCx { c with met := outer }) (scan : DomainScan depth q n r width) :
    ∃ σ, lay c.st layDepth p.ty = some σ ∧ lay c.st layDepth y.ty = some (.set σ) := by
  have site : BodyLimits.site q r.sp = .ok () := by
    cases width with
    | some => exact bitSite (n := n) scan
    | none =>
      cases depth with
      | zero => contradiction
      | succ i => exact (valueSite (d := i) (n := n) scan).1
  rw [scanner] at site
  obtain ⟨⟨_,hit,read⟩,shape⟩ := order.domain record domain
  obtain ⟨τ,layout⟩ := BodyExpr.siteLayout (c := scanCx { c with met := outer }) site hit
  change lay c.st layDepth _ = some τ at layout
  rw [read,shape] at layout
  obtain ⟨σ,rfl,elem⟩ := BodyExpr.setLayout layout
  exact ⟨σ,(order.probe (cx := c) record).2 σ elem,shape.trans layout⟩

/-- Pin the probe input to the selected checker order. Only the literal
case enters the inner checker directly. -/
def ProbeChild (depth : Nat) (c : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (l r : SExpr) (p : V) (m : St)
    (t : Check.Ty) (hint : Option Check.Ty) (u : St) : Prop :=
  if Check.literalSet r then
    ∀ {q σ}, BodyExpr.Frame c.st b Γ c →
      (Check.exprInnerAt d l (some (Check.probeTy .int))).run b = .ok (p,m) →
      ScanCx.toCx q = scanCx { c with met := none } → expected depth q n l = .ok () →
      lay c.st layDepth p.ty = some σ → ∃ x, trAt n .empty Γ c σ l = .ok x
  else if hint.isSome then
    ∀ {a}, (Check.needsContext r).run b = .ok (true,a) → EntryChild c Γ n d a l none depth
  else EntryChild c Γ n d u l (some (Check.probeTy t)) depth

theorem probeTerm (order : ProbeOrder d b l r z p m t start hint y u)
    (frame : BodyExpr.Frame c.st b Γ c) (scanner : q.toCx = scanCx { c with met := none })
    (left : expected depth q n l = .ok ()) (layout : lay c.st layDepth p.ty = some σ)
    (child : ProbeChild depth c Γ n d b l r p m t hint u) : ∃ x, trAt n .empty Γ c σ l = .ok x := by
  unfold ProbeChild at child
  cases order with
  | literal lit lhs _ _ =>
    rw [ite_eq_left lit] at child
    exact child frame lhs scanner left layout
  | infer lit test lhs _ =>
    simp only [lit,Option.isSome_some,↓reduceIte] at child
    exact child test (frame.transport (afterTest test)) lhs scanner left layout
  | known lit test rhs _ lhs =>
    simp only [lit,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at child
    have mid := (frame.transport (afterTest test)).transport (BodyExpr.exprPreserves rhs)
    exact child mid lhs scanner left layout

def DomainChildren (depth : Nat) (c : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (l r : SExpr) (z : St) : Prop :=
  ∀ {p m t start hint y u}, ProbeOrder d b l r z p m t start hint y u →
    TypeWrite.Survives c u r.sp ∧ ProbeChild depth c Γ n d b l r p m t hint u ∧
    match bvAt c l.sp <|> bvAt c r.sp with
    | some _ => TypeWrite.Survives c m l.sp ∧ BitChild depth c Γ n d start r hint
    | none => ∀ {σ q}, BodyExpr.Frame c.st start Γ c →
        (Check.exprAt d r hint).run start = .ok (y,u) →
        ScanCx.toCx q = scanCx { c with met := none } → visit depth q n (.value r) = .ok () →
        lay c.st layDepth y.ty = some (.set σ) → ∃ a, tr n .empty Γ c r = .ok ⟨.set σ,a⟩

/-- Dispatch from the two recorded operand layouts. The checker
intervals for a statement and for a constant assignment supply the
terms differently, but select the same ordinary or fixed-width call. -/
theorem assemble {outer} (ordinary : ∀ lo hi inc, r.k ≠ .range lo hi inc)
    (order : ProbeOrder d b l r z p m t start hint y u)
    (record : b.record = true) (domain : TypeWrite.Survives c u r.sp)
    (scanner : q.toCx = scanCx { c with met := outer })
    (ok : (MemberVisit.right q l r).run depth q n = .ok ())
    (probe : ∀ {σ}, lay c.st layDepth p.ty = some σ → ∃ a, trAt n .empty Γ c σ l = .ok a)
    (plain : ∀ {σ}, (bvAt c l.sp <|> bvAt c r.sp) = none →
      visit depth q n (.value r) = .ok () → lay c.st layDepth y.ty = some (.set σ) →
      ∃ a, tr n .empty Γ c r = .ok ⟨.set σ,a⟩)
    (bits : ∀ {sign width}, (bvAt c l.sp <|> bvAt c r.sp) = some (sign,width) →
      BitScan depth q n r → TypeWrite.Survives c m l.sp ∧
      (lay c.st layDepth y.ty = some (.set (.bv sign width)) →
        ∃ a, trAt n .empty Γ c (.set (.bv sign width)) r = .ok a)) :
    ∃ a, trBinary (n+1) .empty Γ c .in_ l r = .ok ⟨.bool,a⟩ := by
  have scan := domainScan ordinary scanner ok
  obtain ⟨σ,lt,rt⟩ := memberLayouts order record domain scanner scan
  obtain ⟨a,lhs⟩ := probe lt
  have indirect : ∀ lo hi inc pos, r ≠ .mk (.range lo hi inc) pos := by
    rintro _ _ _ _ rfl
    exact ordinary _ _ _ rfl
  cases hit : (bvAt c l.sp <|> bvAt c r.sp) with
  | none =>
    rw [hit] at scan
    obtain ⟨_,rhs⟩ := plain hit scan rt
    rw [trBinary]
    · simp only [hit,rhs,lhs,Bind.bind,Except.bind,STm.at,Tm.at?,↓reduceDIte,
        Tm.cast,pure,Except.pure]
      exact ⟨_,rfl⟩
    · exact indirect
  | some pair =>
    obtain ⟨sign,width⟩ := pair
    rw [hit] at scan
    obtain ⟨slot,child⟩ := bits hit scan
    obtain ⟨_,pl,lp⟩ := (order.probe record).1 slot
    obtain ⟨_,pr,rp⟩ := (order.domain record domain).1
    have eq : σ = .bv sign width := by
      simp only [bvAt,pl,pr,Bind.bind,Option.bind,lp,rp,lt,rt] at hit
      cases σ <;> try contradiction
      change some (_,_) = some (sign,width) at hit
      cases hit
      rfl
    subst σ
    obtain ⟨_,rhs⟩ := child rt
    rw [trBinary]
    · simp only [hit,lhs,rhs]
      exact ⟨_,rfl⟩
    · exact indirect

theorem domainTerms (ordinary : ∀ lo hi inc, r.k ≠ .range lo hi inc)
    (run : ProbeRun d b l r z) (frame : BodyExpr.Frame c.st b Γ c)
    (scanner : q.toCx = scanCx { c with met := none }) (left : expected depth q n l = .ok ())
    (ok : (MemberVisit.right q l r).run depth q n = .ok ())
    (children : DomainChildren depth c Γ n d b l r z) :
    ∃ a, trBinary (n+1) .empty Γ c .in_ l r = .ok ⟨.bool,a⟩ := by
  obtain ⟨p,m,t,start,hint,y,u,order⟩ := run
  obtain ⟨domain,probe,rest⟩ := children order
  have base := domainFrame order frame
  refine assemble ordinary order frame.recording domain scanner ok
    (fun ty => probeTerm order frame scanner left ty probe) ?_ ?_
  · intro σ hit scan ty
    rw [hit] at rest
    exact rest base order.right scanner scan ty
  · intro sign width hit scan
    rw [hit] at rest
    obtain ⟨slot,child⟩ := rest
    exact ⟨slot,fun ty => bitTerm base order.right ty scanner scan child⟩


end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary.Member
