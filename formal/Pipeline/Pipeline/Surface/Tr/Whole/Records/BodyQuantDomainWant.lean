import Pipeline.Surface.Tr.Whole.Records.BodyQuantWant
import Pipeline.Surface.Tr.Whole.Records.BodyStmtAround
import Pipeline.Surface.Tr.Whole.Records.BodyQuantBinderPath

/-! F0019, #440. A literal domain may own the protected occurrence.
Only its siblings need separation from the observed destination. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.RecordingFrame BodyLayout BodyLayout.NamedDispatch
open BodyHistory.Slots (Focus Good)

variable {k : Focus} {d : Nat} {e : SExpr} {w : Option Check.Ty}

private theorem literalLoop {xs : List SExpr}
    (items : ∀ x ∈ xs, ∀ i t, Walks (wantPolicy k.key) k (Check.exprAt i x t)) :
    Walks (wantPolicy k.key) k (Check.sameTypeAt d xs w) := by
  cases d with
  | zero => rw [Check.sameTypeAt.eq_def]; exact Walks.failure _
  | succ d =>
    apply Walks.fromEmpty
    intro start
    have probe : ∀ x, BodyExpr.Lexical.Keeps (RecordingFrame.Prefix (wantPolicy k.key) k start)
        (Check.needsContext x) := fun _ => Walks.extend Walks.needsContext
    have item : ∀ (i : Nat) t, BodyExpr.Lexical.Keeps (RecordingFrame.Prefix (wantPolicy k.key) k start)
        (Check.exprAt d xs[i]! t) := by
      intro i t
      apply Walks.extend
      by_cases lt : i < xs.length
      · rw [getElem!_pos xs i lt]
        exact items _ (List.getElem_mem _) d t
      · rw [getElem!_neg xs i lt]
        intro s v z run
        obtain ⟨j,_,_,_,trace⟩ := BodyExpr.traceExpr run
        exact False.elim (BodyLayout.NonValue.hole.bodyImpossible trace.body)
    rw [Check.sameTypeAt.eq_def]
    dsimp only
    recording_pattern

private theorem literalCheck {p : Span → Prop} (tree : LiteralTree p e)
    (body : ∀ i, Walks (wantPolicy k.key) k (Check.exprBodyAt (i+1) e w)) :
    Walks (wantPolicy k.key) k (Check.exprAt d e w) := by
  intro b v z run active
  obtain ⟨j,_,_,eq,trace⟩ := BodyExpr.traceExpr run
  subst d
  cases j with
  | zero => have bad := trace.body; rw [Check.exprBodyAt] at bad; contradiction
  | succ j =>
    refine (body j).exprAtBy ?_ run active
    intro _ _ _ _ _ _ visit _ _ _ _ _
    obtain ⟨_,_,_,call⟩ := visit.continuation
    exact .checked call (fun ⦃_ _ _⦄ checked => tree.tables checked)

/-- Literal checks retain the active mode and registry needed by later
binders. Their own spans need no separation, even for a reused pivot. -/
theorem LiteralTree.walks {p : Span → Prop} (tree : LiteralTree p e) :
    Walks (wantPolicy k.key) k (Check.exprAt d e w) := by
  induction tree generalizing d w with
  | atom leaf h =>
    apply literalCheck (.atom leaf h)
    intro j
    cases leaf <;> apply Walks.fromEmpty <;> intro s <;> rw [Check.exprBodyAt.eq_def] <;>
      dsimp only [Expr.k,Expr.sp] <;> recording_pattern
  | set h xs each =>
    apply literalCheck (.set h xs)
    intro j
    rw [Check.exprBodyAt.eq_def]
    dsimp only [Expr.k]
    split
    · split <;> first | exact Walks.pure _ | exact Walks.failure _
    · apply Walks.bind (literalLoop (fun x h _ _ => each x h))
      rintro ⟨_,_⟩; exact Walks.pure _
  | map h left right keys values =>
    apply literalCheck (.map h left right)
    intro j
    rw [Check.exprBodyAt.eq_def]
    dsimp only [Expr.k]
    apply Walks.bind
    · apply Walks.loop
      rintro ⟨x,y⟩ mem _
      apply Walks.bind (keys _ mem)
      intro _
      apply Walks.bind (values _ mem)
      intro _; exact Walks.pure _
    intro _
    repeat' first | exact Walks.pure _ | exact Walks.failure _ | split

open BodyLimits.Occurrence (Node)
open BinderVisit (inputs)
local notation "walk" => BodyLimits.Occurrence.visit

variable {prior rest bs : List SBinder} {pat : _root_.Surface.Pattern} {loc sp : Span} {seq : Bool}
  {x root : SExpr} {b mid z start a u post : St} {xs : List Node} {m : Nat}

/-- Charge the selected descendant, wherever it occurs in the domain.
The source walk can put a projection before the binders even though
the checker evaluates it after the filter. -/
theorem domainApart (mode : Slots.Mode)
    (path : BinderPath.Path d seq bs b mid root start xs)
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (child : InsideValue a u e x post)
    (room : Slots.Room x.sp (walk m (.expr root)) 1) :
    let k := Slots.focus mode x.sp
    k.clear root.sp ∧ Good k (prior ++ rest) ∧
      ∃ j, ∀ node ∈ xs, Slots.child k (walk j node) := by
  subst bs
  obtain ⟨source,perm,order⟩ := path.order
  let item := Node.binder (.mk pat (.in_ e) loc)
  have reorder : source.Perm (item :: (inputs (prior ++ rest) ++ xs)) := by
    apply List.Perm.trans perm
    simp only [inputs,List.map_append,List.map_cons]
    exact List.perm_middle.append_right xs
  cases m with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ m =>
    have use : BinderVisit.Uses item (.expr e) := .domain
    have cut := Operand.focusItem (f := walk m) reorder (fun _ => Slots.growsVisit)
      (use.cost (y := x) child.cost)
    rw [order] at room
    obtain ⟨stamp,all⟩ := room.split Slots.growsAdd cut.1
    have apart := (cut.2 all).2
    refine ⟨fun _ => Slots.Apart.add (stamp.none Slots.growsAdd),?_,m,?_⟩
    · intro binder mem
      apply Slots.child.binder (d := m)
      exact fun _ => apart _ (List.mem_append_left _ (List.mem_map.mpr ⟨binder,mem,rfl⟩))
    · exact fun node mem _ => apart node (List.mem_append_right _ mem)

/-- For every nonselected binder use the checker induction, including
listed types. For the selected expression use the literal recording
proof at arbitrary input state, with either sequence setting. -/
theorem literalBinders {p : Span → Prop}
    (calls : BlockCalls (wantPolicy k.key) k (d+1))
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (others : Good k (prior ++ rest)) (tree : LiteralTree p e) :
    Walks (wantPolicy k.key) k (Check.bindersAt (d+1) bs seq) := by
  subst bs
  have casesOf (binder : SBinder) (mem : binder ∈ prior ++ .mk pat (.in_ e) loc :: rest) :
      binder = .mk pat (.in_ e) loc ∨ Good k binder := by
    rcases List.mem_append.mp mem with h | h
    · exact .inr (others _ (List.mem_append_left _ h))
    rcases List.mem_cons.mp h with h | h
    · exact .inl h
    · exact .inr (others _ (List.mem_append_right _ h))
  have ok := wantPassive k.key
  refine Walks.bindersAtBy ok ?_ ?_ (fun p t => Walks.letPatternAt ok d p t .none)
  · intro q y pos mem
    rcases casesOf _ mem with eq | away
    · cases eq
      cases d with
      | zero => rw [Check.valueDomainAt.eq_def]; exact Walks.failure _
      | succ d => exact Walks.valueDomainAt tree.walks
    · exact calls.domain (by omega) _ _ _ away.takeBinder_mk.2.takeDomain_in_
  · intro q ty pos mem
    rcases casesOf _ mem with eq | away
    · cases eq
    cases d with
    | zero => rw [Check.domainWantAt.eq_def]; exact Walks.failure _
    | succ d =>
      exact Walks.domainWantAt (dom := .type ty)
        (calls.ty d (by omega) ty away.takeBinder_mk.2.takeDomain_type)

variable {q : _root_.Surface.Quant} {body : SBlock}

/-- The entire quantifier preserves this destination. The checker
may still write other destinations before or after this domain. -/
theorem quantifiedWant (mode : Slots.Mode) (fuel : d+4 ≤ checkDepth)
    (path : BinderPath.Path d seq bs b mid (.mk (.quant q bs body) sp) start [.block body])
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (tree : LiteralTree (fun _ => True) e)
    (child : InsideValue a u e x post)
    (room : Slots.Room x.sp (walk m (.expr (.mk (.quant q bs body) sp))) 1) :
    let k := Slots.focus mode x.sp
    Walks (wantPolicy k.key) k (Check.exprAt (d+4) (.mk (.quant q bs body) sp) w) := by
  let key := Slots.focus mode x.sp
  have ok := wantPassive key.key
  have values := wantValues key.key
  have below : BodyExpr.Ordinary.Below (wantPolicy key.key) key.key (d+1) :=
    fun j i le => BodyExpr.Ordinary.intrinsic ok values j i (by omega)
  have calls := BlockCalls.ofBelow (k := key) below ok values
  obtain ⟨away,others,j,tail⟩ := domainApart mode path split child room
  exact Walks.exprAtClear values away (Walks.quantBody ok
    (literalBinders calls split others tree)
    (calls.value ok (Nat.le_refl _) body _ (Slots.child.block (d := j) (tail _ List.mem_cons_self))))

variable {st : St} {rs : BodyLimits.RequestRoots st} {c : Cx} {n : Nat}

/-- Resolve a destination once the enclosing expression's local
interval is known. The mode and occurrence allowance are supplied
by the committed schedule at the selected statement. -/
def DestinationReads (c : Cx) (b z : St) (root : SExpr) : Prop :=
  ∀ ⦃y state⦄, InsideValue b z root y state →
    (∀ mode, let key := Slots.focus mode y.sp
      Active key b → Slots.Room y.sp (walk (checkDepth-1) (.expr root)) 1 →
        CommittedInterval (wantPolicy key.key) b z) →
    c.wantAtRec c.unit y.sp = none

/-- A selected domain can be preceded by the value in source order
and followed by both filter and value in checker order. Discharge
their calls independently of the protected literal's spans. -/
theorem collectionWant {value : SExpr} {g : Option SExpr}
    (mode : Slots.Mode) (fuel : d+4 ≤ checkDepth)
    (path : BinderPath.Path d seq bs b mid (.mk (BinderVisit.collect seq value bs g) sp)
      start (BinderVisit.result g value))
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (tree : LiteralTree (fun _ => True) e)
    (child : InsideValue a u e x post)
    (room : Slots.Room x.sp (walk m (.expr (.mk (BinderVisit.collect seq value bs g) sp))) 1) :
    let k := Slots.focus mode x.sp
    Walks (wantPolicy k.key) k
      (Check.exprAt (d+4) (.mk (BinderVisit.collect seq value bs g) sp) w) := by
  let key := Slots.focus mode x.sp
  have ok := wantPassive key.key
  have values := wantValues key.key
  have below : BodyExpr.Ordinary.Below (wantPolicy key.key) key.key (d+1) :=
    fun j i le => BodyExpr.Ordinary.intrinsic ok values j i (by omega)
  have calls := BlockCalls.ofBelow (k := key) below ok values
  obtain ⟨away,others,j,tail⟩ := domainApart mode path split child room
  refine Walks.exprAtClear values away (Walks.comprehension seq ok
    (literalBinders calls split others tree) ?_ ?_)
  · intro f eq
    subst g
    exact calls.expr _ (Nat.le_refl _) f _ (Slots.child.expr (d := j) (tail _ List.mem_cons_self))
  · exact calls.expr _ (Nat.le_refl _) value _ (Slots.child.expr (d := j)
      (tail _ (List.mem_append_right _ List.mem_cons_self)))

/-- A predicate can continue with a pattern and further statements
after the observed expression. Retain the active mode at its exit so
the same recording traversal can resume there. -/
def ResumingReads (c : Cx) (b z : St) (root : SExpr) : Prop :=
  ∀ ⦃y state⦄, InsideValue b z root y state →
    (∀ mode, let key := Slots.focus mode y.sp
      Slots.Room y.sp (walk (checkDepth-1) (.expr root)) 1 →
        BodyStmt.Want.Across key b z) →
    c.wantAtRec c.unit y.sp = none

open BodyHistory.Slots (Address Focus home localMode) in
/-- After a first unannotated let initializer, resume both destination
reads across the remaining pattern and statement checks. -/
theorem firstLetReads {raw result Φ Γ τ}
    (here : BodyExpr.ExprReached rs d b root none raw mid result z n Φ Γ c τ)
    (depth : d+2 = checkDepth-1) : ResumingReads c b z root := by
  have state := here.finalState
  subst st
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨history⟩ := checkedHistory checked
  obtain ⟨ph⟩ := phases history
  obtain ⟨i,q,p,s,ss,tail,pos,visit,action,ret,body,enter,unit,key⟩ :=
    firstLetOccurrence history here.selected here.path depth
  obtain ⟨job,atPos,hit⟩ := Option.bind_eq_some_iff.mp visit.position
  have mem := List.mem_of_getElem? atPos
  have loc := ((BodyStmt.Log.visitLog (history.completed job mem)).block _ hit).1
  obtain ⟨_,_,_,run⟩ := here.continuation
  rw [depth] at run
  intro y u child keep
  have row := Slots.lines ph (Pass.unique (BodyLimits.roots_distinctDeclarations here.selected)) mem
  have room := Slots.sourceRoom (BodyLimits.roots_spanInjective here.selected) row.unit row.source y.sp
  rw [← (row.block _ hit).2.1] at room
  have spent := child.cost (checkDepth-1)
  have ann := Slots.growsOpt (sp := y.sp) (o := (none : BodyStmt.Ann))
    (f := fun t => walk (checkDepth-1) (.ty t)) fun _ => Slots.growsVisit
  have cost : Slots.Cost y.sp (Slots.bodySites q.item) 1 := by
    rw [Slots.bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,Slots.blockSites]
    change Slots.Cost y.sp (Slots.suffixSites (checkDepth-1) (.let_ p none root s :: ss) tail) 1
    rw [Slots.suffixCons,Slots.statements]
    exact Slots.Cost.seq (Slots.Cost.seq Slots.growsVisit (Slots.Cost.seq ann spent)) Slots.growsSuffix
  rw [Slots.bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,Slots.blockSites] at room
  change Slots.Room y.sp (Slots.suffixSites (checkDepth-1) (.let_ p none root s :: ss) tail) 1 at room
  rw [Slots.suffixCons,Slots.statements] at room
  obtain ⟨front,rest⟩ := room.split
    (Slots.Cost.seq Slots.growsVisit (Slots.Cost.seq ann spent)) Slots.growsSuffix
  have inner := ((front.split Slots.growsVisit (Slots.Cost.seq ann spent)).2.split ann spent).2
  have read (owner) (which : owner = none ∨ owner = some q.key) :
      wantSlot ⟨home job.job,owner,y.sp,none,none⟩ c.st = none := by
    let addr : Address := ⟨home job.job,owner,y.sp,none,none⟩
    let k : Focus := ⟨addr,localMode job.job q.key⟩
    have ok := wantPassive addr
    obtain ⟨start,pre,_,call,post⟩ :=
      BodyStmt.Want.boundary (r := addr) ph here.selected mem hit cost rfl which (wantRules _)
    obtain ⟨_,_,trace,leave⟩ := Slots.ordinarySuffixRun (BodyStmt.plainAt visit)
      (Slots.ordinaryRoot (.inr ret)) body enter call
    rw [action] at trace
    have rules := BodyStmt.Want.localRules k
    have rhs : BodyStmt.Want.Across k b z := by
      by_cases live : k.live
      · have eq : k = Slots.focus (localMode job.job q.key) y.sp := by
          have same : (localMode job.job q.key).owner = owner := live.2
          simp only [k,addr,Slots.focus,Slots.modeUnit,same]
        rw [eq]
        exact keep _ inner
      exact rules.expr _ (by decide) _ _ (.inr fun on => (live on).elim) run
    have after : ∀ {a v}, BodyStmt.Suffixes (checkDepth-1) q.sig.result tail a false v b
        (.let_ p none root s :: ss) → BodyStmt.Want.Across k z a := by
      intro a v steps
      cases steps with
      | cons _ head more =>
        cases head with
        | value hint expr pat _ _ =>
          cases hint
          rw [run] at expr
          cases expr
          exact (Walks.letPatternAt ok _ _ _ _ pat).trans
            (BodyStmt.Want.remaining rules rfl more (rest.none Slots.growsSuffix))
    obtain ⟨active,first⟩ := Walks.enter ok enter start
    obtain ⟨last,inside⟩ := (rhs.trans (after trace)) active
    obtain ⟨done,exit⟩ := Walks.leave ok leave last
    rw [wantFrame (pre.seq (first.seq (inside.seq (exit.seq (post done)))))]
    have initial := recordingStartOfStable (w := history) (resolvedInputStability history)
    have ordinary : history.source.wantAt = ∅ := by rw [initial]; rfl
    have keyed : history.source.monoWant = ∅ := by rw [initial]; rfl
    cases owner <;> simp [addr,wantSlot,ordinary,keyed]
  change (wantSlot (wantAddress c y.sp (some c.key)) c.st).orElse
    (fun _ => wantSlot (wantAddress c y.sp none) c.st) = none
  simp only [wantAddress,unit,loc,key,read _ (.inr rfl),read _ (.inl rfl)]
  rfl

/-- The unannotated initializer has no outer expected destination.
All calls in the set comprehension are separated from its own span. -/
theorem firstLetSetPlain {value : SExpr} {g : Option SExpr} {raw result Φ Γ τ}
    (here : BodyExpr.ExprReached rs d b (.mk (.setOf value bs g) sp)
      none raw mid result z n Φ Γ c τ)
    (depth : d+2 = checkDepth-1) :
    c.wantAtRec c.unit sp = none := by
  obtain ⟨_,_,_,full⟩ := here.continuation
  apply firstLetReads here depth (.here full)
  intro mode key room
  have shape : BodyStmt.Want.ScopedBody (.mk (.setOf value bs g) sp) := .setOf
  have check := shape.walk (d := d) (w := none) (BodyStmt.Want.localRules key)
    (Slots.children room rfl) (by omega)
  refine check.exprAtBy ?_ full
  intro _ _ _ _ _ _ visit inner meet _ _ pre
  exact .seq pre (.finish visit inner meet (by intro _ _ eq; cases eq))

private theorem binderDomainAcross {raw result Φ Γ τ}
    (here : BodyExpr.ExprReached rs (d+2) b root w raw mid result z n Φ Γ c τ)
    (read : ResumingReads c b z root)
    (path : BinderPath.Path d seq bs b mid root start xs)
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (tree : LiteralTree (fun _ => True) e)
    (preserve : ∀ mode ⦃a u x post⦄, InsideValue a u e x post →
      Slots.Room x.sp (walk (checkDepth-1) (.expr root)) 1 →
      let key := Slots.focus mode x.sp
      Walks (wantPolicy key.key) key (Check.exprAt (d+4) root w)) :
    LiteralTree (fun p => c.wantAtRec c.unit p = none) e := by
  subst bs
  obtain ⟨_,_,_,_,_,domain,part⟩ := path.atDomain
  have step := BinderVisit.valueDomain (p := pat) (s := loc) part.window.valid Index.Good.none domain
  obtain ⟨i,hint,v,run,_,_⟩ := step.extract .domain
  obtain ⟨_,_,_,full⟩ := here.continuation
  have slice := (BinderPath.namesAt part).finish ⟨_,.inl full⟩ here.body
  refine tree.observe (d := i) (w := hint) (v := v) run ?_
  intro y state child _
  apply read (slice.inside child)
  intro mode key room
  exact preserve mode child room full

/-- Project a destination through the actual domain visit. This
step is independent of the checker calls after the binder list. -/
theorem binderDomainPlain {raw result Φ Γ τ}
    (here : BodyExpr.ExprReached rs (d+2) b root w raw mid result z n Φ Γ c τ)
    (read : DestinationReads c b z root)
    (path : BinderPath.Path d seq bs b mid root start xs)
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (tree : LiteralTree (fun _ => True) e)
    (preserve : ∀ mode ⦃a u x post⦄, InsideValue a u e x post →
      Slots.Room x.sp (walk (checkDepth-1) (.expr root)) 1 →
      let key := Slots.focus mode x.sp
      Walks (wantPolicy key.key) key (Check.exprAt (d+4) root w)) :
    LiteralTree (fun p => c.wantAtRec c.unit p = none) e := by
  apply binderDomainAcross here _ path split tree preserve
  intro y u child keep
  apply read child
  intro mode key active room
  exact (keep mode room active).2

/-- Use the unannotated initializer's actual check and the charge
of the literal descendant, including in a later shadowing binder. -/
theorem firstLetDomainPlain {value : SExpr} {g : Option SExpr} {raw result Φ Γ τ}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.setOf value bs g) sp)
      none raw mid result z n Φ Γ c τ)
    (depth : d+4 = checkDepth-1)
    (path : BinderPath.Path d false bs b mid (.mk (.setOf value bs g) sp)
      start (BinderVisit.result g value))
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (tree : LiteralTree (fun _ => True) e) :
    LiteralTree (fun p => c.wantAtRec c.unit p = none) e := by
  apply binderDomainAcross here (firstLetReads here depth) path split tree
  intro mode _ _ _ _ child
  exact collectionWant (seq := false) (g := g) (value := value) (sp := sp) mode
    (Nat.le_of_lt here.path.depth.1) path split tree child

/-- The same child charge works at predicates and guards. The visit
path bounds checker fuel independently of the source walk depth. -/
theorem quantifiedDomainPlain {raw result Φ Γ τ}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.quant q bs body) sp)
      w raw mid result z n Φ Γ c τ)
    (read : DestinationReads c b z (.mk (.quant q bs body) sp))
    (path : BinderPath.Path d seq bs b mid (.mk (.quant q bs body) sp) start [.block body])
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (tree : LiteralTree (fun _ => True) e) :
    LiteralTree (fun p => c.wantAtRec c.unit p = none) e := by
  apply binderDomainPlain here read path split tree
  intro mode _ _ _ _ child
  exact quantifiedWant mode (Nat.le_of_lt here.path.depth.1) path split tree child

/-- At a predicate tail there is no initial-destination premise, even
for a nested key or value. Take the actual domain visit and charge
each descendant separately to the enclosing predicate. -/
theorem predicateDomainPlain {raw result Φ Γ τ}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.quant q bs body) sp)
      (some .bool) raw mid result z n Φ Γ c τ)
    (depth : d+4 = checkDepth-1)
    (path : BinderPath.Path d seq bs b mid (.mk (.quant q bs body) sp) start [.block body])
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (tree : LiteralTree (fun _ => True) e) :
    LiteralTree (fun p => c.wantAtRec c.unit p = none) e :=
  quantifiedDomainPlain here (fun ⦃_ _⦄ => predicatePlainAt here depth) path split tree

/-- A guard path identifies the actual statement even when the
action also returns a Boolean. Earlier bindings may change scope. -/
theorem guardDomainPlain {raw result Φ Γ τ Δ} {tail : SExpr} {stmt : Span}
    {later : List SStmt}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.quant q bs body) sp)
      (some .bool) raw mid result z n Φ Γ c τ)
    (guard : BodyStmt.StmtPath rs tail true (d+5) b
      (.require (.mk (.quant q bs body) sp) stmt :: later) (n+1) Δ c)
    (path : BinderPath.Path d seq bs b mid (.mk (.quant q bs body) sp) start [.block body])
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (tree : LiteralTree (fun _ => True) e) :
    LiteralTree (fun p => c.wantAtRec c.unit p = none) e :=
  quantifiedDomainPlain here (fun ⦃_ _⦄ => guardPlainAt here guard) path split tree

/-- At an expected statement site, the reached visit determines the
prefix and the destination address. Only the ordinary return case
needs the probe to preserve its input. -/
theorem statementReads {raw result Φ Γ τ}
    (here : BodyExpr.ExprReached rs d b e w raw mid result z n Φ Γ c τ)
    (shallow : ¬ PendingWrite (d+2)) (want : w ≠ none)
    (quiet : BodyExpr.Ordinary e → ∀ a,
      (Check.actionCallAt (d+2) e).run a = .ok (none,b) → b = a) :
    DestinationReads c b z e := by
  by_cases depth : d+2 = checkDepth-1
  · have expected : w = some .bool := by
      cases statementBoundary here.path shallow with
      | predicate => rfl
      | matching | binding => contradiction
      | action site =>
        cases site with
        | guard => rfl
        | returned path _ _ => have := statementDepth path; omega
    subst w
    exact fun ⦃_ _⦄ => predicatePlainAt here depth
  have top := here.path.depth.1
  have lower : d+2 = checkDepth-2 := by unfold PendingWrite at shallow; omega
  rcases actionValuePath here.path lower want with
    ⟨rfl,_,_,_,_,guard⟩ | ⟨rfl,form,a,_,path,miss⟩
  · exact fun ⦃_ _⦄ => guardPlainAt here guard
  have same := quiet form a miss
  subst a
  exact fun ⦃_ _⦄ => returnPlainAt here path form miss

/-- A Boolean expression whose action form is checked by stepAt itself
can only be a guard or predicate at statement depth. In particular a
Boolean model state does not introduce an ordinary return here. -/
theorem nonReturnReads {raw result Φ Γ τ}
    (here : BodyExpr.ExprReached rs d b e (some .bool) raw mid result z n Φ Γ c τ)
    (shallow : ¬ PendingWrite (d+2)) (form : ¬ BodyExpr.Ordinary e) :
    DestinationReads c b z e := by
  exact statementReads here shallow (by simp) fun ordinary => (form ordinary).elim

/-- Protect the selected domain at an arbitrary prefix, including
under a filter. No separation within the literal is required. -/
theorem collectionDomainPlain {value : SExpr} {g : Option SExpr} {raw result Φ Γ τ}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (BinderVisit.collect seq value bs g) sp)
      w raw mid result z n Φ Γ c τ)
    (read : DestinationReads c b z (.mk (BinderVisit.collect seq value bs g) sp))
    (path : BinderPath.Path d seq bs b mid (.mk (BinderVisit.collect seq value bs g) sp)
      start (BinderVisit.result g value))
    (split : bs = prior ++ .mk pat (.in_ e) loc :: rest)
    (tree : LiteralTree (fun _ => True) e) :
    LiteralTree (fun p => c.wantAtRec c.unit p = none) e := by
  apply binderDomainPlain here read path split tree
  intro mode _ _ _ _ child
  exact collectionWant mode (Nat.le_of_lt here.path.depth.1) path split tree child

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
