import Pipeline.Surface.Tr.Preservation.LetChoice

/-!
# Experimental #249, integer initializers in an open action scope

Compose the actual checker loop and Body at the same statement boundary.
The former records names. The latter uses the final recordings after all
later writes. RelatedEnv.extend supplies the corresponding dynamic lookup.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface TypedTLA

abbrev Scope := List (String × Check.Ty)

/-- Connect the checker scope to the translator's local and type lookups.
The dynamic environments remain separate from this static fact. -/
def Visible (sc : Scope) (cx : Cx) (Δ : TyEnv) : Prop :=
  ∀ x, sc.lookup x = some .int →
    cx.locals.lookup x = some (cx.name x) ∧ Δ (cx.name x) = some .int

variable {sc : Scope} {cx : Cx} {Δ : TyEnv} {id m d k : Nat}
  {ps : TypeWrites} {xs : LocalWrites} {ss : List SStmt}

theorem Visible.push (a : Visible sc cx Δ) (x : String) :
    Visible ((x,.int)::sc) (cx.bind x) (Δ.extend (cx.name x) .int) := by
  intro y hit
  by_cases eq : y = x
  · subst y
    simp [Cx.bind,Cx.bindVar,Cx.name,TyEnv.extend]
  have old := a y (by simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using hit)
  have apart : cx.name y ≠ cx.name x := by simp [Cx.name,eq]
  change ((x,cx.name x)::cx.locals).lookup y = some (cx.name y) ∧
    Δ.extend (cx.name x) .int (cx.name y) = some .int
  simp [List.lookup,beq_eq_false_iff_ne.mpr eq,TyEnv.extend,apart,old]

/-- The same occurrence supplies the recorded path, visible name and
typed slot. The spelling of the next binder is irrelevant to this read. -/
theorem Visible.read (a : Visible sc cx Δ) (r : LocalRef)
    (hit : cx.resAtRec cx.unit r.path = some (.local_ r.use.text))
    (bound : sc.lookup r.use.text = some .int) :
    ∃ t, Number id cx "n" Δ (d+1) (k+2) r.name t := by
  obtain ⟨localHit,ty⟩ := a _ bound
  exact ⟨_,.read r.use hit localHit ty⟩

def NumericSites (cx : Cx) : Prop :=
  ∀ p, Syntax.Inside ⟨89,233⟩ p → bvAt cx p = none

/-- The indices are checker offset, source depth and translator fuel.
The return is the existing record using the nearest x. -/
structure Suffix (m d k : Nat) (sc : Scope) (ss : List SStmt)
    (ps : TypeWrites) (xs : LocalWrites) : Prop where
  run : Recording.Visits m sc ss ps xs
  form : ∀ {id cx Δ}, Visible sc cx Δ → cx.fn = "step" →
    Mixed.Reads id cx ps → NumericSites cx → Mixed.Names cx xs →
    Preservation.Body id "n" cx Δ d k ss useX

theorem Suffix.finish (m d k : Nat) (sc : Scope) (x : sc.lookup "x" = some .int) :
    Suffix m (d+2) (k+8) sc [] (returned 168) letNames := by
  refine ⟨Recording.Visits.finish m sc x,?_⟩
  intro id cx Δ env _ hits _ names
  obtain ⟨bound,typed⟩ := env "x" x
  exact .ret _ _ rfl (hits _ (.head _))
    (.read (Witness.ident "x" 175) (names _ (.head _)) bound typed)

theorem Suffix.done (m d k : Nat) (sc : Scope) :
    Suffix m (d+2) (k+8) (("x",.int)::sc) [] (returned 168) letNames :=
  Suffix.finish m d k _ rfl

/-- Reuse #248's operand traversal for the initializer. Its names must
be visible before the push. Only the continuation receives the push. -/
theorem Suffix.cons {e w flat n} (x : Ident) (p pat stmt : Span)
    (name : one ⟨[x],p⟩ = some x.text) (src : x.text ≠ "self")
    (tree : LocalTail.Operand e w flat n) (fuel : 6 * n ≤ m+24)
    (bound : ∀ u ∈ w.names, sc.lookup u.2 = some .int)
    (num : ∀ {id cx Δ}, Visible sc cx Δ → NumericSites cx → Mixed.Names cx w.names →
      ∃ t, Number id cx "n" Δ d k e t)
    (rest : Suffix m d (k+1) ((x.text,.int)::sc) ss ps xs) :
    Suffix m d (k+3) sc (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss)
      (ps ++ w.types) (xs ++ w.names) := by
  refine ⟨Recording.Visits.cons x p pat stmt tree fuel bound rest.run,?_⟩
  intro id cx Δ env fn hits dispatch names
  obtain ⟨later,uses⟩ := List.forall_mem_append.mp names
  obtain ⟨t,init⟩ := num (id := id) env dispatch uses
  have dst : cx.name x.text ≠ "self" := by
    intro eq
    have len := congrArg String.length eq
    simp [Cx.name,fn] at len
    change 5 + x.text.length = 4 at len
    omega
  exact .bind x p pat stmt name src dst init
    (rest.form (env.push x.text) fn (List.forall_mem_append.mp hits).1 dispatch later)

def pairWrites (l r : LocalRef) (sp : Span) : LocalTail.Writes :=
  (LocalTail.visits l.name r.name ⟨[(l.ref,.number)],l.names⟩
    ⟨[(r.ref,.number)],r.names⟩).mark sp .number

/-- Either visit order gives both readings. The operator still uses
the written left and right operands, even when x shadows one of them. -/
theorem Suffix.pair (x : Ident) (p pat stmt : Span) (l r : LocalRef) (sp : Span) (add : Bool)
    (name : one ⟨[x],p⟩ = some x.text) (src : x.text ≠ "self")
    (left : sc.lookup l.use.text = some .int) (right : sc.lookup r.use.text = some .int)
    (lhs : Syntax.Inside ⟨89,233⟩ l.ref) (rhs : Syntax.Inside ⟨89,233⟩ r.ref)
    (rest : Suffix m (d+2) (k+6) ((x.text,.int)::sc) ss ps xs) :
    Suffix m (d+2) (k+8) sc (.let_ (.mk (.path ⟨[x],p⟩) pat) none
      (.mk (.binary (if add then .add else .sub) l.name r.name) sp) stmt :: ss)
      (ps ++ (pairWrites l r sp).types) (xs ++ (pairWrites l r sp).names) := by
  have arith : (if add then _root_.Surface.BinaryOp.add else .sub) = .add ∨
      (if add then _root_.Surface.BinaryOp.add else .sub) = .sub := by cases add <;> simp
  have uses (P : Span × String → Prop) :
      (∀ u ∈ (pairWrites l r sp).names, P u) ↔
      P (l.path,l.use.text) ∧ P (r.path,r.use.text) := by
    unfold pairWrites LocalTail.visits
    split <;> simp [LocalTail.Writes.mark,LocalTail.Writes.thenWrite,LocalRef.names,and_comm]
  refine Suffix.cons x p pat stmt name src (.pair sp arith (by cases add <;> rfl)
    (.use l) (.use r)) (by omega) ((uses _).mpr ⟨left,right⟩) ?_ rest
  intro id cx Δ env dispatch names
  obtain ⟨lh,rh⟩ := (uses (fun u => cx.resAtRec cx.unit u.1 = some (.local_ u.2))).mp names
  obtain ⟨_,a⟩ := env.read (id := id) (d := d) (k := k) l lh left
  obtain ⟨_,b⟩ := env.read (id := id) (d := d) (k := k) r rh right
  exact ⟨_,.op sp add a b (dispatch _ lhs) (dispatch _ rhs)⟩

theorem Suffix.start {st}
    (tail : Suffix m (d+4) (k+10) [("x",.int)] ss ps xs)
    (hits : Mixed.Reads id (Capture.stepCx st) (ps ++ sumWrites))
    (dispatch : Dispatch st) (names : Mixed.Names (Capture.stepCx st) xs) :
    Preservation.Body id "n" (Capture.stepCx st) Γ (d+4) (k+12) (firstLet :: ss) useX := by
  obtain ⟨later,first⟩ := List.forall_mem_append.mp hits
  obtain ⟨_,sum⟩ := sum_form d k (id := id) (first (⟨128,132⟩,.state)
    (by simp [sumWrites,flatWrites])) dispatch
  have empty : Visible [] (Capture.stepCx st) Γ := by simp [Visible]
  exact .bind (Witness.ident "x" 122) _ _ _ rfl (by decide)
    (by change "step.x" ≠ "self"; decide) sum
    (tail.form (empty.push "x") rfl later dispatch names)

theorem Suffix.trace (tail : Suffix 99971 16 998 [("x",.int)] ss ps xs)
    (positions : Mixed.Range ⟨89,233⟩ (ps ++ sumWrites))
    (paths : Mixed.LocalRange ⟨89,233⟩ xs) :
    Trace (firstLet :: ss) useX (ps ++ sumWrites) xs :=
  ⟨positions,paths,fun a => Recording.Visits.block _ tail.run a rfl,
    fun hits dispatch names => Suffix.start (d := 12) (k := 988) tail hits dispatch names⟩

theorem Suffix.choice (tail : Suffix 99968 14 994 [("x",.int)] ss ps xs)
    (positions : Mixed.Range ⟨89,233⟩ (siblings ++ (ps ++ sumWrites)))
    (paths : Mixed.LocalRange ⟨89,233⟩ xs) :
    Trace [] (withSiblings (firstLet :: ss)) (siblings ++ (ps ++ sumWrites)) xs := by
  refine ⟨positions,paths,fun a => Recording.sibling_block 99968 a
    (fun b => Recording.Visits.block _ tail.run b rfl),?_⟩
  intro id st hits dispatch names
  exact sibling_form hits dispatch (Suffix.start (d := 10) (k := 984) tail
    (List.forall_mem_append.mp hits).2 dispatch names)

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
