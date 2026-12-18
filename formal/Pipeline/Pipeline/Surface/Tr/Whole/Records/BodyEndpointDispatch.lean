import Pipeline.Surface.Tr.Whole.Records.BodyEndpointBinder

/-! F0019, #440. A computed bound may resolve a callable before the
declaration pass ends. Only its actual name write and callable suffix
are needed to exclude a missing function signature. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyLimits (ScanCx roots resolved)
open BodyLimits.Failure (resolutionClash)
open NamedDispatch

variable {c : ScanCx} {g : Graph} {m : String} {rs : BodyLimits.RequestRoots c.st}
  {b a z : St} {d n : Nat} {x e : Expr} {s sp loc site : Span} {f : Ident}
  {w : Option Check.Ty} {v : V} {p : _root_.Surface.Path} {args : List Arg}

theorem EndpointRegion.nameReadThrough {u r t} (reg : EndpointRegion c c.st b z)
    (post : Pass.During t z) (run : ValueRun d b e w t) (body : (Check.exprBodyAt d e w).run b = .ok (v,a))
    (hc : Check.checkModel g m true = .ok c.st)
    (clean : resolutionClash c site = false)
    (note : (Check.noteRes site r).run u = .ok ((),a)) : resolved c site = some r := by
  obtain ⟨pre,same⟩ := run.progressOwner
  obtain ⟨owner,mode⟩ := Prod.mk.inj same
  exact run.resolvedWrite body reg.home (post.resolutions.trans reg.later.resolutions) (pre.record.trans reg.active)
    (fun on => owner.trans (reg.owner (mode.symm.trans on))) (by
      intro off pos _
      obtain ⟨history⟩ := checkedHistory hc
      rw [reg.ordinary (mode.symm.trans off)]
      exact (Slots.emptyKey history pos.1 ⟨pos.2.1,pos.2.2⟩).2.owner pos) clean note

theorem EndpointRegion.nameRead {u r} (reg : EndpointRegion c c.st b z)
    (run : ValueRun d b e w z) (body : (Check.exprBodyAt d e w).run b = .ok (v,a))
    (hc : Check.checkModel g m true = .ok c.st)
    (clean : resolutionClash c site = false)
    (note : (Check.noteRes site r).run u = .ok ((),a)) : resolved c site = some r :=
  reg.nameReadThrough (.refl _) run body hc clean note

/-- The final name may now be ambiguous. A constructor published at
any earlier cut still has its own row in the completed variant. -/
theorem publishedConstructor {id i : Nat} {key : String}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (hit : (id,i) ∈ c.st.ctors.getD key []) :
    ∃ row, (BodyLimits.ctors c (.def_ id))[i]? = some row := by
  obtain ⟨history⟩ := checkedHistory hc
  obtain ⟨_,rows,found,lt,_⟩ := (Pass.registry history selected).published _ _ _ hit
  rw [BodyLimits.ctors,found]
  exact ⟨_,List.getElem?_eq_getElem lt⟩

/-- A local tag may belong to a generic variant with no global entry.
Read the allocated row at the actual endpoint exit, even if the row
was allocated while checking an earlier argument. -/
theorem EndpointRegion.localRow {id i : Nat} {rows row}
    (reg : EndpointRegion c c.st b z) (later : Pass.Tables a z)
    (valid : Index.Good (Index.extent a) (Check.Ty.def_ id))
    (decl : BodyStmt.Guard.variants a (.def_ id) = some rows) (pos : rows[i]? = some row) :
    ∃ key root depth start last result name, EndpointRun c key root depth start last result ∧
      last.types[id]? = some ⟨name,.variant rows⟩ ∧ rows[i]? = some row := by
  obtain ⟨_,_,_,_,_,_,writer,suffix⟩ := reg.exit
  have lt : id < a.types.size := Index.Good.allocated valid
  have same := (later.trans suffix.toTables).rows id lt
  refine ⟨_,_,_,_,_,_,a.types[id].name,writer,?_,pos⟩
  rw [same]
  simp only [BodyStmt.Guard.variants,getElem!_def,Array.getElem?_eq_getElem lt] at decl
  rw [Array.getElem?_eq_getElem lt]
  generalize a.types[id] = r at decl ⊢
  obtain ⟨name,kind⟩ := r
  cases kind <;> try contradiction
  cases decl
  rfl

/-- An empty forward declaration can acquire fields, but once a supplied
field was found the checker cannot replace its declaration again. -/
theorem EndpointRegion.suppliedField {id : Nat} {name fs r}
    (reg : EndpointRegion c c.st b z) (later : Pass.Tables a z)
    (selected : roots c.st = .ok rs)
    (slot : a.types[id]? = some ⟨name,.struct fs⟩) (hit : RecordVisit.Has fs r) :
    RecordVisit.direct c (.def_ id) = some fs := by
  obtain ⟨_,_,_,_,_,_,writer,suffix⟩ := reg.exit
  have ordered := Pass.ownerKeysUnique (BodyLimits.roots_distinctDeclarations selected)
  have saved := (later.trans suffix.toTables).slot slot
  cases fs with
  | nil =>
    obtain ⟨_,eq⟩ := hit
    contradiction
  | cons =>
    rw [RecordVisit.direct,writer.populated.fixed ordered saved rfl]

/-- Unlike global constructors, generic variants and Result have no
registry entry. Selection protects every populated slot across both
ordinary declaration fills and lazy instantiation. -/
theorem EndpointRun.localConstructor {id i : Nat} {key name rows row}
    (writer : EndpointRun c key x d b z v) (selected : roots c.st = .ok rs)
    (slot : z.types[id]? = some ⟨name,.variant rows⟩) (pos : rows[i]? = some row) :
    (BodyLimits.ctors c (.def_ id))[i]? = some row := by
  cases rows with
  | nil => simp at pos
  | cons =>
    have ordered := Pass.ownerKeysUnique (BodyLimits.roots_distinctDeclarations selected)
    rw [BodyLimits.ctors,writer.populated.fixed ordered slot rfl]
    exact pos

/-- A nested name needs only the resolution and declaration histories
of its later siblings. They can narrow types independently. -/
theorem EndpointRegion.callGapThrough {t} (reg : EndpointRegion c c.st b z)
    (post : Pass.During t z) (run : ValueRun d b e w t) (body : (Check.exprBodyAt d e w).run b = .ok (v,a))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (clean : resolutionClash c site = false) (write : LocalWrite site a)
    (gap : Requirements.CallGap c site loc) : False := by
  obtain ⟨u,r,note,target⟩ := write
  have read := reg.nameReadThrough post run body hc clean note
  have rest := (run.afterBody body).1.during.trans post
  have tail := rest.calls.trans reg.calls
  cases target with
  | fn sig after =>
    have hit := DispatchTarget.functionAt sig (after.calls.trans tail) selected
    exact (hit.excludes read hc selected gap).elim
  | @tag t i origin found valid after =>
    cases gap with
    | invoke fn => cases Option.some.inj (fn.symm.trans read)
    | ctor row miss =>
      cases Option.some.inj (row.symm.trans read)
      cases found with
      | globalIndex hit =>
        have table := reg.published
        rw [← (run.progressOwner.1.tables rfl).globals, ((run.afterBody body).1.tables rfl).globals,
          after.globals] at table
        obtain ⟨_,present⟩ := publishedConstructor (c := c) hc selected (table.singleton hit)
        rw [present] at miss
        contradiction
      | localIndex decl pos =>
        cases t <;> try contradiction
        case option =>
          simp only [BodyStmt.Guard.variants] at decl
          cases decl
          rw [BodyLimits.ctors] at miss
          rw [pos] at miss
          contradiction
        obtain ⟨_,_,_,_,_,_,_,writer,slot,atRow⟩ :=
          reg.localRow (after.trans rest).toTables valid decl pos
        rw [writer.localConstructor selected slot atRow] at miss
        contradiction

theorem EndpointRegion.callGap (reg : EndpointRegion c c.st b z)
    (run : ValueRun d b e w z) (body : (Check.exprBodyAt d e w).run b = .ok (v,a))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (clean : resolutionClash c site = false) (write : LocalWrite site a)
    (gap : Requirements.CallGap c site loc) : False :=
  reg.callGapThrough (.refl _) run body hc selected clean write gap

/-- A specialized call always writes its target, even when the
generic type's source name coincides with a builtin. -/
theorem EndpointRegion.specializedGapThrough {ts mem t}
    (reg : EndpointRegion c c.st b t) (post : Pass.During z t)
    (run : ValueRun d b (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s) w z)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (bad : (Requirements.forValue c n s (.call (.mk (.genericPath p ts (some mem)) sp) args)).issue
      loc .missingRecord) : False := by
  obtain ⟨clean,_,gap⟩ := Requirements.callReady (p := p)
    (x := .mk (.genericPath p ts (some mem)) sp) (.inr ⟨_,_,_,rfl⟩) bad
  obtain ⟨_,_,body,_⟩ := run.body
  refine reg.callGapThrough post run body hc selected clean ?_ gap
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    cases d with
    | zero => rw [Check.callExprAt] at body; contradiction
    | succ => exact Specialized.localWrite body reg.valid

namespace EndpointValue

theorem specializedGap {ts mem}
    (seen : EndpointValue c c.st (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (bad : (Requirements.forValue c n s (.call (.mk (.genericPath p ts (some mem)) sp) args)).issue
      loc .missingRecord) : False := by
  obtain ⟨_,_,_,_,run,_,reg⟩ := seen
  exact reg.specializedGapThrough (.refl _) run hc selected bad

end EndpointValue

namespace EndpointRegion

/-- Only an implicit builtin can leave a function resolution without
a matching signature. Retain its exact visit for the absence proof. -/
theorem namedGap (reg : EndpointRegion c c.st b z)
    (run : ValueRun d b (.mk (.call (.mk (.path p) sp) args) s) w z)
    (good : Index.Good (Index.extent b) w) (ok : BodyLimits.site c s = .ok ())
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (bad : (Requirements.forValue c n s (.call (.mk (.path p) sp) args)).issue loc .missingRecord) :
    Vacant (.mk (.call (.mk (.path p) sp) args) s) p.span b z := by
  obtain ⟨clean,plain,gap⟩ := Requirements.callReady (p := p)
    (x := .mk (.path p) sp) (.inl ⟨_,rfl⟩) bad
  obtain ⟨v,a,body,_⟩ := run.body
  have call := body
  cases d with
  | zero => rw [Check.exprBodyAt] at call; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at call
    dsimp only [Expr.k] at call
    cases d with
    | zero => rw [Check.callExprAt] at call; contradiction
    | succ =>
      rcases classifyAt call reg.valid good plain with builtin | write
      · refine (builtin.inferredWith ok run ?_ call).vacant
        intro rat _
        have agree := reg.agreement run hc ok body
        rw [rat] at agree
        exact Or.resolve_right agree fun h => by cases h.1
      exact (reg.callGap run body hc selected clean write gap).elim

end EndpointRegion

theorem ValueRun.methodName (run : ValueRun d b (.mk (.method x f args) s) w z)
    (later : Pass.CallFrame a c.st) (selected : roots c.st = .ok rs)
    (body : (Check.exprBodyAt d (.mk (.method x f args) s) w).run b = .ok (v,a)) :
    DispatchWrite c f.span a ∨ Vacant (.mk (.method x f args) s) f.span b z := by
  have check := body
  cases d with
  | zero => rw [Check.exprBodyAt] at check; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at check
    dsimp only [Expr.k] at check
    cases d with
    | zero => rw [Check.methodExprAt] at check; contradiction
    | succ =>
      rcases MethodName.classify (c := c) check later selected with
        write | safe
      · exact .inl write
      exact .inr (methodVacant run body safe)

namespace EndpointRegion

/-- Both direct and fallback self calls have a signature. A remaining
lookup failure is confined to a method whose checker wrote no name. -/
theorem methodGapThrough {t} (reg : EndpointRegion c c.st b t) (post : Pass.During z t)
    (run : ValueRun d b (.mk (.method x f args) s) w z)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (bad : (Requirements.forValue c n s (.method x f args)).issue loc .missingRecord) :
    Vacant (.mk (.method x f args) s) f.span b z := by
  obtain ⟨v,a,body,after⟩ := run.body
  have calls := post.calls.trans reg.calls
  rcases run.methodName (c := c) (after.calls.trans calls) selected body with ⟨_,_,note,target⟩ | safe
  · have read := reg.nameReadThrough post run body hc (Requirements.methodReady bad).1 note
    exact (target.excludes read hc selected (Requirements.methodGap bad)).elim
  exact safe

theorem methodGap (reg : EndpointRegion c c.st b z)
    (run : ValueRun d b (.mk (.method x f args) s) w z)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (bad : (Requirements.forValue c n s (.method x f args)).issue loc .missingRecord) :
    Vacant (.mk (.method x f args) s) f.span b z := by
  exact reg.methodGapThrough (.refl _) run hc selected bad

/-- A derived field resolves through a row installed by declareDerived.
A failed field lookup can only be on the stored-field path. -/
theorem fieldGapThrough {t} (reg : EndpointRegion c c.st b t) (post : Pass.During z t)
    (run : ValueRun d b (.mk (.field x f) s) w z)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (bad : (Requirements.forValue c n s (.field x f)).issue loc .missingRecord) :
    Vacant (.mk (.field x f) s) f.span b z := by
  obtain ⟨v,a,body,after⟩ := run.body
  have calls := post.calls.trans reg.calls
  rcases fieldName run body with hole | ⟨u,o,key,t,row,note⟩
  · exact hole
  obtain ⟨history⟩ := checkedHistory hc
  have unique := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have log := (Index.headerEnv history).log unique
  have pre := run.progressOwner.1
  have known : Pass.Getters b := reg.valid.getters (log.earlier reg.input (pre.order.trans calls.order))
  have knowZ : Pass.Getters z := pre.getters.valid (calls.order.sublist.nodup unique.order) known
  have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
  obtain ⟨ps,sig⟩ := knowZ (after.getters.keep (wrote.getters.keep row))
  have read := reg.nameReadThrough post run body hc (Requirements.fieldReady bad).1 note
  have target := DispatchTarget.functionAt sig calls selected
  exact (target.excludes read hc selected (Requirements.fieldGap bad)).elim

theorem fieldGap (reg : EndpointRegion c c.st b z)
    (run : ValueRun d b (.mk (.field x f) s) w z)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (bad : (Requirements.forValue c n s (.field x f)).issue loc .missingRecord) :
    Vacant (.mk (.field x f) s) f.span b z := by
  exact reg.fieldGapThrough (.refl _) run hc selected bad

end EndpointRegion
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
