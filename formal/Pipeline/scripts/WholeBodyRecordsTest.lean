import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyExpr
import Pipeline.Surface.Tr.Whole.Records.BodyRecordConstructors
import Pipeline.Surface.Tr.Whole.Records.BodyRecordGuards
import Pipeline.Surface.Tr.Whole.Records.BodyRecordActions
import Pipeline.Surface.Tr.Whole.Records.BodyRecordArmSites
import Pipeline.Surface.Tr.Whole.Records.BodyRecordStorage
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueSlot
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueRead
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueIndex
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueTables
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueArms
import Pipeline.Surface.Tr.Whole.Records.BodyRecordOrdered
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueSites
import Pipeline.Surface.Tr.Whole.Records.BodyRecordReplay
import Pipeline.Surface.Tr.Whole.Records.BodyRecordPayloads
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueDispatch
import Pipeline.Surface.Tr.Whole.Records.BodyRecordQueues
import Pipeline.Surface.Tr.Whole.Records.BodyRecordProbes
import Pipeline.Surface.Tr.Whole.Records.BodyRecordProbeFuel
import Pipeline.Surface.Tr.Whole.Records.BodyRecordProbeSelection
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValuePlan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordMatchScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordQueueScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordLocalScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordFieldScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordReceiver
import Pipeline.Surface.Tr.Whole.Records.BodyRecordResolution
import Pipeline.Surface.Tr.Whole.Records.BodyRecordNullary
import Pipeline.Surface.Tr.Whole.Records.BodyRecordBranchScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordRoles
import Pipeline.Surface.Tr.Whole.Records.BodyRecordTupleScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordLocals
import Pipeline.Surface.Tr.Whole.Records.BodyRecordGuardLocals
import Pipeline.Surface.Tr.Whole.Records.BodyRecordNegative
import Pipeline.Surface.Tr.Whole.Records.BodyRecordDispatch
import Pipeline.Surface.Tr.Whole.Records.BodyRecordBuiltin
import Pipeline.Surface.Tr.Whole.Records.BodyRecordAbsence
import Pipeline.Surface.Tr.Whole.Records.BodyRecordModel
import Pipeline.Surface.Tr.Whole.Records.BodyRecordNameSite
import Pipeline.Surface.Tr.Whole.Records.BodyRecordNameHead
import Pipeline.Surface.Tr.Whole.Records.BodyRecordScope
import Pipeline.Surface.Tr.Whole.Records.BodyRecordPathScope
import Pipeline.Surface.Tr.Whole.Records.BodyRecordOwner
import Pipeline.Surface.Tr.Whole.Records.BodyRecordPatternScope
import Pipeline.Surface.Tr.Whole.Records.BodyRecordDeclarations
import Pipeline.Surface.Tr.Whole.Records.BodyRecordOrdinary
import Pipeline.Surface.Tr.Whole.Records.BodyRecordPublication
import Pipeline.Surface.Tr.Whole.Records.BodyRecordRowChecks
import Pipeline.Surface.Tr.Whole.Records.BodyRecordStructScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordExplicit
import Pipeline.Surface.Tr.Whole.Records.BodyRecordConversion
import Pipeline.Surface.Tr.Whole.Records.BodyRecordInduction
import Pipeline.Surface.Tr.Whole.Records.BodyRecordShortSlot
import Pipeline.Surface.Tr.Whole.Records.BodyRecordScanCases
import Pipeline.Surface.Tr.Whole.Records.BodyRecordArmSlot
import Pipeline.Surface.Tr.Whole.Records.BodyRecordInline
import Pipeline.Surface.Tr.Whole.Records.BodyRecordWant
import Pipeline.Surface.Tr.Whole.Records.BodyRecordWantRun
import Pipeline.Surface.Tr.Whole.Records.BodyRecordAlternatives
import Pipeline.Surface.Tr.Whole.Records.BodyRecordBounds
import Pipeline.Surface.Tr.Whole.Records.BodyRecordLets
import Pipeline.Surface.Tr.Whole.Records.BodyRecordRows
import Pipeline.Surface.Tr.Whole.Records.BodyRecordFlat

/-! F0019, #440. Audit the records lemmas and both induction principles. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords

open _root_.Surface

-- A match nested in the second component spends its own scrutinee
-- occurrence. The earlier component starts in b and finishes in z.
example {d : Nat} {b z u : Check.St} {x a : SExpr} {xs : Arms} {s p : Span}
    {v : Check.V} {vs : List Check.V}
    (first : (([(a,none)] : List (SExpr × Option Check.Ty)).mapM fun t =>
      Check.exprAt (d+3) t.1 t.2).run b = .ok (vs,z))
    (checked : (Check.exprAt d x none).run z = .ok (v,u)) :
    ValueSlot x u (d+6) b (.mk (.tuple [a,.mk (.match_ x xs) s]) p) none :=
  ValueSlot.element (rest := []) (ValueSlot.here checked).scrutinee rfl first

-- The protected scrutinee is inside a field between a shorthand and
-- a later override. The computed spread is checked after both.
example {d : Nat} {b z u : Check.St} {x e spread : SExpr} {xs : Arms} {s t : Span}
    {p args w} {a key h : Ident} {g : Check.Field} {v : Check.V}
    (field : WrittenField (d+3) b p args
      [(a,none),(key,some (.mk (.match_ x xs) s)),(h,some e)] (some spread) t w z key
      (.mk (.match_ x xs) s) g)
    (checked : (Check.exprAt d x none).run z = .ok (v,u)) :
    ValueSlot x u (d+7) b (.mk (.struct p args
      [(a,none),(key,some (.mk (.match_ x xs) s)),(h,some e)] (some spread)) t) w :=
  (ValueSlot.here checked).scrutinee.written field

-- A match used as the spread records its scrutinee only after
-- the shorthand and explicit field checks have both finished.
example {d id : Nat} {b m u : Check.St} {x e : SExpr} {xs : Arms} {s t : Span}
    {p args w} {a key : Ident} {v : Check.V}
    (last : CheckedSpread (d+3) b p args [(a,none),(key,some e)] t w m
      (.mk (.match_ x xs) s) id)
    (checked : (Check.exprAt d x none).run m = .ok (v,u)) :
    ValueSlot x u (d+7) b (.mk (.struct p args [(a,none),(key,some e)]
      (some (.mk (.match_ x xs) s))) t) w :=
  (ValueSlot.here checked).scrutinee.spread last

-- A spread pays the expected-type wrapper and the enclosing record.
-- The match scrutinee starts in the post-row state, even with a
-- shorthand on the left and the extra charge at a let root.
example {st b m : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx} {Γ : TypedTLA.TyEnv}
    {d n id : Nat} {p args w s t} {x e : SExpr} {xs : Arms} {a key : Ident}
    (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs Γ c (d+7) b (.mk (.struct p args [(a,none),(key,some e)]
      (some (.mk (.match_ x xs) s))) t) w (n+2))
    (plain : c.wantAtRec c.unit t = none) (inner : c.wantAtRec c.unit s = none)
    (last : CheckedSpread (d+3) b p args [(a,none),(key,some e)] t w m
      (.mk (.match_ x xs) s) id) :
    ValuePath rs Γ c d m x none (n-1) ∧
      ∃ j k, (n = k+2 ∨ n = k+4) ∧
        BodyLimits.Scanned j (ValueScan.scanCx c) (k+1) (.value x) := by
  obtain ⟨j,k,cost,_,child,passed⟩ := (path.spread plain last).matchScan selected inner
  exact ⟨child,j,k,cost,passed⟩

-- A match override after a shorthand keeps the checked field input
-- and pays its own budget in the computed base's extended environment.
example {st b u m : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d n id k : Nat} {p args w s t} {x spread : SExpr} {xs : Arms} {a key : Ident}
    {g : Check.Field} {term : Tm Φ Γ τ}
    (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs Γ c (d+7) b (.mk (.struct p args
      [(a,none),(key,some (.mk (.match_ x xs) s))] (some spread)) t) w (n+4))
    (plain : c.wantAtRec c.unit t = none) (inner : c.wantAtRec c.unit s = none)
    (field : WrittenField (d+3) b p args [(a,none),(key,some (.mk (.match_ x xs) s))]
      (some spread) t w u key (.mk (.match_ x xs) s) g)
    (last : CheckedSpread (d+3) b p args [(a,none),(key,some (.mk (.match_ x xs) s))]
      t w m spread id)
    (layout : c.lay (.def_ id) = .ok τ) (fits : k+2 ≤ n+4)
    (run : trAt (k+1) Φ Γ c τ spread = .ok term) (nonvar : ∀ y, term.e ≠ .var y) :
    ValuePath rs (Γ.extend (c.temp "base") τ) c.deeper d u x none (n-1) ∧
      c.deeper.temp "base" ∉ c.deeper.live ∧
      ∃ j q, (n = q+2 ∨ n = q+4) ∧
        BodyLimits.Scanned j (ValueScan.scanCx c.deeper) (q+1) (.value x) := by
  have sub := path.computed plain field (.checked last layout fits run nonvar)
  obtain ⟨j,q,cost,_,child,passed⟩ := sub.matchScan selected inner
  exact ⟨child,child.baseSpace,j,q,cost,passed⟩

-- Even when a later declaration shares the name, the signed
-- literal recording determines the declaration the checker used.
example {st b a m mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {τ : TypedTLA.Ty} {d depth id fuel : Nat}
    {p args gs base s w raw result fs f g x i t u}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (finish : RowFinish d id fs gs m base mid)
    (site : ExplicitSite d depth 2 c a m fs gs f g x (.mk (.unary .neg (.mk (.int i) t)) u))
    (read : c.tyAtRec c.unit u = some (.bv true 8)) : g.ty = .bv true 8 := by
  obtain ⟨_,_,_,recorded⟩ := site.immediateType here selected ty (.record start decl finish) (by
    simp only [BodyLimits.Failure.immediate,BodyLimits.typed,_root_.Surface.Expr.sp,
      _root_.Surface.Expr.k,read])
  exact Option.some.inj (recorded.symm.trans read)

-- A tuple containing Nat cannot take the immediate shortcut.
-- Recover both the source type and the smaller value scan.
example {st b a m mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {τ : TypedTLA.Ty} {d depth k id fuel : Nat}
    {p args gs base s w raw result fs f g x e}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (finish : RowFinish d id fs gs m base mid)
    (site : ExplicitSite d depth k c a m fs gs f g x e)
    (target : g.ty = .tuple [.nat,.int]) (plain : c.wantAtRec c.unit e.sp = none) :
    ∃ src j, c.tyAtRec c.unit e.sp = some src ∧
      BodyLimits.conversion (ValueScan.scanCx c) e.sp 64 src (.tuple [.nat,.int]) = .ok () ∧
      k = j+2 ∧ BodyLimits.Scanned depth (ValueScan.scanCx c) j (.value e) := by
  rw [← target]
  exact site.nestedScan here selected ty (.record start decl finish) (by rw [target]; rfl) plain

-- A previously checked option of Nat still takes the nested
-- destination branch even though the stored type is identical.
example {c : Cx} {e : SExpr} {Φ : TypedTLA.FnTyEnv} {Γ : TypedTLA.TyEnv} {k : Nat}
    (plain : c.wantAtRec c.unit e.sp = none)
    (read : c.tyAtRec c.unit e.sp = some (.option .nat))
    (ready : BodyExpr.Ready k Φ Γ c e (.sum .bool .int)) :
    ∃ a, trDest (k+2) Φ Γ c (.option .nat) (.sum .bool .int) e = .ok a :=
  nestedDestination rfl plain read ready PartsAt.same

-- Under a map lookup, a set of optional range values needs a
-- sign check only at the payload of a present option.
example {c : Cx} {e : SExpr} {Φ : TypedTLA.FnTyEnv} {Γ : TypedTLA.TyEnv} {k : Nat}
    {lo hi : String} (plain : c.wantAtRec c.unit e.sp = none)
    (read : c.tyAtRec c.unit e.sp = some (.map .bool (.set (.option (.range lo hi)))))
    (ready : BodyExpr.Ready k Φ Γ c e (.map .bool (.set (.sum .bool .int)))) :
    ∃ a, trDest (k+2) Φ Γ c (.map .bool (.set (.option .nat)))
      (.map .bool (.set (.sum .bool .int))) e = .ok a :=
  nestedDestination rfl plain read ready
    (PartsAt.map (PartsAt.set (PartsAt.option (PartsAt.narrow (.inr ⟨_,_,rfl⟩)))))

-- The second projection receives the sign test. The first
-- projection contributes no condition to the accumulated list.
example {c : Cx} :
    PartsAt c 64 (.tuple [.bool,.int]) (.tuple [.bool,.nat])
      (Front.tupTy [.bool,.int]) := by
  apply PartsAt.tuple (by rfl)
  intro a b member σ layout
  simp at member
  rcases member with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact PartsAt.same
  · cases layout
    exact PartsAt.narrow (.inl rfl)

-- A successful comparison for any pair, including tuples of
-- collections, suffices once the child has the destination layout.
example {c sc : Cx} {src dst : Check.Ty} {τ : TypedTLA.Ty} {e : SExpr}
    {Φ : TypedTLA.FnTyEnv} {Γ : TypedTLA.TyEnv} {k : Nat}
    (nested : natNested dst = true) (plain : c.wantAtRec c.unit e.sp = none)
    (read : c.tyAtRec c.unit e.sp = some src)
    (layout : Front.lay c.st Front.layDepth dst = some τ)
    (checked : BodyLimits.conversion sc e.sp 64 src dst = .ok ())
    (ready : BodyExpr.Ready k Φ Γ c e τ) :
    ∃ a, trDest (k+2) Φ Γ c dst τ e = .ok a :=
  nestedDestination nested plain read ready (PartsAt.ofScan checked layout)

-- A successful declaration cannot contain a repeated field,
-- even when the second occurrence has a different type expression.
example {b z : Check.St} {fs : List Check.Field} {f g : _root_.Surface.FieldDecl}
    {middle : List _root_.Surface.FieldDecl} (same : f.name.text = g.name.text) :
    (Check.fields (f :: middle ++ [g])).run b ≠ .ok (fs,z) := by
  intro run
  obtain ⟨unique,names⟩ := fieldNames run
  rw [names] at unique
  simp [same] at unique

-- Nested generic field types may append more rows. The reservation
-- made before the field pass must still be present afterwards.
example {b z : Check.St} {i d unit : Nat} {name sub decls fs}
    (reserved : b.types[i]? = some ⟨name,.struct []⟩)
    (run : (Check.inDeclaration unit sub (declaredAt d decls)).run b = .ok (fs,z)) :
    z.types[i]? = some ⟨name,.struct []⟩ ∧ (fs.map (·.name)).Nodup := by
  obtain ⟨unique,_,rows⟩ := genericFieldNames run
  exact ⟨(rows i (Array.getElem?_eq_some_iff.mp reserved).1).trans reserved,unique⟩

-- The declaration selected after further type allocations must
-- agree with the first lookup in the freshly instantiated struct.
example {b z a m q : Check.St} {d depth k : Nat} {c : Cx}
    {key tys sp item unit id name fs gs f g x e}
    (miss : b.monoTypes.lookup (key,tys) = none)
    (found : b.genericStructs.get? key = some (item,unit))
    (run : (Check.instTysAt (d+1) key tys sp).run b = .ok (.def_ id,z))
    (later : BodyHistory.Pass.Tables z q)
    (decl : q.types[id]? = some ⟨name,.struct fs⟩)
    (site : ExplicitSite d depth k c a m fs gs f g x e) : f = g := by
  obtain ⟨eq,_,_,slot,names,_⟩ := freshStructNames miss found run
  cases eq
  cases (later.slot slot).symm.trans decl
  exact site.sameDeclaration names

-- Ordinary declarations and subsequent allocations determine
-- the exact field chosen by a later record update.
example {b m a z u v : Check.St} {id d depth k : Nat} {c : Cx}
    {row decls fields fs gs f g x e}
    (slot : b.types[id]? = some row)
    (checked : (Check.fields decls).run b = .ok (fields,m))
    (posted : (Check.setKind id (.struct fields)).run m = .ok ((),a))
    (later : BodyHistory.Pass.Tables a z)
    (decl : z.types[id]!.kind = .struct fs)
    (site : ExplicitSite d depth k c u v fs gs f g x e) : f = g := by
  have published : FieldOrigin a id := .ordinary slot checked posted (.refl _)
  exact site.sameDeclaration ((published.later later).names decl)

-- A specialization can be allocated while lowering the arguments.
-- A hit at that point uses the row published by that earlier run.
example {b z : Check.St} {id d : Nat} {key args sp item unit fs}
    (found : b.genericStructs.get? key = some (item,unit))
    (run : (Check.instGenericAt (d+2) key args sp).run b = .ok (.def_ id,z))
    (prior : ∀ {tys m}, (args.mapM (Check.tyAt (d+1))).run b = .ok (tys,m) →
      m.monoTypes.lookup (key,tys) = some (.def_ id) →
      ∃ a k u priorSpan, a.monoTypes.lookup (key,tys) = none ∧
        a.genericStructs.get? key = some (item,unit) ∧
        (Check.instTysAt (k+1) key tys priorSpan).run a = .ok (.def_ id,u) ∧
        BodyHistory.Pass.Tables u m)
    (decl : z.types[id]!.kind = .struct fs) : (fs.map (·.name)).Nodup := by
  apply FieldOrigin.names _ decl
  apply instGenericOrigin found run
  intro tys m lowered hit
  obtain ⟨a,k,u,_,miss,source,checked,tables⟩ := prior lowered hit
  exact .generic miss source checked tables

-- A cached struct needs no name-table registration or earlier
-- publication witness, even if the final row is a specialization.
example {g model st id name f fs}
    (history : BodyHistory.History g model st)
    (slot : st.types[id]? = some ⟨name,.struct (f :: fs)⟩) :
    FieldPublication id (f :: fs) ∧ f.name ∉ fs.map (·.name) := by
  have source := (checkedPublications history).record slot
  exact ⟨source,(List.nodup_cons.mp source.names).1⟩

-- The final ordinary table cannot contain two fields with the same
-- name, even when the two types differ and more fields follow.
example {g model st key id name label t u fs}
    (history : BodyHistory.History g model st)
    (hit : st.names.get? key = some (.def_ id))
    (row : st.types[id]? = some ⟨name,.struct (⟨label,t⟩ :: ⟨label,u⟩ :: fs)⟩) :
    False := by
  have unique := ordinaryNames history hit row
  simp at unique

-- Checking a generic field can allocate another struct. Updating
-- the reservation leaves the nested row's publication available.
example {b m z : Check.St} {i j name unit sub d decls fs gs}
    (checked : (Check.inDeclaration unit sub (declaredAt d decls)).run b = .ok (fs,m))
    (prior : PublishedRows m.types)
    (posted : (Check.setKind i (.struct fs)).run m = .ok ((),z))
    (inner : m.types[j]? = some ⟨name,.struct gs⟩) (other : i ≠ j) :
    FieldPublication j gs := by
  have written := PublishedRows.generic checked prior posted
  apply written.record (name := name)
  cases posted
  simp only [Array.getElem?_modify,ite_eq_right other,inner]

-- A named literal reads the selected payload at the path, regardless
-- of how many field expressions ran before the resolution write.
example {st b a u m mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {τ : TypedTLA.Ty} {raw result : Check.V}
    {d depth n fuel i : Nat} {t p args gs s w cs}
    (here : Visit rs (d+2) b (.mk (.struct p args gs none) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n (.value (.mk (.struct p args gs none) s)))
    (plain : c.wantAtRec c.unit s = none)
    (ty : raw = {ty := t}) (start : RowStart d p args b a)
    (ctor : (Check.resolveCtorAt d p w).run a = .ok (some (t,i),u))
    (ctors : (Check.variantCtors t).run u = .ok (cs,u))
    (rows : RowChecks d (cs.getD [])[i]!.fields u gs m)
    (note : (Check.noteRes p.span (.ctor t i)).run m = .ok ((),mid)) :
    ∃ id, t = .def_ id ∧
      c.literalCtor t (c.resAtRec c.unit p.span) = some (i,(cs.getD [])[i]!.fields) ∧
      ∃ k, n = k+2 ∧ RecordScan (depth-1) k c (cs.getD [])[i]!.fields gs none := by
  have payload := here.namedPayload selected start ctor ctors rows note
  obtain ⟨id,rfl⟩ := here.namedOwner selected scan ty payload
  have tag : raw.ty = .def_ id := by rw [ty]
  have lookup := (here.namedRead selected scan tag start ctor ctors rows note).2
  exact ⟨id,rfl,lookup,namedBudget plain (here.readDef selected trivial tag) lookup scan⟩

-- An empty named payload needs no child translation, including at
-- the two-unit boundary. The enclosing sum still comes from the visit.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty} {raw result : Check.V}
    {d fuel id i : Nat} {p args s w}
    (here : Visit rs (d+2) b (.mk (.struct p args [] none) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (ty : raw.ty = .def_ id)
    (read : c.resAtRec c.unit p.span = some (.ctor (.def_ id) i))
    (lookup : c.literalCtor (.def_ id) (c.resAtRec c.unit p.span) = some (i,[])) :
    BodyExpr.Ready 2 Φ Γ c (.mk (.struct p args [] none) s) τ := by
  obtain ⟨_,ts,fields,_,finish⟩ := here.namedLayout (Φ := Φ) selected plain ty read lookup
  cases fields
  exact finish (k := 0) .nil

-- All written payloads use the smaller induction, including when
-- their source order differs from the constructor declaration.
example {st b a u m mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty} {raw result : Check.V}
    {d depth n fuel id i : Nat} {p args gs s w cs}
    (here : Visit rs (d+2) b (.mk (.struct p args gs none) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n (.value (.mk (.struct p args gs none) s)))
    (smaller : SmallerValues rs Φ Γ c (d+1))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (ctor : (Check.resolveCtorAt d p w).run a = .ok (some (.def_ id,i),u))
    (ctors : (Check.variantCtors (.def_ id)).run u = .ok (cs,u))
    (rows : RowChecks d (cs.getD [])[i]!.fields u gs m)
    (complete : CompleteRow (cs.getD [])[i]!.fields gs)
    (note : (Check.noteRes p.span (.ctor (.def_ id) i)).run m = .ok ((),mid))
    (written : AllExplicit gs) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs none) s) τ :=
  here.namedReady selected plain fits scan smaller ty start ctor ctors rows complete note (.inl written)

-- Ordinary positional payloads are also addressable by field name.
-- Check the actual map at declaration depth, including multi-digit keys.
example {b z : Check.St} {ts : List _root_.Surface.TypeExpr} {fs : List Check.Field}
    (run : ((ts.zip (List.range ts.length)).mapM fun (pair : _root_.Surface.TypeExpr × Nat) => do
      return (⟨toString pair.2, ← Check.ty pair.1⟩ : Check.Field)).run b = .ok (fs,z)) :
    (fs.map (·.name)).Nodup :=
  payloadNames (p := .positional ts) (d := _root_.Surface.checkDepth) run

-- A constructor selected by index after specialization retains
-- field uniqueness even when its type arguments allocate more rows.
example {b z : Check.St} {unit sub depth owner decls cs} {i : Nat} {ctor : Check.Ctor}
    (run : (Check.inDeclaration unit sub (specializedCtors depth owner decls)).run b =
      .ok (cs,z))
    (slot : cs[i]? = some ctor) : (ctor.fields.map (·.name)).Nodup := by
  obtain ⟨_,_,_,_,checked,_⟩ := declarationRun run
  exact specializedNames checked _ (List.mem_of_getElem? slot)

-- The ordinary loop registers each index before publishing the row.
example {b z : Check.St} {owner id cs} {decls : List _root_.Surface.CtorDecl}
    (run : (forIn (decls.zip (List.range decls.length)) [] (ordinaryCtor owner id)).run b =
      .ok (cs,z)) : DistinctPayloads cs :=
  ordinaryPayloadNames run

-- A duplicate label in any one published constructor contradicts
-- the recorded checker run, even if the two field types differ.
example {g model st owner tag label t u fs} {id i : Nat} {cs : List Check.Ctor}
    (history : BodyHistory.History g model st)
    (slot : st.types[id]? = some ⟨owner,.variant cs⟩)
    (hit : cs[i]? = some (⟨tag,⟨label,t⟩ :: ⟨label,u⟩ :: fs⟩ : Check.Ctor)) : False := by
  have names := (checkedPublications history).variant slot _ (List.mem_of_getElem? hit)
  simp at names

-- Any admitted shorthand at zero path fuel must resolve locally.
example {c : Cx} {depth fs gs base} {x : Ident}
    (scan : RecordScan depth 0 c fs gs base) (mem : (x,none) ∈ gs) :
    ∃ name, c.resAtRec c.unit x.span = some (.local_ name) := by
  rcases (scan.shortResolution mem).2 with localHit | ⟨_,_,_,fuel⟩
  · exact localHit
  · omega

-- A receiver shorthand survives later overrides and a checked spread.
example {st b a m mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {τ : TypedTLA.Ty} {raw result : Check.V}
    {d depth k fuel id : Nat} {p args rest s w fs t info spread pos}
    (here : Visit rs (d+2) b
      (.mk (.struct p args ((⟨"self",pos⟩,none)::rest) (some spread)) s)
      w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : RecordScan depth k c fs ((⟨"self",pos⟩,none)::rest) (some spread))
    (start : RowStart d p args b a) (decl : a.types[id]!.kind = .struct fs)
    (rows : RowChecks d fs a ((⟨"self",pos⟩,none)::rest) m)
    (finish : RowFinish d id fs ((⟨"self",pos⟩,none)::rest) m (some spread) mid)
    (seen : (b.body.scopes.findSome? fun sc => sc.lookup "self") = some (t,info)) :
    c.resAtRec c.unit pos = some (.local_ "self") :=
  here.shortLocal (x := ⟨"self",pos⟩) selected scan (.record start decl finish) rows (.head _) seen

-- A shorthand after an arbitrary prefix uses the registry available
-- before the row. It has a path run and no expression visit of its own.
example {a u v : Check.St} {fs gs d t raw} {x : Ident}
    (registered : BodyStmt.Guard.Registry a)
    (earlier : RowChecks (d+1) fs a gs u)
    (path : (Check.pathExprAt (d+1) ⟨[x],x.span⟩ (some t)).run u = .ok (raw,v))
    (absent : (u.body.scopes.findSome? fun sc => sc.lookup x.text) = none) :
    OtherRun d u ⟨[x],x.span⟩ raw v ∨ NullaryRun u v x.span raw.ty := by
  apply (pathAlternatives (registryLater registered earlier.tables) path).resolve_left
  rintro ⟨y,_,_,seg,seen⟩
  cases List.cons.inj seg |>.1
  rw [absent] at seen
  contradiction

-- A free shorthand supplies a constructor slot without taking a tag,
-- a layout table or a positive fuel premise from the caller.
example {st b a m mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ σ : TypedTLA.Ty} {raw result : Check.V}
    {d depth k fuel id j : Nat} {p args gs s w fs base} {x : Ident} {f : Check.Field}
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : RecordScan depth k c fs gs base)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (rows : RowChecks d fs a gs m)
    (found : gs.find? (·.1.text == f.name) = some (x,none))
    (first : fs.find? (·.name == x.text) = some f) (layout : c.lay f.ty = .ok σ)
    (absent : (b.body.scopes.findSome? fun sc => sc.lookup x.text) = none)
    (free : c.locals.lookup f.name = none) :
    ∃ term, Families.Records.Slot k c gs (none : Option (Tm Φ Γ (Front.tupTy [σ]))) f σ j term := by
  have mem := List.mem_of_find?_eq_some found
  obtain ⟨t,i,pts,hit,_,rfl,types,index⟩ :=
    here.shortConstructor selected scan route rows mem first layout absent
  exact Short.slot here.frame.scope found (.constructorName free hit types index) (scan.shortRoom mem)

-- A constructor override still reads the same tag under the base binder.
example {b : Check.St} {c : Cx} {fs gs} {f : Check.Field} {x : Ident} {σ : TypedTLA.Ty}
    (shorts : RowShorts b c fs gs) (mem : f ∈ fs)
    (first : fs.find? (·.name == f.name) = some f)
    (found : gs.find? (·.1.text == f.name) = some (x,none))
    (layout : c.lay f.ty = .ok σ)
    (absent : (b.body.scopes.findSome? fun sc => sc.lookup f.name) = none) :
    ∃ t i, c.deeper.resAtRec c.deeper.unit x.span = some (.ctor t i) := by
  cases shorts.deeper mem first found layout with
  | localName visible => rw [absent] at visible; contradiction
  | constructorName _ hit => exact ⟨_,_,hit⟩

-- The state argument may be a receiver or an explicit parameter.
-- Even under a deeper binder, no absent source name can select a local.
example {g : Graph} {model : String} {st b : Check.St} {rs : BodyLimits.RequestRoots st}
    {act root} {c : Cx} {name : String}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (entry : BodyEntry.Entry rs act root b c)
    (absent : (b.body.scopes.findSome? fun sc => sc.lookup name) = none) :
    c.deeper.locals.lookup name = none :=
  ReflectsLocals.root hc selected entry name absent

-- Absence after a predicate let holds at the checked RHS of the next one.
example {st b z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d p ann e sp ss tail n Γ c w} {name : String}
    (selected : BodyLimits.roots st = .ok rs)
    (site : BodyStmt.StmtReached rs false d b (.let_ p ann e sp :: ss) tail n Γ c)
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,z))
    (absent : BodyBindings.visible z name = none) :
    c.locals.lookup name = none :=
  (predicateLocals selected site).annotation read name absent

-- A free shorthand below a computed base cannot select the base temporary.
example {st b : Check.St} {rs : BodyLimits.RequestRoots st}
    {Γ c d e w n} {name : String}
    (path : ValuePath rs Γ c d b e w n) (selected : BodyLimits.roots st = .ok rs)
    (actions : ∀ {i a xs ret k Δ next}, BodyStmt.StmtReached rs true i a xs ret k Δ next →
      b.body = a.body → c.locals = next.locals → ReflectsLocals a next)
    (absent : BodyBindings.visible b name = none) : c.deeper.locals.lookup name = none :=
  path.localAgreement selected actions name absent

-- Internal tuple slots participate in the same lookup order as source names.
example {b z : Check.St} {d p ann e sp Γ c n cost Δ next}
    (plain : b.structLets = false)
    (head : (Check.stepStmtAt (d+1) (.let_ p ann e sp)).run b = .ok ((),z))
    (move : BodyStmt.Move Γ c n z true (.let_ p ann e sp) cost Δ next)
    (absent : BodyBindings.visible z "(tuple)" = none) :
    next.locals.lookup "(tuple)" = c.locals.lookup "(tuple)" := by
  rcases (actionLetLocal plain head move absent).2 with same | ⟨bad,_⟩
  · exact same
  contradiction

-- With no step spelling, a free name can first disagree only at require let.
example {st b : Check.St} {rs : BodyLimits.RequestRoots st}
    {Γ c d e w n} {name : String}
    (path : ValuePath rs Γ c d b e w n) (selected : BodyLimits.roots st = .ok rs)
    (ordinary : name ≠ "(step)") (absent : BodyBindings.visible b name = none)
    (hit : c.locals.lookup name ≠ none) :
    ∃ tail i a p rhs sp ss k Δ next,
      BodyStmt.StmtPath rs tail true (i+1) a (.requireLet p rhs sp :: ss) k Δ next := by
  obtain ⟨_,_,_,stmt,_,_,_,_,_,_,_,_,parent,_,_,_,_,_,kind⟩ :=
    path.localConflict selected absent hit
  cases stmt with
  | requireLet => exact ⟨_,_,_,_,_,_,_,_,_,_,parent⟩
  | require => exact False.elim kind
  | let_ => exact (ordinary kind.1).elim

-- A guard before later shadowing uses the pattern type at its own slot.
example {g : Graph} {model : String} {st b u z : Check.St} {rs : BodyLimits.RequestRoots st}
    {tail d p e sp ss n Γ c v pat t}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (path : BodyStmt.StmtPath rs tail true (d+1) b (.requireLet p e sp :: ss) n Γ c)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (checked : (Check.patternAt d p v.ty none).run u = .ok (pat,z))
    (read : c.checkTy e.sp = .ok t) :
    BodyStmt.Guard.Lookups (BodyStmt.scanCx c) d u p t := by
  rw [guardPrefixRead hc selected scan path expr read]
  exact (guardPrefixLookups hc selected scan path expr checked).1

-- A short guard path may be a tag or an introduced name. Neither
-- interpretation changes the lookup of an absent name in a later field.
example {a c : Cx} {b u z : Check.St} {d n path s t pat τ Φ v}
    {r : PRes Φ} {name : String}
    (prior : GuardLocals b u c a)
    (checked : (Check.patternAt (d+1) (.mk (.path path) s) t none).run u = .ok (pat,z))
    (sites : BodyStmt.Guard.Lookups a (d+1) u (.mk (.path path) s) t)
    (layout : Front.lay a.st Front.layDepth t = some τ)
    (matched : matchPat .testing (n+1) a.deeper (.mk (.path path) s) t τ v = .ok r)
    (absent : BodyBindings.visible z name = none) :
    r.cx.locals.lookup name = c.locals.lookup name := by
  have step := guardPathLocals (c := a.deeper) checked sites rfl rfl layout matched
  have next : GuardLocals u z a r.cx := step
  exact (prior.trans next name absent).2

-- A nested tuple and the next sibling share the checker and translator
-- states left by the first component.
example {a c : Cx} {b z : Check.St} {d n ps s q sp cs t pat τ Φ v} {r : PRes Φ}
    (child : GuardLocalStep a d)
    (checked : (Check.patternAt (d+1) (.mk (.tuple [.mk (.tuple ps) s,q]) sp)
      (.tuple [.tuple cs,t]) none).run b = .ok (pat,z))
    (sites : BodyStmt.Guard.Lookups a (d+1) b (.mk (.tuple [.mk (.tuple ps) s,q]) sp)
      (.tuple [.tuple cs,t]))
    (same : c.st = a.st) (unit : c.unit = a.unit)
    (layout : Front.lay a.st Front.layDepth (.tuple [.tuple cs,t]) = some τ)
    (matched : matchPat .testing (n+1) c (.mk (.tuple [.mk (.tuple ps) s,q]) sp)
      (.tuple [.tuple cs,t]) τ v = .ok r) :
    GuardLocals b z c r.cx :=
  guardTupleLocals child checked sites same unit layout matched

-- The generated payload variable is not a new source binding, even
-- when the payload itself is destructured by a tuple.
example {a c : Cx} {b z : Check.St} {d n path ps s sp t pat τ Φ v} {r : PRes Φ}
    (child : GuardLocalStep a d)
    (checked : (Check.patternAt (d+1) (.mk (.positional path [.mk (.tuple ps) s]) sp)
      t none).run b = .ok (pat,z))
    (sites : BodyStmt.Guard.Lookups a (d+1) b (.mk (.positional path [.mk (.tuple ps) s]) sp) t)
    (same : c.st = a.st) (unit : c.unit = a.unit)
    (layout : Front.lay a.st Front.layDepth t = some τ)
    (matched : matchPat .testing (n+1) c (.mk (.positional path [.mk (.tuple ps) s]) sp)
      t τ v = .ok r) (absent : BodyBindings.visible z "(tuple)" = none) :
    r.cx.locals.lookup "(tuple)" = c.locals.lookup "(tuple)" :=
  (guardPositionalLocals child checked sites same unit layout matched "(tuple)" absent).2

-- The first named field is shorthand. The second is explicitly tested.
-- The checker visits both in that order even if their slot indices decrease.
example {b z : Check.St} {k : Check.Ctor} {d acc last} {x y : Ident} {q : _root_.Surface.Pattern}
    (checked : (forIn [(x,none),(y,some q)] acc (BodyStmt.Guard.visitNamed d k)).run b =
      .ok (last,z)) :
    ∃ pats, (BodyStmt.Guard.checkList d (BodyStmt.Guard.namedSites k.fields
      [(x,none),(y,some q)])).run b = .ok (pats,z) :=
  namedGuardChecks checked

-- A real action path can no longer produce a first conflict at a
-- matching guard, including guards with nested named patterns.
example {g : Graph} {model : String} {st : Check.St} {rs : BodyLimits.RequestRoots st}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ()) :
    ¬ LocalConflict rs "(tuple)" := by
  intro bad
  have eq := (bad.step hc selected scan).1
  contradiction

-- A declared field with the internal tuple spelling can also resolve
-- a free constructor. No prior translator lookup is needed.
example {st b : Check.St} {rs : BodyLimits.RequestRoots st}
    {d e w raw mid result after fuel Γ c τ} {f : Check.Field}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (absent : BodyBindings.visible b f.name = none) (name : f.name = "(tuple)") :
    DirectShort b c f :=
  here.freeShort selected absent (by rw [name]; decide)

-- A protected input of an action let retains ordinary name resolutions
-- without knowing how the target classified the call.
example {g : Graph} {model : String} {st b u : Check.St} {rs : BodyLimits.RequestRoots st}
    {tail d p ann e sp ss n Γ c x} {sc : BodyLimits.ScanCx}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail true d b (.let_ p ann e sp :: ss) n Γ c)
    (ctx : sc.toCx = BodyStmt.scanCx c)
    (site : BodyLayout.StatementSlot.Inside d true b (.let_ p ann e sp) x u)
    (off : (u.inMono || u.synthetic) = false) :
    BodyLayout.NoOverlap sc u :=
  (actionSaved hc selected path ctx site).noShadow off

-- The second method receiver visit is recoverable even if boundKey succeeded.
example {g : Graph} {model : String} {st b z : Check.St} {rs : BodyLimits.RequestRoots st}
    {tail d ss n Γ c} {sc : BodyLimits.ScanCx} {x : SExpr} {f args s}
    {p ann sp w u m}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail true (d+1) b (.let_ p ann (.mk (.method x f args) s) sp :: ss) n Γ c)
    (ctx : sc.toCx = BodyStmt.scanCx c)
    (head : (Check.stepStmtAt (d+1) (.let_ p ann (.mk (.method x f args) s) sp)).run b = .ok ((),z))
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,u))
    (probe : (Check.actionCallAt d (.mk (.method x f args) s)).run u = .ok (none,m)) :
    ∃ i a r t, (Check.exprAt i x none).run a = .ok (r,t) ∧ a.cur = sc.unit ∧
      BodyHistory.Pass.During t sc.st ∧
      ((BodyLayout.Saved sc t x.sp ∧ BodyLimits.typed sc x.sp = some r.ty) ∨
        sc.st.monoClash.contains (sc.key,sc.unit,x.sp.lo,x.sp.hi) = true) :=
  (negativeInput hc selected path ctx head read probe rfl).receiver.root

-- A final action let checks the receiver's recording. No
-- separate receiver scan or assumption that its type survived is needed.
example {g : Graph} {model : String} {st b z : Check.St} {rs : BodyLimits.RequestRoots st}
    {tail d n Γ c} {x : SExpr} {f : Ident} {args s key ps t}
    {p ann sp w u m}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail true (d+1) b (.let_ p ann (.mk (.method x f args) s) sp :: []) (n+2) Γ c)
    (passed : BodyLimits.scan st = .ok ())
    (head : (Check.stepStmtAt (d+1) (.let_ p ann (.mk (.method x f args) s) sp)).run b = .ok ((),z))
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,u))
    (probe : (Check.actionCallAt d (.mk (.method x f args) s)).run u = .ok (none,m))
    (hit : c.resAtRec c.unit f.span = some (.fn key))
    (sig : c.st.callables.get? key = some (.action ps t)) :
    ∃ i a r v, (Check.exprAt i x none).run a = .ok (r,v) ∧
      c.tyAtRec c.unit x.sp = some r.ty := by
  obtain ⟨_,sc,ctx,i,a,r,v,second,_,_,_,typed⟩ :=
    negativeReceiverType hc selected path passed head read probe hit sig
  rw [ctx] at typed
  exact ⟨i,a,r,v,second,typed⟩

-- Choice syntax cannot add an invisible step alias.
example {b z : Check.St} {c : Cx} {x : Ident} {path pat ann e sp d}
    (draw : BodyStmt.Draw (.mk (.path ⟨[x],path⟩) pat) e)
    (head : (Check.stepStmtAt (d+1)
      (.let_ (.mk (.path ⟨[x],path⟩) pat) ann e sp)).run b = .ok ((),z))
    (prior : BodyBindings.visible b "(step)" = none → c.locals.lookup "(step)" = none)
    (absent : BodyBindings.visible z "(step)" = none) :
    (c.bind x.text).locals.lookup "(step)" = none := by
  obtain ⟨before,same⟩ := choiceLocal (c := c) draw head absent
  exact same.trans (prior before)

-- Generic action dispatch reads the path, even if the callee and
-- enclosing call spans differ from it.
example {c : Cx} {q ts member loc args s key recv actual fn unit ps t}
    (called : calledAction c (.mk (.call (.mk (.genericPath q ts (some member)) loc) args) s) =
      some (key,recv,actual))
    (sig : actionOf c key = .ok (fn,unit,ps,t)) :
    c.resAtRec c.unit q.span = some (.fn key) := by
  obtain ⟨_,_,site,read⟩ := boundRead called sig
  cases site
  exact read

-- Even a nullary generic constructor or function must record a
-- resolution distinct from the selected action.
example {st b z : Check.St} {rs : BodyLimits.RequestRoots st}
    {key ps t d q ts mem loc w s v}
    (selected : BodyLimits.roots st = .ok rs)
    (action : st.callables.get? key = some (.action ps t))
    (run : (Check.callExprAt (d+1) (.mk (.genericPath q ts (some mem)) loc) [] w s).run b =
      .ok (v,z)) (later : BodyHistory.Pass.During z st) :
    ∃ a r, r ≠ Check.Res.fn key ∧ (Check.noteRes q.span r).run a = .ok ((),z) := by
  have unique := BodyHistory.Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  obtain ⟨a,r,_,ne,note⟩ := ValueDispatch.generic unique.order action run later
  exact ⟨a,r,ne,note⟩

-- A repeated generic call cannot resolve to a selected action at its
-- path span, independently of the call's type arguments.
example {sc : BodyLimits.ScanCx} {rs : BodyLimits.RequestRoots sc.st}
    {q ts mem loc args s key ps t}
    (selected : BodyLimits.roots sc.st = .ok rs)
    (input : BodyLayout.StatementSlot.ProbedValue sc
      (.mk (.call (.mk (.genericPath q ts (some mem)) loc) args) s))
    (clear : BodyStmt.Calls.Clear sc q.span)
    (hit : sc.resAtRec sc.unit q.span = some (.fn key)) :
    sc.st.callables.get? key ≠ some (.action ps t) :=
  fun action => genericAgreement selected input clear action hit

-- The dispatch split has no generic branch and preserves the exact
-- span whose resolution can conflict with the checker.
example {g : Graph} {model : String} {st : Check.St} {rs : BodyLimits.RequestRoots st}
    (bad : LocalConflict rs "(step)") (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    ∃ sc : BodyLimits.ScanCx, ∃ e pos key,
      (BodyLimits.Failure.keySite e = some pos ∧
        sc.resAtRec sc.unit pos = some (.fn key)) ∧
      (BodyLimits.Failure.inherited sc e = false ∧ ¬
        ∃ p ts mem loc args s, e = .mk (.call (.mk (.genericPath p ts (some mem)) loc) args) s) := by
  obtain ⟨sc,_,_,e,pos,_,key,_,_,shape,veto,hit,_⟩ := bad.remaining hc selected passed
  refine ⟨sc,e,pos,key,⟨?_,hit⟩,veto,?_⟩
  · rcases shape with ⟨_,_,_,rfl,rfl⟩ | ⟨_,_,_,rfl,rfl⟩ <;> rfl
  rintro ⟨_,_,_,_,_,_,rfl⟩
  rcases shape with ⟨_,_,_,eq,_⟩ | ⟨_,_,_,eq,_⟩ <;> cases eq

-- An ordinary name needs no extra lookup or write premise.
example {sc : BodyLimits.ScanCx} {rs : BodyLimits.RequestRoots sc.st}
    {q loc args s key ps t}
    (selected : BodyLimits.roots sc.st = .ok rs)
    (input : BodyLayout.StatementSlot.ProbedValue sc (.mk (.call (.mk (.path q) loc) args) s))
    (clear : BodyStmt.Calls.Clear sc q.span)
    (action : sc.st.callables.get? key = some (.action ps t))
    (name : Check.pathText q = "lookup") :
    sc.resAtRec sc.unit q.span ≠ some (.fn key) := by
  apply directAgreement selected input clear action
  · change ["maps","enabled","steps_to"].contains (Check.pathText q) = false
    rw [name]; rfl
  all_goals rw [name]; decide

-- A fallback may have a different key from the primary method.
example {st b z : Check.St} {rs : BodyLimits.RequestRoots st}
    {key k ps t d r f args s v}
    (selected : BodyLimits.roots st = .ok rs)
    (action : st.callables.get? key = some (.action ps t))
    (run : (Check.selfCallAt d r f k args s).run b = .ok (some v,z))
    (later : BodyHistory.Pass.During z st) : k ≠ key := by
  have unique := BodyHistory.Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  obtain ⟨_,_,ne,_⟩ := ValueDispatch.selfCall unique.order action run later
  exact fun eq => ne (congrArg Check.Res.fn eq)

-- Primary method lookup or a successful fallback must write at the
-- member, even when the definition lookup first instantiates a type.
example {st b z u a : Check.St} {rs : BodyLimits.RequestRoots st}
    {d x f args s v r dn key ps t}
    (selected : BodyLimits.roots st = .ok rs)
    (action : st.callables.get? key = some (.action ps t))
    (run : (Check.methodExprAt (d+1) x f args s).run b = .ok (v,z))
    (later : BodyHistory.Pass.During z st)
    (receiver : (Check.exprAt d x none).run b = .ok (r,u))
    (definition : (Check.defKey?At d r.ty).run u = .ok (some dn,a)) :
    ∃ start entry, entry ≠ Check.Res.fn key ∧
      (Check.noteRes f.span entry).run start = .ok ((),z) := by
  have unique := BodyHistory.Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  rcases ValueDispatch.primary unique.order action run later with
    ⟨_,_,_,ne,note⟩ | ⟨_,_,_,visit,miss⟩
  · exact ⟨_,_,ne,note⟩
  rw [receiver] at visit
  cases visit
  rw [definition] at miss
  cases miss

-- The miss concerns the committed receiver type at the second visit.
example {sc : BodyLimits.ScanCx} {rs : BodyLimits.RequestRoots sc.st}
    {x f args s key ps t ty}
    (selected : BodyLimits.roots sc.st = .ok rs)
    (input : BodyLayout.StatementSlot.ProbedValue sc (.mk (.method x f args) s))
    (clear : BodyStmt.Calls.Clear sc f.span)
    (action : sc.st.callables.get? key = some (.action ps t))
    (hit : sc.resAtRec sc.unit f.span = some (.fn key))
    (accepted : BodyLimits.site sc x.sp = .ok ())
    (typed : BodyLimits.typed sc x.sp = some ty) :
    ∃ i u m, (Check.defKey?At i ty).run u = .ok (none,m) := by
  obtain ⟨i,_,_,u,m,_,miss,_,read⟩ := methodMiss selected input clear action hit accepted
  rw [Option.some.inj (typed.symm.trans read)]
  exact ⟨i,u,m,miss⟩

-- Option has a definition key even though it is represented separately
-- from nominal types. The scan supplies the receiver site check.
example {g : Graph} {model : String} {sc : BodyLimits.ScanCx}
    {rs : BodyLimits.RequestRoots sc.st} {x f args s ps t key n inner}
    (hc : Check.checkModel g model true = .ok sc.st)
    (selected : BodyLimits.roots sc.st = .ok rs)
    (input : BodyLayout.StatementSlot.ProbedValue sc (.mk (.method x f args) s))
    (clear : BodyStmt.Calls.Clear sc f.span)
    (action : sc.st.callables.get? key = some (.action ps t))
    (scan : BodyLimits.Failure.visit 1000 sc (n+2) (.action (.mk (.method x f args) s)) = .ok ())
    (option : BodyLimits.typed sc x.sp = some (.option inner)) :
    sc.resAtRec sc.unit f.span ≠ some (.fn key) :=
  primaryAgreement (d := 998) hc selected input clear action scan (.inr ⟨_,option⟩)

-- A remaining method conflict must have a recorded non-nominal type,
-- even if the receiver was checked twice.
example {g : Graph} {model : String} {st : Check.St} {rs : BodyLimits.RequestRoots st}
    (bad : LocalConflict rs "(step)") (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    (∃ sc : BodyLimits.ScanCx, ∃ q loc args s,
      Check.pathText q ∈ ["Some","Option::Some","Rational::new","Rational::from_int"] ∧
      BodyLayout.StatementSlot.ProbedValue sc (.mk (.call (.mk (.path q) loc) args) s)) ∨
    (∃ sc : BodyLimits.ScanCx, ∃ x f args s ty,
      BodyLayout.StatementSlot.ProbedValue sc (.mk (.method x f args) s) ∧
      BodyLimits.typed sc x.sp = some ty ∧ (∀ id, ty ≠ .def_ id) ∧ (∀ t, ty ≠ .option t)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,shape,_,_,_,_,input,_⟩ := bad.special hc selected passed
  rcases shape with ⟨_,_,_,rfl,_,names⟩ | ⟨_,_,_,_,rfl,_,typed,rest⟩
  · exact .inl ⟨_,_,_,_,_,names,input⟩
  exact .inr ⟨_,_,_,_,_,_,input,typed,rest⟩

-- A string receiver is refused at its own type site, even for
-- a method dispatched to a declared action.
example {g : Graph} {model : String} {sc : BodyLimits.ScanCx}
    {rs : BodyLimits.RequestRoots sc.st} {x f args s ps t key n}
    (hc : Check.checkModel g model true = .ok sc.st)
    (selected : BodyLimits.roots sc.st = .ok rs)
    (hit : sc.resAtRec sc.unit f.span = some (.fn key))
    (action : sc.st.callables.get? key = some (.action ps t))
    (scan : BodyLimits.Failure.visit 1000 sc (n+2) (.action (.mk (.method x f args) s)) = .ok ()) :
    BodyLimits.typed sc x.sp ≠ some .str := by
  intro typed
  obtain ⟨σ,layout⟩ := methodReceiverLayout (d := 998) hc selected hit action scan typed
  change none = some σ at layout
  cases layout

-- The checker starts the value pass after the probe in ordinary mode.
example {g : Graph} {model : String} {st : Check.St} {rs : BodyLimits.RequestRoots st}
    (bad : LocalConflict rs "(step)") (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    ∃ d b a e w v z, (Check.actionCallAt d e).run b = .ok (none,a) ∧
      (Check.exprAt d e w).run a = .ok (v,z) ∧ a.staticOnly = false := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,input,_⟩ := bad.ordinaryDispatch hc selected passed
  obtain ⟨_,_,_,_,_,_,test,expr,mode,_⟩ := input
  exact ⟨_,_,_,_,_,_,_,test,expr,mode⟩

-- The scanner must veto an inherited action at a unary modifier.
example {c : Cx} {x : SExpr} {f : Ident} {arg : _root_.Surface.Arg} {s : Span}
    (typed : BodyLimits.typed c x.sp = some (.bv false 8)) (name : f.text = "wrapping_add") :
    BodyLimits.Failure.inherited c (.mk (.method x f [arg]) s) = true :=
  Recognized.modifier (name := "wrapping_add") (by decide +kernel) typed name rfl

-- Only the ordinary branch can run. The static arm is arbitrary.
example {st : Check.St} {key : String} {f : Ident} {args d s b w}
    {static : Check.M Check.V} (name : f.text = "to_int") :
    Builtin.Checks st key (.bv b w) f args (do
      if (← get).staticOnly then static
      else
        let _ ← Check.callArgsAt d args [] f.text s
        pure { ty := .int }) := by
  apply Builtin.Checks.read
  intro a off
  simp only [off,Bool.false_eq_true,↓reduceIte]
  apply Builtin.Checks.builtin
  rw [name]
  exact Recognized.toInt

-- A successful value check with no intrinsic veto must have written
-- a distinct resolution after the receiver's definition lookup.
example {st b a u z : Check.St} {c : Cx} {x : SExpr} {f : Ident} {args s d r v key ps t}
    (unique : st.callableOrder.Nodup)
    (action : st.callables.get? key = some (.action ps t))
    (run : (Check.methodExprAt (d+1) x f args s).run b = .ok (v,z))
    (recv : (Check.exprAt d x none).run b = .ok (r,u))
    (miss : (Check.defKey?At d r.ty).run u = .ok (none,a))
    (off : b.staticOnly = false) (later : BodyHistory.Pass.During z st)
    (layout : ∃ σ, Front.lay st Front.layDepth r.ty = some σ)
    (typed : BodyLimits.typed c x.sp = some r.ty)
    (veto : BodyLimits.Failure.inherited c (.mk (.method x f args) s) = false) :
    ∃ p q, q ≠ Check.Res.fn key ∧ (Check.noteRes f.span q).run p = .ok ((),z) := by
  rcases builtinMethod unique action run recv miss off later layout with ok | ⟨_,_,_,ne,note⟩
  · rw [ok typed rfl rfl] at veto
    contradiction
  exact ⟨_,_,ne,note⟩

-- At the bound-action budget the negative probe alone supplies ordinary
-- mode. No nominal type or definition lookup is assumed by the control.
example {sc : BodyLimits.ScanCx} {rs : BodyLimits.RequestRoots sc.st}
    {g model n key ps t x f args s}
    (hc : Check.checkModel g model true = .ok sc.st)
    (selected : BodyLimits.roots sc.st = .ok rs)
    (input : OrdinaryProbe sc (.mk (.method x f args) s))
    (clear : BodyStmt.Calls.Clear sc f.span)
    (action : sc.st.callables.get? key = some (.action ps t))
    (scan : BodyLimits.Failure.visit 1000 sc (n+2) (.action (.mk (.method x f args) s)) = .ok ()) :
    sc.resAtRec sc.unit f.span ≠ some (.fn key) :=
  methodAgreement (d := 998) hc selected input clear action scan

-- The first discrepancy must still expose a direct path with an
-- action resolution. A method or generic callee cannot witness it.
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {name g model}
    (bad : LocalConflict rs name) (hc : Check.checkModel g model true = .ok st)
    (roots : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    ∃ sc : BodyLimits.ScanCx, sc.st = st ∧ ∃ p : _root_.Surface.Path, ∃ loc args s key,
      OrdinaryProbe sc (.mk (.call (.mk (.path p) loc) args) s) ∧
      sc.resAtRec sc.unit p.span = some (.fn key) := by
  obtain ⟨sc,state,_,p,loc,args,s,key,_,_,_,hit,_,_,input,_⟩ := bad.directOnly hc roots passed
  exact ⟨sc,state,p,loc,args,s,key,input,hit⟩

-- Both rational spellings and contextual Some must record a resolution.
example {st b z : Check.St} {p : _root_.Surface.Path} {d loc args w s v key ps t}
    (unique : st.callableOrder.Nodup)
    (action : st.callables.get? key = some (.action ps t))
    (off : b.staticOnly = false)
    (kind : Check.pathText p = "Rational::new" ∨ Check.pathText p = "Rational::from_int" ∨
      (Check.pathText p = "Some" ∧ ∃ inner, w = some (Check.Ty.option inner)))
    (run : (Check.callExprAt (d+1) (.mk (.path p) loc) args w s).run b = .ok (v,z))
    (later : BodyHistory.Pass.During z st) :
    ∃ a r, r ≠ Check.Res.fn key ∧ (Check.noteRes p.span r).run a = .ok ((),z) := by
  have other : Check.pathText p ≠ "maps" ∧ Check.pathText p ≠ "enabled" ∧
      Check.pathText p ≠ "steps_to" := by
    rcases kind with eq | eq | ⟨eq,_⟩ <;> rw [eq] <;> decide
  rcases ValueDispatch.directOrdinary unique action off other.1 other.2.1 other.2.2 run later with
    ⟨names,absent,_⟩ | ⟨a,r,_,ne,note⟩
  · rcases kind with eq | eq | ⟨_,inner,eq⟩
    · rw [eq] at names; simp at names
    · rw [eq] at names; simp at names
    exact (absent inner eq).elim
  exact ⟨a,r,ne,note⟩

-- Preserve the payload check's actual end point even if the subsequent
-- expression recording changes the state again.
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {name g model}
    (bad : LocalConflict rs name) (hc : Check.checkModel g model true = .ok st)
    (roots : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    ∃ p : _root_.Surface.Path, ∃ loc x s i a w y raw out,
      Check.pathText p ∈ ["Some","Option::Some"] ∧
      (Check.exprAt i x none).run a = .ok (y,out) ∧
      (Check.exprBodyAt (i+2) (.mk (.call (.mk (.path p) loc) [.mk none x]) s) w).run a =
        .ok (raw,out) := by
  obtain ⟨_,_,p,loc,x,s,_,_,_,names,_,_,_,_,_,a,w,_,_,i,y,raw,out,_,_,_,payload,_,body⟩ :=
    bad.inferredOnly hc roots passed
  exact ⟨p,loc,x,s,i,a,w,y,raw,out,names,payload,body⟩

-- A first conflict would leave even the path's own resolution absent
-- at the value exit if the protected slot starts empty and the payload
-- does not use that slot.
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {name g model}
    (bad : LocalConflict rs name) (hc : Check.checkModel g model true = .ok st)
    (roots : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    ∃ (p : _root_.Surface.Path) (loc : Span) (x : SExpr) (s : Span), ∃ d b a w v z,
      let e : SExpr := .mk (.call (.mk (.path p) loc) [.mk none x]) s
      (Check.actionCallAt d e).run b = .ok (none,a) ∧
      (Check.exprAt d e w).run a = .ok (v,z) ∧
      ∀ k : BodyHistory.Slots.FocusAt true, k.key.span = p.span →
        BodyHistory.Slots.State k b → BodyHistory.Slots.Good k x →
        BodyHistory.Pass.resolution z k.key.owner (k.key.unit,p.span.lo,p.span.hi) = none := by
  obtain ⟨_,_,p,loc,x,s,_,_,_,_,_,_,_,d,b,a,w,v,z,_,_,_,_,test,expr,_,child,run,body⟩ :=
    bad.inferredOnly hc roots passed
  refine ⟨p,loc,x,s,d,b,a,w,v,z,test,expr,?_⟩
  intro k eq h good
  rw [← eq]
  exact (inferredPreserves test child run body h good).protectedSite

-- Even with coincident expression and resolution spans, a single
-- resolution occurrence belongs to the callee, leaving the payload clear.
example {k : BodyHistory.Slots.FocusAt true} {p : _root_.Surface.Path} {n} {x : SExpr}
    (eq : k.key.span = p.span)
    (room : BodyHistory.Slots.FocusFor.live k → BodyHistory.Slots.ByRole.Room k.key.span
      (BodyLimits.Occurrence.visit n
        (.expr (.mk (.call (.mk (.path p) p.span) [.mk none x]) p.span))) 1 .resolution) :
    BodyHistory.Slots.Good k x :=
  directArguments room eq (.mk none x) (.head _)

-- A body may spend a resolution occurrence without ever writing it.
-- Even then the ordinary fallback starts empty before callable visits.
open BodyHistory BodyHistory.Slots in
example {g model st} {w : History g model st} {rs : BodyLimits.RequestRoots st}
    {v : BodyHistory.Visit} {q : BodyHistory.Block} {sp : Span}
    (p : Phases w) (roots : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) :
    p.declared.resAt.get? (home v.job,sp.lo,sp.hi) = none :=
  (resolutionSetup p roots mem hit cost).protectedSite

-- When the specialized slot stays empty, the real translator lookup
-- reads exactly the ordinary table, even for a generated callable.
open BodyHistory BodyHistory.Slots in
example {c : Cx} {g model i} {w : History g model c.st}
    {rs : BodyLimits.RequestRoots c.st} {q : BodyHistory.Block} {sp : Span}
    (roots : BodyLimits.roots c.st = .ok rs) (pos : At w i q) (key : c.key = q.key)
    (keep : ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
      State (specializedName q c.unit sp) q.start → State (specializedName q c.unit sp) z) :
    c.resAtRec c.unit sp = c.st.resAt.get? (c.unit,sp.lo,sp.hi) := by
  rw [Cx.resAtRec,key,specializedAbsent roots pos keep]
  rfl

-- At the first callable the declaration result directly supplies
-- the premise for entry, including a potentially effectful owner lookup.
open BodyHistory BodyHistory.Slots in
example {g model st} {w : History g model st} {rs : BodyLimits.RequestRoots st}
    {v : BodyHistory.Visit} {q : BodyHistory.Block} {sp : Span}
    (p : Phases w) (roots : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q) (first : v.before = p.declared)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) :
    q.start.resAt.get? (home v.job,sp.lo,sp.hi) = none := by
  have initial : State (ordinaryName (home v.job) sp) v.before := by
    rw [first]
    exact resolutionSetup p roots mem hit cost
  exact (resolutionEntry hit initial).protectedSite

-- Both queue drains can check the same source at the same unit.
-- The registered job still cannot populate the ordinary name slot.
open BodyHistory BodyHistory.Slots in
example {g model st} {w : History g model st} {v : BodyHistory.Visit} {u} {sp : Span}
    (p : Phases w) (mem : v ∈ p.early ++ p.late)
    (initial : State (ordinaryName u sp) v.before) :
    v.after.resAt.get? (u,sp.lo,sp.hi) = none := by
  have checked := w.completed v (by rw [p.visits,List.append_assoc]; exact List.mem_append_right _ mem)
  exact (resolutionInactive checked initial (.inr ((queueOrder p).methods v mem).1)).protectedSite

-- The late drain starts at the result of model lowering. A task
-- enqueued during this drain is covered by the same visit induction.
open BodyHistory BodyHistory.Slots in
example {g model st} {w : History g model st} {v : BodyHistory.Visit} {u} {sp : Span}
    {q : BodyHistory.Block} (p : Phases w) (mem : v ∈ p.late)
    (hit : blockAt v = some q) (initial : State (ordinaryName u sp) p.lowered) :
    q.start.resAt.get? (u,sp.lo,sp.hi) = none := by
  have held := resolutionDrain p.second
    (fun j m => w.completed j (by rw [p.visits]; exact List.mem_append_right _ m)) initial
  exact (resolutionEntry hit (held.2 v mem)).protectedSite

-- The first visit in a file inherits an empty ordinary slot even
-- after arbitrary completed visits in other files.
open BodyHistory BodyHistory.Slots in
example {g model st} {w : History g model st} {rs : BodyLimits.RequestRoots st}
    {v : BodyHistory.Visit} {q : BodyHistory.Block} {sp : Span} {xs ys}
    (p : Phases w) (roots : BodyLimits.roots st = .ok rs)
    (schedule : p.direct = xs ++ v :: ys) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution)
    (other : ∀ j ∈ xs, home j.job ≠ home v.job) :
    q.start.resAt.get? (home v.job,sp.lo,sp.hi) = none := by
  have mem : ∀ j ∈ xs ++ v :: ys, j ∈ w.visits := by
    rw [p.visits,schedule]
    exact fun _ m => List.mem_append_left _ (List.mem_append_left _ m)
  have initial := resolutionSetup p roots (mem v (by simp)) hit cost
  refine (resolutionPrefix p schedule hit initial ?_).protectedSite
  intro j before start
  exact resolutionInactive (w.completed j (mem j (List.mem_append_left _ before)))
    start (.inl (other j before))

-- A second method of the same impl can have its own resolutions.
-- Its body cannot spend the first method's path occurrence again.
open BodyHistory BodyHistory.Slots in
example {st : Check.St} {u} {sp : Span} {impl : ImplItem} {f other : _root_.Surface.FnItem}
    (inj : BodyLimits.SpanInjective st) (lt : u < st.units.size)
    (mem : _root_.Surface.Item.impl impl ∈ st.units[u]!.file.items)
    (one : f ∈ impl.items) (two : other ∈ impl.items) (diff : f ≠ other)
    (cost : ByRole.Cost sp (bodySites f) 1 .resolution) :
    ByRole.Apart sp (bodySites other) .resolution :=
  otherBody inj lt (List.mem_flatMap.mpr ⟨_,mem,one⟩) cost
    (List.mem_flatMap.mpr ⟨_,mem,two⟩) diff

-- Arbitrary direct prefix, including siblings from the same file.
open BodyHistory BodyHistory.Slots in
example {g model st} {w : History g model st} {rs : BodyLimits.RequestRoots st}
    {v : BodyHistory.Visit} {q : BodyHistory.Block} {sp : Span}
    (p : Phases w) (roots : BodyLimits.roots st = .ok rs)
    (mem : v ∈ p.direct) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) :
    q.start.resAt.get? (home v.job,sp.lo,sp.hi) = none :=
  (directInitial p roots mem hit cost).protectedSite

-- Preservation for the selected block suffices even with generated
-- jobs between the direct checks and model entry.
open BodyHistory BodyHistory.Slots in
example {g model st} {w : History g model st} {rs : BodyLimits.RequestRoots st}
    {v : BodyHistory.Visit} {q : BodyHistory.Block} {sp : Span}
    (p : Phases w) (roots : BodyLimits.roots st = .ok rs)
    (mem : v ∈ p.direct) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution)
    (keep : ∀ t, (checkBlock q.sig q.item).run q.start = .ok ((),t) →
      State (ordinaryAt v q (home v.job) sp) q.start →
      State (ordinaryAt v q (home v.job) sp) t) :
    p.defined.resAt.get? (home v.job,sp.lo,sp.hi) = none :=
  (directExit p roots mem hit cost keep).protectedSite

-- Even the successful scanner lookup cannot recover an action
-- from either table after both slots have been protected.
open BodyHistory BodyHistory.Slots in
example {g model st} {w : History g model st} {rs : BodyLimits.RequestRoots st}
    {q : BodyHistory.Block} {sp : Span} {i r} {c : Cx}
    (p : Phases w) (roots : BodyLimits.roots st = .ok rs)
    (pos : At w i q) (state : c.st = st) (key : c.key = q.key)
    (empty : State (ordinaryName c.unit sp) p.lowered)
    (keep : ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
      State (specializedName q c.unit sp) q.start → State (specializedName q c.unit sp) z)
    (read : BodyLimits.resolution c sp = .ok r) : r = none := by
  simp only [BodyLimits.resolution,BodyLimits.resolved,lookupAbsent p roots pos state key empty keep,
    BodyLimits.stop,Bind.bind,Except.bind,pure,Except.pure] at read
  split at read <;> split at read <;> cases read <;> rfl

-- A job first queued by the model itself still cannot supply a
-- formula tail at that method's resolution site.
open BodyHistory BodyHistory.Slots in
example {g model st} {w : History g model st} {rs : BodyLimits.RequestRoots st}
    {v : BodyHistory.Visit} {q : BodyHistory.Block} {sp : Span} {name f b j}
    (p : Phases w) (roots : BodyLimits.roots st = .ok rs)
    (mem : v ∈ p.late) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution)
    (found : p.defined.callables.get? name = some (.formula f b j)) :
    Good ((ordinaryName (home v.job) sp).home j) (Check.blockTail f.body) :=
  Good.blockTail (queuedFormulas p roots (List.mem_append_right _ mem) hit cost found)

-- The same source can be specialized several times before lowering.
-- None of those keyed checks creates an ordinary fallback.
open BodyHistory BodyHistory.Slots in
example {g model st} {w : History g model st} {rs : BodyLimits.RequestRoots st}
    {v : BodyHistory.Visit} {q : BodyHistory.Block} {sp : Span}
    (p : Phases w) (roots : BodyLimits.roots st = .ok rs)
    (mem : v ∈ p.early) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) :
    q.start.resAt.get? (home v.job,sp.lo,sp.hi) = none ∧
    p.defined.resAt.get? (home v.job,sp.lo,sp.hi) = none := by
  obtain ⟨last,inputs⟩ := queuedBeforeModel p roots (List.mem_append_left _ mem) hit cost
  exact ⟨(resolutionEntry hit (inputs v mem)).protectedSite,last.protectedSite⟩

-- Checking a direct method or popping a queued job cannot install
-- a formula. A model-entry formula still has its original body and unit.
open BodyHistory in
example {g model st} {w : History g model st} {rs : BodyLimits.RequestRoots st}
    {name f fair j} (p : Phases w) (roots : BodyLimits.roots st = .ok rs)
    (found : p.defined.callables.get? name = some (.formula f fair j)) :
    p.declared.callables.get? name = some (.formula f fair j) :=
  (formulaLogAtModel p roots).previous _ _ _ _ found

-- A formula imported from any unit can be followed at its home,
-- with no equality between the name span and the expression span.
open BodyHistory BodyHistory.Slots in
example {g model st} {w : History g model st} {rs : BodyLimits.RequestRoots st}
    {v : BodyHistory.Visit} {q : BodyHistory.Block} {sp : Span} {name f b j}
    (p : Phases w) (roots : BodyLimits.roots st = .ok rs)
    (mem : v ∈ p.direct) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution)
    (keep : ∀ t, (checkBlock q.sig q.item).run q.start = .ok ((),t) →
      State (ordinaryAt v q (home v.job) sp) q.start →
      State (ordinaryAt v q (home v.job) sp) t)
    (found : p.defined.callables.get? name = some (.formula f b j)) :
    Good ((ordinaryName (home v.job) sp).home j) (Check.blockTail f.body) := by
  have full : v ∈ w.visits := by
    rw [p.visits]
    exact List.mem_append_left _ (List.mem_append_left _ mem)
  have inputs := modelInputs p roots full hit cost (fun _ => keep)
  exact Good.blockTail (inputs.formulas _ _ _ _ found)

-- Resolve both actions, possibly instantiating a generic method.
-- Formula reads in the continuation still have protected bodies.
open BodyHistory BodyHistory.Slots in
example {u sp settings owner name result} {s t : Check.St}
    (h : ModelInputs u sp s) (src : Good (ordinaryName u sp) settings)
    (checked : (Check.behavior settings owner name).run s = .ok (result,t))
    (nd : t.callableOrder.Nodup) {key f fair j}
    (found : t.callables.get? key = some (.formula f fair j)) :
    t.resAt.get? (u,sp.lo,sp.hi) = none ∧
      Good ((ordinaryName u sp).home j) (Check.blockTail f.body) := by
  have next := (h.step checked nd (Pass.Safe.behavior _ _ _) (modelBehavior _ _ src)).1
  exact ⟨next.initial.protectedSite,Good.blockTail (next.formulas _ _ _ _ found)⟩

-- The closure occurrence itself pays for both the parameter and
-- the action body. No separate support premise for the body is needed.
open BodyHistory.Slots in
example {u sp ps body loc state} {s t : Check.St}
    (src : Good (ordinaryName u sp) (_root_.Surface.Expr.mk (.closure ps body) loc))
    (start : State (ordinaryName u sp) s)
    (checked : (Check.liftAction ps body state).run s = .ok ((),t)) :
    t.resAt.get? (u,sp.lo,sp.hi) = none := by
  obtain ⟨args,action⟩ := Good.takeExprKind_closure src.ofExpr
  exact ((formulaAction state args action) start checked).1.protectedSite

-- Cross-unit fairness reference. The recursive check is at the
-- registration's home, while the watched name stays in the caller.
open BodyHistory.Slots in
example {u unit sp name f n ty d} {s t : Check.St}
    (h : ModelInputs u sp s u)
    (found : s.callables.get? name = some (.formula f true unit))
    (run : (Check.inUnit unit (Check.fairnessInAt n (Check.blockTail f.body) ty (d+1))).run s =
      .ok ((),t))
    (ih : ∀ e, Good ((ordinaryName u sp).home unit) e →
      ∀ z, (Check.fairnessInAt n e ty (d+1)).run {s with cur := unit} = .ok ((),z) →
      ModelInputs u sp {s with cur := unit} unit → ModelInputs u sp z unit) :
    t.cur = u ∧ t.resAt.get? (u,sp.lo,sp.hi) = none := by
  have after := h.formula (check := fun e => Check.fairnessInAt n e ty (d+1)) found run
    (fun e good z body _ => ih e good z body)
  exact ⟨after.initial.cur,after.initial.protectedSite⟩

-- A whole fairness path check, including its resolution write.
-- Only the smaller-depth formula call is delegated.
open BodyHistory.Slots in
example {u j sp n ty d p loc} {s t : Check.St} (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j) (_root_.Surface.Expr.mk (.path p) loc))
    (run : (Check.fairnessInAt (n+1) (.mk (.path p) loc) ty d).run s = .ok ((),t))
    (ih : ∀ unit e, Good ((ordinaryName u sp).home unit) e →
      ∀ a z, (Check.fairnessInAt n e ty (d+1)).run a = .ok ((),z) →
      ModelInputs u sp a unit → ModelInputs u sp z unit) :
    t.resAt.get? (u,sp.lo,sp.hi) = none :=
  (fairnessPath h src run (fun unit e good a z body _ => ih unit e good a z body)).initial.protectedSite

-- The second item can use a registration from the first. Only the
-- final order is assumed distinct.
open BodyHistory.Slots in
example {u j sp n ty d a b loc} {s t : Check.St}
    (ih : FairnessStep u sp n) (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j) (_root_.Surface.Expr.mk (.seq [a,b]) loc))
    (run : (Check.fairnessInAt (n+1) (.mk (.seq [a,b]) loc) ty d).run s = .ok ((),t))
    (nd : t.callableOrder.Nodup) :
    t.resAt.get? (u,sp.lo,sp.hi) = none :=
  (fairnessSequence ih src run nd h).initial.protectedSite

-- A quantified body protects the watched name after checking its binders.
open BodyHistory.Slots in
example {u j sp n ty d bs tail bsp loc} {s t : Check.St}
    (ih : FairnessStep u sp n) (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j) (_root_.Surface.Expr.mk (.quant .all bs (.mk [] tail bsp)) loc))
    (run : (Check.fairnessInAt (n+1) (.mk (.quant .all bs (.mk [] tail bsp)) loc) ty d).run s = .ok ((),t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none :=
  (fairnessQuantified ih src run nd h).initial.protectedSite

-- The changes closure may precede the unnamed action.
open BodyHistory.Slots in
example {u j sp n ty d pos name ps body cl action loc} {s t : Check.St}
    (ih : FairnessStep u sp n) (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j)
      (_root_.Surface.Expr.mk (.call (.mk (.path ⟨[⟨"strongly_fair",pos⟩],pos⟩) pos)
        [.mk (some ⟨"changes",name⟩) (.mk (.closure ps body) cl), .mk none action]) loc))
    (run : (Check.fairnessInAt (n+1) (.mk (.call (.mk (.path ⟨[⟨"strongly_fair",pos⟩],pos⟩) pos)
        [.mk (some ⟨"changes",name⟩) (.mk (.closure ps body) cl), .mk none action]) loc)
      ty d).run s = .ok ((),t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none :=
  (fairnessCall ih src run nd h).initial.protectedSite

-- The checker's actual budget also covers a nested list and a path.
open BodyHistory.Slots in
example {u j sp ty d e loc p pos} {s t : Check.St}
    (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j)
      (_root_.Surface.Expr.mk (.seq [.mk (.seq [e]) loc, .mk (.path p) pos]) loc))
    (run : (Check.fairnessIn (.mk (.seq [.mk (.seq [e]) loc, .mk (.path p) pos]) loc)
      ty d).run s = .ok ((),t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none :=
  (modelFairness u sp checkDepth src run nd h).initial.protectedSite

-- Observe the temporal tag as well as the protected resolution.
open BodyHistory.Slots in
example {u j sp ty d e result} {s t : Check.St}
    (h : ModelInputs u sp s j) (src : Good ((ordinaryName u sp).home j) e)
    (run : (Check.fair e ty d).run s = .ok (result,t)) (nd : t.callableOrder.Nodup) :
    result = .fair ∧ t.resAt.get? (u,sp.lo,sp.hi) = none := by
  obtain ⟨tag,next⟩ := modelFair (n := checkDepth) src run nd h
  exact ⟨tag,next.initial.protectedSite⟩

-- A step predicate under an operator can capture from its enclosing scope.
open BodyHistory.Slots in
example {u j sp ty d p q body loc result} {s t : Check.St}
    (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j) (_root_.Surface.Expr.mk (.closure [p,q] body) loc))
    (run : (Check.temporal (.mk (.closure [p,q] body) loc) ty d true none).run s = .ok (result,t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none :=
  (temporalClosure (n := checkDepth - 1) src run nd h).initial.protectedSite

-- A nested within replaces the surrounding bound for its tail.
open BodyHistory.Slots in
example {u j sp n ty d e bsp loc result} {s t : Check.St}
    (ih : TemporalStep u sp n) (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j) (_root_.Surface.Expr.mk (.within 2 (.mk [] e bsp)) loc))
    (run : (Check.temporalAt (n+1) (.mk (.within 2 (.mk [] e bsp)) loc)
      ty d true (some 4)).run s = .ok (result,t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none :=
  (temporalWithin ih src run nd h).initial.protectedSite

-- Either operand can require history validation after both have run.
open BodyHistory.Slots in
example {u j sp n ty d l r loc result} {s t : Check.St}
    (ih : TemporalStep u sp n) (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j) (_root_.Surface.Expr.mk (.binary .implies l r) loc))
    (run : (Check.temporalAt (n+1) (.mk (.binary .implies l r) loc)
      ty d false none).run s = .ok (result,t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none :=
  (temporalBinary ih src run nd h).initial.protectedSite

-- Existential quantification checks the tail inside the binder scope.
open BodyHistory.Slots in
example {u j sp n ty d bs e bsp loc result} {s t : Check.St}
    (ih : TemporalStep u sp n) (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j)
      (_root_.Surface.Expr.mk (.quant .exists_ bs (.mk [] e bsp)) loc))
    (run : (Check.temporalAt (n+1) (.mk (.quant .exists_ bs (.mk [] e bsp)) loc)
      ty d false none).run s = .ok (result,t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none :=
  (temporalQuantified ih src run nd h).initial.protectedSite

-- Only the call case remains as a premise at the public budget.
open BodyHistory.Slots in
example {u j sp ty d e around changes result} {s t : Check.St}
    (calls : TemporalCalls u sp) (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j) e)
    (run : (Check.temporal e ty d around changes).run s = .ok (result,t))
    (nd : t.callableOrder.Nodup) :
    t.cur = j ∧ t.resAt.get? (u,sp.lo,sp.hi) = none := by
  have out := temporalInduction calls checkDepth src run nd h
  exact ⟨out.initial.cur,out.initial.protectedSite⟩

-- State validation follows the recursive argument at its actual output.
open BodyHistory.Slots in
example {u j sp n ty d changes e result} {s t : Check.St}
    (ih : TemporalStep u sp n) (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j) e)
    (run : (do
      Check.stateFormula (← Check.temporalAt n e ty d true changes) e.sp
      pure Check.T.branch : Check.M Check.T).run s = .ok (result,t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none :=
  ((temporalBranch ih src ty d changes).preserve run nd h).initial.protectedSite

-- The two history predicates of since are evaluated in source order.
open BodyHistory.Slots in
example {u j sp n ty d} {a b : _root_.Surface.Arg} {s t : Check.St}
    (ih : TemporalStep u sp n) (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j) [a,b])
    (run : (do
      for i in List.range [a,b].length do
        Check.historyPredicate (← Check.temporalAt n [a,b][i]!.value ty d true none)
          [a,b][i]!.value.sp
      pure Check.T.past : Check.M Check.T).run s = .ok (.past,t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none :=
  ((temporalHistoryArgs ih src ty d none).preserve run nd h).initial.protectedSite

-- Either registered kind can be reached by an empty argument list.
example {u j sp n p ty d around changes pos msg result} {s t : Check.St}
    (ih : TemporalStep u sp n) (h : ModelInputs u sp s j)
    (run : (do
      match (← get).callables.get? (← Check.qualify p) with
      | some (.formula item false unit) =>
        Check.inUnit unit (Check.temporalAt n (Check.blockTail item.body) ty (d+1) around changes)
      | some (.formula item true unit) =>
        Check.inUnit unit (Check.fairAt n (Check.blockTail item.body) ty (d+1))
      | _ => Check.err pos msg : Check.M Check.T).run s = .ok (result,t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none :=
  ((temporalRegistered (j := j) ih p [] ty d around changes pos msg).preserve run nd h).initial.protectedSite

-- An eventually goal supplies its own predicate support, even for a
-- compound predicate. No support for the inner expression is assumed.
open BodyHistory.Slots in
example {u j sp n ty d loc e} {s t : Check.St} (ih : TemporalStep u sp n)
    (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j)
      ([_root_.Surface.Arg.mk none (.mk (.call (.mk (.path ⟨[⟨"eventually",loc⟩],loc⟩) loc)
        [.mk none e]) loc)]))
    (run : (Check.temporalAt n e ty d true none).run s = .ok (.state true,t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none := by
  have valid := temporalProbability ih src ty d loc
  apply (ModelInputs.initial (valid.preserve (s := s) (x := .prob) ?_ nd h)).protectedSite
  change (do
    match ← Check.temporalAt n e ty d true none with
    | .state true => pure Check.T.prob
    | _ => Check.err e.sp "probability reachability needs a closed predicate of one state"
    : Check.M Check.T).run s = _
  rw [StateT.run_bind,run]
  rfl

-- An empty call with a probability operator's name can be a registered
-- formula. No separate assumption about the selected operator is needed.
open BodyHistory.Slots in
example {u j sp ty d pos loc result} {s t : Check.St} (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j)
      (_root_.Surface.Expr.mk (.call (.mk (.path ⟨[⟨"almost_surely",pos⟩],pos⟩) pos) []) loc))
    (run : (Check.temporal (.mk (.call (.mk (.path ⟨[⟨"almost_surely",pos⟩],pos⟩) pos) []) loc)
      ty d false none).run s = .ok (result,t))
    (nd : t.callableOrder.Nodup) :
    t.cur = j ∧ t.resAt.get? (u,sp.lo,sp.hi) = none := by
  have out := modelTemporal u sp checkDepth src run nd h
  exact ⟨out.initial.cur,out.initial.protectedSite⟩

-- The restored state can supply a later registered formula's tail.
open BodyHistory.Slots in
example {u j sp e ty key item b unit} {s t : Check.St} (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j) e)
    (run : (Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)).run s = .ok ((),t))
    (nd : t.callableOrder.Nodup)
    (found : t.callables.get? key = some (.formula item b unit)) :
    t.resAt.get? (u,sp.lo,sp.hi) = none ∧
      Good ((ordinaryName u sp).home unit) (Check.blockTail item.body) := by
  have out := (modelFairnessBody src ty).preserve run nd h
  exact ⟨out.initial.protectedSite,Good.blockTail (out.formulas _ _ _ _ found)⟩

-- A non-path first property uses the generated label in the fresh body.
open BodyHistory.Slots in
example {u j sp ty ps body loc f} {s t : Check.St} (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j) (_root_.Surface.Expr.mk (.closure ps body) loc))
    (run : (Check.withBody (Check.freshBody .formula) do
      pure ("property 1", ← Check.temporal (.mk (.closure ps body) loc) ty 0 false none)).run s =
        .ok (("property 1",f),t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none :=
  ((modelProperty src ty 0).preserve run nd h).initial.protectedSite

-- A refinement counts the checked fairness items in its declared unit.
open BodyHistory.Slots in
example {u j sp ty count a b loc} {s t : Check.St} (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j)
      [("fairness", _root_.Surface.Expr.mk (.seq [a,b]) loc)])
    (run : (do
      let mut n := 0
      for e in [a,b] do
        Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)
        n := n + 1
      pure n : Check.M Nat).run s = .ok (count,t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none :=
  ((refinementFairnessList src ty).preserve run nd h).initial.protectedSite

-- A later lookup reads the registrations after both properties.
open BodyHistory.Slots in
example {u j sp a b loc ty info out key item fair unit} {s t : Check.St}
    (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j) (_root_.Surface.Expr.mk (.seq [a,b]) loc))
    (run : (propertyLoop (.mk (.seq [a,b]) loc) ty info).run s = .ok (out,t))
    (nd : t.callableOrder.Nodup)
    (found : t.callables.get? key = some (.formula item fair unit)) :
    Good ((ordinaryName u sp).home unit) item.body :=
  ((modelProperties src ty info).preserve run nd h).formulas _ _ _ _ found

-- Imported fairness settings belong to the spec, while the watched
-- resolution belongs to the caller's checker history.
open BodyHistory.Slots in
example {u j unit sp ty settings} {s t : Check.St} (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home unit) (settings : List (String × _root_.Surface.Expr)))
    (run : (Check.inUnit unit do
      for e in ((settings.lookup "fairness").map Check.listOf).getD [] do
        Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)).run s = .ok ((),t))
    (nd : t.callableOrder.Nodup) :
    t.cur = j ∧ t.resAt.get? (u,sp.lo,sp.hi) = none := by
  have out := (modelSpecFairness (j := j) src ty).preserve run nd h
  exact ⟨out.initial.cur,out.initial.protectedSite⟩

-- No separate support premise is needed for an imported setting.
open BodyHistory.Slots in
example {u j sp p item unit settings e} {s a t : Check.St} (h : ModelInputs u sp s j)
    (found : (Check.findSpec p).run s = .ok ((item,unit),a))
    (read : (Check.specSettings item unit).run a = .ok (settings,t))
    (hit : settings.lookup "fairness" = some e) :
    t = s ∧ Good ((ordinaryName u sp).home unit) e := by
  obtain ⟨rfl,src⟩ := modelFindSpec h found
  obtain ⟨rfl,values⟩ := modelSpecSettings src read
  exact ⟨rfl,Good.lookup (k := "fairness") values _ hit⟩

-- The map and target spec are chosen by the actual refinement run.
-- No separate premises describe their units, settings or recording mode.
example {u j sp r ty result} {s t : Check.St} (h : ModelInputs u sp s j)
    (run : (Check.refinement r ty).run s = .ok (result,t))
    (nd : t.callableOrder.Nodup) :
    t.cur = j ∧ t.resAt.get? (u,sp.lo,sp.hi) = none := by
  have out := (modelRefinement r ty).preserve run nd h
  exact ⟨out.initial.cur,out.initial.protectedSite⟩

-- The expectation check uses the labels accumulated from both refinements.
example {u j sp a b ty v out} {info : Check.ModelInfo} {s t : Check.St}
    (h : ModelInputs u sp s j)
    (run : (do
      let mut acc := info
      for r in [a,b] do
        let (props, steps) ← Check.refinement r ty
        acc := { acc with properties := acc.properties ++ props, stepProperties := acc.stepProperties ++ [steps] }
      let x ← Check.expectSetting v acc false
      modify fun s => { s with expect := x }
      pure acc : Check.M Check.ModelInfo).run s = .ok (out,t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none :=
  ((modelFinish [a,b] ty info [("expect",v)] false).preserve run nd h).initial.protectedSite

-- Use the imported settings directly after their actual checker lookup.
open BodyHistory.Slots in
example {u j sp p item unit settings ss a b rs ty noSt info out} {s t : Check.St}
    (h : ModelInputs u sp s j) (src : Good ((ordinaryName u sp).home j) (settings : BodyHistory.Slots.Entries))
    (find : (Check.findSpec p).run s = .ok ((item,unit),a))
    (read : (Check.specSettings item unit).run a = .ok (ss,b))
    (run : (modelSuffix settings (some (ss,unit,item)) rs ty noSt info).run b = .ok (out,t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none := by
  obtain ⟨rfl,spec⟩ := modelFindSpec h find
  obtain ⟨rfl,values⟩ := modelSpecSettings spec read
  have chosen : Good ((ordinaryName u sp).home j) (some (ss,unit,item)) :=
    Good.some ⟨values,spec⟩
  exact ((modelChecks src chosen rs ty noSt info).preserve run nd h).initial.protectedSite

-- The checker itself selects the source of the fairness list.
open BodyHistory.Slots in
example {u j sp rs ty noSt info out} {settings : BodyHistory.Slots.Entries}
    {spec : Option _root_.Surface.Path} {s t : Check.St} (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j) settings)
    (run : (match spec with
      | some p => do
        for key in ["init", "next", "fairness"] do
          if let some e := settings.lookup key then
            Check.err e.sp s!"the model's spec, {Check.pathText p}, gives its {key}"
        let (item, unit) ← Check.findSpec p
        let choice ← pure (some (← Check.specSettings item unit, unit, item))
        modelSuffix settings choice rs ty noSt info
      | none => modelSuffix settings none rs ty noSt info
      : Check.M Check.ModelInfo).run s = .ok (out,t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none := by
  obtain ⟨choice,selected,rest⟩ := modelSelectSpec (spec := spec) (settings := settings)
    (next := fun c => modelSuffix settings c rs ty noSt info) h run
  exact ((modelChecks src selected rs ty noSt info).preserve rest nd h).initial.protectedSite

-- A properties expression must come from the checked model's entries.
open BodyHistory.Slots in
example {u sp resolver info settings spec rs e} {s t : Check.St} (h : ModelInputs u sp s)
    (run : (modelEntryLoop resolver s.model.entries).run s = .ok ((info,settings,spec,rs),t))
    (lookup : settings.lookup "properties" = some e) :
    t = s ∧ Good ((ordinaryName u sp).home 0) e := by
  obtain ⟨same,values⟩ := modelEntries h run
  exact ⟨same,Good.lookup (k := "properties") values _ lookup⟩

-- Each behavior branch supplies the state type written by the checker.
open BodyHistory.Slots in
example {u j sp name rs} {settings : BodyHistory.Slots.Entries} {choice : SpecChoice}
    {noSt : Bool} {s t : Check.St} (h : ModelInputs u sp s j)
    (src : Good ((ordinaryName u sp).home j) settings)
    (selected : Good ((ordinaryName u sp).home j) choice)
    (run : (do
      let (_,_,ty) ← match choice with
        | some (ss,unit,item) => Check.inUnit unit (Check.behavior ss "spec" item.name)
        | none => if noSt then Check.noStates settings rs else Check.behavior settings "model" name
      modify fun s => {s with stateTy := some ty} : Check.M Unit).run s = .ok ((),t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none := by
  have checked := modelBehaviorChoice (rs := rs) (name := name) (noSt := noSt)
    (next := fun (_,_,ty) => modify fun s => {s with stateTy := some ty}) src selected
    (fun x => modelStateType x.2.2)
  exact (checked.preserve run nd h).initial.protectedSite

-- Both step constraints see the state type selected for the model.
open BodyHistory.Slots in
example {u sp a b loc ty ids} {s t : Check.St} (h : ModelInputs u sp s)
    (src : Good ((ordinaryName u sp).home 0)
      [("step_constraints", _root_.Surface.Expr.mk (.seq [a,b]) loc)])
    (run : (predicateSettings [("step_constraints", .mk (.seq [a,b]) loc)]
      ty "step_constraints" 2).run s = .ok (ids,t))
    (nd : t.callableOrder.Nodup) : t.resAt.get? (u,sp.lo,sp.hi) = none :=
  ((modelPredicates src ty "step_constraints" 2).preserve run nd h).initial.protectedSite

-- The full ordinary checker provides every setting and behavior choice.
example {u sp info} {s t : Check.St} (h : ModelInputs u sp s)
    (run : (Check.lowerModel false).run s = .ok (info,t))
    (nd : t.callableOrder.Nodup) :
    t.cur = 0 ∧ t.resAt.get? (u,sp.lo,sp.hi) = none := by
  have out := (modelLowering u sp).preserve run nd h
  exact ⟨out.initial.cur,out.initial.protectedSite⟩

-- Follow a direct block to the final resolution table without any
-- assumptions about the model's settings, formula targets or late jobs.
open BodyHistory BodyHistory.Slots in
example {g model st} {w : History g model st} {rs : BodyLimits.RequestRoots st}
    {v : BodyHistory.Visit} {q : BodyHistory.Block} {sp : Span}
    (p : Phases w) (roots : BodyLimits.roots st = .ok rs)
    (mem : v ∈ p.direct) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution)
    (keep : ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
      State (ordinaryAt v q (home v.job) sp) q.start →
      State (ordinaryAt v q (home v.job) sp) z) :
    st.resAt.get? (home v.job,sp.lo,sp.hi) = none := by
  have full : v ∈ w.visits := by
    rw [p.visits]
    exact List.mem_append_left _ (List.mem_append_left _ mem)
  exact ordinaryAbsent p roots full hit cost (fun _ => keep)

-- An absent specialized slot falls back to the same absent ordinary site.
open BodyHistory BodyHistory.Slots in
example {g model st} {w : History g model st} {rs : BodyLimits.RequestRoots st}
    {i} {q : BodyHistory.Block} {sp : Span} {c : Cx}
    (roots : BodyLimits.roots st = .ok rs) (pos : At w i q)
    (state : c.st = st) (owner : c.key = q.key) (unit : c.unit = q.start.cur)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) (keep : KeepsName q sp) :
    c.resAtRec c.unit sp = none := by
  obtain ⟨specialized,ordinary⟩ := recordedAbsent roots pos cost keep
  rw [Cx.resAtRec,state,owner,unit,specialized]
  exact ordinary

-- A preceding statement changes the state used by the selected head.
open BodyHistory.Slots in
example {d n : Nat} {b a z : Check.St} {first stmt : SStmt} {ss : List SStmt}
    {tail : SExpr} {k : FocusAt true} {ret out}
    (prior : (Check.stepStmtAt d first).run b = .ok ((),a))
    (site : NameHead d a stmt k.key.span) (h : State k b)
    (room : ByRole.Room k.key.span (suffixSites n (first :: stmt :: ss) tail) 1 .resolution)
    (trace : BodyStmt.Suffixes d ret tail z true out b (first :: stmt :: ss)) :
    State k z :=
  site.suffix (prior := [first]) (ss := ss) (.next prior .here) h room trace

-- The callee expression and the whole call may have distinct spans.
example {g model st} {rs : BodyLimits.RequestRoots st} {d b tail stmt ss n Γ c}
    {p : _root_.Surface.Path} {loc args s}
    (hc : Check.checkModel g model true = .ok st) (roots : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail true d b (stmt :: ss) n Γ c)
    (site : NameHead d b stmt p.span) :
    calledAction c (.mk (.call (.mk (.path p) loc) args) s) = none := by
  simp only [calledAction,site.absent hc roots path]

-- Unannotated let with the actual post-binding state and a nested payload.
example {g model st} {rs : BodyLimits.RequestRoots st} {d b tail ss n Γ c}
    {p : _root_.Surface.Path} {loc x s pat sp t a i y last z raw} {ws : List BodyBindings.Write}
    (hc : Check.checkModel g model true = .ok st) (roots : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail true (d+1) b
      (.let_ pat none (.mk (.call (.mk (.path p) loc) [.mk none x]) s) sp :: ss) n Γ c)
    (head : (Check.stepStmtAt (d+1)
      (.let_ pat none (.mk (.call (.mk (.path p) loc) [.mk none x]) s) sp)).run b = .ok ((),t))
    (test : (Check.actionCallAt d (.mk (.call (.mk (.path p) loc) [.mk none x]) s)).run b =
      .ok (none,a))
    (payload : (Check.exprAt i x none).run a = .ok (y,last))
    (run : BodyLayout.ValueRun (i+2) a (.mk (.call (.mk (.path p) loc) [.mk none x]) s) none z)
    (body : (Check.exprBodyAt (i+2) (.mk (.call (.mk (.path p) loc) [.mk none x]) s) none).run a =
      .ok (raw,last))
    (post : t = ws.foldl BodyBindings.push z) : c.resAtRec c.unit p.span = none :=
  (inferredHead head (want := none) rfl test payload run body post).absent hc roots path

-- A qualified option call cannot borrow the resolution of an action.
example {sc : BodyLimits.ScanCx} {rs : BodyLimits.RequestRoots sc.st}
    {g model d b tail ss n Γ c} {p : _root_.Surface.Path}
    {loc args s pat ann sp t want u a key ps ty}
    (hc : Check.checkModel g model true = .ok sc.st) (roots : BodyLimits.roots sc.st = .ok rs)
    (path : BodyStmt.StmtPath rs tail true (d+1) b
      (.let_ pat ann (.mk (.call (.mk (.path p) loc) args) s) sp :: ss) n Γ c)
    (ctx : sc.toCx = BodyStmt.scanCx c)
    (head : (Check.stepStmtAt (d+1)
      (.let_ pat ann (.mk (.call (.mk (.path p) loc) args) s) sp)).run b = .ok ((),t))
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (want,u))
    (test : (Check.actionCallAt d (.mk (.call (.mk (.path p) loc) args) s)).run u =
      .ok (none,a))
    (name : Check.pathText p = "Option::Some")
    (clear : BodyStmt.Calls.Clear sc p.span)
    (action : sc.st.callables.get? key = some (.action ps ty)) :
    sc.resAtRec sc.unit p.span ≠ some (.fn key) :=
  implicitAgreement hc roots path ctx head read test (by rw [name]; decide) clear action

-- An internal step binder cannot appear only in the translator's scope.
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Γ c d b e w n}
    (path : ValuePath rs Γ c d b e w n)
    (roots : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ())
    (absent : BodyBindings.visible b "(step)" = none) : c.locals.lookup "(step)" = none :=
  path.reflectsLocals roots passed _ absent

-- Even a free shorthand named like the step slot needs no exception.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b p args gs base s w raw mid result after fuel Γ c τ} {fs : List Check.Field}
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (free : ∀ f ∈ fs, BodyBindings.visible b f.name = none) :
    DirectRow b c fs gs := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨f,mem,_,_,_,_,hit,_⟩ := here.uncoveredShort roots bad
  exact nomatch (free f mem).symm.trans hit

-- A local shorthand with nested Nat can run its checked conversion.
example {depth k c fs gs base} {x : Ident} {f : Check.Field} {name τ}
    {Φ : TypedTLA.FnTyEnv} {Γ : TypedTLA.TyEnv} (term : Tm Φ Γ τ)
    (scan : RecordScan depth k c fs gs base) (mem : (x,none) ∈ gs)
    (first : fs.find? (·.name == x.text) = some f)
    (hit : c.resAtRec c.unit x.span = some (.local_ name))
    (nested : natNested f.ty = true) (layout : c.lay f.ty = .ok τ) :
    ∃ src value, c.tyAtRec c.unit x.span = some src ∧
      natMeet c src f.ty ⟨τ,term⟩ = .ok ⟨τ,value⟩ := by
  obtain ⟨src,read,parts⟩ := scan.shortParts mem first hit nested layout
  obtain ⟨value,run⟩ := parts.meet term
  exact ⟨src,value,read,run⟩

-- Reduce an actual singleton row to the shared local read.
example {Φ : TypedTLA.FnTyEnv} {Γ : TypedTLA.TyEnv} {k : Nat} {c : Cx}
    {x : Ident} {f : Check.Field} {τ v a}
    (name : x.text = f.name) (localVar : c.locals.lookup f.name = some v)
    (read : shortRead Φ Γ c x f τ v = .ok ⟨τ,a⟩) :
    trFields (k+1) Φ Γ c [f] [τ] [(x,none)] none = .ok [⟨τ,a⟩] := by
  rw [trFields]
  simp only [List.zip_cons_cons,List.zip_nil_left,List.zipIdx_cons,List.zipIdx_nil,
    List.mapM_cons,List.mapM_nil,List.find?_cons,name,beq_self_eq_true,localVar]
  change (shortRead Φ Γ c x f τ v >>= fun item => do
    let rest ← pure []
    pure (item :: rest)) = _
  rw [read]
  rfl

-- The receiver branch requires both a miss and the local resolution.
example {Φ : TypedTLA.FnTyEnv} {Γ : TypedTLA.TyEnv} {k : Nat} {c : Cx}
    {x : Ident} {f : Check.Field} {τ v a}
    (name : x.text = f.name) (miss : c.locals.lookup f.name = none)
    (hit : c.resAtRec c.unit x.span = some (.local_ f.name))
    (receiver : c.receiverFor f.name = some v)
    (read : shortRead Φ Γ c x f τ v = .ok ⟨τ,a⟩) :
    trFields (k+1) Φ Γ c [f] [τ] [(x,none)] none = .ok [⟨τ,a⟩] := by
  rw [trFields]
  simp only [List.zip_cons_cons,List.zip_nil_left,List.zipIdx_cons,List.zipIdx_nil,
    List.mapM_cons,List.mapM_nil,List.find?_cons,name,beq_self_eq_true,miss,hit,receiver]
  have eq : (some (Check.Res.local_ f.name) == some (Check.Res.local_ f.name)) = true := by
    change (f.name == f.name) = true
    simp
  rw [eq,ite_eq_left rfl]
  change (shortRead Φ Γ c x f τ v >>= fun item => do
    let rest ← pure []
    pure (item :: rest)) = _
  rw [read]
  rfl

-- A computed spread can have a shorthand override whose source is
-- an unshadowed constructor or a receiver in the enclosing scope.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b p args gs e s w raw mid result after fuel Γ c τ depth k fs id a m σ}
    {f : Check.Field} {x : Ident}
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some e)) s)
      w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (scan : RecordScan depth k c fs gs (some e))
    (route : FieldRoute d b p args gs w id (some e) fs a m mid)
    (rows : RowChecks d fs a gs m)
    (first : fs.find? (·.name == f.name) = some f)
    (found : gs.find? (·.1.text == f.name) = some (x,none))
    (layout : c.lay f.ty = .ok σ) : ShortSource b c.deeper x f σ :=
  (here.shortSource roots scan route rows first found layout).deeper

-- Source order is reversed. No explicit child proof is needed.
open TypedTLA in
example {Φ : FnTyEnv} {Γ : TyEnv} {d depth k id c b a m mid} {x y : Ident}
    {f g : Check.Field} {τ σ : Ty}
    (left : x.text = f.name) (right : y.text = g.name) (diff : x.text ≠ y.text)
    (scan : RecordScan depth k c [f,g] [(y,none),(x,none)] none)
    (layF : c.lay f.ty = .ok τ) (layG : c.lay g.ty = .ok σ)
    (scope : BodyEntry.Scope b Γ c)
    (rows : RowChecks d [f,g] a [(y,none),(x,none)] m)
    (finish : RowFinish d id [f,g] [(y,none),(x,none)] m none mid)
    (shorts : ShortSources b c [f,g] [(y,none),(x,none)]) :
    ∃ xs, trFields (k+1) Φ Γ c [f,g] [τ,σ] [(y,none),(x,none)] none = .ok xs ∧
      xs.map (·.ty) = [τ,σ] := by
  refine scan.orderedRow ?_ scope rows finish rfl ?_ ?_ shorts
  · rw [List.mapM_cons,layF,List.mapM_cons,layG]; rfl
  · intro _ _ _ _ _ site
    have mem := List.mem_of_find?_eq_some site.found
    simp at mem
  · simp [← left,← right,diff]

-- Neither the spread form nor the override kind is supplied by the caller.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b p args gs e s w raw mid result after fuel Γ c τ depth n fs id a m v}
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some e)) s)
      w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p args gs (some e)) s)))
    (smaller : ∀ {Δ cx}, SmallerValues rs Φ Δ cx (d+1))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (rows : RowChecks d fs a gs m)
    (check : (Check.exprAt d e (some (.def_ id))).run m = .ok (v,mid)) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs (some e)) s) τ :=
  here.orderedRecord roots plain fits scan smaller ty start decl rows (.update check)

-- Constructor identity comes from the recorded path, including for
-- payload rows whose shorthand fields require a destination conversion.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b p args gs s w raw mid result after fuel Γ c τ depth n id a m u i cs}
    (here : Visit rs (d+2) b (.mk (.struct p args gs none) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n (.value (.mk (.struct p args gs none) s)))
    (smaller : SmallerValues rs Φ Γ c (d+1))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (ctor : (Check.resolveCtorAt d p w).run a = .ok (some (.def_ id,i),u))
    (ctors : (Check.variantCtors (.def_ id)).run u = .ok (cs,u))
    (rows : RowChecks d (cs.getD [])[i]!.fields u gs m)
    (complete : CompleteRow (cs.getD [])[i]!.fields gs)
    (note : (Check.noteRes p.span (.ctor (.def_ id) i)).run m = .ok ((),mid)) :
    ∃ term, trAt (n+1) Φ Γ c τ (.mk (.struct p args gs none) s) = .ok term :=
  (here.orderedVariant (Φ := Φ) roots plain fits scan smaller ty start ctor ctors rows complete note).2

-- The induction no longer asks the caller for a row classification,
-- field translations, receiver exclusions or a translated spread.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b p args gs base s w raw mid result after fuel Γ c τ depth n}
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n (.value (.mk (.struct p args gs base) s)))
    (smaller : ∀ {Δ cx}, SmallerValues rs Φ Δ cx (d+1)) :
    ∃ term, tr n Φ Γ c (.mk (.struct p args gs base) s) = .ok ⟨τ,term⟩ :=
  (here.orderedStruct (Φ := Φ) roots plain fits scan smaller).1

-- A direct body using the span rules out an ordinary type beneath
-- a keyed struct type, regardless of whether a conversion was written.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b p args gs base s w raw mid result after fuel Γ c τ}
    (here : Visit rs d b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (specific : c.st.monoTy.get? (c.key,c.unit,s.lo,s.hi) ≠ none)
    (direct : ¬ BodyExpr.DirectApart c.st c.unit s) :
    c.st.tyAt.get? (c.unit,s.lo,s.hi) = none := by
  apply Classical.byContradiction
  exact fun ordinary => direct (here.typeOverlap roots trivial specific ordinary).apart

-- A nominal type cannot support a conversion in its own table.
-- Integer narrowing and an in-place Nat rewrite remain allowed.
example : ¬ CoveredWant (some (.def_ 3)) (some .nat) false := by
  intro h
  obtain ⟨_,eq,ok⟩ := h (by decide)
  cases eq
  obtain ⟨_,_,pair⟩ := ok rfl
  exact nominalSource pair.source
example : CoveredWant (some .int) (some .nat) false :=
  fun _ => ⟨_,rfl,fun _ => ⟨_,rfl,.inr ⟨rfl,rfl⟩⟩⟩
example : CoveredWant (some .nat) (some .nat) false :=
  fun _ => ⟨_,rfl,fun _ => ⟨_,rfl,.inl ⟨rfl,rfl⟩⟩⟩

-- A flattened conditional cannot turn an existing ordinary
-- conversion into a clean nominal conversion.
example {s : Check.St} {sp : Span} {id : Nat} (h : ConversionSources s)
    (hit : s.wantAt.get? (s.cur,sp.lo,sp.hi) ≠ none) :
    (s.afterType .expression none sp (.def_ id)).contains
      (.expression,none,s.cur,sp.lo,sp.hi) = true := by
  have post := h.joinPlain (sp := sp) (t := .def_ id)
  obtain ⟨_,read,allow⟩ := post.1 _ hit
  dsimp only at read
  rw [Std.HashMap.get?_insert,ite_eq_left (beq_self_eq_true _)] at read
  cases read
  cases clean : (s.afterType .expression none sp (.def_ id)).contains
      (.expression,none,s.cur,sp.lo,sp.hi)
  · obtain ⟨_,_,pair⟩ := allow clean
    exact (nominalSource pair.source).elim
  · rfl

-- Membership can stop after the inner probe, before any expected
-- value is checked. A successful destination write has a source.
example {s b z : Check.St} {d x w v}
    (h : ConversionSources s)
    (body : (Check.exprBodyAt d x w).run b = .ok (v,s))
    (probe : (Check.exprInnerAt (d+1) x w).run b = .ok (v,z)) :
    BodyExpr.CoercionsTyped z := (h.inner body probe).typed

-- A nominal struct at a direct expression span cannot meet any
-- recorded destination. The checker history supplies both tables.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b p args gs base s w raw mid result after fuel Γ c τ id}
    (here : Visit rs d b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs) (ty : raw.ty = .def_ id)
    (direct : ¬ BodyExpr.DirectApart c.st c.unit s) :
    c.wantAtRec c.unit s = none := by
  apply Classical.byContradiction
  exact fun hit => direct (here.nominalOverlap roots trivial here.conversionSources ty hit).apart

-- The spread need not be a variable. Even a matching instance
-- destination at this span cannot have supplied the conversion.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b p args gs base s w raw mid result after fuel Γ c τ depth n t}
    (here : Visit rs (d+1) b (.mk (.struct p args gs (some base)) s)
      w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p args gs (some base)) s)))
    (hit : c.st.monoWant.get? (c.key,c.unit,s.lo,s.hi) = some t) : False := by
  have present : c.wantAtRec c.unit s ≠ none := by rw [Cx.wantAtRec,hit]; simp
  exact Option.some_ne_none _ (hit.symm.trans (here.structConversion roots scan present).2.1)

-- A named payload needs no premise about ordinary recordings.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b p args gs s w raw mid result after fuel Γ c τ depth n}
    (here : Visit rs (d+1) b (.mk (.struct p args gs none) s)
      w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p args gs none) s))) :
    c.wantAtRec c.unit s = none :=
  here.structPlain roots scan

-- The ordinary frame follows from the checker history, including
-- for both spread paths.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b p args gs base s w raw mid result after fuel Γ c τ depth n}
    (here : Visit rs (d+1) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n (.value (.mk (.struct p args gs base) s)))
    (smaller : ∀ {Δ cx}, SmallerValues rs Φ Δ cx d) :
    ∃ term, tr n Φ Γ c (.mk (.struct p args gs base) s) = .ok ⟨τ,term⟩ :=
  (here.scannedStruct (Φ := Φ) roots fits scan smaller).1

-- At the induction boundary the caller supplies neither a proof
-- of conversion absence nor translations of any field or spread.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b p args gs base s w raw mid result after fuel Γ c τ depth n}
    (here : Visit rs (d+1) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs) (laws : ScanCases rs Φ)
    (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n (.value (.mk (.struct p args gs base) s))) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs base) s) τ :=
  laws.translate roots here fits scan

-- A nominal field cannot acquire a conversion from the ordinary
-- table when its intrinsic type comes from the instance table.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e field s w raw mid result after fuel Γ c τ id}
    (here : Visit rs d b (.mk (.field e field) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (ty : raw.ty = .def_ id) : c.wantAtRec c.unit s = none := by
  apply Classical.byContradiction
  intro hit
  exact nominalSource (here.convertible roots trivial hit (here.readDef roots trivial ty))

-- A component may have a conversion. Recover its actual source
-- without assuming that its type or destination is nominal.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e i atSpan s w raw mid result after fuel Γ c τ}
    (here : Visit rs d b (.mk (.component e i atSpan) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (hit : c.wantAtRec c.unit s ≠ none) :
    ∃ t, c.checkTy s = .ok t ∧ ConversionSource t :=
  here.conversionRead roots hit trivial

-- Sequence elements cannot convert in place, even if needsCoerce
-- recurses into their types. A range, on the other hand, can narrow.
example : Check.needsCoerce (.seq .int) (.seq .nat) = true := by rfl
example : ¬ ConversionPair (.seq .int) (.seq .nat) := by
  intro pair
  have no := pair.compatible
  contradiction
example {lo hi dst} (pair : ConversionPair (.range lo hi) dst) : dst = .nat :=
  pair.narrow (w := .nat) rfl

-- The source alone cannot validate a recorded destination.
example : ¬ CoveredWant (some .int) (some .bool) false := by
  intro h
  obtain ⟨_,typed,allow⟩ := h (by decide)
  cases typed
  obtain ⟨_,eq,pair⟩ := allow rfl
  cases eq
  have bad := pair.compatible
  contradiction

-- An ordinary type read excludes a destination from another table.
example {c : Cx} {s : Span} {src dst}
    (valid : ConversionSources c.st) (site : BodyLimits.site c s = .ok ())
    (read : c.checkTy s = .ok src) (hit : c.wantAtRec c.unit s = some dst)
    (ordinary : c.st.monoTy.get? (c.key,c.unit,s.lo,s.hi) = none) :
    Check.compatible src dst = true :=
  ((valid.pairOrCrossed site read hit).resolve_right fun cross => cross.1 ordinary).compatible

-- No expected type or destination layout is supplied by the
-- caller, even for a projection used as an operand.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e field s raw mid result after fuel Γ c τ dst}
    (here : Visit rs d b (.mk (.field e field) s) none raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (hit : c.wantAtRec c.unit s = some dst) :
    Front.lay c.st Front.layDepth dst = some τ := by
  obtain ⟨_,_,_,layout⟩ := here.destination roots trivial hit
  exact layout

-- A nested tuple conversion works at the recovered layout without
-- supplying a second scan or an independent compatibility hypothesis.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e field s w raw mid result after fuel Γ c τ}
    (here : Visit rs d b (.mk (.field e field) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (hit : c.wantAtRec c.unit s = some (.tuple [.option .nat,.bool])) (a : Tm Φ Γ τ) :
    ∃ src term, c.tyAtRec c.unit s = some src ∧
      natMeet c src (.tuple [.option .nat,.bool]) ⟨τ,a⟩ = .ok ⟨τ,term⟩ := by
  obtain ⟨src,stored,_,_,parts⟩ := here.conversionParts roots trivial hit
  obtain ⟨term,ok⟩ := parts.meet a
  exact ⟨src,term,stored,ok⟩

-- The first visit of a converted field cannot be mistaken for the
-- recursive call that is already processing its conversion.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b tail step ss fuel Γ c} (s : Span)
    (path : BodyStmt.StmtPath rs tail step d b ss fuel Γ c) :
    (c.met != some (c.unit,s.lo,s.hi)) = true := by
  rw [ValueScan.unmarkedStatements path]
  rfl

-- The scalar conversion of a field uses one translation step and
-- recovers its integer layout from the destination.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e field s w raw mid result after fuel Γ c τ n}
    (here : Visit rs d b (.mk (.field e field) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (hit : c.wantAtRec c.unit s = some .nat)
    (inner : ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)}
      (.mk (.field e field) s) = .ok ⟨τ,a⟩) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.field e field) s) τ :=
  here.converted roots trivial hit inner

-- The component case uses the operand scan and recovers the outer
-- conversion and the trAt result without the generic marked callback.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e i pos s w raw mid result after fuel Γ c τ depth n dst}
    (here : Visit rs (d+1) b (.mk (.component e i pos) s)
      w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (fits : n+1 ≤ fuel) (hit : c.wantAtRec c.unit s = some dst)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+1)
      (.value (.mk (.component e i pos) s)))
    (go : SmallerValues rs Φ Γ {c with met := some (c.unit,s.lo,s.hi)} d) :
    ∃ a, trAt (n+2) Φ Γ c τ (.mk (.component e i pos) s) = .ok a := by
  have inner := Visit.componentProjection roots here fits scan hit go
  exact (here.converted (Φ := Φ) roots trivial hit inner).2

-- A converted stored field spends three units before the receiver.
example {c : Cx} {s : Span} {e : SExpr} {f : Ident} {d n dst}
    (scan : BodyLimits.Scanned (d+1) (ValueScan.scanCx c) (n+1)
      (.value (.mk (.field e f) s)))
    (stored : c.resAtRec c.unit f.span = none)
    (regular : BodyLimits.Failure.immediate c e = false)
    (hit : c.wantAtRec c.unit s = some dst) :
    ∃ k, n = k+2 ∧ BodyLimits.Scanned d (ValueScan.scanCx c) k (.value e) := by
  simpa [BodyLimits.Failure.charge,hit] using fieldBudget scan stored regular

-- No regularity or resolution assumption is needed on the stored
-- branch of a converted visit.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e field s w raw mid result after fuel Γ c τ depth n dst}
    (here : Visit rs (d+1) b (.mk (.field e field) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs) (hit : c.wantAtRec c.unit s = some dst)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n (.value (.mk (.field e field) s))) :
    DerivedRun d b e field raw mid ∨
      ∃ k, n = k+3 ∧ c.resAtRec c.unit field.span = none ∧
        BodyLimits.Scanned (depth-1) (ValueScan.scanCx c) k (.value e) := by
  rcases here.fieldBranch roots scan with call |
    ⟨_,_,_,_,_,k,_,_,_,_,_,_,empty,cost,child⟩
  · exact .inl call
  simp [BodyLimits.Failure.charge,hit] at cost
  exact .inr ⟨k,by omega,empty,child⟩

-- A marked stored projection only requires the underlying receiver.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e f s w raw mid result after fuel Γ c τ depth n dst}
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+1) (.value (.mk (.field e f) s)))
    (hit : c.wantAtRec c.unit s = some dst) (stored : ¬ DerivedRun d b e f raw mid)
    (child : ∀ {v σ id}, ProjectionBase c d b e v mid (depth-1) (n-2) σ → v.ty = .def_ id →
      ∃ term, trAt (n-2+1) Φ Γ {c with met := some (c.unit,s.lo,s.hi)} σ e = .ok term) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.field e f) s) τ :=
  here.converted roots trivial hit
    ((here.markedField roots scan hit (fun _ _ => child)).resolve_left stored)

-- Changing the parent marker cannot expose a conversion for a
-- nominal receiver, even if the receiver is a computed value.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e f s w raw mid result after fuel Γ c τ depth k v σ id}
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (base : ProjectionBase c d b e v mid depth k σ) (ty : v.ty = .def_ id) :
    ({c with met := some (c.unit,s.lo,s.hi)} : Cx).wantAtRec c.unit e.sp = none :=
  here.receiverPlain roots base ty

-- The declared stored self field needs no projection or receiver IH.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x f s w raw mid result after fuel Γ c τ depth n id name fs fd}
    (here : Visit rs (d+1) b (.mk (.field (.mk .selfValue x) f) s)
      w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.field (.mk .selfValue x) f) s)))
    (hit : c.wantAtRec c.unit s = some .nat) (owner : b.body.selfTy = .def_ id)
    (row : b.types[id]? = some ⟨name,.struct fs⟩) (stored : fs.find? (·.name == f.text) = some fd) :
    BodyExpr.Ready n Φ Γ c (.mk (.field (.mk .selfValue x) f) s) τ :=
  (here.convertedSelfField roots scan hit).resolve_left
    fun call => call.notStoredSelf owner row stored

-- The projection marker uses s, the receiver type uses x, and the
-- variable resolution uses p.span. None must be identified.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b p x f s w raw mid result after fuel Γ c τ depth n dst}
    (here : Visit rs (d+1) b (.mk (.field (.mk (.path p) x) f) s)
      w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+1)
      (.value (.mk (.field (.mk (.path p) x) f) s)))
    (hit : c.wantAtRec c.unit s = some dst) (seen : LocalPath b p)
    (stored : ¬ DerivedRun d b (.mk (.path p) x) f raw mid) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.field (.mk (.path p) x) f) s) τ := by
  apply here.converted roots trivial hit
  refine (here.markedField (Φ := Φ) roots scan hit ?_).resolve_left stored
  intro _ _ v σ id base ty
  exact (here.directBase (Φ := Φ) roots base
    (.path seen (here.receiverPlain roots base ty))).2

-- The second component gets its actual checker type, even when
-- translation spends one step on a recorded destination.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e pos s w raw mid result after fuel Γ c τ depth n dst}
    (here : Visit rs (d+1) b (.mk (.component e 1 pos) s)
      w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs) (hit : c.wantAtRec c.unit s = some dst)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n (.value (.mk (.component e 1 pos) s))) :
    ∃ cs k, c.tyAtRec c.unit e.sp = some (.tuple cs) ∧ cs[1]? = some raw.ty ∧
      n = k+3 ∧ BodyLimits.Scanned (depth-1) (ValueScan.scanCx c) k (.value e) := by
  obtain ⟨v,cs,k,_,ty,item,read,cost,test⟩ := here.componentBranch roots scan
  simp [BodyLimits.Failure.charge,hit] at cost
  exact ⟨cs,k,read.trans (congrArg some ty),item,by omega,test⟩

-- A tuple operand can carry its own conversion. The outer proof
-- only needs its translation under the actual component marker.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e j pos s w raw mid result after fuel Γ c τ depth n dst}
    (here : Visit rs (d+1) b (.mk (.component e j pos) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+1) (.value (.mk (.component e j pos) s)))
    (hit : c.wantAtRec c.unit s = some dst)
    (child : ∀ {v σ cs}, ProjectionBase c d b e v mid (depth-1) (n-2) σ →
      v.ty = .tuple cs → cs[j]? = some raw.ty →
      ∃ term, trAt (n-2+1) Φ Γ {c with met := some (c.unit,s.lo,s.hi)} σ e = .ok term) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.component e j pos) s) τ :=
  here.converted roots trivial hit (here.markedComponent roots scan hit (fun _ => child))

-- A converted projection of a local tuple needs no supplied term
-- or path resolution, including when the local has a destination.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b p x j pos s w raw mid result after fuel Γ c τ depth n dst}
    (here : Visit rs (d+1) b (.mk (.component (.mk (.path p) x) j pos) s)
      w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+1)
      (.value (.mk (.component (.mk (.path p) x) j pos) s)))
    (hit : c.wantAtRec c.unit s = some dst) (seen : LocalPath b p) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.component (.mk (.path p) x) j pos) s) τ := by
  apply here.converted roots trivial hit
  refine here.markedComponent roots scan hit ?_
  intro _ v σ cs base ty item
  exact (here.tupleLocal (Φ := Φ) roots base ty item seen).2

-- A second destination at the operand uses the operand's layout,
-- independent of the projected component's destination.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x j pos s w raw mid result after fuel Γ c τ depth k v σ dst}
    (here : Visit rs (d+1) b (.mk (.component x j pos) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (base : ProjectionBase c d b x v mid depth k σ)
    (hit : c.wantAtRec c.unit x.sp = some dst) (a : Tm Φ Γ σ) :
    ∃ term, natMeet c v.ty dst ⟨σ,a⟩ = .ok ⟨σ,term⟩ :=
  PartsAt.meet (here.tupleDestination roots base hit).2.2 a

-- The tuple check supplies address separation even for a singleton.
-- The operand pays one conversion under the parent's marker.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b k x j pos s w raw mid result after fuel Γ c τ depth n dst v σ cs}
    (here : Visit rs (d+1) b (.mk (.component (.mk k x) j pos) s)
      w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (base : ProjectionBase c d b (.mk k x) v mid depth (n+1) σ)
    (hit : c.wantAtRec c.unit x = some dst)
    (ty : v.ty = .tuple cs) (item : cs[j]? = some raw.ty)
    (inner : ∃ a, tr n Φ Γ {c with met := some (c.unit,x.lo,x.hi)} (.mk k x) = .ok ⟨σ,a⟩) :
    ∃ a, trAt (n+2) Φ Γ {c with met := some (c.unit,s.lo,s.hi)} σ (.mk k x) = .ok a := by
  refine (here.tupleArgument (Φ := Φ) roots base ty item ?_).2
  simpa only [Surface.Expr.sp,BodyLimits.Failure.charge,hit,Option.isSome_some,
    ↓reduceIte,Nat.add_sub_cancel] using inner

-- An operand with no destination keeps the enclosing marker and
-- uses all of its value budget, even when it is not a local path.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x j pos s w raw mid result after fuel Γ c τ depth n v σ cs}
    (here : Visit rs (d+1) b (.mk (.component x j pos) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (base : ProjectionBase c d b x v mid depth n σ)
    (plain : c.wantAtRec c.unit x.sp = none)
    (ty : v.ty = .tuple cs) (item : cs[j]? = some raw.ty)
    (inner : ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} x = .ok ⟨σ,a⟩) :
    ∃ a, trAt (n+1) Φ Γ {c with met := some (c.unit,s.lo,s.hi)} σ x = .ok a := by
  refine (here.tupleArgument (Φ := Φ) roots base ty item ?_).2
  simpa only [BodyLimits.Failure.charge,plain,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,Nat.sub_zero] using inner

-- The stored branch of the induction recovers the expected-layout
-- result without invoking the derived-method continuation.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x f s w raw mid result after fuel Γ c τ depth n dst}
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (fits : n+1 ≤ fuel) (hit : c.wantAtRec c.unit s = some dst)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+1) (.value (.mk (.field x f) s)))
    (stored : ¬ DerivedRun d b x f raw mid)
    (go : SmallerValues rs Φ Γ {c with met := some (c.unit,s.lo,s.hi)} d) :
    ∃ a, trAt (n+2) Φ Γ c τ (.mk (.field x f) s) = .ok a := by
  have inner := (Visit.storedProjection roots here fits scan hit go).resolve_left stored
  exact (here.converted (Φ := Φ) roots trivial hit inner).2

-- A self receiver need not have a source local. Neither the
-- operand translation nor a missing conversion is supplied here.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x j pos s w raw mid result after fuel Γ c τ depth n dst}
    (here : Visit rs (d+1) b (.mk (.component (.mk .selfValue x) j pos) s)
      w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+1)
      (.value (.mk (.component (.mk .selfValue x) j pos) s)))
    (hit : c.wantAtRec c.unit s = some dst) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.component (.mk .selfValue x) j pos) s) τ := by
  apply here.converted roots trivial hit
  refine here.markedComponent roots scan hit ?_
  intro _ v σ cs base ty item
  exact (here.tupleSelf (Φ := Φ) roots base ty item).2

-- Either kind of direct operand completes the component without
-- any scan induction callbacks or a condition on the operand span.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x j pos s w raw mid result after fuel Γ c τ depth n dst}
    (here : Visit rs (d+1) b (.mk (.component x j pos) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+1) (.value (.mk (.component x j pos) s)))
    (hit : c.wantAtRec c.unit s = some dst) (direct : DirectOperand b x) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.component x j pos) s) τ := by
  apply here.converted roots trivial hit
  refine here.markedComponent roots scan hit ?_
  intro _ v σ cs base ty item
  exact (here.directTuple (Φ := Φ) roots base ty item direct).2

-- The key that translation reconstructs has the signature of the
-- function recorded at the field-name span.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b x f s w raw mid result after fuel Γ c τ depth k id key σ}
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (site : DerivedSite c d b x f raw mid depth k id key σ) :
    ∃ name ps, c.resAtRec c.unit f.span = some (.fn name) ∧
      c.derivedKey (.def_ id) f.text = some name ∧
      c.st.callables.get? name = some (.fn ps raw.ty) := by
  obtain ⟨method,ps,sig⟩ := site.dispatch roots here
  exact ⟨key,ps,site.resolved,method,sig⟩

-- No receiver translation is supplied for a direct getter call.
-- Inlining is indexed by the surviving signature and exact term.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x f s w raw mid result after fuel Γ c τ depth k id key σ}
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (site : DerivedSite c d b x f raw mid depth k id key σ)
    (direct : DirectOperand b x)
    (invoke : ∀ {ps}, c.st.callables.get? key = some (.fn ps raw.ty) →
      ∀ a : Tm Φ Γ σ, tr k Φ Γ c x = .ok ⟨σ,a⟩ →
        ∃ z, inlineFn k Φ Γ c key (some ⟨σ,a⟩) (some x) [] = .ok ⟨τ,z⟩) :
    DerivedCall Φ Γ c k id x f key σ τ := by
  refine site.finish (mark := c.met) roots here ?_
  intro _ ps sig
  exact ⟨fun absent => (absent direct).elim,invoke sig⟩

-- A getter uses tr on its receiver, so no trAt charge intervenes.
example {c : Cx} {s : Span} {e : SExpr} {f : Ident} {d n key}
    (scan : BodyLimits.Scanned (d+1) (ValueScan.scanCx c) (n+1)
      (.value (.mk (.field e f) s)))
    (plain : c.wantAtRec c.unit s = none)
    (hit : c.resAtRec c.unit f.span = some (.fn key)) :
    BodyLimits.Scanned d (ValueScan.scanCx c) n (.value e) :=
  (fieldCallScan scan plain hit).2.1

-- Each function field consumes one unit even when its receiver
-- is another getter. The innermost value retains the caller's scan.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b x w Γ c n outer inner} {g f : Ident} {s t : Span}
    (roots : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs Γ c (d+6) b (.mk (.field (.mk (.field x f) t) g) s) w (n+2))
    (a : c.wantAtRec c.unit s = none) (b' : c.wantAtRec c.unit t = none)
    (first : c.resAtRec c.unit g.span = some (.fn outer))
    (second : c.resAtRec c.unit f.span = some (.fn inner))
    (regular : BodyLimits.Failure.immediate c x = false)
    (free : BodyLimits.Failure.boundKey c x = none) :
    LocalScan c n x := by
  have child : ValuePath rs Γ c (d+3) b (.mk (.field x f) t) none (n+1) :=
    .getter path a first
  exact ValuePath.scanned roots (.getter (i := d) child b' second) regular free

-- Recover the pre-write state and keep the two units of path slack.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b x f s w raw mid result after Γ c τ depth k id key σ}
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after (k+3) Γ c τ)
    (plain : c.wantAtRec c.unit s = none)
    (site : DerivedSite c d b x f raw mid depth k id key σ) :
    ∃ i p m v u, d = i+2 ∧ Visit rs i b x none p m v u (k+2) Γ c σ ∧
      (Check.noteRes f.span (.fn key)).run u = .ok ((),mid) :=
  site.operand here plain (by omega)

-- A getter on another field can pass the translated term directly.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x f g s t w raw mid result after Γ c τ depth k id key σ}
    (here : Visit rs (d+1) b (.mk (.field (.mk (.field x g) t) f) s) w
      raw mid result after (k+3) Γ c τ)
    (plain : c.wantAtRec c.unit s = none)
    (site : DerivedSite c d b (.mk (.field x g) t) f raw mid depth k id key σ)
    (go : SmallerValues rs Φ Γ c d) :
    ∃ a, tr k Φ Γ c (.mk (.field x g) t) = .ok ⟨σ,a⟩ :=
  (site.receiverReady here plain (by omega) go).1

-- An arbitrary unconverted getter needs no translation hypothesis
-- for its receiver beyond the induction on smaller checked values.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x f s w raw mid result after Γ c τ depth n id key σ}
    (branches : ScanBranches rs Φ) (bodies : GetterBodies rs Φ) (roots : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after (n+2) Γ c τ)
    (scan : BodyLimits.Scanned (depth+1) (ValueScan.scanCx c) (n+2)
      (.value (.mk (.field x f) s)))
    (plain : c.wantAtRec c.unit s = none)
    (site : DerivedSite c d b x f raw mid depth (n+1) id key σ)
    (go : SmallerValues rs Φ Γ c d) :
    DerivedCall Φ Γ c (n+1) id x f key σ τ := by
  refine site.finish (mark := c.met) roots here ?_
  intro free ps sig
  exact (branches.withGetters roots bodies).pending here (by omega) scan plain (by omega) site free sig go

-- A destination spends one unit before getter dispatch. Both jobs
-- must still have room at the common remaining budget.
example {c : Cx} {s : Span} {e : SExpr} {f : Ident} {d n key dst}
    (scan : BodyLimits.Scanned (d+1) (ValueScan.scanCx c) (n+2)
      (.value (.mk (.field e f) s)))
    (hit : c.wantAtRec c.unit s = some dst)
    (keyed : c.resAtRec c.unit f.span = some (.fn key)) :
    0 < n ∧ FieldCall d c n e f key := by
  simpa [BodyLimits.Failure.charge,hit] using getterBudget scan keyed

-- The marked branch recovers a checked site at the reduced budget.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b x f s w raw mid result after fuel Γ c τ depth n dst}
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+1)
      (.value (.mk (.field x f) s)))
    (hit : c.wantAtRec c.unit s = some dst)
    (run : DerivedRun d b x f raw mid) :
    1 < n ∧ ∃ id key σ, DerivedSite c d b x f raw mid (depth-1) (n-1) id key σ := by
  simpa [BodyLimits.Failure.charge,hit] using run.site here roots scan

-- Mark the field span, keeping the receiver and call in that context.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x f s w raw mid result after fuel Γ c τ depth n id key σ}
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after fuel Γ c τ)
    (site : DerivedSite c d b x f raw mid depth n id key σ)
    (call : DerivedCall Φ Γ {c with met := some (c.unit,s.lo,s.hi)} n id x f key σ τ) :
    ∃ a, tr (n+1) Φ Γ {c with met := some (c.unit,s.lo,s.hi)}
      (.mk (.field x f) s) = .ok ⟨τ,a⟩ :=
  site.project here (.inr rfl) call

-- The field conversion marker leaves a direct receiver readable.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x f s w raw mid result after fuel Γ c τ depth k id key σ}
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (site : DerivedSite c d b x f raw mid depth k id key σ)
    (direct : DirectOperand b x) :
    ∃ a, tr k Φ Γ {c with met := some (c.unit,s.lo,s.hi)} x = .ok ⟨σ,a⟩ :=
  site.receiver roots here (direct.receiver (site.receiverPlain roots here))

-- The getter branch produces the marked term consumed by conversion.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x f s w raw mid result after fuel Γ c τ depth n dst}
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs) (branches : ScanBranches rs Φ) (bodies : GetterBodies rs Φ)
    (fits : n+1 ≤ fuel) (hit : c.wantAtRec c.unit s = some dst)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+1) (.value (.mk (.field x f) s)))
    (run : DerivedRun d b x f raw mid)
    (go : SmallerValues rs Φ Γ {c with met := some (c.unit,s.lo,s.hi)} d) :
    ∃ a, trAt (n+2) Φ Γ c τ (.mk (.field x f) s) = .ok a := by
  have inner := (branches.withGetters roots bodies).markedGetter roots here fits scan hit go run
  exact (here.converted (Φ := Φ) roots trivial hit inner).2

-- At a selected state method, enter supplies a nominal self before
-- the first statement. Exercise the actual checker and marked translator
-- without postulating a component visit or a successful receiver check.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {step r b c Γ id} {d k : Nat} {x s : Span}
    (entry : BodyEntry.Entry rs step r b c)
    (frame : BodyStmt.Frame b Γ c)
    (method : r.fn.selfParam.isSome = true)
    (state : rs.state = .def_ id)
    (plain : c.wantAtRec c.unit x = none) :
    (Check.exprBodyAt (d+1) (.mk .selfValue x) none).run b =
        .ok (({ty := .def_ id} : Check.V),b) ∧
    ∃ σ a, Front.lay c.st Front.layDepth (.def_ id) = some σ ∧
      tr (k+1) Φ Γ {c with met := some (c.unit,s.lo,s.hi)}
        (.mk .selfValue x) = .ok ⟨σ,a⟩ := by
  obtain ⟨start,_,_,_,_,has,owner,enter,_⟩ := entry.block
  have active : b.body.hasSelf = true := by cases enter; exact has.trans method
  have nominal : b.body.selfTy = .def_ id := by
    cases enter
    exact (owner (has.trans method)).trans state
  obtain ⟨_,σ,read,layout,bound⟩ := frame.scope.receiver active
  rw [nominal] at layout
  refine ⟨?_,σ,_,layout,BodyExpr.receiver (cx := {c with met := some (c.unit,s.lo,s.hi)})
    plain read bound⟩
  rw [Check.exprBodyAt.eq_def]
  simp only [_root_.Surface.Expr.k,StateT.run_bind,StateT.run_get,pure_bind,active,
    ↓reduceIte,nominal,StateT.run_pure]
  <;> rfl

-- When a caller has already paid for this field's conversion, an
-- additional unit of fuel does not require a second conversion.
open TypedTLA in
example {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty} {x : SExpr}
    {s : Span} {f : Ident} {n : Nat}
    (done : ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)}
      (.mk (.field x f) s) = .ok ⟨τ,a⟩) :
    BodyExpr.Ready (n+1) Φ Γ {c with met := some (c.unit,s.lo,s.hi)}
      (.mk (.field x f) s) τ :=
  Enclosing.more trivial done

-- Installing a field marker cannot alter the selected statement scan.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {tail step d b ss fuel Γ c j n x} {s : Span}
    (path : BodyStmt.StmtPath rs tail step d b ss fuel Γ c)
    (scan : BodyLimits.Scanned j (BodyStmt.scanCx c) n (.value x)) :
    BodyLimits.Scanned j (ValueScan.scanCx {c with met := some (c.unit,s.lo,s.hi)})
      n (.value x) := by
  change BodyLimits.Scanned j (ValueScan.scanCx c) n (.value x)
  rw [ValueScan.atStatement path]
  exact scan

-- A caller marker preserves the selected scan's pattern evidence.
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {d b x f s w r m v z fuel Γ c τ} {a : BodyLimits.ScanCx}
    (here : Visit rs d b (.mk (.field x f) s) w r m v z fuel Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (same : a.toCx = ValueScan.scanCx {c with met := some (c.unit,s.lo,s.hi)}) :
    BodyLayout.PatternFree a z :=
  (here.saved roots trivial same).patterns

-- A nested field sees the outer getter's marker and the reduced budget.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x f g s t w raw mid result after Γ c τ depth k id key σ dst}
    (here : Visit rs (d+1) b (.mk (.field (.mk (.field x g) t) f) s) w
      raw mid result after (k+2) Γ c τ)
    (hit : c.wantAtRec c.unit s = some dst)
    (site : DerivedSite c d b (.mk (.field x g) t) f raw mid depth k id key σ)
    (go : SmallerValues rs Φ Γ {c with met := some (c.unit,s.lo,s.hi)} d) :
    ∃ a, tr k Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.field x g) t) = .ok ⟨σ,a⟩ :=
  (site.markedReceiverReady here hit (by omega) go).1

-- A marked component of a stored tuple field spends three units
-- on the component and two on the plain field under that marker.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b x w Γ c n outer j pos} {f : Ident} {s t : Span}
    (roots : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs Γ c (d+6) b (.mk (.component (.mk (.field x f) t) j pos) s) w (n+5))
    (a : c.wantAtRec c.unit s = some outer) (b' : c.wantAtRec c.unit t = none)
    (stored : c.resAtRec c.unit f.span = none)
    (regular : BodyLimits.Failure.immediate c x = false)
    (free : BodyLimits.Failure.boundKey c x = none) :
    LocalScan c n x := by
  have child : ValuePath rs Γ {c with met := some (c.unit,s.lo,s.hi)}
      (d+3) b (.mk (.field x f) t) none (n+2) :=
    .markedComponent path a
  have sub := ValuePath.field (i := d) (n := n) child b' stored
  exact sub.scanned (c := {c with met := some (c.unit,s.lo,s.hi)}) roots regular free

-- At a stored projection the receiver can retain two units of
-- path slack. Its translation uses exactly the smaller scan budget.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x f s w raw mid result after Γ c τ depth k y σ dst}
    (here : Visit rs (d+1) b (.mk (.field x f) s) w raw mid result after (k+5) Γ c τ)
    (hit : c.wantAtRec c.unit s = some dst) (stored : c.resAtRec c.unit f.span = none)
    (base : ProjectionBase c d b x y mid depth k σ)
    (go : SmallerValues rs Φ Γ {c with met := some (c.unit,s.lo,s.hi)} d) :
    ∃ term, trAt (k+1) Φ Γ {c with met := some (c.unit,s.lo,s.hi)} σ x = .ok term :=
  (base.fromPath (mark := some (c.unit,s.lo,s.hi)) here
    (.markedField (n := k+2) here.path hit stored) (by omega) go).2

-- The second tuple element pays for the previous element as well
-- as the tuple, list dispatch and recorded conversion.
example {d n c s x y dst}
    (scan : BodyLimits.Scanned (d+1) (ValueScan.scanCx c) (n+4)
      (.value (.mk (.tuple [x,y]) s)))
    (hit : c.wantAtRec c.unit s = some dst) :
    BodyLimits.Scanned d (ValueScan.scanCx c) n (.value y) := by
  obtain ⟨k,paid,child⟩ := (tupleRemaining scan).2 (e := y) (i := 1)
    (List.mk_mem_zipIdx_iff_getElem?.mpr rfl)
  simp [BodyLimits.Failure.charge,hit] at paid
  rwa [show n = k by omega]

-- The second element inherits the tuple marker, the second
-- expectation and the state returned by checking the first.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {Γ c d b a x y s n u t v dst}
    (path : ValuePath rs Γ c (d+3) b (.mk (.tuple [x,y]) s) (some (.tuple [u,t])) (n+4))
    (hit : c.wantAtRec c.unit s = some dst)
    (first : (Check.exprAt d x (some u)).run b = .ok (v,a)) :
    ValuePath rs Γ {c with met := some (c.unit,s.lo,s.hi)} d a y (some t) n := by
  refine .element (pre := [(x,some u)]) (rest := []) (vs := [v]) (fee := 1)
    path (.marked hit) rfl ?_
  simp only [List.mapM_cons,List.mapM_nil,StateT.run_bind,first,BodyHistory.okBind,
    StateT.run_pure,pure_bind]
  rfl

-- The third element uses the remaining budget after conversion
-- even though the caller has already installed the new marker.
example {d n c s x y z dst}
    (scan : BodyLimits.Scanned (d+1) (ValueScan.scanCx c) (n+5)
      (.value (.mk (.tuple [x,y,z]) s)))
    (hit : c.wantAtRec c.unit s = some dst) :
    BodyLimits.Scanned d (ValueScan.scanCx {c with met := some (c.unit,s.lo,s.hi)})
      n (.value z) := by
  obtain ⟨k,cost,child⟩ := ((ValueEntry.marked hit).tupleBudget (n := n+4) scan).2
    (e := z) (i := 2) (List.mk_mem_zipIdx_iff_getElem?.mpr rfl)
  have eq : k = n := by omega
  exact eq ▸ child

-- Spend one conversion step at the tuple and keep both units of
-- slack for the children of an annotated pair.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x y s w raw mid result after Γ c τ depth n dst}
    (here : Visit rs (d+1) b (.mk (.tuple [x,y]) s) w raw mid result after (n+3) Γ c τ)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+1) (.value (.mk (.tuple [x,y]) s)))
    (hit : c.wantAtRec c.unit s = some dst)
    (go : SmallerValues rs Φ Γ {c with met := some (c.unit,s.lo,s.hi)} d) :
    ∃ term, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.tuple [x,y]) s) = .ok ⟨τ,term⟩ := by
  refine (ValueEntry.marked hit).tupleTerm (fuel := n+2) here (by omega) scan tuplePrefixScope ?_
  intro i a e t p m v z σ k f _ eq _ fits sub test
  exact (go (by omega) sub fits test).1

-- Only the marked caller is available for the nested pair. The outer
-- lookup must spend one unit before the inner tuple can be visited.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x y z t s w raw mid result after fuel Γ c τ depth n dst}
    (here : Visit rs (d+1) b (.mk (.tuple [x,.mk (.tuple [y,z]) t]) s)
      w raw mid result after (fuel+1) Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (fits : n ≤ fuel)
    (hit : c.wantAtRec c.unit s = some dst)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+1)
      (.value (.mk (.tuple [x,.mk (.tuple [y,z]) t]) s)))
    (go : SmallerValues rs Φ Γ {c with met := some (c.unit,s.lo,s.hi)} d) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.tuple [x,.mk (.tuple [y,z]) t]) s) τ := by
  apply here.converted selected trivial hit
  refine (ValueEntry.marked hit).tupleTerm here fits scan tuplePrefixScope ?_
  intro i a e t p m v z σ k f _ eq _ room sub child
  exact (go (by omega) sub room child).1

-- Conversion spends one unit before the Boolean wildcard test.
-- The scrutinee keeps five units and the arm gets four.
example (s p : Span) (c : Cx) (e body : SExpr) (depth : Nat) {dst}
    (hit : c.wantAtRec c.unit s = some dst) (read : c.checkTy e.sp = .ok .bool)
    (scan : BodyLimits.Scanned (depth+1) (ValueScan.scanCx c) 7
      (.value (.mk (.match_ e [.mk (.mk .wild p) body p]) s))) :
    ∃ sc : BodyLimits.ScanCx, sc.toCx = ValueScan.scanCx c ∧
      BodyLimits.Failure.visit depth sc 5 (.value e) = .ok () ∧
      BodyLimits.Failure.expected depth sc 4 body = .ok () := by
  obtain ⟨sc,same,test,arms⟩ := (ValueEntry.marked hit).matchScan (k := 4) scan read
  have edge : BodyLayout.ArmPlan.Reaches
      (BodyLayout.ArmPlan.plan sc e.sp false .bool 5 [.mk (.mk .wild p) body p])
      4 body := .test .here
  exact ⟨sc,same,test,edge.passes arms⟩

-- Conversion and dispatch leave the marked scrutinee exactly k+1
-- scan units. The induction receives the actual child output state.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x xs s w raw mid result after Γ c τ depth k dst} {v : Check.V} {u : Check.St}
    (here : Visit rs (d+1) b (.mk (.match_ x xs) s) w raw mid result after (k+5) Γ c τ)
    (roots : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.Scanned (depth+1) (ValueScan.scanCx c) (k+3) (.value (.mk (.match_ x xs) s)))
    (hit : c.wantAtRec c.unit s = some dst)
    (expr : (Check.exprAt d x none).run b = .ok (v,u))
    (go : SmallerValues rs Φ Γ {c with met := some (c.unit,s.lo,s.hi)} d) :
    ∃ σ term, Front.lay st Front.layDepth v.ty = some σ ∧
      tr (k+1) Φ Γ {c with met := some (c.unit,s.lo,s.hi)} x = .ok ⟨σ,term⟩ := by
  obtain ⟨j,m,h,eq,child⟩ := (ValueEntry.marked hit).matchStart (k := k+2) scan
  cases h
  have size : m = k := by omega
  subst m
  obtain ⟨_,i,p,a,σ,dep,sub⟩ := here.scrutinee roots (.marked hit) (by omega) expr child
  obtain ⟨term,ok⟩ := (go (by omega) sub (by omega) child).1
  exact ⟨σ,term,sub.layout,ok⟩

-- A Boolean scrutinee forces ordered dispatch under the outer
-- match marker. There is no constructor assumption.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x xs s w raw mid result after Γ c τ fuel k dst} {a : Tm Φ Γ .bool}
    (here : Visit rs (d+1) b (.mk (.match_ x xs) s) w raw mid result after fuel Γ c τ)
    (recorded : ∀ {v u}, (Check.exprAt d x none).run b = .ok (v,u) → v.ty = .bool)
    (hit : c.wantAtRec c.unit s = some dst)
    (target : c.tyAt s = .ok τ) (read : c.checkTy x.sp = .ok .bool)
    (child : tr k Φ Γ {c with met := some (c.unit,s.lo,s.hi)} x = .ok ⟨.bool,a⟩)
    (queue : OrderedInput Φ st d b x xs w .bool τ .bool {c with met := some (c.unit,s.lo,s.hi)} k Γ) :
    ∃ v, tr (k+1) Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.match_ x xs) s) = .ok ⟨τ,v⟩ :=
  sequentialValue here recorded (.marked hit) rfl target read child rfl queue

-- An Option match that requires ordered binding has no flat payload
-- obligation. Retry keeps the marker and the full scrutinee budget.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x xs s w raw mid result after Γ c τ fuel k dst σ depth} {a : Tm Φ Γ σ}
    (here : Visit rs (d+1) b (.mk (.match_ x xs) s) w raw mid result after fuel Γ c τ)
    (scan : BodyLimits.Scanned (depth+1) (ValueScan.scanCx c) (k+3) (.value (.mk (.match_ x xs) s)))
    (recorded : ∀ {v u}, (Check.exprAt d x none).run b = .ok (v,u) → v.ty = .option .bool)
    (hit : c.wantAtRec c.unit s = some dst)
    (target : c.tyAt s = .ok τ) (read : c.checkTy x.sp = .ok (.option .bool))
    (layout : Front.lay c.st Front.layDepth (.option .bool) = some σ)
    (child : tr (k+1) Φ Γ {c with met := some (c.unit,s.lo,s.hi)} x = .ok ⟨σ,a⟩)
    (ordered : flatNames {c with met := some (c.unit,s.lo,s.hi)} (.option .bool) xs = false)
    (queue : ∀ sc : BodyLimits.ScanCx, sc.toCx = ValueScan.scanCx c →
      (BodyLayout.ArmPlan.ordered sc x.sp (.option .bool) (k+1) xs).run depth sc false (.option .bool) =
        .ok () → OrderedInput Φ st d b x xs w (.option .bool) τ σ
          {c with met := some (c.unit,s.lo,s.hi)} (k+1) Γ) :
    ∃ v, tr (k+2) Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.match_ x xs) s) = .ok ⟨τ,v⟩ := by
  refine scannedValueDispatch (k := k) (fee := 1) (σ := σ)
    (ctors := [("None",[]),("Some",[⟨"0",.bool⟩])])
    here scan recorded (.marked hit) rfl target read layout rfl (fun _ _ _ => ⟨a,child⟩) ?_ queue
  intro sc same pts types known
  rw [ordered] at known
  contradiction

-- The second alternative still belongs to the original source row.
example {Φ : TypedTLA.FnTyEnv} {σ : TypedTLA.Ty} {input : Open Φ σ}
    {c : Cx} {t : Check.Ty} {p q : _root_.Surface.Pattern} {k : Nat} {r : PRes Φ}
    (body : SExpr) (s pos : Span)
    (one : ∀ ps a, p ≠ _root_.Surface.Pattern.mk (.or ps) a)
    (hit : matchPat .testing (k+1) c p t σ input = .ok r) (test : r.isTrue = false) :
    BodyStmt.MatchRhs.Sibling.Route q k (k+3) (.mk (.or [p,q]) s) := by
  have first := QueueAt.expand (QueueAt.start (c := c) (t := t) (input := input)
    (n := k+3) (xs := [.mk (.mk (.or [p,q]) s) body pos]))
  have second := QueueAt.next first one hit test
  obtain ⟨orig,mem,route⟩ := second.route (.head _) .here
  simp only [List.mem_singleton,_root_.Surface.Arm.mk.injEq] at mem
  exact mem.1 ▸ route

-- Check the rejected singleton and the exhaustive queue with the same first arm.
#eval show IO Unit from do
  let start : Check.St := {units := #[default], model := default, record := true}
  let first : _root_.Surface.Arm := .mk (.mk (.bool true) ⟨13,17⟩) (.mk (.bool false) ⟨21,26⟩) ⟨13,26⟩
  let last : _root_.Surface.Arm := .mk (.mk (.bool false) ⟨28,33⟩) (.mk (.bool true) ⟨37,41⟩) ⟨28,41⟩
  let test := fun arms => _root_.Surface.Expr.mk (.match_ (.mk (.bool true) ⟨6,10⟩) arms) ⟨0,43⟩
  let .error diag := (Check.exprAt 32 (test [first]) none).run start
    | throw <| IO.userError "checker accepted a Boolean match missing false"
  unless diag.msg.contains "doesn't cover `false`" do throw <| IO.userError diag.msg
  let .ok (v,st) := (Check.exprAt 32 (test [first,last]) none).run start
    | throw <| IO.userError "checker rejected both Boolean heads"
  let .bool := v.ty | throw <| IO.userError "expected Boolean match result"
  let marked : Cx := {st, unit := 0, fn := "run", met := some (0,0,43)}
  let .ok .bool := marked.checkTy ⟨6,10⟩ | throw <| IO.userError "missing Boolean scrutinee"
  let .ok _ := tr 32 .empty (fun _ => none) marked (test [first,last])
    | throw <| IO.userError "translator rejected marked Boolean match"

-- The scan at a marked Boolean head reads the caller's checker tables.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e body pos fallback other s w raw mid result after fuel Γ τ k} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e
      [.mk (.mk (.bool true) pos) body pos, .mk (.mk (.bool false) other) fallback other]) s)
      w raw mid result after fuel Γ c τ)
    (fits : k+3 ≤ fuel)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = .bool) :
    let marked := {c with met := some (c.unit,s.lo,s.hi)}
    Matched (Γ.extend (marked.temp "ms") .bool) marked.deeper (k+1) (.mk (.bool true) pos)
      .bool (fun _ => varAt (Φ := Φ) (marked.temp "ms") .bool) := by
  obtain ⟨valid,expected⟩ := here.path.index selected
  exact queuePlan (mark := some (c.unit,s.lo,s.hi)) selected here rfl fits valid expected
    (here.tables selected) recorded rfl .start (by rw [BodyLimits.pattern]; rfl)

-- The entry accounts for the scan budget without forcing a destination.
-- Neither the Boolean scrutinee nor the wildcard needs a constructor table.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b x p y q pos s w raw mid result after fuel Γ τ depth n mark fee} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+3+1) b
      (.mk (.match_ (.mk (.bool x) p) [.mk (.mk .wild pos) (.mk (.bool y) q) pos]) s)
      w raw mid result after fuel Γ c τ)
    (fits : n+fee ≤ fuel) (entry : ValueEntry c s mark fee)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+fee)
      (.value (.mk (.match_ (.mk (.bool x) p) [.mk (.mk .wild pos) (.mk (.bool y) q) pos]) s))) :
    BodyExpr.Ready (n+fee) Φ Γ c
      (.mk (.match_ (.mk (.bool x) p) [.mk (.mk .wild pos) (.mk (.bool y) q) pos]) s) τ := by
  apply here.booleanMatch selected entry fits scan
  intro i pat body sp source
  have mem := List.mem_of_getElem? source
  rw [List.mem_singleton] at mem
  cases mem
  exact ⟨_,_,rfl⟩

-- The body is checked in the original arm scope, even when the
-- translated lets come from a later alternative under a marker.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e p q body pos s w raw mid result after fuel Γ τ k v u σ}
    {caller c : Cx} {r first : PRes Φ}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e [.mk (.mk (.or [p,q]) pos) body pos]) s)
      w raw mid result after fuel Γ caller τ)
    (context : c = {caller with met := some (caller.unit,s.lo,s.hi)})
    (fits : k+4 ≤ fuel)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (layout : Front.lay c.st Front.layDepth v.ty = some σ)
    (one : ∀ ps a, p ≠ _root_.Surface.Pattern.mk (.or ps) a)
    (head : matchPat .testing (k+1) c.deeper p v.ty σ
      (fun _ => varAt (c.temp "ms") σ) = .ok first)
    (test : first.isTrue = false)
    (scan : BodyLimits.pattern c false k v.ty q = .ok ())
    (hit : matchPat .testing k c.deeper q v.ty σ (fun _ => varAt (c.temp "ms") σ) = .ok r) :
    ∃ m hint, ArmTrace st d m body hint τ ∧
      BodyStmt.Frame m (BodyStmt.letEnv r.lets (Γ.extend (c.temp "ms") σ)) r.cx ∧
      ReflectsLocals m r.cx := by
  have expanded := QueueAt.expand (QueueAt.start (c := c.deeper) (t := v.ty)
    (input := fun _ => varAt (Φ := Φ) (c.temp "ms") σ)
    (n := k+3) (xs := [.mk (.mk (.or [p,q]) pos) body pos]))
  have later := QueueAt.next expanded one head test
  obtain ⟨_,_,m,hint,_,_,row,frame,back⟩ :=
    later.orderedRow selected here context (by omega) expr layout scan hit
  exact ⟨m,hint,here.armTrace row,frame,back⟩

-- The same marked child hypothesis suffices before a conditional
-- first test and a wildcard fallback with different source bodies.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e left right pos s w raw mid result after fuel Γ τ depth n dst} {c : Cx}
    (laws : ScanCases rs Φ) (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e
      [.mk (.mk (.bool true) pos) left pos,.mk (.mk .wild pos) right pos]) s)
      w raw mid result after fuel Γ c τ)
    (fits : n+1 ≤ fuel) (hit : c.wantAtRec c.unit s = some dst)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+1) (.value (.mk (.match_ e
      [.mk (.mk (.bool true) pos) left pos,.mk (.mk .wild pos) right pos]) s)))
    (go : SmallerValues rs Φ Γ {c with met := some (c.unit,s.lo,s.hi)} d) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.match_ e
      [.mk (.mk (.bool true) pos) left pos,.mk (.mk .wild pos) right pos]) s) τ :=
  here.converted selected trivial hit (laws.matchTerm selected here (.marked hit) rfl fits scan go)

-- The flat probe chooses one payload field. Its local scope is the
-- installed fieldLets context, including the source name.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e xs s w raw mid result after fuel Γ τ k v u cs pts env ctor p rest body name}
    {c : Cx} (ts : List Ty) (pv : Var)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (fits : k+2 ≤ fuel)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (table : c.ctorInfo v.ty = .ok cs) (flat : flatNames c v.ty xs = true)
    (path : ValueChain c k xs Γ (cs.zip pts) env ((ctor,p)::rest))
    (hit : ctorArm ctor.1 (ctor.2.map c.patternField) k xs = .ok ([(0,name)],body)) :
    ∃ m hint y z, (Check.exprAt d body hint).run m = .ok (y,z) ∧
      ReflectsLocals m (fieldLets (Φ := Φ) c ts pv [(0,name)]).2 := by
  obtain ⟨_,_,_,m,hint,_,_,_,row,_,_,back⟩ :=
    path.payloadRow (mark := c.met) selected here rfl fits expr table flat hit
  obtain ⟨y,z,run,_⟩ := row.body
  exact ⟨m,hint,y,z,run,back⟩

-- A skipped constructor installs the sum suffix before either payload role.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e w fuel Γ k xs next rest binds body} {ctor : Families.Matching.Constructor} (p : Ty) {c : Cx} (ty : Ty)
    (source : ValuePath rs Γ c d b e w fuel)
    (selected : BodyLimits.roots st = .ok rs)
    (pick : ctorArm ctor.1 (ctor.2.map c.patternField) k xs = .ok (binds,body)) :
    let env := Γ.extend (generated "m") (Families.Matching.sum (next::rest))
    BodyStmt.Preserves c Γ (env.extend (generated "p") ty) ∧
      BodyStmt.Preserves c Γ (env.extend (generated "ignore") ty) := by
  have skipped := ValueChain.next (ValueChain.start (Γ := Γ) (c := c) (xs := xs)
    (cs := (ctor,p)::next::rest)) pick
  exact ⟨skipped.keep (mark := c.met) source selected rfl (.inr rfl) ty,
    skipped.keep (mark := c.met) source selected rfl (.inl rfl) ty⟩

-- A named pattern can visit the second field first.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e xs s w raw mid result after fuel Γ τ k v u cs pts env ctor p rest body ts}
    {c : Cx}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (fits : k+2 ≤ fuel)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (table : c.ctorInfo v.ty = .ok cs) (flat : flatNames c v.ty xs = true)
    (path : ValueChain c k xs Γ (cs.zip pts) env ((ctor,p)::rest))
    (hit : ctorArm ctor.1 (ctor.2.map c.patternField) k xs = .ok ([(1,"y"),(0,"x")],body))
    (fields : ctor.2.mapM (c.lay ·.ty) = .ok ts) (slot : p = Front.payloadTy ts) :
    let pair := fieldLets (Φ := Φ) c ts (generated "p") [(1,"y"),(0,"x")]
    ∃ m hint y z, (Check.exprAt d body hint).run m = .ok (y,z) ∧
      BodyStmt.Frame m (BodyStmt.letEnv pair.1 (env.extend (generated "p") p)) pair.2 ∧
      ReflectsLocals m pair.2 ∧ BodyHistory.Pass.During z c.st ∧
      ((z.inMono || z.synthetic) = false → ∀ site, c.st.monoRes.get? (c.key,site) = none) := by
  obtain ⟨_,_,m,hint,row,_,frame,back,_⟩ := path.payloadFrame (Φ := Φ)
    (mark := c.met) selected here rfl fits expr table flat hit fields slot
  obtain ⟨y,z,run,_⟩ := row.body
  exact ⟨m,hint,y,z,run,frame,back,here.armDuring selected expr row run,
    here.armFree selected expr row run⟩

-- One conversion and two dispatch steps leave exactly k for
-- payload bodies. The checked path can have additional slack.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e xs s w raw mid result after fuel Γ τ k depth dst} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (fits : k+3 ≤ fuel) (hit : c.wantAtRec c.unit s = some dst)
    (scan : BodyLimits.Scanned (depth+1) (ValueScan.scanCx c) (k+3)
      (.value (.mk (.match_ e xs) s)))
    (go : SmallerValues rs Φ Γ {c with met := some (c.unit,s.lo,s.hi)} d)
    (flat : PayloadBodies Φ Γ {c with met := some (c.unit,s.lo,s.hi)}
      st b d e xs w raw τ depth k)
    (retry : OrderedValueChildren Φ Γ {c with met := some (c.unit,s.lo,s.hi)}
      st b d e xs w τ (depth+1) (k+2)) :
    BodyExpr.Ready (k+3) Φ Γ c (.mk (.match_ e xs) s) τ := by
  apply here.converted selected trivial hit
  refine scannedValueMatch selected here (.marked hit) rfl fits scan ?_
    (here.payloadChildren selected rfl (by omega) flat) retry
  intro _ i a z v u σ eq sub test
  exact (go (by omega) sub (by omega) test).1

-- A nested computed update can translate a match two levels down.
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e w fuel Γ} {c : Cx}
    (source : ValuePath rs Γ c d b e w fuel)
    (selected : BodyLimits.roots st = .ok rs) :
    c.deeper.deeper.temp "ms" ∉ c.live ∧ BodyExpr.MatchScope c.deeper.deeper := by
  have space := source.matchSpace selected
  exact ⟨space.unused _,space.deeper.deeper.scope⟩

-- A payload local leaves the receiver readable with either destination lookup.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e xs s w raw mid result after fuel Γ k v u cs pts env ctor p rest ts q depth τ}
    {c : Cx} {a : BodyLimits.ScanCx}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (fits : k+2 ≤ fuel)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (table : c.ctorInfo v.ty = .ok cs) (flat : flatNames c v.ty xs = true)
    (path : ValueChain c k xs Γ (cs.zip pts) env ((ctor,p)::rest))
    (hit : ctorArm ctor.1 (ctor.2.map c.patternField) k xs =
      .ok ([(0,"x")],.mk .selfValue q))
    (fields : ctor.2.mapM (c.lay ·.ty) = .ok ts) (slot : p = Front.payloadTy ts)
    (passed : BodyLimits.Failure.expected depth a k (.mk .selfValue q) = .ok ())
    (same : a.toCx = ValueScan.scanCx c) :
    let pair := fieldLets (Φ := Φ) c ts (generated "p") [(0,"x")]
    ArmAt Φ τ (BodyStmt.letEnv pair.1 (env.extend (generated "p") p))
      pair.2 k (.mk .selfValue q) := by
  obtain ⟨_,_,_,_,row,_,frame,_,_⟩ := path.payloadFrame (Φ := Φ)
    (mark := c.met) selected here rfl fits expr table flat hit fields slot
  refine here.closeArm (mark := c.met) selected rfl expr row frame rfl same passed ?_
    (by intro _ _ eq; cases eq)
  exact fun _ skip => False.elim (skip q rfl)

-- A plain receiver supplies its result without the remaining-arm callback.
open TypedTLA in
example {st b : Check.St} {d s w τ Γ c a depth n} {Φ : FnTyEnv}
    (trace : ArmTrace st d b (.mk .selfValue s) w τ)
    (frame : BodyStmt.Frame b Γ c) (state : c.st = st)
    (passed : BodyLimits.Failure.expected depth a n (.mk .selfValue s) = .ok ())
    (plain : c.wantAtRec c.unit s = none) :
    PendingArm Φ τ Γ c n (.mk .selfValue s) :=
  trace.pending frame state passed fun other => False.elim (other s rfl plain)

-- The path and expression spans may differ after a pattern bind.
example {a : BodyLimits.ScanCx} {c : Cx} {d k : Nat} {x : Ident}
    (same : a.toCx = ValueScan.scanCx c)
    (passed : BodyLimits.Failure.expected d a (k+3)
      (.mk (.path ⟨[x],⟨10,11⟩⟩) ⟨9,12⟩) = .ok ()) :
    BodyLimits.Scanned d (ValueScan.scanCx c) (k+2)
      (.value (.mk (.path ⟨[x],⟨10,11⟩⟩) ⟨9,12⟩)) := by
  obtain ⟨i,level,scan⟩ := armPathScan same passed
  have eq : i = k+1 := by omega
  subst i
  exact scan

-- Read a pattern local at the smaller expected-type budget.
open TypedTLA in
example {Φ : FnTyEnv} {p : _root_.Surface.Path} {s : Span} {a : BodyLimits.ScanCx}
    {d b Γ c w v after τ depth n}
    (frame : BodyStmt.Frame b Γ c) (seen : LocalPath b p)
    (run : (Check.exprAt d (.mk (.path p) s) w).run b = .ok (v,after))
    (target : Front.lay c.st Front.layDepth v.ty = some τ)
    (later : BodyHistory.Pass.During after c.st)
    (free : (BodyLayout.PathVisit.owner after).2 = false →
      ∀ site, c.st.monoRes.get? (c.key,site) = none)
    (same : a.toCx = ValueScan.scanCx c)
    (passed : BodyLimits.Failure.expected depth a n (.mk (.path p) s) = .ok ())
    (plain : c.wantAtRec c.unit s = none) :
    ArmAt Φ τ Γ c n (.mk (.path p) s) := by
  obtain ⟨k,rfl,scan⟩ := armPathScan same passed
  exact localArmValue frame seen run target later free scan plain

-- A marked match reads a named payload local with or without a conversion.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e xs s w raw mid result after fuel Γ τ k v u cs pts env ctor p rest ts path pos depth}
    {parent c : Cx} {sc : BodyLimits.ScanCx}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ parent τ)
    (context : c = {parent with met := some (parent.unit,s.lo,s.hi)})
    (fits : k+2 ≤ fuel)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (table : c.ctorInfo v.ty = .ok cs) (flat : flatNames c v.ty xs = true)
    (chain : ValueChain c k xs Γ (cs.zip pts) env ((ctor,p)::rest))
    (hit : ctorArm ctor.1 (ctor.2.map c.patternField) k xs =
      .ok ([(0,"x")],.mk (.path path) pos))
    (fields : ctor.2.mapM (c.lay ·.ty) = .ok ts) (slot : p = Front.payloadTy ts)
    (same : sc.toCx = ValueScan.scanCx c)
    (passed : BodyLimits.Failure.expected depth sc k (.mk (.path path) pos) = .ok ())
    (seen : ∀ {pat a m hint},
      BodyExpr.RowAt d xs v.ty raw.ty u w pat (.mk (.path path) pos) a m hint → LocalPath m path) :
    let pair := fieldLets (Φ := Φ) c ts (generated "p") [(0,"x")]
    ArmAt Φ τ (BodyStmt.letEnv pair.1 (env.extend (generated "p") p)) pair.2 k
      (.mk (.path path) pos) := by
  obtain ⟨_,_,_,_,row,_,frame,_,_⟩ := chain.payloadFrame (Φ := Φ)
    selected here context fits expr table flat hit fields slot
  refine here.closeArm selected context expr row frame rfl same passed ?_
    (by intro _ _ eq; cases eq)
  exact fun skip => False.elim (skip path pos rfl (seen row))

-- The recorded getter scan excludes any argument after self.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e f s w raw mid result after fuel Γ τ depth k id key σ} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (site : DerivedSite c d b e f raw mid depth k id key σ) :
    ∃ fn home, c.st.fnDefs.get? key = some (fn,home) ∧
      fn.selfParam.isSome = true ∧ fn.params = [] := by
  obtain ⟨fn,home,_,decl,recv,noArgs⟩ :=
    (site.getter selected here).declaration here.checked selected here.finalState
  exact ⟨fn,home,decl.item,recv,noArgs⟩

-- A foreign getter resets the stacks even under a conversion.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e w raw mid result after fuel Γ τ key home} {c : Cx} {s : _root_.Surface.Span}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ) (foreign : home ≠ c.unit) :
    BodyExpr.GetterInline.Inactive {c with met := some (c.unit,s.lo,s.hi)} key home :=
  (here.getterRoute).resolve_left (fun eq => foreign eq.1)

-- A different key always pays for the callee block.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e f s w raw mid result after fuel Γ τ depth k id key σ} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (site : DerivedSite c d b e f raw mid depth k id key σ) (different : key ≠ c.key) :
    2 < k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,route⟩ := site.getterChecks (mark := c.met) selected here
  exact (route.resolve_left (fun same => different same.2)).2.1

-- No inlineFn hypothesis on a marked, nonrecursive getter.
open TypedTLA in
open BodyExpr.GetterInline in
example {Φ : FnTyEnv} {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e f s w raw mid result after fuel Γ τ depth k id key σ} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (site : DerivedSite c d b e f raw mid depth k id key σ) (different : key ≠ c.key) (recv : Tm Φ Γ σ)
    (body : ∀ {fn home t}, BodyHistory.Declaration c.st key fn home ⟨[t],false,raw.ty⟩ →
      GetterBlock c key fn home k →
      let a := {c with met := some (c.unit,s.lo,s.hi)}
      ReturnScan a key home raw.ty fn.body ∧ BodyTerm (k-2) (scope a key home) recv fn.body τ) :
    ∃ y, inlineFn k Φ Γ {c with met := some (c.unit,s.lo,s.hi)} key
      (some ⟨σ,recv⟩) (some e) [] = .ok ⟨τ,y⟩ := by
  apply site.inlineTerm selected here
  intro fn home t decl receiver empty
  exact ⟨fun _ eq => False.elim (different eq),fun _ _ seen => .inr (body decl seen)⟩

-- The expected wrapper and the local's own conversion each cost one.
open TypedTLA in
example {Φ : FnTyEnv} {p : _root_.Surface.Path} {s : Span} {a : BodyLimits.ScanCx}
    {d b Γ c w v after τ depth k dst}
    (frame : BodyStmt.Frame b Γ c) (seen : LocalPath b p)
    (run : (Check.exprAt d (.mk (.path p) s) w).run b = .ok (v,after))
    (target : Front.lay c.st Front.layDepth v.ty = some τ)
    (later : BodyHistory.Pass.During after c.st)
    (free : (BodyLayout.PathVisit.owner after).2 = false →
      ∀ site, c.st.monoRes.get? (c.key,site) = none)
    (same : a.toCx = ValueScan.scanCx c)
    (passed : BodyLimits.Failure.expected depth a (k+2) (.mk (.path p) s) = .ok ())
    (hit : c.wantAtRec c.unit s = some dst) :
    ∃ t, tr k Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.path p) s) = .ok ⟨τ,t⟩ := by
  obtain ⟨i,eq,scan⟩ := armPathScan same passed
  have level : i = k := by omega
  subst i
  exact (localArmReady frame seen run target later free scan (.marked hit)).1

-- A scrutinee's destination has the child's layout.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e xs s w raw mid result after fuel Γ c τ v u σ dst}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (layout : Front.lay st Front.layDepth v.ty = some σ)
    (site : BodyLimits.site c e.sp = .ok ()) (hit : c.wantAtRec c.unit e.sp = some dst) :
    Front.lay c.st Front.layDepth dst = some σ := by
  obtain ⟨_,_,_,target⟩ := here.slotDestination selected trivial
    (ValueSlot.here expr).scrutinee expr here.frame.recording layout site hit
  exact target

-- The checked body's own exit supplies the type, even under an inferred hint.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e xs s w raw mid result after fuel Γ c τ v u pat body a m hint y out}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (row : BodyExpr.RowAt d xs v.ty raw.ty u w pat body a m hint)
    (run : (Check.exprAt d body hint).run m = .ok (y,out))
    (record : m.record = true) :
    ∃ t, c.tyAtRec c.unit body.sp = some t ∧ Check.compatible t y.ty = true ∧
      (hint = none → t = y.ty) :=
  here.path.slotAgreement selected trivial (ValueSlot.arm expr row run record) run record

-- A payload read uses the local expression's recorded destination.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e xs s w raw mid result after fuel Γ τ k v u cs pts env ctor p rest ts path pos depth dst}
    {parent c : Cx} {sc : BodyLimits.ScanCx}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ parent τ)
    (context : c = {parent with met := some (parent.unit,s.lo,s.hi)})
    (fits : k+2 ≤ fuel)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (table : c.ctorInfo v.ty = .ok cs) (flat : flatNames c v.ty xs = true)
    (chain : ValueChain c k xs Γ (cs.zip pts) env ((ctor,p)::rest))
    (hit : ctorArm ctor.1 (ctor.2.map c.patternField) k xs =
      .ok ([(0,"x")],.mk (.path path) pos))
    (fields : ctor.2.mapM (c.lay ·.ty) = .ok ts) (slot : p = Front.payloadTy ts)
    (same : sc.toCx = ValueScan.scanCx c)
    (passed : BodyLimits.Failure.expected depth sc k (.mk (.path path) pos) = .ok ())
    (dest : c.wantAtRec c.unit pos = some dst) :
    Front.lay c.st Front.layDepth dst = some τ := by
  obtain ⟨_,_,_,_,row,_,frame,_,_⟩ := chain.payloadFrame (Φ := Φ)
    selected here context fits expr table flat hit fields slot
  obtain ⟨_,_,scan⟩ := armPathScan same passed
  subst c
  obtain ⟨_,_,_,layout,_⟩ :=
    here.armDestination (mark := some (parent.unit,s.lo,s.hi)) selected expr row frame rfl scan dest
  exact layout

-- The field case can use the same wrapper as a local path.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e xs s w raw mid result after fuel Γ c τ v u pat x f pos a m hint Δ dst depth k} {cx : Cx}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (row : BodyExpr.RowAt d xs v.ty raw.ty u w pat (.mk (.field x f) pos) a m hint)
    (frame : BodyStmt.Frame m Δ cx) (caller : BodyStmt.caller cx = BodyStmt.caller c)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx cx) (k+1) (.value (.mk (.field x f) pos)))
    (hit : cx.wantAtRec cx.unit pos = some dst)
    (read : BodyExpr.Ready k Φ Δ {cx with met := some (cx.unit,pos.lo,pos.hi)} (.mk (.field x f) pos) τ) :
    ArmAt Φ τ Δ cx (k+2) (.mk (.field x f) pos) :=
  here.convertedArm (mark := c.met) selected expr row frame caller scan hit
    (by rintro ⟨_,bad⟩; contradiction) read

-- Two units cannot cover all three operations on a marked receiver.
example {a : BodyLimits.ScanCx} {c : Cx} {s : Span} {depth dst}
    (same : a.toCx = ValueScan.scanCx c) (hit : c.wantAtRec c.unit s = some dst) :
    BodyLimits.Failure.expected depth a 2 (.mk .selfValue s) ≠ .ok () := by
  intro passed
  obtain ⟨k,eq,paid,_⟩ := armSelfScan same passed
  simp only [BodyLimits.Failure.charge,hit,Option.isSome_some,↓reduceIte] at paid
  omega

-- The scan leaves fuel for the inner receiver at its own marker.
open TypedTLA in
example {st b : Check.St} {d s w τ Γ c depth n dst} {a : BodyLimits.ScanCx} {Φ : FnTyEnv}
    (trace : ArmTrace st d b (.mk .selfValue s) w τ)
    (frame : BodyStmt.Frame b Γ c) (state : c.st = st)
    (same : a.toCx = ValueScan.scanCx c)
    (passed : BodyLimits.Failure.expected depth a n (.mk .selfValue s) = .ok ())
    (hit : c.wantAtRec c.unit s = some dst) :
    BodyExpr.Ready (n-2) Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk .selfValue s) τ := by
  obtain ⟨k,rfl,paid,_⟩ := armSelfScan same passed
  simp [BodyLimits.Failure.charge,hit] at paid
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨_,_,_,_,_,_,checked,target,_⟩ := trace
  rw [← state] at target
  exact checkedReceiver (n := j) checked.body target frame.scope (.inr rfl)

-- Boolean scrutinees cannot inherit an ordinary conversion at their own site.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e xs s w raw mid result after fuel Γ τ v u} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (expr : (Check.exprAt d e none).run b = .ok (v,u)) (boolean : v.ty = .bool)
    (site : BodyLimits.site c e.sp = .ok ()) :
    c.tyAtRec c.unit e.sp = some .bool ∧ c.wantAtRec c.unit e.sp = none :=
  here.booleanSlot selected trivial (ValueSlot.here expr).scrutinee expr
    here.frame.recording boolean site

-- The literal can supply the inferred type or be checked against it.
example {d xs t target u w pat a m hint s}
    (row : BodyExpr.RowAt d xs t target u w pat (.mk (.bool false) s) a m hint) :
    ∃ y out, (Check.exprAt d (.mk (.bool false) s) hint).run m = .ok (y,out) ∧ y.ty = .bool := by
  obtain ⟨y,out,run,_⟩ := row.body
  exact ⟨y,out,run,booleanLiteralResult run⟩

-- The same exclusion holds for a Boolean path read under a match marker.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {d b e xs s w raw mid result after fuel Γ τ v u pat p pos a m hint y out depth k}
    {c cx : Cx} {sc : BodyLimits.ScanCx}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (row : BodyExpr.RowAt d xs v.ty raw.ty u w pat (.mk (.path p) pos) a m hint)
    (run : (Check.exprAt d (.mk (.path p) pos) hint).run m = .ok (y,out))
    (boolean : y.ty = .bool) (record : m.record = true)
    (caller : BodyStmt.caller cx = BodyStmt.caller {c with met := some (c.unit,s.lo,s.hi)})
    (same : sc.toCx = ValueScan.scanCx c)
    (passed : BodyLimits.Failure.expected depth sc k (.mk (.path p) pos) = .ok ()) :
    cx.tyAtRec cx.unit pos = some .bool ∧ cx.wantAtRec cx.unit pos = none := by
  apply here.armBoolean selected expr row run boolean record caller same passed
  simp only [BodyLimits.Failure.immediate,_root_.Surface.Expr.k]
  split <;> first | contradiction | rfl

-- A Boolean arm can inherit a marker without a plain lookup premise.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b e xs s w raw mid result after fuel Γ τ v u pat pos a m hint Δ depth k armPos}
    {parent c cx : Cx} {sc : BodyLimits.ScanCx} {q : Span}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ parent τ)
    (context : c = {parent with met := some (parent.unit,q.lo,q.hi)})
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (row : BodyExpr.RowAt d xs v.ty raw.ty u w pat (.mk (.bool true) pos) a m hint)
    (branch : ValueBranch st d b e xs w v.ty τ (.mk pat (.mk (.bool true) pos) armPos))
    (frame : BodyStmt.Frame m Δ cx) (caller : BodyStmt.caller cx = BodyStmt.caller c)
    (same : sc.toCx = ValueScan.scanCx c)
    (passed : BodyLimits.Failure.expected depth sc k (.mk (.bool true) pos) = .ok ()) :
    ArmAt Φ τ Δ cx k (.mk (.bool true) pos) := by
  apply branch.atExpected passed
  apply here.closeArm selected context expr row frame caller same passed
  exact fun _ _ skip => False.elim (skip true pos rfl)

-- The resolution uses the name span, the marker uses the whole expression.
open TypedTLA in
example {st : Check.St} {rs : BodyLimits.RequestRoots st} {Φ : FnTyEnv}
    {d b w raw mid result after fuel Γ τ depth n fee mark} {c : Cx} {x : Ident}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b (.mk (.path ⟨[x],⟨12,17⟩⟩) ⟨11,18⟩)
      w raw mid result after fuel Γ c τ)
    (ctor : NullaryRun b mid ⟨12,17⟩ raw.ty)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+fee)
      (.value (.mk (.path ⟨[x],⟨12,17⟩⟩) ⟨11,18⟩)))
    (entry : ValueEntry c ⟨11,18⟩ mark fee) :
    BodyExpr.Ready n Φ Γ {c with met := mark} (.mk (.path ⟨[x],⟨12,17⟩⟩) ⟨11,18⟩) τ :=
  scannedNullary selected here (.path _) ctor scan entry

-- A marked path discharges the whole conversion when the name
-- cannot be a constant. No local or constructor witness is required.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d n depth fuel : Nat} {raw result : Check.V} {w : Option Check.Ty}
    {p : _root_.Surface.Path} {s : Span} {dst : Check.Ty}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.path p) s) w raw mid result after fuel Γ c τ)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) (n+1) (.value (.mk (.path p) s)))
    (hit : c.wantAtRec c.unit s = some dst)
    (missing : ∀ key, c.resAtRec c.unit p.span ≠ some (.const key)) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.path p) s) τ := by
  apply here.converted selected trivial hit
  exact here.markedPath selected scan hit fun _ _ _ _ res => False.elim (missing _ res)

-- Replay covers the second alternative of the nested disjunction
-- even when dispatch could already select the enclosing first arm.
example {step : Bool} {sc : BodyLimits.ScanCx} {depth n : Nat}
    {s outer inner loc : Span} {p : _root_.Surface.Path} {q r : _root_.Surface.Pattern}
    {t : Check.Ty} {body fallback : SExpr} :
    let sub := Pattern.mk (.or [r,.mk (.path p) loc]) inner
    let xs : Arms := [.mk (.mk (.or [q,sub]) outer) body outer,.mk (.mk .wild s) fallback s]
    (BodyLayout.ArmPlan.plan sc s step t n xs).run depth sc step t = .ok () →
    sc.toCx.lookupCtor t p = none →
    BodyLimits.roleAgrees sc.toCx loc t .binding = true := by
  intro sub xs ok miss
  have leaf : ArmLeaf xs (.mk (.mk (.path p) loc) body outer) :=
    .expand (ps := [r,.mk (.path p) loc]) (s := inner)
      (.expand (ps := [q,sub]) (s := outer) (.source (.head _)) (by simp [sub])) (by simp)
  simpa only [miss] using leaf.pathRole ok

-- After a conditional prefix, the original scan still checks the
-- constructor index at the head of the remaining queue.
example {Φ : TypedTLA.FnTyEnv} {σ : TypedTLA.Ty} {input : Open Φ σ}
    {c : Cx} {sc : BodyLimits.ScanCx} {step : Bool} {t : Check.Ty}
    {xs rest : Arms} {n k depth i : Nat} {p : _root_.Surface.Path}
    {s loc pos : Span} {body : SExpr} {name fs}
    (path : QueueAt c t input n xs (k+1) (.mk (.mk (.path p) loc) body pos :: rest))
    (ok : (BodyLayout.ArmPlan.plan sc s step t n xs).run depth sc step t = .ok ())
    (hit : sc.toCx.lookupCtor t p = some (i,name,fs)) :
    BodyLimits.roleAgrees sc.toCx loc t (.ctor t i) = true := by
  simpa only [hit] using (path.leaf _ (.head _)).pathRole ok

-- A struct records no constructor at its outer span. Its shorthand
-- still replays a binding at the field span, before StructPattern.
example {c : Cx} {k : Nat} {t : Check.Ty} {s : Span} {p : _root_.Surface.Path}
    {x : Ident} {fs : List Check.Field} {f : Check.Field} {ps : BodyStmt.Guard.Named}
    (row : c.structFields t = .ok fs)
    (field : fs.find? (·.name == x.text) = some f)
    (miss : c.lookupCtor f.ty ⟨[x],x.span⟩ = none)
    (ok : BodyLimits.replayPattern c (k+1) t (.mk (.named p ((x,none)::ps) true) s) = none) :
    BodyLimits.roleAgrees c x.span f.ty .binding = true := by
  obtain ⟨fields,source,children⟩ := replayNamed ok
  rcases source with hit | ⟨_,_,_,bad,_⟩
  · rw [row] at hit
    cases hit
    obtain ⟨_,found,child⟩ := children x none (.head _)
    rw [field] at found
    cases found
    change BodyLimits.replayPattern c k f.ty (.mk (.path ⟨[x],x.span⟩) x.span) = none at child
    simpa only [miss] using replayPathRole child
  rw [row] at bad
  contradiction

-- The constructor indices for Some(None) belong to different owners.
example {c : Cx} {k : Nat} {outer inner : Span} :
    let t := Check.Ty.option .bool
    let p := _root_.Surface.Pattern.mk (.path ⟨[⟨"None",inner⟩],inner⟩) inner
    BodyLimits.replayPattern c (k+1) (.option t)
      (.mk (.positional ⟨[⟨"Some",outer⟩],outer⟩ [p]) outer) = none →
    BodyLimits.roleAgrees c outer (.option t) (.ctor (.option t) 1) = true ∧
    BodyLimits.roleAgrees c inner t (.ctor t 0) = true := by
  intro t p ok
  obtain ⟨i,name,fs,hit,role,children⟩ := replayPositional ok
  change some ((1,"Some",[⟨"0",t⟩]) : Nat × String × List Check.Field) = some (i,name,fs) at hit
  cases hit
  exact ⟨role,replayPathRole (children p ⟨"0",t⟩ (.head _))⟩

-- Follow an arbitrary payload field, then the second tuple component.
example {c : Cx} {k i fee : Nat} {t u v : Check.Ty} {s inner loc : Span}
    {kind items} {q : _root_.Surface.Pattern} {p : _root_.Surface.Path} {name fs}
    (fields : BodyLayout.PatternFields c false t kind fee items)
    (member : (_root_.Surface.Pattern.mk (.tuple [q,.mk (.path p) loc]) inner,
      Check.Ty.tuple [u,v]) ∈ items)
    (ok : BodyLimits.replayPattern c (k+2) t (.mk kind s) = none)
    (hit : c.lookupCtor v p = some (i,name,fs)) :
    BodyLimits.roleAgrees c loc v (.ctor v i) = true := by
  have pair := replayField fields ok member
  have child := replayField (bind := false) (p := .mk (.path p) loc) (u := v)
    .tuple pair (.tail _ (.head _))
  simpa only [hit] using replayPathRole child

-- The ordered value queue needs no plan, budget equality, or type
-- recording premise to recover the comparison for a path binder.
example {st b mid after u : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {τ σ : TypedTLA.Ty} {Φ : TypedTLA.FnTyEnv} {input : Open Φ σ}
    {d fuel n k : Nat} {raw result v : Check.V} {w : Option Check.Ty}
    {p : _root_.Surface.Path} {s loc pos : Span} {e body : SExpr} {xs rest : Arms}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (queue : QueueAt c.deeper v.ty input n xs (k+1) (.mk (.mk (.path p) loc) body pos :: rest))
    (miss : c.lookupCtor v.ty p = none) :
    BodyLimits.roleAgrees c loc v.ty .binding = true := by
  obtain ⟨_,_,pass⟩ := here.replayLeaf selected expr (queue.leaf _ (.head _))
  have clear := replayPathRole pass
  change BodyLimits.roleAgrees c loc v.ty (match c.lookupCtor v.ty p with
    | some (i,_,_) => .ctor v.ty i
    | none => .binding) = true at clear
  simpa only [miss] using clear

-- A later alternative in an action has the same source body. The
-- checked scrutinee determines which role the pattern must replay.
example {Φ : TypedTLA.FnTyEnv} {F : TypedTLA.TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
    {st b z : Check.St} {rs : BodyLimits.RequestRoots st}
    {e body : SExpr} {p : _root_.Surface.Path} {q : _root_.Surface.Pattern}
    {s pos sp loc : Span} {n d Γ c}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e [.mk (.mk (.or [q,.mk (.path p) loc]) s) body pos]) sp)
      z (n+2) Γ c alg out) :
    ∃ v u, (Check.exprAt d e none).run b = .ok (v,u) ∧
      BodyLimits.roleAgrees c loc v.ty (match c.lookupCtor v.ty p with
        | some (i,_,_) => .ctor v.ty i
        | none => .binding) = true ∧
      ∃ a pat m y, Check.enter.run u = .ok ((),a) ∧
        (Check.patternAt d (.mk (.or [q,.mk (.path p) loc]) s) v.ty none).run a = .ok (pat,m) ∧
        (Check.stepBranchAt d body rs.state).run m = .ok ((),y) := by
  obtain ⟨v,u,expr,origin,_,_,pass⟩ := stepReplayLeaf selected reached
    (p := .mk (.path p) loc) (body := body) (loc := pos)
    (.expand (ps := [q,.mk (.path p) loc]) (s := s) (.source (.head _)) (by simp))
  obtain ⟨pre,orig,rest,start,a,pat,m,y,split,_,prior,enter,run,branch⟩ := origin.sourceRun
  cases pre with
  | cons => simp at split
  | nil =>
    cases split
    cases prior
    exact ⟨v,u,expr,replayPathRole (c := ValueScan.scanCx c) pass,a,pat,m,y,enter,run,branch⟩

-- None consumes the first flat probe. The checked Some branch has
-- the wildcard body at the original budget, with no replay hypothesis.
example {Φ : TypedTLA.FnTyEnv} {F : TypedTLA.TyEnv → Type}
    {alg : Alg Φ F} {out : Out Φ F} {st b u z : Check.St} {rs : BodyLimits.RequestRoots st}
    {e left right : SExpr} {s pos sp last : Span} {d Γ c} {v : Check.V}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e [.mk (.mk (.path ⟨[⟨"None",s⟩],s⟩) s) left pos,
        .mk (.mk .wild last) right last]) sp) z (4+2) Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u)) (typed : v.ty = .option .bool) :
    ∃ a : BodyLimits.ScanCx, a.toCx = ValueScan.scanCx c ∧
      BodyLimits.Failure.visit 999 a 4 (.action right) = .ok () := by
  let cs : List Families.Matching.Constructor := [("None",[]),("Some",[⟨"0",.bool⟩])]
  refine (stepFlatHead (cs := cs) (ctor := ("Some",[⟨"0",.bool⟩])) (i := 1) (binds := [])
    (body := right) selected reached expr (by rw [typed]; rfl) (by rw [typed]; rfl) ?_ rfl).2
  refine ⟨[(("None",[]),0)],[],rfl,?_⟩
  intro pair mem
  cases List.mem_singleton.mp mem
  exact ⟨([],left),rfl⟩

-- A specialized binding cannot be rescued by a constructor in the
-- ordinary table when the final path lookup has changed.
example {c : Cx} {k i : Nat} {t u : Check.Ty} {s : Span}
    {p : _root_.Surface.Path} {name fs}
    (recorded : c.st.patternRoles.get? (some c.key,c.unit,s.lo,s.hi) = some (u,.binding))
    (hit : c.lookupCtor t p = some (i,name,fs)) :
    BodyLimits.replayPattern c k t (.mk (.path p) s) ≠ none := by
  intro pass
  have agrees := replayPathRole pass
  rw [hit] at agrees
  rcases roleRecording agrees with seen | ⟨seen,_⟩ <;> rw [recorded] at seen <;> cases seen

-- The queue can already have expanded a disjunction. Pattern induction
-- still starts at the checked source and its actual result state.
example {Φ : TypedTLA.FnTyEnv} {F : TypedTLA.TyEnv → Type} {σ : TypedTLA.Ty}
    {alg : Alg Φ F} {out : Out Φ F} {st b u z : Check.St} {rs : BodyLimits.RequestRoots st}
    {e body : SExpr} {p : _root_.Surface.Pattern} {pos sp : Span} {xs rest : Arms}
    {n k d Γ c} {v : Check.V}
    (selected : BodyLimits.roots st = .ok rs)
    (here : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e xs) sp) z (n+2) Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (path : QueueAt c v.ty (fun _ => varAt (Φ := Φ) c.matchVar σ)
      n xs (k+1) (.mk p body pos :: rest)) :
    ∃ orig a pat m y, ArmLeaf [.mk orig body pos] (.mk p body pos) ∧
      PatternPath rs d a orig v.ty ∧
      (Check.patternAt d orig v.ty none).run a = .ok (pat,m) ∧
      (Check.stepBranchAt d body rs.state).run m = .ok ((),y) ∧
      BodyLimits.replayPattern (ValueScan.scanCx c) checkDepth v.ty orig = none := by
  obtain ⟨_,_,orig,a,pat,m,y,check,source⟩ :=
    (path.leaf _ (.head _)).stepSource selected here
  rw [expr] at check
  cases check
  exact ⟨orig,a,pat,m,y,source⟩

-- The last pattern starts after both earlier checks. Two tuple
-- levels consume two replay steps irrespective of the earlier binds.
example {st b z : Check.St} {rs : BodyLimits.RequestRoots st}
    {c : Cx} {d k : Nat} {u v t : Check.Ty} {s inner : Span}
    {p q x : _root_.Surface.Pattern} {pat}
    (site : PatternPath rs (d+2) b (.mk (.tuple [p,.mk (.tuple [q,x]) inner]) s)
      (.tuple [u,.tuple [v,t]]))
    (run : (Check.patternAt (d+2) (.mk (.tuple [p,.mk (.tuple [q,x]) inner]) s)
      (.tuple [u,.tuple [v,t]]) none).run b = .ok (pat,z))
    (pass : BodyLimits.replayPattern c (k+2) (.tuple [u,.tuple [v,t]])
      (.mk (.tuple [p,.mk (.tuple [q,x]) inner]) s) = none) :
    ∃ a r, PatternPath rs d a x t ∧ (Check.patternAt d x t none).run a = .ok (r,z) ∧
      BodyLimits.replayPattern c k t x = none := by
  obtain ⟨_,_,_,_,_,_,pair,check,last,replay⟩ := site.tupleReplay
    (pre := [(p,u)]) (rest := []) (p := .mk (.tuple [q,x]) inner)
    (t := .tuple [v,t]) run pass rfl
  cases last
  obtain ⟨_,a,r,_,_,_,child,hit,finish,ok⟩ := pair.tupleReplay
    (pre := [(q,v)]) (rest := []) (p := x) (t := t) check replay rfl
  cases finish
  exact ⟨a,r,child,hit,ok⟩

-- The empty set needs a sibling type. The second body supplies it
-- before the checker visits the first source arm.
private theorem secondSetSeed (s t left right item l r : Span) {u b : Check.St} {order : List Nat} :
    let xs : Arms := [.mk (.mk (.bool true) s) (.mk (.set []) left) l,
      .mk (.mk (.bool false) t) (.mk (.set [.mk (.bool true) item]) right) r]
    InferenceOrder xs none u b order → order = [1,0] ∧ b = u := by
  intro xs picked
  obtain ⟨seed,run,eq⟩ := picked.probes
  have probe : ((List.range xs.length).findM? (armCandidate xs)).run u =
      .ok (some 1,u) := by rfl
  rw [probe] at run
  cases run
  exact ⟨eq,rfl⟩

-- The entry for the first source position comes after the other
-- body's successful scope exit, with its inferred sibling type.
example {xs : Arms} {t : Check.Ty} {d rows} {u b z : Check.St}
    {p : _root_.Surface.Pattern} {body : SExpr} {s : Span}
    (seed : InferenceOrder xs none u b [1,0])
    (runs : ValueRuns d xs t b none [1,0] rows z)
    (index : xs[0]? = some (.mk p body s)) :
    ∃ a pat m, (enterRow d t xs 0 [1,0] none).run b = .ok (a,a) ∧
      (Check.patternAt d p t none).run a = .ok (pat,m) := by
  obtain ⟨pat,_,_,a,m,_,_,_,before,enter,run,_⟩ := runs.source seed index
  exact ⟨a,pat,m,before.enter (by decide) enter,run⟩

-- With no expected type, a later seed precedes source index zero.
-- The pattern path uses the entry for index zero after the seed.
example {Γ : TypedTLA.TyEnv} {c : Cx}
    {st b u start z : Check.St} {rs : BodyLimits.RequestRoots st}
    {xs : Arms} {e body : SExpr} {s sp : Span} {p : _root_.Surface.Pattern}
    {d n rows} {v : Check.V}
    (parent : ValuePath rs Γ c (d+3) b (.mk (.match_ e xs) sp) none n)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (picked : InferenceOrder xs none u start [1,0])
    (runs : ValueRuns d xs v.ty start none [1,0] rows z)
    (index : xs[0]? = some (.mk p body s)) :
    ∃ a pat m, PatternPath rs d a p v.ty ∧ (Check.patternAt d p v.ty none).run a = .ok (pat,m) := by
  obtain ⟨pat,_,_,a,m,_,_,_,prior,entry,run,_⟩ := runs.source picked index
  exact ⟨a,pat,m,picked.patternPath parent index expr prior entry,run⟩

-- An expanded second alternative reuses the original pattern's
-- post-state and sibling expectation for its body.
example {Γ : TypedTLA.TyEnv} {c : Cx} {τ : TypedTLA.Ty}
    {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st}
    {e body : SExpr} {s pos sp first last : Span} {d n w} {raw result : Check.V}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e
      [.mk (.mk (.or [.mk (.bool true) first,.mk (.bool false) last]) s) body pos]) sp)
      w raw mid result after n Γ c τ) :
    ∃ t orig a pat m hint v y,
      PatternPath rs d a orig t ∧
      ArmLeaf [.mk orig body pos] (.mk (.mk (.bool false) last) body pos) ∧
      (Check.patternAt d orig t none).run a = .ok (pat,m) ∧
      (Check.exprAt d body hint).run m = .ok (v,y) ∧
      Front.lay st Front.layDepth v.ty = some τ := by
  obtain ⟨scr,_,_,src,path,_⟩ := ArmLeaf.valueSource
    (p := .mk (.bool false) last) (body := body) (loc := pos)
    (.expand (ps := [.mk (.bool true) first,.mk (.bool false) last]) (s := s)
      (.source (.head _)) (.tail _ (.head _))) selected here
  exact ⟨scr.ty,_,_,_,_,_,_,_,path,src.leaf,src.pattern,src.child,src.layout⟩

-- No order, result type or earlier body run is supplied. The empty
-- set gets an expected type from the later nonempty set.
example {Γ : TypedTLA.TyEnv} {c : Cx} {τ : TypedTLA.Ty}
    {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st}
    {e : SExpr} {s t left right item l r sp : Span} {d n} {raw result : Check.V}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e
      [.mk (.mk (.bool true) s) (.mk (.set []) left) l,
       .mk (.mk (.bool false) t) (.mk (.set [.mk (.bool true) item]) right) r]) sp)
      none raw mid result after n Γ c τ) :
    ∃ ty a pat m hint v y, PatternPath rs d a (.mk (.bool true) s) ty ∧
      (Check.patternAt d (.mk (.bool true) s) ty none).run a = .ok (pat,m) ∧
      (Check.exprAt d (.mk (.set []) left) (some hint)).run m = .ok (v,y) := by
  obtain ⟨scr,_,_,order,_,a,pat,m,w,v,y,_,picked,prior,_,path,run,child,_⟩ :=
    here.patternAtIndex (i := 0) (p := .mk (.bool true) s) (body := .mk (.set []) left)
      (loc := l) selected rfl
  obtain ⟨rfl,_⟩ := secondSetSeed s t left right item l r picked
  cases prior with
  | next _ _ _ _ _ later =>
    cases later with
    | here => exact ⟨scr.ty,a,pat,m,_,v,y,path,run,child⟩
    | next _ _ _ _ _ stop => cases stop

-- A later alternative that bound a name attempted the binding
-- observation even if the checker already had a role at that key.
example {b z : Check.St} {p : _root_.Surface.Path} {s : Span} {t : Check.Ty}
    {d : Nat} {names : Exports}
    (checked : (Check.patternAt (d+1) (.mk (.path p) s) t (some names)).run b =
      .ok (.bind,z)) :
    ∃ m, (BodyStmt.Guard.bare d p t).run b = .ok (none,m) ∧
      z.patternRoles = m.observePattern s t .binding := by
  rcases checkedPathObservation checked with ⟨m,miss,_,write⟩ | ⟨_,_,_,_,_,_,bad,_⟩
  · exact ⟨m,miss,write⟩
  cases bad

open BodyStmt.Guard.Observed in
example {c : Cx} {d : Nat} {t : Check.Ty} {b z : Check.St} {w rows}
    {p : _root_.Surface.Path} {sp l r : Span}
    (short : p.segments.length ≤ 1) (left : l ≠ sp) (right : r ≠ sp)
    (runs : ValueRuns (d+2)
      [.mk (.mk (.path p) l) (.mk (.bool true) sp) l,
       .mk (.mk (.path p) r) (.mk (.bool false) sp) r] t b w [1,0] rows z) :
    slot c sp z = slot c sp b := by
  apply survives
  apply runs.roleInterval
  intro j mem pat body loc hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · cases hit; exact .shortBool short right
  · cases hit; exact .shortBool short left

open BodyStmt.Guard.Observed in
example {c : Cx} {d : Nat} {t : Check.Ty} {b z : Check.St} {w rows pat v}
    {p q : _root_.Surface.Path} {sp l : Span} {body : SExpr}
    (short : p.segments.length ≤ 1) (apart : l ≠ sp)
    (runs : ValueRuns (d+2)
      [.mk (.mk (.path p) l) (.mk (.bool true) l) l,
       .mk (.mk (.path q) sp) body sp] t b w [0,1] rows z)
    (row : (1,pat,v) ∈ rows) :
    ∃ a m y target, slot c sp a = slot c sp b ∧
      (Check.patternAt (d+2) (.mk (.path q) sp) t none).run a = .ok (pat,m) ∧
      (Check.exprAt (d+2) body target).run m = .ok (v,y) ∧ slot c sp z = slot c sp y := by
  obtain ⟨_,a,m,target,y,_,_,before,check,child,after⟩ :=
    runs.patternIntervals (c := c) (sp := sp) (p := .mk (.path q) sp)
      (body := body) (pos := sp) (by decide) row rfl (by
        intro j mem ne r e loc hit
        have : j = 0 := by simpa [ne] using mem
        subst j
        cases hit
        exact .shortBool short apart)
  exact ⟨a,m,y,target,survives before,check,child,survives after⟩

open BodyStmt.Guard.Observed in
example {Γ : TypedTLA.TyEnv} {c : Cx} {τ : TypedTLA.Ty}
    {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st}
    {p : _root_.Surface.Path} {s t l pos sp : Span} {d n w} {raw result : Check.V}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ (.mk (.bool true) s)
      [.mk (.mk (.path p) sp) (.mk (.bool false) t) l]) pos)
      w raw mid result after n Γ c τ) :
    ∃ ty a pat m, PatternPath rs d a (.mk (.path p) sp) ty ∧
      a.record = true ∧ a.cur = c.unit ∧ a.within = some c.key ∧
      slot c sp a = slot c sp b ∧
      (Check.patternAt d (.mk (.path p) sp) ty none).run a = .ok (pat,m) ∧
      slot c sp after = slot c sp m := by
  obtain ⟨v,_,a,pat,m,_,_,_,_,path,frame,before,run,child,_,later,_⟩ :=
    here.roleIntervals (i := 0) (sp := sp) (p := .mk (.path p) sp)
      (body := .mk (.bool false) t) (loc := l) selected rfl
      (fun h => boolInterval h) (by
        intro _ _ _ j ne q x u hit
        cases j with
        | zero => contradiction
        | succ k => simp at hit)
  exact ⟨v.ty,a,pat,m,path,frame.recording,frame.unit,frame.owner,survives before,
    run,survives (.seq (boolInterval child) later)⟩

open BodyStmt.Guard.Observed in
example {c : Cx} {Γ : TypedTLA.TyEnv} {a m : Check.St} {t : Check.Ty}
    {sp : Span} {p : _root_.Surface.Path} {d n i : Nat}
    (short : p.segments.length ≤ 1) (frame : BodyStmt.Frame a Γ c)
    (run : (Check.patternAt (d+2) (.mk (.path p) sp) t none).run a = .ok (.ctor i [],m))
    (before : Interval c sp (BodyEntry.recordingStart c.st) a) (after : Interval c sp m c.st)
    (ok : BodyLimits.replayPattern (ValueScan.scanCx c) (n+1) t (.mk (.path p) sp) = none) :
    ∃ name fields, c.lookupCtor t p = some (i,name,fields) := by
  have agree := shortRoleResult short frame run before after ok
  cases hit : c.lookupCtor t p with
  | none => rw [hit] at agree; contradiction
  | some item =>
    obtain ⟨j,name,fields⟩ := item
    rw [hit] at agree
    cases agree
    exact ⟨name,fields,rfl⟩

open BodyStmt.Guard.Observed in
example {Γ : TypedTLA.TyEnv} {c : Cx} {τ : TypedTLA.Ty}
    {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st}
    {p : _root_.Surface.Path} {s t l pos sp : Span} {d n w} {raw result : Check.V}
    (short : p.segments.length ≤ 1)
    (before : Interval c sp (BodyEntry.recordingStart c.st) b) (post : Interval c sp after c.st)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+3) b (.mk (.match_ (.mk (.bool true) s)
      [.mk (.mk (.path p) sp) (.mk (.bool false) t) l]) pos)
      w raw mid result after n Γ c τ) :
    ∃ a m, PatternPath rs (d+2) a (.mk (.path p) sp) .bool ∧
      (Check.patternAt (d+2) (.mk (.path p) sp) .bool none).run a = .ok (.bind,m) := by
  obtain ⟨v,_,a,pat,m,_,_,_,expr,path,run,agree,_⟩ :=
    here.shortRole (i := 0) (body := .mk (.bool false) t) (loc := l)
      selected rfl short before post (fun h => boolInterval h) (by
        intro _ _ _ j ne q x u hit
        cases j with
        | zero => contradiction
        | succ k => simp at hit) (fun h => boolInterval h)
  have ty : v.ty = .bool := by
    obtain ⟨i,x,_,depth,trace⟩ := BodyExpr.traceExpr expr
    rw [trace.resultEq]
    have lit := trace.body
    cases i <;> rw [Check.exprBodyAt.eq_def] at lit
    · contradiction
    · change Except.ok (ε := Check.Diag) (({ ty := .bool } : Check.V),b) = .ok (x,_) at lit
      cases lit
      rfl
  rw [ty] at path run agree
  change pat = .bind at agree
  subst pat
  exact ⟨a,m,path,run⟩

open BodyStmt.Guard.Observed in
example {c : Cx} {b z : Check.St} {p q : _root_.Surface.Path} {sp l r pos : Span}
    {d : Nat} {t : Check.Ty} {pat : Check.IPat}
    (left : p.segments.length ≤ 1) (right : q.segments.length ≤ 1)
    (hl : l ≠ sp) (hr : r ≠ sp)
    (run : (Check.patternAt (d+3) (.mk (.or [.mk (.path p) l,.mk (.path q) r]) pos)
      t none).run b = .ok (pat,z)) :
    slot c sp z = slot c sp b := by
  apply survives
  apply orRoleInterval run
  intro item mem a m result _ child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact shortInterval left child (.apart (.inr hl))
  · exact shortInterval right child (.apart (.inr hr))

open BodyStmt.Guard.Observed in
example {c : Cx} {b z : Check.St} {p : _root_.Surface.Path} {sp pos : Span}
    {d : Nat} {t : Check.Ty} {pat : Check.IPat}
    (hit : (some c.key,c.unit,sp.lo,sp.hi) ∈ b.patternRoles)
    (short : p.segments.length ≤ 1)
    (run : (Check.patternAt (d+3) (.mk (.or [.mk (.path p) sp,.mk (.path p) sp]) pos)
      t none).run b = .ok (pat,z)) :
    slot c sp z = slot c sp b := by
  apply survives
  apply orRoleInterval run
  intro item mem a m result gap child
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at mem
  subst item
  exact occupiedShortInterval hit gap short child

open BodyStmt.Guard.Observed in
example {c : Cx} {st b z : Check.St} {rs : BodyLimits.RequestRoots st} {d k : Nat}
    {t : Check.Ty} {p : _root_.Surface.Pattern} {x y : _root_.Surface.Path} {l r sp pos : Span}
    {pat : Check.IPat}
    (left : x.segments.length ≤ 1) (right : y.segments.length ≤ 1)
    (hl : l ≠ sp) (hr : r ≠ sp)
    (site : PatternPath rs (d+3) b (.mk (.tuple [.mk (.path x) l,p,.mk (.path y) r]) pos)
      (.tuple [.bool,t,.bool]))
    (run : (Check.patternAt (d+3) (.mk (.tuple [.mk (.path x) l,p,.mk (.path y) r]) pos)
      (.tuple [.bool,t,.bool]) none).run b = .ok (pat,z))
    (ok : BodyLimits.replayPattern c (k+1) (.tuple [.bool,t,.bool])
      (.mk (.tuple [.mk (.path x) l,p,.mk (.path y) r]) pos) = none) :
    ∃ a q m, Interval c sp b a ∧ PatternPath rs (d+2) a p t ∧
      (Check.patternAt (d+2) p t none).run a = .ok (q,m) ∧ Interval c sp m z ∧
      BodyLimits.replayPattern c k t p = none := by
  refine site.tupleIntervals run ok (pre := [(.mk (.path x) l,.bool)])
    (rest := [(.mk (.path y) r,.bool)]) rfl ?_
  intro item mem a m result child
  simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact shortInterval left child (.apart (.inr hl))
  · exact shortInterval right child (.apart (.inr hr))

open BodyStmt.Guard.Observed in
example {b z : Check.St} {p : _root_.Surface.Path} {l sp : Span} {t : Check.Ty}
    {d : Nat}
    (bind : (Check.patternAt d (.mk (.path p) l) t none).run b = .ok (.bind,z)) :
    address z sp = address b sp ∧ z.record = b.record ∧ z.body.scopes.tail = b.body.scopes.tail := by
  have runs : ([(_root_.Surface.Pattern.mk (.path p) l,t)].mapM fun x =>
      Check.patternAt d x.1 x.2 none).run b = .ok ([Check.IPat.bind],z) := by
    simp only [List.mapM_cons,List.mapM_nil,StateT.run_bind,bind,BodyHistory.okBind,
      StateT.run_pure,pure_bind]
    <;> rfl
  obtain ⟨lex,eff⟩ := patternListFrame runs
  have flags := lex.2
  simp only [BodyExpr.Lexical.recording,Prod.mk.injEq] at flags
  exact ⟨by simp only [address,flags.1,flags.2.1,flags.2.2,eff.cur],eff.record,
    congrArg Check.Body.scopes lex.1⟩

open BodyStmt BodyStmt.Guard TypedTLA in
example {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {b a : Check.St} {d n : Nat}
    {x : Var} {ξ : Ty} {p : _root_.Surface.Path} {sp : Span} {q : _root_.Surface.Pattern}
    {t u : Check.Ty} {ts : List Ty} {v : Open Φ (Front.tupTy ts)}
    (bind : (Check.patternAt d (.mk (.path p) sp) t none).run b = .ok (.bind,a))
    (site : Lookups c d b (.mk (.path p) sp) t)
    (layouts : Layouts c [t,u] ts) (budget : FieldBudget c n [(.mk (.path p) sp,t)])
    (safe : Protected c x) (read : Reads x ξ v)
    (frame : BodyStmt.Frame b Γ c) (sep : Separate c) (space : Spare c) :
    ∃ r, subPats .testing n c ts v (indexed [(.mk (.path p) sp,t)]) ⟨trueO,true,[],c⟩ = .ok r ∧
      BodyStmt.Frame a (letEnv r.lets Γ) r.cx ∧ Separate r.cx ∧ Spare r.cx := by
  refine tuplePrefixFrame (d := d) (ps := [.mk (.path p) sp,q]) (rest := [(q,u)])
    (results := [.bind]) rfl ?_ ?_ layouts budget safe read frame sep space
  · simp only [List.mapM_cons,List.mapM_nil,StateT.run_bind,bind,BodyHistory.okBind,
      StateT.run_pure,pure_bind]
    <;> rfl
  · exact ⟨site,fun _ _ _ => trivial⟩

example (c : Cx) (s l r : Span) :
    BodyStmt.Guard.FieldBudget c 3 [(.mk .wild l,.bool)] ∧
      BodyLimits.pattern c false 1 .bool (.mk .wild r) = .ok () := by
  exact tuplePrefixBudget (ps := [.mk .wild l,.mk .wild r]) (cs := [.bool,.bool])
    (pos := s) (rest := []) rfl (by
      simp [BodyLimits.pattern,BodyLimits.budget,List.zipIdx_cons,List.forIn_cons,
        Bind.bind,Except.bind,pure,Except.pure])

-- A checked guarded value arm is excluded by the selected scan.
example {d n : Nat} {c : Cx} {x arms s}
    (covered : BodyLimits.Scanned d c n (.value (.mk (.guardedMatch x arms) s))) : False :=
  covered.notGuarded

-- Neither a nested tuple nor its literals require a constructor table.
example (c : Cx) (d : Nat) (b : Check.St) (s : Span) (t : Check.Ty) :
    BodyStmt.Guard.Lookups c d b
      (.mk (.tuple [.mk .wild s, .mk (.tuple [.mk (.int 3) s, .mk (.bool true) s]) s]) s) t := by
  apply LiteralTree.lookups
  apply LiteralTree.tuple
  intro p h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact .wild
  apply LiteralTree.tuple
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact .int
  · exact .bool

-- The nested name is checked after the Boolean, in the same fresh scope.
example (c : Cx) (s : Span) (a : Check.St) (x : Ident) :
    ProductSites c 3 a
      (.mk (.tuple [.mk (.bool false) s, .mk (.tuple [.mk (.path ⟨[x],s⟩) s]) s]) s)
      (.tuple [.bool,.tuple [.int]]) := by
  refine ⟨_,rfl,True.intro,?_⟩
  intro pat b run
  exact ⟨⟨_,rfl,⟨rfl,rfl⟩,fun _ _ _ => True.intro⟩,fun _ _ _ => True.intro⟩

-- The alternative costs one extra probe. At one unit the wildcard
-- has no fuel, at two the very same branch supplies its body.
example (s : Span) (body : SExpr) (name : String) (fields : List PatternField) :
    let arms : Arms := [.mk (.mk (.or [.mk .wild s]) s) body s]
    ctorArm name fields 1 arms = .error exhausted ∧
      ctorArm name fields 2 arms = .ok ([],body) := by
  exact ⟨rfl,rfl⟩

-- Both the first arm and the first alternative miss B. The nested
-- wildcard has no fuel left. Neither later wildcard can win.
example (s inner arm : Span) (left right : SExpr) (sc : BodyLimits.ScanCx) :
    let a := _root_.Surface.Pattern.mk (.path ⟨[⟨"A",s⟩],s⟩) s
    let leaf := _root_.Surface.Pattern.mk .wild inner
    let nested := _root_.Surface.Pattern.mk (.or [leaf]) s
    let xs : Arms := [.mk a left s, .mk (.mk (.or [a,nested,.mk .wild s]) s) right arm,
      .mk (.mk .wild s) left s]
    BodyLayout.ArmPlan.probe sc 2 xs ⟨"B",[]⟩ = some (.exhausted inner,right) ∧
      ctorArm "B" [] 2 xs = .error exhausted ∧ ctorArm "B" [] 3 xs = .ok ([],right) := by
  intro a leaf nested xs
  have site : SpentArm "B" [] 2 xs leaf right arm := by
    refine ⟨[.mk a left s],.mk (.or [a,nested,.mk .wild s]) s,[.mk (.mk .wild s) left s],
      rfl,?_,.alt (pre := [a]) (q := nested) (rest := [.mk .wild s]) ?_
        (.alt (pre := []) (q := leaf) (rest := []) (by simp) .here)⟩
    all_goals intro x mem; cases List.mem_singleton.mp mem; rfl
  have scanned : BodyLayout.ArmPlan.probe sc 2 xs ⟨"B",[]⟩ = some (.exhausted inner,right) :=
    scannedExhaustion.mpr ⟨leaf,arm,site,rfl⟩
  exact ⟨scanned,(probeExhausted (sc := sc) (ctor := ⟨"B",[]⟩)).mpr ⟨_,_,scanned⟩,rfl⟩

-- An ordinary refusal in an earlier alternative stops this probe,
-- even if later alternatives and arms would supply a body.
example (s : Span) (left right : SExpr) (name : String) (fields : List PatternField) :
    ctorArm name fields 2
      [.mk (.mk (.or [.mk (.bool true) s, .mk .wild s]) s) left s,
       .mk (.mk .wild s) right s] =
      .error "translator: not yet a match on a literal or tuple pattern" := rfl

-- A named payload can reorder two fields and use shorthand for one.
-- A later wildcard is irrelevant to both searches.
example (s : Span) (sc : BodyLimits.ScanCx) (left right : SExpr) :
    let ctor : Check.Ctor := ⟨"K",[⟨"x",.bool⟩,⟨"y",.int⟩]⟩
    let p := _root_.Surface.Pattern.mk (.named ⟨[⟨"K",s⟩],s⟩
      [(⟨"y",s⟩,none),(⟨"x",s⟩,some (.mk (.path ⟨[⟨"z",s⟩],s⟩) s))] false) s
    let xs : Arms := [.mk p left s,.mk (.mk .wild s) right s]
    BodyLayout.ArmPlan.probe sc 1 xs ctor = some (.selected,left) := by
  intro ctor p xs
  exact probeSelected.mpr ⟨[(1,"y"),(0,"z")],rfl⟩

-- Some(None) needs an ordered test even though a wildcard could
-- supply a body. A completed flat refusal permits that retry.
example (s : Span) (sc : BodyLimits.ScanCx) (left right : SExpr) :
    let ctor : Check.Ctor := ⟨"Some",[⟨"0",.option .bool⟩]⟩
    let p := _root_.Surface.Pattern.mk (.positional ⟨[⟨"Some",s⟩],s⟩
      [.mk (.path ⟨[⟨"None",s⟩],s⟩) s]) s
    let xs : Arms := [.mk p left s,.mk (.mk .wild s) right s]
    ∃ msg, ctorArm ctor.name (ctor.fields.map sc.toCx.patternField) 1 xs = .error msg ∧
      msg ≠ exhausted := by
  intro ctor p xs
  exact (probeRetry (sc := sc) (ctor := ctor)).mp (.inr ⟨left,rfl⟩)

-- The second constructor retains the original action budget after
-- the first constructor selected a different body.
example (s : Span) (sc : BodyLimits.ScanCx) (left right : SExpr) :
    let xs : Arms := [.mk (.mk (.path ⟨[⟨"None",s⟩],s⟩) s) left s,.mk (.mk .wild s) right s]
    BodyLimits.replaySite sc.toCx (.option .bool) xs = none →
    BodyLayout.ArmPlan.Reaches (BodyLayout.ArmPlan.plan sc s true (.option .bool) 4 xs) 4 right := by
  intro xs roles
  let cs : List Families.Matching.Constructor := [("None",[]),("Some",[⟨"0",.bool⟩])]
  refine ProbeAt.stepReaches (cs := cs) (a := ("Some",[⟨"0",.bool⟩])) (i := 1) (binds := [])
    ?_ rfl rfl roles rfl
  refine ⟨[(("None",[]),0)],[],rfl,?_⟩
  intro pair mem
  cases List.mem_singleton.mp mem
  exact ⟨([],left),rfl⟩

-- The same two probes on a value spend one unit entering the sum
-- chain. Only the right-hand sum variable passes to the second body.
example (s : Span) (sc : BodyLimits.ScanCx) (Γ : TypedTLA.TyEnv) (left right : SExpr) :
    let xs : Arms := [.mk (.mk (.path ⟨[⟨"None",s⟩],s⟩) s) left s,.mk (.mk .wild s) right s]
    BodyLimits.replaySite sc.toCx (.option .bool) xs = none →
    BodyLayout.ArmPlan.Reaches (BodyLayout.ArmPlan.plan sc s false (.option .bool) 4 xs) 3 right := by
  intro xs roles
  let cs : List Families.Matching.Constructor := [("None",[]),("Some",[⟨"0",.bool⟩])]
  have path : ValueChain sc 3 xs Γ (cs.zip [.bool,.bool]) (Γ.extend (generated "m") .bool)
      [(("Some",[⟨"0",.bool⟩]),.bool)] :=
    .next (ctor := ("None",[])) (p := .bool) (binds := []) (body := left) .start rfl
  exact ValueChain.reaches (sc := sc) (cs := cs) (pts := [.bool,.bool]) (binds := [])
    path rfl rfl rfl roles rfl

-- The first constructor succeeds. The next one hits zero fuel on
-- the inner wildcard, before the trailing arm can be selected.
example (s inner : Span) (sc : BodyLimits.ScanCx) (Γ : TypedTLA.TyEnv) (left right : SExpr) :
    let xs : Arms := [.mk (.mk (.path ⟨[⟨"None",s⟩],s⟩) s) left s,
      .mk (.mk (.or [.mk .wild inner]) s) right s,.mk (.mk .wild s) left s]
    BodyLimits.replaySite sc.toCx (.option .bool) xs = none →
    BodyLayout.ArmPlan.Issue sc (.option .bool)
      (BodyLayout.ArmPlan.plan sc s false (.option .bool) 2 xs) inner (.limit .bodyFuel) := by
  intro xs roles
  let cs : List Families.Matching.Constructor := [("None",[]),("Some",[⟨"0",.bool⟩])]
  have path : ValueChain sc 1 xs Γ (cs.zip [.bool,.bool]) (Γ.extend (generated "m") .bool)
      [(("Some",[⟨"0",.bool⟩]),.bool)] :=
    .next (ctor := ("None",[])) (p := .bool) (binds := []) (body := left) .start rfl
  refine ValueChain.issue (cs := cs) (pts := [.bool,.bool]) (body := right) (pos := s)
    (leaf := .mk .wild inner) path rfl rfl rfl roles ?_
  refine ⟨[.mk (.mk (.path ⟨[⟨"None",s⟩],s⟩) s) left s],.mk (.or [.mk .wild inner]) s,
    [.mk (.mk .wild s) left s],rfl,?_,.alt (pre := []) (rest := []) (by simp) .here⟩
  intro arm mem
  cases List.mem_singleton.mp mem
  rfl

-- None succeeds before Some(None) forces an ordered retry. Resuming
-- at three instead of four would leave only one unit for the second body.
example (s outer inner : Span) (sc : BodyLimits.ScanCx) (Γ : TypedTLA.TyEnv) (left right other : SExpr) :
    let n := _root_.Surface.Pattern.mk (.path ⟨[⟨"None",s⟩],s⟩) s
    let p := _root_.Surface.Pattern.mk (.positional ⟨[⟨"Some",outer⟩],outer⟩
      [.mk (.path ⟨[⟨"None",inner⟩],inner⟩) inner]) outer
    let xs : Arms := [.mk n left s,.mk p right s,.mk (.mk .wild s) other s]
    BodyLimits.replaySite sc.toCx (.option (.option .bool)) xs = none →
    BodyLayout.ArmPlan.Reaches
      (BodyLayout.ArmPlan.plan sc s false (.option (.option .bool)) 4 xs) 2 right := by
  intro n p xs roles
  let cs : List Families.Matching.Constructor := [("None",[]),("Some",[⟨"0",.option .bool⟩])]
  let pts : List TypedTLA.Ty := [.bool,.sum .bool .bool]
  have retry : ValueRetry sc 3 xs Γ (cs.zip pts) (.option (.option .bool))
      "translator: nested constructor pattern" := by
    refine .declined rfl ⟨Γ.extend (generated "m") (.sum .bool .bool),
      ("Some",[⟨"0",.option .bool⟩]),.sum .bool .bool,[],?_,rfl⟩
    exact .next (ctor := ("None",[])) (p := .bool) (binds := []) (body := left) .start rfl
  obtain ⟨bodies,plan⟩ := ValueRetry.ordered (sc := sc) (s := s) (cs := cs) (pts := pts)
    retry (by decide) rfl rfl roles
  rw [plan]
  clear plan
  induction bodies with
  | nil => exact .test (.arm (.test .here))
  | cons _ _ ih => exact .arm ih

-- Replaying the nested retry reads three distinct records. Changing
-- just the nested role must stop before the retry can select a body.
#eval show IO Unit from do
  let inner := Check.Ty.option .bool
  let outer := Check.Ty.option inner
  let st : Check.St := {units := #[default], model := default, record := true}
  let roles := st.patternRoles
    |>.insert (none,0,13,17) (outer,.ctor outer 0)
    |>.insert (none,0,24,34) (outer,.ctor outer 1)
    |>.insert (none,0,29,33) (inner,.ctor inner 0)
  let c : BodyLimits.ScanCx := { st, unit := 0, fn := "run", source := Thunk.mk fun _ => some st }
  let path := fun name i => _root_.Surface.Path.mk [⟨name,i,i+4⟩] ⟨i,i+4⟩
  let p := Pattern.mk (.positional (path "Some" 24) [.mk (.path (path "None" 29)) ⟨29,33⟩]) ⟨24,34⟩
  let body := Expr.mk (.bool true) ⟨37,41⟩
  let xs : Arms := [.mk (.mk (.path (path "None" 13)) ⟨13,17⟩) body ⟨13,22⟩,
    .mk p body ⟨24,41⟩,.mk (.mk .wild ⟨42,43⟩) body ⟨42,48⟩]
  let replay := fun roles => BodyLimits.replaySite { c.toCx with st := {st with patternRoles := roles} } outer xs
  unless (replay roles).isNone do throw <| IO.userError "valid nested roles rejected"
  let some ⟨29,33⟩ := replay (roles.insert (none,0,29,33) (inner,.binding))
    | throw <| IO.userError "changed nested role escaped replay"

-- A scan at six units leaves five for the scrutinee and four
-- for the selected payload, even under a nonempty local environment.
example (s : Span) (c : Cx) (e body : SExpr) (depth : Nat)
    (plain : c.wantAtRec c.unit s = none) (read : c.checkTy e.sp = .ok (.option .bool))
    (scan : BodyLimits.Scanned (depth+1) (ValueScan.scanCx c) 6
      (.value (.mk (.match_ e [.mk (.mk .wild s) body s]) s))) :
    ∃ sc : BodyLimits.ScanCx, sc.toCx = ValueScan.scanCx c ∧
      BodyLimits.Failure.visit depth sc 5 (.value e) = .ok () ∧
      BodyLimits.Failure.expected depth sc 4 body = .ok () := by
  obtain ⟨sc,same,test,arms⟩ := (ValueEntry.plain plain).matchScan (k := 4) scan read
  have edge : BodyLayout.ArmPlan.Reaches
      (BodyLayout.ArmPlan.plan sc e.sp false (.option .bool) 5 [.mk (.mk .wild s) body s])
      4 body := .here
  exact ⟨sc,same,test,edge.passes arms⟩

-- The same wildcard tests a Boolean once but visits both Option payloads.
-- The constructor premise of scannedValueDispatch excludes the former.
example (sc : BodyLimits.ScanCx) (s : Span) (body : SExpr) :
    let p := _root_.Surface.Pattern.mk .wild s
    let xs : Arms := [.mk p body s]
    (∀ cs, sc.toCx.ctorInfo .bool ≠ .ok cs) ∧
    BodyLayout.ArmPlan.plan sc s false .bool 3 xs = .test 2 p (.arm 2 body .done) ∧
    sc.toCx.ctorInfo (.option .bool) = .ok [("None",[]),("Some",[⟨"0",.bool⟩])] ∧
    BodyLayout.ArmPlan.plan sc s false (.option .bool) 3 xs = .arm 2 body (.arm 2 body .done) :=
  ⟨fun _ h => by contradiction,rfl,rfl,rfl⟩

private def boolWildcard : SExpr :=
  .mk (.match_ (.mk (.bool true) ⟨6,10⟩)
    [.mk (.mk .wild ⟨13,14⟩) (.mk (.bool false) ⟨18,23⟩) ⟨13,23⟩]) ⟨0,25⟩

-- Run the checker with recording enabled, then use those tables for both
-- the scan and translation. Three units leave no fuel for the body literal.
#eval show IO Unit from do
  let start : Check.St := {units := #[default], model := default, record := true}
  let .ok (v,st) := (Check.exprAt 32 boolWildcard none).run start
    | throw <| IO.userError "checker rejected Boolean wildcard"
  let c : Cx := {st, unit := 0, fn := "run"}
  let .bool := v.ty | throw <| IO.userError "wrong match result type"
  let .ok .bool := c.checkTy ⟨6,10⟩ | throw <| IO.userError "missing Boolean scrutinee"
  let sc : BodyLimits.ScanCx := { ValueScan.scanCx c with source := Thunk.mk fun _ => some st }
  let .ok () := BodyLimits.Failure.visit 32 sc 4 (.value boolWildcard)
    | throw <| IO.userError "scanner rejected Boolean wildcard"
  let .error ⟨.limit .bodyFuel,_,_,⟨18,23⟩,_⟩ := BodyLimits.Failure.visit 32 sc 3 (.value boolWildcard)
    | throw <| IO.userError "expected fuel exhaustion at the wildcard body"
  let run := fun n => tr n .empty (fun _ => none) c boolWildcard
  let .ok r := run 4 | throw <| IO.userError "translator rejected Boolean wildcard"
  let .letIn _ (.boolLit true) (.boolLit false) := r.tm.e
    | throw <| IO.userError "expected ordered wildcard translation"
  let .error msg := run 3 | throw <| IO.userError "missing wildcard fuel charge"
  unless msg == exhausted do throw <| IO.userError msg

-- Both Option probes expand the same source arm. Each uses the
-- checked Boolean body in its own payload environment.
#eval show IO Unit from do
  let start : Check.St := {
    units := #[default], model := default, record := true
    body := { ctx := .fn, scopes := [[("opt",.option .bool,.none)]] } }
  let x := _root_.Surface.Expr.mk (.path ⟨[⟨"opt",⟨6,9⟩⟩],⟨6,9⟩⟩) ⟨6,9⟩
  let l := Pattern.mk (.path ⟨[⟨"None",⟨12,16⟩⟩],⟨12,16⟩⟩) ⟨12,16⟩
  let r := Pattern.mk (.positional ⟨[⟨"Some",⟨19,23⟩⟩],⟨19,23⟩⟩
    [.mk .wild ⟨24,25⟩]) ⟨19,26⟩
  let arms : Arms := [.mk (.mk (.or [l,r]) ⟨12,26⟩) (.mk (.bool true) ⟨30,34⟩) ⟨12,34⟩]
  let term := _root_.Surface.Expr.mk (.match_ x arms) ⟨0,36⟩
  let .ok (_,st) := (Check.exprAt 64 term none).run start
    | throw <| IO.userError "checker rejected exhaustive Option alternatives"
  let c : Cx := {st, unit := 0, fn := "run", locals := [("opt","arg")]}
  let sc : BodyLimits.ScanCx := { ValueScan.scanCx c with source := Thunk.mk fun _ => some st }
  let .ok () := BodyLimits.Failure.visit 32 sc 6 (.value term)
    | throw <| IO.userError "scan failed on the shared Boolean arm"
  let Γ : TypedTLA.TyEnv := fun name => if name == "arg" then some (.sum .bool .bool) else none
  let .ok ⟨.bool,tm⟩ := tr 6 .empty Γ c term | throw <| IO.userError "Option translation failed"
  let .matchSum (.var "arg") _ (.boolLit true) tmp (.letIn _ (.var y) (.boolLit true)) := tm.e
    | throw <| IO.userError "expected two constructor branches sharing one Boolean body"
  unless tmp == y do throw <| IO.userError "second branch lost its payload variable"

-- At tuple index one the match needs four units after three for the
-- tuple. A destination mentioning Nat adds two more at the let.
#eval show IO Unit from do
  let start : Check.St := {units := #[default], model := default, record := true}
  let choice := _root_.Surface.Expr.mk (.match_ (.mk (.bool true) ⟨10,14⟩)
    [.mk (.mk .wild ⟨17,18⟩) (.mk (.bool false) ⟨22,27⟩) ⟨17,27⟩]) ⟨4,29⟩
  let pair := _root_.Surface.Expr.mk (.tuple [.mk (.int 0) ⟨1,2⟩,choice]) ⟨0,30⟩
  let want := some (Check.Ty.tuple [.nat,.bool])
  let .ok (_,st) := (Check.exprAt 32 pair want).run start
    | throw <| IO.userError "checker rejected tuple containing Boolean wildcard"
  let sc : BodyLimits.ScanCx := {st, unit := 0, fn := "run", source := Thunk.mk fun _ => some st}
  let run := fun n w => BodyLimits.Failure.rhs 32 sc n w pair
  let .ok () := run 7 none | throw <| IO.userError "unexpected unannotated tuple charge"
  let .error ⟨.limit .bodyFuel,_,_,⟨22,27⟩,_⟩ := run 6 none
    | throw <| IO.userError "expected fuel exhaustion at the second tuple element"
  let .ok () := run 9 want | throw <| IO.userError "unexpected Nat destination charge"
  let .error ⟨.limit .bodyFuel,_,_,⟨22,27⟩,_⟩ := run 8 want
    | throw <| IO.userError "expected Nat destination to spend two units before the tuple"
  let translate := fun n => trDest n .empty (fun _ => none) sc.toCx
    (.tuple [.nat,.bool]) (Front.tupTy [.int,.bool]) pair
  let .ok _ := translate 9 | throw <| IO.userError "Nat tuple translation failed at nine"
  let .error msg := translate 8 | throw <| IO.userError "missing Nat tuple translation charge"
  unless msg == exhausted do throw <| IO.userError msg

  -- Projection checks its base without an expected type. The two units
  -- before the tuple are the expression itself and trAt on the base.
  let projection := _root_.Surface.Expr.mk (.component pair 1 ⟨31,32⟩) ⟨0,32⟩
  let .ok (v,st) := (Check.exprAt 32 projection none).run start
    | throw <| IO.userError "checker rejected tuple projection"
  let .bool := v.ty | throw <| IO.userError "expected Boolean second component"
  let sc : BodyLimits.ScanCx := {st, unit := 0, fn := "run", source := Thunk.mk fun _ => some st}
  let scan := fun n => BodyLimits.Failure.visit 32 sc n (.value projection)
  let .ok () := scan 9 | throw <| IO.userError "projection scan failed at nine"
  let .error ⟨.limit .bodyFuel,_,_,⟨22,27⟩,_⟩ := scan 8
    | throw <| IO.userError "expected projection exhaustion at the Boolean arm"
  let project := fun n => tr n .empty (fun _ => none) sc.toCx projection
  let .ok ⟨.bool,_⟩ := project 9 | throw <| IO.userError "projection failed at nine"
  let .error msg := project 8 | throw <| IO.userError "projection succeeded at eight"
  unless msg == exhausted do throw <| IO.userError msg

-- Read the second stored field from a checked local. An unrelated
-- resolution at the very same field span must invalidate this scan.
#eval show IO Unit from do
  let start : Check.St := {
    units := #[default], model := default, record := true
    types := #[⟨"Cell",.struct [⟨"count",.nat⟩,⟨"active",.bool⟩]⟩]
    body := { ctx := .fn, scopes := [[("point",.def_ 0,.none)]] } }
  let x := _root_.Surface.Expr.mk (.path ⟨[⟨"point",⟨0,5⟩⟩],⟨0,5⟩⟩) ⟨0,5⟩
  let field := _root_.Surface.Expr.mk (.field x ⟨"active",⟨6,12⟩⟩) ⟨0,12⟩
  let .ok (v,st) := (Check.exprAt 32 field none).run start
    | throw <| IO.userError "checker rejected stored field"
  let .bool := v.ty | throw <| IO.userError "wrong checked field type"
  let c : Cx := {st, unit := 0, fn := "run", locals := [("point","arg")]}
  let scan := fun (st : Check.St) n =>
    let sc : BodyLimits.ScanCx := { ValueScan.scanCx c with st, source := Thunk.mk fun _ => some st }
    BodyLimits.Failure.visit 32 sc n (.value field)
  let .ok () := scan st 4 | throw <| IO.userError "stored field scan failed"
  let clash := { st with resAt := st.resAt.insert (0,6,12) (.fn "unrelated") }
  let .error ⟨.limit .siteConflict,_,_,⟨6,12⟩,_⟩ := scan clash 4
    | throw <| IO.userError "stored field inherited a resolution"
  let Γ : TypedTLA.TyEnv := fun name =>
    if name == "arg" then some (Front.tupTy [.int,.bool]) else none
  let .ok ⟨.bool,tm⟩ := tr 4 .empty Γ c field | throw <| IO.userError "stored field translation failed"
  let .snd (.var "arg") := tm.e | throw <| IO.userError "expected projection of the second field"
  let .error ⟨.limit .bodyFuel,_,_,⟨0,5⟩,_⟩ := scan st 3
    | throw <| IO.userError "expected exhaustion at the stored field base"
  let .error msg := tr 3 .empty Γ c field | throw <| IO.userError "missing projection charge"
  unless msg == exhausted do throw <| IO.userError msg

-- The derived field pays for the receiver as a value, then the call
-- inlines the Boolean body. The name span is smaller than the field.
#eval show IO Unit from do
  let key := "Cell::ready"
  let body := _root_.Surface.Expr.mk (.bool true) ⟨40,44⟩
  let fn : _root_.Surface.FnItem := ⟨false,.fn,⟨"ready",17,22⟩,some ⟨.move,23,27⟩,[],
    .mk (.path ⟨[⟨"Bool",32,36⟩],⟨32,36⟩⟩ []) ⟨32,36⟩,
    .mk [] body ⟨38,46⟩,⟨14,46⟩,[]⟩
  let start : Check.St := {
    units := #[default], model := default, record := true
    types := #[⟨"Cell",.struct [⟨"active",.bool⟩]⟩]
    body := { ctx := .fn, scopes := [[("point",.def_ 0,.none)]] }
    derived := [(0,"ready",key,.bool)]
    fnDefs := .ofList [(key,(fn,0))]
    callables := .ofList [(key,.fn [.def_ 0] .bool)] }
  let base := _root_.Surface.Expr.mk (.path ⟨[⟨"point",0,5⟩],⟨0,5⟩⟩) ⟨0,5⟩
  let field := _root_.Surface.Expr.mk (.field base ⟨"ready",6,11⟩) ⟨0,11⟩
  let .ok (v,st) := (Check.exprAt 32 field none).run start
    | throw <| IO.userError "checker rejected derived field"
  let .bool := v.ty | throw <| IO.userError "wrong derived field type"
  let c : Cx := {st, unit := 0, fn := "run", locals := [("point","arg")]}
  let some (.fn "Cell::ready") := c.resAtRec 0 ⟨6,11⟩
    | throw <| IO.userError "missing derived method at the name span"
  let sc : BodyLimits.ScanCx := { ValueScan.scanCx c with source := Thunk.mk fun _ => some st }
  let scan := fun n => BodyLimits.Failure.visit 32 sc n (.value field)
  let .ok () := scan 5 | throw <| IO.userError "derived field scan failed"
  let .error ⟨.limit .bodyFuel,_,_,⟨40,44⟩,_⟩ := scan 4
    | throw <| IO.userError "expected exhaustion in the derived method"
  let .error ⟨.limit .bodyFuel,_,_,⟨0,5⟩,_⟩ := scan 2
    | throw <| IO.userError "expected exhaustion at the derived receiver"
  let Γ : TypedTLA.TyEnv := fun name =>
    if name == "arg" then some (Front.tupTy [.bool]) else none
  let .ok ⟨.bool,_⟩ := tr 5 .empty Γ c field | throw <| IO.userError "derived translation failed"
  let .error msg := tr 4 .empty Γ c field | throw <| IO.userError "missing derived call charge"
  unless msg == exhausted do throw <| IO.userError msg

-- Check an entire range, including the exclusive case. The upper
-- endpoint starts in the state returned by the lower endpoint.
example {d : Nat} {lo hi : SExpr} {s : Span} {inclusive : Bool} :
    KeepsScope (Check.tyAt (d+1) (.mk (.range lo hi inclusive) s)) := by
  intro a t z run
  rw [Check.tyAt.eq_def] at run
  obtain ⟨_,_,left,rest⟩ := BodyHistory.bindRun run
  obtain ⟨_,_,right,last⟩ := BodyHistory.bindRun rest
  cases last
  exact ⟨(boundScope right).1.trans (boundScope left).1,
    (boundScope right).2.trans (boundScope left).2⟩

-- Earlier matches may bind and shadow names. Neither the shape of
-- their patterns nor an equality of the intermediate scopes is given.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d n depth fuel : Nat} {raw result : Check.V} {w : Option Check.Ty}
    {xs : List SExpr} {s : Span}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.tuple xs) s) w raw mid result after fuel Γ c τ)
    (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n (.value (.mk (.tuple xs) s)))
    (items : ∀ e ∈ xs, ∃ p q arms r, e = .mk (.match_ (.mk (.path p) q) arms) r ∧
      ¬ PendingPath c p ∧ ∀ {i : Nat} {pat body pos}, arms[i]? = some (.mk pat body pos) →
        ∃ x sp, body = .mk (.bool x) sp) :
    BodyExpr.Ready n Φ Γ c (.mk (.tuple xs) s) τ := by
  refine here.tupleReady selected fits scan ?_
  intro mark i a e t p m v y σ k f mem _ _ visit room test
  obtain ⟨_,_,_,_,rfl,paths,arms⟩ := items _ mem
  cases i with
  | zero => have bad := visit.body; rw [Check.exprBodyAt] at bad; contradiction
  | succ i => exact visit.pathMatch selected room test (.inr paths) arms

-- A successful spread must be a struct. Its expected type and starting
-- state follow from the checked entries, including any shorthand.
example {d : Nat} {b z : Check.St} {p args gs base w sp} {v : Check.V}
    (run : (Check.exprBodyAt (d+2) (.mk (.struct p args gs (some base)) sp) w).run b =
      .ok (v,z)) :
    ∃ a id fields m val, RowStart d p args b a ∧
      a.types[id]!.kind = .struct fields ∧ RowChecks d fields a gs m ∧
      (Check.exprAt d base (some (.def_ id))).run m = .ok (val,z) ∧ v.ty = .def_ id := by
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  cases (structChecks run).1 with
  | record start decl rows finish =>
    cases finish with
    | update spread => exact ⟨_,_,_,_,_,start,decl,rows,spread,rfl⟩

-- A shorthand and an explicit field precede a computed base. The
-- second tuple element needs the original lexical scope, whatever
-- expression it contains.
example {st b : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {d fuel : Nat} {p args f g q sp s r h a} {last : SExpr} :
    PreservesTuplePrefix rs Γ c d b
      [.mk (.struct p args [(f,none),(g,some (.mk (.path q) sp))]
        (some (.mk (.field (.mk .selfValue r) h) a))) s,last] none fuel := by
  apply closePrefix
  intro pre e w rest vs u i raw mid result finish τ pos next _ _ _ other
  simp [componentChecks] at pos
  cases pre with
  | cons x xs =>
    cases xs <;> simp_all
  | nil =>
    simp only [List.nil_append,List.cons.injEq,Prod.mk.injEq] at pos
    apply False.elim
    apply other
    rw [← pos.1.1]
    apply ScopeValue.struct
    · intro x val hit
      simp at hit
      obtain ⟨_,rfl⟩ := hit
      exact .path
    · intro base eq
      cases eq
      exact .field .self

-- The selected update fixes both the declaration read by the
-- translator and the expected type and budget at the actual spread check.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {τ : TypedTLA.Ty} {d depth n fuel : Nat} {raw result : Check.V}
    {p args gs base s w}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some base)) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p args gs (some base)) s))) :
    ∃ id name fs ts m val k, τ = Front.tupTy ts ∧ Families.Records.Layout c s id name fs ts ∧
      (Check.exprAt d base (some (.def_ id))).run m = .ok (val,mid) ∧
      n = k+2 ∧ BodyLimits.AtTypeScan (depth-1) (ValueScan.scanCx c) (k+1) base := by
  have run := here.body
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  cases (structChecks run).1 with
  | record start decl rows finish =>
    obtain ⟨_,_,eq,layout,_⟩ := here.structLayout selected plain rfl decl rows finish
    obtain ⟨k,rfl,_,spreadScan⟩ := structBudget layout scan
    cases finish with
    | update spread => exact ⟨_,_,_,_,_,_,k,eq,layout,spread,rfl,spreadScan _ rfl⟩

-- Reordering the fields still locates the check and the destination
-- scan at the same source occurrence, with its actual prefix state.
example {d depth k : Nat} {a m : Check.St} {c : Cx} {fields gs base}
    {f : Check.Field} {x : Ident} {e : SExpr}
    (rows : RowChecks d fields a gs m) (scan : RecordScan depth k c fields gs base)
    (found : gs.find? (·.1.text == f.name) = some (x,some e)) :
    ∃ pre rest u v g val, ∃ sc : BodyLimits.ScanCx,
      gs = pre ++ (x,some e)::rest ∧ RowChecks d fields a pre u ∧
      fields.find? (·.name == f.name) = some g ∧
      (Check.exprAt d e (some g.ty)).run u = .ok (val,v) ∧
      RowChecks d fields v rest m ∧ sc.toCx = ValueScan.scanCx c ∧
      BodyLimits.Failure.destination depth sc k g.ty e = .ok () := by
  obtain ⟨_,_,_,_,_,_,pos,pre,decl,check,rest,same,_,passed⟩ :=
    scan.written (f := f) rows found
  cases check with
  | explicit expr => exact ⟨_,_,_,_,_,_,_,pos,pre,decl,expr,rest,same,passed⟩

-- No omitted declaration can be supplied without a spread.
example {d depth k id : Nat} {m z : Check.St} {c : Cx} {fields gs}
    {f : Check.Field} (mem : f ∈ fields)
    (scan : RecordScan depth k c fields gs none)
    (finish : RowFinish d id fields gs m none z) :
    gs.find? (·.1.text == f.name) ≠ none := by
  intro miss
  obtain ⟨_,_,bad,_⟩ := scan.inherited finish mem miss
  contradiction

-- An empty declaration needs neither a layout nor a child term
-- from the caller, even for an instantiated record.
example {st b a after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d depth n fuel id : Nat} {raw result : Check.V} {p args s w}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args [] none) s) w raw a result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p args [] none) s)))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct []) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args [] none) s) τ := by
  refine scannedUnwritten here selected plain scan ty start decl
    (.whole (by intro f mem; contradiction)) ?_
  intro e v k eq
  contradiction

-- An update with no overrides needs only the smaller induction.
-- The checked spread supplies its frame, expected type and value scan.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d depth n fuel : Nat} {raw result : Check.V} {p args s w e}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args [] (some e)) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p args [] (some e)) s)))
    (fits : n ≤ fuel) (smaller : SmallerValues rs Φ Γ c (d+1)) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args [] (some e)) s) τ := by
  have run := here.body
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  cases (structChecks run).1 with
  | record start decl rows finish =>
    cases rows
    refine scannedUnwritten here selected plain scan rfl start decl finish ?_
    intro x v k eq cost _ _ checked passed
    cases eq
    obtain ⟨i,r,q,level,sub,subScan⟩ :=
      here.spread selected plain (cost ▸ fits) rfl start decl .nil checked passed
    exact (smaller (by omega) sub (by omega) subScan).2

-- Retain both endpoint identities from the declaration. The child
-- consumes the selected scan at its own budget, after earlier fields.
example {d depth k : Nat} {a m : Check.St} {c : Cx} {gs base}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {name lo hi : String}
    {x : Ident} {e : SExpr}
    (rows : RowChecks d [⟨name,.range lo hi⟩] a gs m)
    (scan : RecordScan depth k c [⟨name,.range lo hi⟩] gs base)
    (found : gs.find? (·.1.text == name) = some (x,some e))
    (regular : BodyLimits.Failure.immediate c e = false)
    (child : ∀ {pre rest u v val j}, gs = pre ++ (x,some e)::rest →
      RowChecks d [⟨name,.range lo hi⟩] a pre u →
      (Check.exprAt d e (some (.range lo hi))).run u = .ok (val,v) →
      RowChecks d [⟨name,.range lo hi⟩] v rest m →
      BodyLimits.Scanned depth (ValueScan.scanCx c) j (.value e) →
      BodyExpr.Ready j Φ Γ c e .int) :
    ∃ term, trDest k Φ Γ c (.range lo hi) .int e = .ok term := by
  obtain ⟨_,_,_,_,g,_,j,pos,first,hit,run,last,rfl,passed⟩ :=
    scan.explicit (f := ⟨name,.range lo hi⟩) rows found regular
  simp at hit
  subst g
  exact fieldDestination rfl (.inr rfl) (child pos first run last passed)

-- The same budget covers the top-level Nat check on a nonliteral.
example {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {c : Cx} {e k}
    (ready : BodyExpr.Ready k Φ Γ c e .int) :
    ∃ term, trDest (k+2) Φ Γ c .nat .int e = .ok term :=
  fieldDestination rfl (.inr rfl) ready

-- A source-ordered list of explicit values can be assembled in
-- declaration order without a separate hypothesis for any omission.
example {a m : Check.St} {d depth k id : Nat} {fs gs ts} {c : Cx}
    {Φ : TypedTLA.FnTyEnv} {Γ : TypedTLA.TyEnv}
    (decl : fs.mapM (fun f : Check.Field => c.lay f.ty) = .ok ts)
    (rows : RowChecks d fs a gs m) (finish : RowFinish d id fs gs m none m)
    (scan : RecordScan depth k c fs gs none) (explicit : AllExplicit gs)
    (children : ExplicitChildren d depth k c a m fs gs (Destination Φ Γ c k)) :
    ∃ xs, Families.Records.Row (Φ := Φ) (Δ := Γ) (ts := ts) k c gs none 0 fs ts xs ∧
      trFields (k+1) Φ Γ c fs ts gs none = .ok xs ∧ xs.map (·.ty) = ts := by
  have terms := scan.explicitFields rows finish explicit children
  obtain ⟨xs,row⟩ := BodyExpr.orderedFields (j := 0)
    (base := (none : Option (Tm Φ Γ (Front.tupTy ts)))) decl rfl terms
  exact ⟨xs,row,Families.Records.fields row,row.types⟩

-- Two different names, written in reverse order. No Ready or
-- destination term is assumed for either Boolean expression.
example {a m : Check.St} {d depth k id : Nat} {c : Cx}
    {Φ : TypedTLA.FnTyEnv} {Γ : TypedTLA.TyEnv}
    {x y : Ident} {s t : Span} {u v : Bool}
    (diff : x.text ≠ y.text)
    (left : c.wantAtRec c.unit s = none) (right : c.wantAtRec c.unit t = none) :
    let fs : List Check.Field := [⟨x.text,.bool⟩,⟨y.text,.bool⟩]
    let gs : Families.Records.Entries := [(y,some (.mk (.bool v) t)),(x,some (.mk (.bool u) s))]
    RowChecks d fs a gs m → RowFinish d id fs gs m none m → RecordScan depth k c fs gs none →
    ∃ xs, trFields (k+1) Φ Γ c fs [.bool,.bool] gs none = .ok xs ∧
      xs.map (·.ty) = [.bool,.bool] := by
  intro fs gs rows finish scan
  have values : BooleanFields c gs := by
    intro name rhs mem
    simp only [gs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact ⟨_,_,rfl,right⟩
    · exact ⟨_,_,rfl,left⟩
  have terms := scan.explicitFields (Φ := Φ) (Γ := Γ) rows finish values.explicit
    (closeExplicit (values.children (by simp [fs,diff])))
  obtain ⟨xs,row⟩ := BodyExpr.orderedFields (j := 0) (us := [.bool,.bool])
    (base := (none : Option (Tm Φ Γ (Front.tupTy [.bool,.bool])))) rfl rfl terms
  exact ⟨_,Families.Records.fields row,row.types⟩

-- An arbitrary Boolean override list can use either kind of spread.
-- Only the base term remains, at the actual check and scan.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d depth n fuel : Nat} {raw result : Check.V} {p args s w e gs}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some e)) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p args gs (some e)) s)))
    (values : BooleanFields c gs)
    (unique : ∀ {a id fs}, RowStart d p args b a → raw.ty = .def_ id →
      a.types[id]!.kind = .struct fs → (fs.map (·.name)).Nodup)
    (child : ∀ {a m id fs v}, RowStart d p args b a → RowChecks d fs a gs m →
      (Check.exprAt d e (some (.def_ id))).run m = .ok (v,mid) →
      BodyLimits.AtTypeScan (depth-1) (ValueScan.scanCx c) (n-2+1) e →
      ∃ term, trAt (n-2+1) Φ Γ c τ e = .ok term) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs (some e)) s) τ := by
  have run := here.body
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  cases (structChecks run).1 with
  | record start decl rows finish =>
    refine scannedExplicit here selected plain scan rfl start decl rows finish values.explicit ?_
    intro _ _ v check passed
    obtain ⟨term,base⟩ := child start rows check passed
    have names := unique start rfl decl
    have deeper : BooleanFields c.deeper gs := values
    exact ⟨term,base,fun _ => values.children names,fun _ => deeper.children names⟩

-- A range override between a shorthand and a spread inherits the
-- lexical frame at the state reached by checking that shorthand.
example {st b a m mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {τ : TypedTLA.Ty} {d depth k fuel id : Nat}
    {raw result : Check.V} {p args s w} {x y : Ident} {e spread : SExpr}
    {fs : List Check.Field} {lo hi : String}
    (here : Visit rs (d+2) b (.mk (.struct p args [(y,none),(x,some e)] (some spread)) s)
      w raw mid result after fuel Γ c τ)
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs)
    (rows : RowChecks d fs a [(y,none),(x,some e)] m)
    (finish : RowFinish d id fs [(y,none),(x,some e)] m (some spread) mid)
    (pass : RecordScan depth k c fs [(y,none),(x,some e)] (some spread))
    (distinct : y.text ≠ x.text)
    (hit : fs.find? (·.name == x.text) = some ⟨x.text,.range lo hi⟩) :
    ∃ u val v, WrittenField d b p args [(y,none),(x,some e)] (some spread) s w
        u x e ⟨x.text,.range lo hi⟩ ∧ BodyStmt.Frame u Γ c ∧
      (Check.exprAt d e (some (.range lo hi))).run u = .ok (val,v) := by
  have found : [(y,none),(x,some e)].find? (·.1.text == x.text) = some (x,some e) := by
    simp [distinct]
  obtain ⟨pre,rest,u,v,g,sc,pos,first,lookup,check,last,same,child,dest⟩ :=
    pass.written (f := ⟨x.text,.range lo hi⟩) rows found
  rw [hit] at lookup
  cases lookup
  cases check with
  | explicit run =>
    have site : ExplicitSite d depth k c a m fs [(y,none),(x,some e)]
        ⟨x.text,.range lo hi⟩ ⟨x.text,.range lo hi⟩ x e :=
      ⟨List.mem_of_find?_eq_some hit,found,hit,⟨pre,rest,u,v,_,pos,first,run,last⟩,sc,same,child,dest⟩
    exact site.indexed here ty (.record start decl finish)

-- Reopen a nested match after a shorthand, using the site's
-- own scan. The path also protects its recording through the spread.
example {st b a m mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {τ σ : TypedTLA.Ty} {d depth k fuel id : Nat}
    {raw result : Check.V} {p args s w t} {x y : Ident} {arg spread : SExpr} {arms : Arms}
    {fs rest f g}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args
      ((y,none)::(x,some (.mk (.match_ arg arms) t))::rest) (some spread)) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (room : k+2 ≤ fuel)
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs)
    (finish : RowFinish d id fs ((y,none)::(x,some (.mk (.match_ arg arms) t))::rest)
      m (some spread) mid)
    (site : ExplicitSite d depth k c a m fs
      ((y,none)::(x,some (.mk (.match_ arg arms) t))::rest) f g x (.mk (.match_ arg arms) t))
    (layout : c.lay g.ty = .ok σ) :
    ∃ i u r q v z, d = i+2 ∧
      Visit rs i u (.mk (.match_ arg arms) t) (some g.ty) r q v z (fuel-4) Γ c σ ∧
      BodyStmt.TypeWrite.Survives c z t := by
  obtain ⟨j,rfl,scan⟩ := site.value (by
    simp only [BodyLimits.Failure.immediate,_root_.Surface.Expr.k]
    split <;> first | contradiction | rfl)
  obtain ⟨i,u,r,q,v,z,eq,_,sub⟩ := site.visit here plain ty (.record start decl finish) layout room scan
  exact ⟨i,u,r,q,v,z,eq,sub,sub.survives selected trivial⟩

-- A match after a named shorthand survives later fields and the
-- final constructor write at the enclosing path.
example {st b a u m mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {τ σ : TypedTLA.Ty} {d depth k fuel id tag : Nat}
    {raw result : Check.V} {p args s w t} {x y : Ident} {arg : SExpr} {arms : Arms}
    {cs rest f g}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args
      ((y,none)::(x,some (.mk (.match_ arg arms) t))::rest) none) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (room : k+2 ≤ fuel)
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (ctor : (Check.resolveCtorAt d p w).run a = .ok (some (.def_ id,tag),u))
    (ctors : (Check.variantCtors (.def_ id)).run u = .ok (cs,u))
    (complete : CompleteRow (cs.getD [])[tag]!.fields
      ((y,none)::(x,some (.mk (.match_ arg arms) t))::rest))
    (note : (Check.noteRes p.span (.ctor (.def_ id) tag)).run m = .ok ((),mid))
    (site : ExplicitSite d depth k c u m (cs.getD [])[tag]!.fields
      ((y,none)::(x,some (.mk (.match_ arg arms) t))::rest) f g x (.mk (.match_ arg arms) t))
    (layout : c.lay g.ty = .ok σ) :
    ∃ i u r q v z, d = i+2 ∧
      Visit rs i u (.mk (.match_ arg arms) t) (some g.ty) r q v z (fuel-4) Γ c σ ∧
      BodyStmt.TypeWrite.Survives c z t := by
  obtain ⟨j,rfl,scan⟩ := site.value (by
    simp only [BodyLimits.Failure.immediate,_root_.Surface.Expr.k]
    split <;> first | contradiction | rfl)
  obtain ⟨i,u,r,q,v,z,eq,_,sub⟩ := site.visit here plain ty
    (.named start ctor ctors complete note) layout room scan
  exact ⟨i,u,r,q,v,z,eq,sub,sub.survives selected trivial⟩

-- The same override under a computed base retains its match
-- recording in the deeper context, with the original checker input.
example {st b a m mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {τ σ : TypedTLA.Ty} {d depth k fuel id : Nat}
    {raw result : Check.V} {p args s w t} {x y : Ident} {arg spread : SExpr} {arms : Arms}
    {fs rest f g}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args
      ((y,none)::(x,some (.mk (.match_ arg arms) t))::rest) (some spread)) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (room : k+2 ≤ fuel)
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs)
    (finish : RowFinish d id fs ((y,none)::(x,some (.mk (.match_ arg arms) t))::rest)
      m (some spread) mid)
    (held : ComputedBase Γ c d b p args
      ((y,none)::(x,some (.mk (.match_ arg arms) t))::rest) s w spread τ fuel)
    (site : ExplicitSite d depth k c.deeper a m fs
      ((y,none)::(x,some (.mk (.match_ arg arms) t))::rest) f g x (.mk (.match_ arg arms) t))
    (layout : c.lay g.ty = .ok σ) :
    ∃ i u r q v z, d = i+2 ∧
      Visit rs i u (.mk (.match_ arg arms) t) (some g.ty) r q v z (fuel-4)
        (Γ.extend (c.temp "base") τ) c.deeper σ ∧
      BodyStmt.TypeWrite.Survives c.deeper z t := by
  obtain ⟨j,rfl,scan⟩ := site.value (by
    simp only [BodyLimits.Failure.immediate,_root_.Surface.Expr.k]
    split <;> first | contradiction | rfl)
  obtain ⟨i,u,r,q,v,z,eq,sub⟩ :=
    site.computedVisit here plain ty start decl finish held layout room scan
  exact ⟨i,u,r,q,v,z,eq,sub,sub.survives selected trivial⟩

-- An arbitrary number of ordinary fields can be written in a
-- different order from the declaration. No field translation, path
-- resolution or equality of the prefix states is supplied.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d depth n fuel id : Nat} {raw result : Check.V} {p args s w gs}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args gs none) s) w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p args gs none) s)))
    (smaller : SmallerValues rs Φ Γ c (d+1))
    (ty : raw.ty = .def_ id) {a : Check.St} {fs}
    (start : RowStart d p args b a) (decl : a.types[id]!.kind = .struct fs)
    (rows : RowChecks d fs a gs mid) (full : CompleteRow fs gs)
    (names : (fs.map (·.name)).Nodup) (flat : ∀ f ∈ fs, natNested f.ty = false)
    (explicit : AllExplicit gs)
    (regular : ∀ x e, (x,some e) ∈ gs → BodyLimits.Failure.immediate c e = false) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs none) s) τ := by
  refine scannedExplicit here selected plain scan ty start decl rows (.whole full) explicit ?_
  intro _ _ f g x e σ site layout
  refine closeWritten here plain fits smaller ty (.record start decl (.whole full)) ?_ site layout
  intro f g x e σ hit lay miss
  apply False.elim
  apply miss
  rw [← hit.sameDeclaration names,regular _ _ (List.mem_of_find?_eq_some hit.found),
    flat _ hit.member]
  exact ⟨lay,rfl⟩

-- The local Boolean is written first but declared last. The range
-- expression is checked after it and translated into the first slot.
example {st b a mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d depth n fuel id : Nat} {raw result : Check.V} {p args s w}
    {x y : Ident} {e : SExpr} {lo hi : String}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args [(y,none),(x,some e)] none) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p args [(y,none),(x,some e)] none) s)))
    (smaller : SmallerValues rs Φ Γ c (d+1))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct [⟨x.text,.range lo hi⟩,⟨y.text,.bool⟩])
    (rows : RowChecks d [⟨x.text,.range lo hi⟩,⟨y.text,.bool⟩] a [(y,none),(x,some e)] mid)
    (distinct : x.text ≠ y.text) (regular : BodyLimits.Failure.immediate c e = false)
    (seen : ∃ t info, (b.body.scopes.findSome? fun sc => sc.lookup y.text) = some (t,info))
    (ordinary : y.text ≠ "self") :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args [(y,none),(x,some e)] none) s) τ := by
  have names : ([⟨x.text,.range lo hi⟩,⟨y.text,.bool⟩] : List Check.Field).map
      (·.name) |>.Nodup := by simp [distinct]
  refine scannedLocalRow here selected plain fits scan smaller ty start decl rows
    (by simp [CompleteRow]) names ?_ ?_
  · intro f key mem found
    simp at mem
    rcases mem with rfl | rfl
    · simp [Ne.symm distinct] at found
    · exact .inl ⟨seen,ordinary,rfl,rfl⟩
  intro f g key value σ site layout miss
  have mem := List.mem_of_find?_eq_some site.found
  simp at mem
  obtain ⟨_,rfl⟩ := mem
  apply False.elim
  apply miss
  rw [← site.sameDeclaration names,regular]
  have declared := site.member
  simp at declared
  rcases declared with rfl | rfl <;> exact ⟨layout,rfl⟩

-- A first range field of Self uses the induction at its own
-- expectation. The value need not be a literal or a path.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d depth n fuel id : Nat} {raw result : Check.V} {s w} {p : _root_.Surface.Path}
    {x y : Ident} {e : SExpr} {name lo hi : String}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p [] [(x,some e)] none) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p [] [(x,some e)] none) s)))
    (regular : BodyLimits.Failure.immediate c e = false)
    (path : p.segments = [y]) (self : y.text = "Self") (owner : b.body.owner = some (.def_ id))
    (record : b.types[id]? = some ⟨name,.struct [⟨x.text,.range lo hi⟩]⟩)
    (ty : raw.ty = .def_ id)
    (rows : RowChecks d [⟨x.text,.range lo hi⟩] b [(x,some e)] mid)
    (smaller : SmallerValues rs Φ Γ c (d+1)) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p [] [(x,some e)] none) s) τ := by
  have decl : b.types[id]!.kind = .struct [⟨x.text,.range lo hi⟩] := by
    rw [getElem!_def,record]
  refine scannedExplicit here selected plain scan ty (.inl rfl) decl rows
    (.whole (by simp [CompleteRow])) (by simp [AllExplicit]) ?_
  intro _ _
  refine closeFirstEntry (id := id) here plain fits smaller ?_
  intro f g key value σ site _ missing
  have member := site.member
  simp at member
  subst f
  have hit := site.found
  simp at hit
  obtain ⟨rfl,rfl⟩ := hit
  apply False.elim
  apply missing
  exact ⟨⟨rfl,_,[],id,name,_,rfl,record,.inl ⟨_,path,self,owner⟩,by simp⟩,by rw [regular]; rfl⟩

-- The final struct row excludes the named constructor fallback,
-- for both construction and update after generic instantiation.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d depth n fuel : Nat} {raw result : Check.V} {p args s w gs base id name fs}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p args gs base) s)))
    (smaller : ∀ {Δ cx}, SmallerValues rs Φ Δ cx (d+1))
    (ty : raw.ty = .def_ id) (decl : c.st.types[id]? = some ⟨name,.struct fs⟩)
    (shorts : ∀ {f : Check.Field} {x}, f ∈ fs →
      gs.find? (·.1.text == f.name) = some (x,none) → DirectShort b c f) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs base) s) τ :=
  scannedStruct here selected plain fits scan smaller
    (here.recordInputs selected plain ty decl (.inr shorts))

-- The recorded payload alone selects a mixed row of shorthand and
-- explicit fields. No constructor loop or field checks are inputs.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d depth n fuel : Nat} {raw result : Check.V} {p args s w gs i fs}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args gs none) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p args gs none) s)))
    (smaller : ∀ {Δ cx}, SmallerValues rs Φ Δ cx (d+1))
    (hit : c.literalCtor raw.ty (c.resAtRec c.unit p.span) = some (i,fs))
    (shorts : ∀ {f : Check.Field} {x}, f ∈ fs →
      gs.find? (·.1.text == f.name) = some (x,none) → DirectShort b c f) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs none) s) τ :=
  scannedStruct here selected plain fits scan smaller
    (here.payloadInputs selected plain ⟨i,fs,hit,.inr shorts⟩)

-- With only local overrides and a variable spread, the only
-- recursive translation needed is the checked base after the row.
example {st b a m mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d depth n fuel id : Nat} {raw result : Check.V} {p args s w gs fs spread}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some spread)) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p args gs (some spread)) s)))
    (smaller : SmallerValues rs Φ Γ c (d+1))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (rows : RowChecks d fs a gs m)
    (finish : RowFinish d id fs gs m (some spread) mid)
    (names : (fs.map (·.name)).Nodup) (short : ∀ x e, (x,some e) ∉ gs)
    (locals : ∀ {f : Check.Field} {x}, f ∈ fs →
      gs.find? (·.1.text == f.name) = some (x,none) → LocalShort b f)
    (child : ∀ {v}, (Check.exprAt d spread (some (.def_ id))).run m = .ok (v,mid) →
      BodyLimits.AtTypeScan (depth-1) (ValueScan.scanCx c) (n-2+1) spread →
      ∃ term name, trAt (n-2+1) Φ Γ c τ spread = .ok term ∧ term.e = .var name) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs (some spread)) s) τ := by
  refine scannedLocalUpdate here selected plain fits scan smaller ty start decl rows finish
    names (fun mem found => .inl (locals mem found)) child ?_
  intro f g x e σ site
  exact False.elim (short x e (List.mem_of_find?_eq_some site.found))

-- All written overrides under a computed base. The checker
-- selects each declaration and the smaller visit supplies its value.
example {st b a m mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d depth k fuel id : Nat} {raw result v : Check.V} {p args s w gs fs spread}
    {term : Tm Φ Γ τ}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some spread)) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (room : k+2 ≤ fuel)
    (smaller : SmallerValues rs Φ (Γ.extend (c.temp "base") τ) c.deeper (d+1))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (rows : RowChecks d fs a gs m)
    (check : (Check.exprAt d spread (some (.def_ id))).run m = .ok (v,mid))
    (layout : c.lay (.def_ id) = .ok τ)
    (run : trAt (k+1) Φ Γ c τ spread = .ok term) (nonvar : ∀ y, term.e ≠ .var y)
    (names : (fs.map (·.name)).Nodup) :
    FieldValues d depth k Φ (Γ.extend (c.temp "base") τ) c.deeper a m fs gs := by
  refine closeComputed here plain room smaller ty start decl rows check layout run nonvar ?_
  intro f g x e σ site lay
  refine here.otherFields (cx := c.deeper) selected ty (.record start decl (.update check)) names
    rfl ?_ site lay
  have held : ComputedBase Γ c d b p args gs s w spread τ fuel :=
    .checked (.atEnd here.body ty start decl rows check) layout room run nonvar
  intro f' g' x' e' σ' j hit layout' cost scan
  obtain ⟨i,u,r,q,val,z,eq,sub⟩ :=
    hit.computedVisit here plain ty start decl (.update check) held layout' (by omega) scan
  exact smaller (by omega) sub (by omega) scan

-- A computed spread with ordinary locals and any number of
-- interleaved Boolean overrides needs no field translation input.
example {b a m mid : Check.St} {d depth k id : Nat} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {ts name fs gs e p args s}
    {term : Tm Φ Γ (Front.tupTy ts)}
    (scan : RecordScan depth k c fs gs (some e))
    (layout : Families.Records.Layout c s id name fs ts)
    (slots : BodyStmt.Guard.Layouts c (fs.map (·.ty)) ts)
    (scope : BodyEntry.Scope b (Γ.extend (c.temp "base") (Front.tupTy ts)) c.deeper)
    (start : RowStart d p args b a) (rows : RowChecks d fs a gs m)
    (finish : RowFinish d id fs gs m (some e) mid)
    (names : (fs.map (·.name)).Nodup)
    (locals : ∀ {f : Check.Field} {x}, f ∈ fs →
      gs.find? (·.1.text == f.name) = some (x,none) → LocalShort b f)
    (bits : ∀ x y, (x,some y) ∈ gs → ∃ v t, y = .mk (.bool v) t ∧ c.wantAtRec c.unit t = none)
    (child : trAt (k+1) Φ Γ c (Front.tupTy ts) e = .ok term)
    (nonvar : ∀ v, term.e ≠ .var v) :
    BodyExpr.Ready (k+2) Φ Γ c (.mk (.struct p args gs (some e)) s) (Front.tupTy ts) := by
  refine scan.computedUpdate layout slots scope rows finish names
    (rows.localShorts start.scope.1 locals) child nonvar ?_
  intro f g x y σ site _ pending
  obtain ⟨v,t,eq,plain⟩ := bits x y (List.mem_of_find?_eq_some site.found)
  exact False.elim (pending v t eq plain (congrArg Check.Field.ty (site.sameDeclaration names)))

-- Self can refer to a cached specialization with no ordinary registration.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {τ : TypedTLA.Ty}
    {d fuel : Nat} {raw result : Check.V} {pos s w gs spread id name fs}
    (here : Visit rs (d+2) b (.mk (.struct ⟨[⟨"Self",pos⟩],pos⟩ [] gs (some spread)) s)
      w raw mid result after fuel Γ c τ)
    (row : c.st.types[id]? = some ⟨name,.struct fs⟩) :
    FieldPublication id fs :=
  here.publications.record row

-- A free override on any spread needs no tag, registry or field
-- layout from the caller. Written overrides may be interleaved.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d depth n fuel : Nat} {raw result : Check.V} {p args s w gs spread}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some spread)) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p args gs (some spread)) s)))
    (smaller : ∀ {Δ cx}, SmallerValues rs Φ Δ cx (d+1))
    (free : ∀ {id name fs}, raw.ty = .def_ id →
      c.st.types[id]? = some ⟨name,.struct fs⟩ → ∀ {f : Check.Field} {x}, f ∈ fs →
        gs.find? (·.1.text == f.name) = some (x,none) →
          (b.body.scopes.findSome? fun sc => sc.lookup f.name) = none ∧ c.locals.lookup f.name = none) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs (some spread)) s) τ :=
  scannedStruct here selected plain fits scan smaller
    (here.updateInputs selected plain (by
      intro id name fs ty decl f x mem found
      exact .inr (free ty decl mem found)))

-- No branch, declaration or uniqueness premise for fully written fields.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d depth n fuel : Nat} {raw result : Check.V} {p args s w base gs}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.struct p args gs base) s)))
    (smaller : ∀ {Δ cx}, SmallerValues rs Φ Δ cx (d+1)) (written : AllExplicit gs) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs base) s) τ :=
  here.explicitLiteral selected plain fits scan smaller written

-- At exactly two destination units a negated bitvector literal
-- gets one expected-type unit and no recursive value visit.
example {a m : Check.St} {c : Cx} {Φ : TypedTLA.FnTyEnv} {Γ : TypedTLA.TyEnv}
    {d depth fs gs f g x i s t}
    (site : ExplicitSite d depth 2 c a m fs gs f g x (.mk (.unary .neg (.mk (.int i) t)) s))
    (ty : f.ty = .bv true 8) (read : c.tyAtRec c.unit s = some f.ty)
    (layout : c.lay f.ty = .ok (.bv .signed .w8)) :
    Destination Φ Γ c 2 f g (.bv .signed .w8) (.mk (.unary .neg (.mk (.int i) t)) s) :=
  site.bits (DirectBits.ofImmediate site ty layout read (by
    simp only [BodyLimits.Failure.immediate,BodyLimits.typed,_root_.Surface.Expr.sp,
      _root_.Surface.Expr.k,read,ty]))

-- The sign applies before the width check. The negative endpoint
-- fits and the adjacent out-of-range value cannot take this path.
example {s t} : DirectBits ⟨"x",.bv true 8⟩ (.bv .signed .w8)
    (.mk (.unary .neg (.mk (.int 128) t)) s) :=
  ⟨⟨_,_,rfl⟩,.neg,by rw [BodyExpr.FitsLiteral]; decide⟩

example {s t} : ¬ DirectBits ⟨"x",.bv true 8⟩ (.bv .signed .w8)
    (.mk (.unary .neg (.mk (.int 129) t)) s) := by
  rintro ⟨_,_,fits⟩
  exact absurd fits (by rw [BodyExpr.FitsLiteral]; decide)

-- The actual scan and the recorded width supply both bounds checks.
example {a m : Check.St} {c : Cx} {Φ : TypedTLA.FnTyEnv} {Γ : TypedTLA.TyEnv}
    {d depth k fs gs f g x e τ sign width}
    (site : ExplicitSite d depth k c a m fs gs f g x e)
    (ty : f.ty = .bv sign width) (layout : c.lay f.ty = .ok τ)
    (read : c.tyAtRec c.unit e.sp = some f.ty)
    (immediate : BodyLimits.Failure.immediate c e = true) :
    Destination Φ Γ c k f g τ e :=
  site.bits (DirectBits.ofImmediate site ty layout read immediate)

-- A local at a range shorthand can have a different source type.
-- Compatibility comes from the actual path check, even after a prefix.
example {a b m : Check.St} {d : Nat} {c : Cx} {x : Ident} {gs fs lo hi}
    (rows : RowChecks d (⟨x.text,.range lo hi⟩::fs) a gs m)
    (body : a.body = b.body) (values : FieldScopes d gs)
    (found : gs.find? (·.1.text == x.text) = some (x,none))
    (seen : ∃ t info, (b.body.scopes.findSome? fun sc => sc.lookup x.text) = some (t,info))
    (ordinary : x.text ≠ "self") :
    Short b c x ⟨x.text,.range lo hi⟩ .int :=
  rows.localShort body values (by simp) found rfl ⟨seen,ordinary,rfl,rfl⟩

-- One trFields unit suffices for a local. No trPath unit is left.
example {b m : Check.St} {d depth : Nat} {c : Cx} {x : Ident}
    {Φ : TypedTLA.FnTyEnv} {Γ : TypedTLA.TyEnv}
    (scope : BodyEntry.Scope b Γ c)
    (rows : RowChecks d [⟨x.text,.bool⟩] b [(x,none)] m)
    (scan : RecordScan depth 0 c [⟨x.text,.bool⟩] [(x,none)] none)
    (seen : ∃ t info, (b.body.scopes.findSome? fun sc => sc.lookup x.text) = some (t,info))
    (ordinary : x.text ≠ "self") :
    ∃ xs, trFields 1 Φ Γ c [⟨x.text,.bool⟩] [.bool] [(x,none)] none = .ok xs ∧
      xs.map (·.ty) = [.bool] := by
  have hit : ([(x,none)] : Families.Records.Entries).find? (·.1.text == x.text) =
      some (x,none) := by simp
  have short : Short b c x ⟨x.text,.bool⟩ .bool :=
    rows.localShort rfl (by simp [FieldScopes]) (by simp) hit rfl ⟨seen,ordinary,rfl,rfl⟩
  obtain ⟨_,slot⟩ := short.slot (base := (none : Option (Tm Φ Γ (Front.tupTy [.bool]))))
    (j := 0) scope hit (scan.shortRoom (by simp))
  have row := Families.Records.Row.cons slot .nil
  exact ⟨_,Families.Records.fields row,row.types⟩

-- A constructor shorthand with the same budget fails the scan.
example {c : Cx} {depth fs gs base} {x : Ident} {t i}
    (mem : (x,none) ∈ gs) (ctor : c.resAtRec c.unit x.span = some (.ctor t i)) :
    ¬ RecordScan depth 0 c fs gs base := by
  intro scan
  exact Nat.lt_irrefl _ (scan.shortRoom mem _ _ ctor)

-- No restriction on earlier tuple elements or their expected types.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d n depth fuel : Nat} {raw result : Check.V} {w : Option Check.Ty}
    {xs : List SExpr} {s : Span}
    (here : Visit rs (d+1) b (.mk (.tuple xs) s) w raw mid result after fuel Γ c τ)
    (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n (.value (.mk (.tuple xs) s)))
    (plain : c.wantAtRec c.unit s = none) (smaller : SmallerValues rs Φ Γ c d) :
    BodyExpr.Ready n Φ Γ c (.mk (.tuple xs) s) τ := by
  refine scannedTuple here fits scan plain tuplePrefixScope ?_
  intro i a e t p m v y σ k f _ eq _ room visit test
  exact (smaller (by omega) visit room test).1

-- Even an arbitrary computed spread and arbitrary explicit values
-- leave the original caller and lexical body.
example {d : Nat} {b z : Check.St} {p args gs base w sp} {v : Check.V}
    (run : (Check.structExprAt (d+1) p args gs (some base) w sp).run b = .ok (v,z)) :
    z.body = b.body ∧ z.within = b.within :=
  (structChecks run).1.checkedScope

-- The prefix before this local shorthand is arbitrary.
example {a b m : Check.St} {d : Nat} {c : Cx} {x : Ident} {gs fs lo hi p args}
    (start : RowStart d p args b a)
    (rows : RowChecks d (⟨x.text,.range lo hi⟩::fs) a gs m)
    (found : gs.find? (·.1.text == x.text) = some (x,none))
    (direct : LocalShort b ⟨x.text,.range lo hi⟩) :
    Short b c x ⟨x.text,.range lo hi⟩ .int :=
  rows.checkedLocalShort start (by simp) found rfl direct

-- Every nonfinal element of this tuple must leave a frame for the
-- next one. The scan supplies the budget after each earlier element.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d n depth fuel : Nat} {raw result : Check.V} {w : Option Check.Ty}
    {xs : List SExpr} {s : Span}
    (here : Visit rs (d+1) b (.mk (.tuple xs) s) w raw mid result after fuel Γ c τ)
    (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n (.value (.mk (.tuple xs) s)))
    (plain : c.wantAtRec c.unit s = none)
    (items : ∀ e ∈ xs, ∃ x p, e = .mk (.bool x) p ∧ c.wantAtRec c.unit p = none) :
    BodyExpr.Ready n Φ Γ c (.mk (.tuple xs) s) τ := by
  refine scannedTuple here fits scan plain (closePrefix ?_) ?_
  · intro pre e t rest vs a i p m v y σ pos _ _ _ _ other
    have mem := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp (tuplePosition pos))
    obtain ⟨_,_,rfl,_⟩ := items _ mem
    exact False.elim (other .bool)
  · intro i a e t p m v y σ k f mem _ _ _ visit test
    obtain ⟨_,_,rfl,free⟩ := items _ mem
    exact (scannedBool visit test free).1

-- An earlier path may update the checker tables. The tuple proof
-- takes no lexical premise between paths, even with different owners
-- for the declaration a path can refer to and the calling body.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d n depth fuel : Nat} {raw result : Check.V} {w : Option Check.Ty}
    {xs : List SExpr} {s : Span}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.tuple xs) s) w raw mid result after fuel Γ c τ)
    (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n (.value (.mk (.tuple xs) s)))
    (items : ∀ e ∈ xs, (∃ p q, e = .mk (.path p) q ∧ ¬ PendingPath c p) ∨
      (∃ p ts member q, e = .mk (.genericPath p ts member) q)) :
    BodyExpr.Ready n Φ Γ c (.mk (.tuple xs) s) τ := by
  refine here.tupleReady selected fits scan ?_
  intro mark i a e t p m v y σ k f mem _ _ visit _ test
  rcases items _ mem with ⟨_,_,rfl,noOther⟩ | ⟨_,_,_,_,rfl⟩
  · exact visit.pathReady selected test (.inr noOther)
  cases i with
  | zero => have bad := visit.body; rw [Check.exprBodyAt] at bad; contradiction
  | succ i => exact visit.genericReady selected test

-- A singleton needs no frame agreement between elements. The projection
-- uses the same tuple proof at the smaller budget, including after a let.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d n depth fuel : Nat} {raw result : Check.V} {w : Option Check.Ty}
    {x : Bool} {p q s pos : Span}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.component (.mk (.tuple [.mk (.bool x) p]) q) 0 pos) s)
      w raw mid result after fuel Γ c τ)
    (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.component (.mk (.tuple [.mk (.bool x) p]) q) 0 pos) s)))
    (outer : c.wantAtRec c.unit s = none)
    (pair : c.wantAtRec c.unit q = none)
    (literal : c.wantAtRec c.unit p = none) :
    BodyExpr.Ready n Φ Γ c (.mk (.component (.mk (.tuple [.mk (.bool x) p]) q) 0 pos) s) τ := by
  refine scannedComponent selected here fits scan outer ?_
  intro _ i a m v σ eq base test
  cases i with
  | zero =>
    have body := base.body
    rw [Check.exprBodyAt] at body
    contradiction
  | succ i =>
    refine scannedTuple base (by omega) test pair ?_ ?_
    · intro pre e t rest vs start j a z val y t' position nonempty
      have len := congrArg List.length position
      simp only [componentChecks,List.length_zip,List.length_map,List.length_append,
        List.length_cons,List.length_nil] at len
      exact False.elim (nonempty (List.length_eq_zero_iff.mp (by omega)))
    intro j u e t a z val y t' k f mem _ _ _ visit ok
    simp only [List.mem_singleton] at mem
    subst e
    exact (scannedBool visit ok literal).1

-- Apply the shared induction to this visit without supplying a constructor
-- table. The literal fixes the type and the ordered plan fixes the only body.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {d n : Nat} {raw result : Check.V}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+3+1) b boolWildcard none raw mid result after n Γ c .bool) :
    ∃ j m, (n = m ∨ n = m+2) ∧
      BodyLimits.Scanned j (ValueScan.scanCx c) m (.value boolWildcard) ∧
      ∃ y, tr m Φ Γ c boolWildcard = .ok ⟨.bool,y⟩ := by
  unfold boolWildcard at here ⊢
  have all : ∀ {i : Nat} {pat body pos},
      ([_root_.Surface.Arm.mk (.mk .wild ⟨13,14⟩) (.mk (.bool false) ⟨18,23⟩) ⟨13,23⟩])[i]? =
        some (.mk pat body pos) → ∃ y q, body = .mk (.bool y) q := by
    intro i p body pos source
    have mem := List.mem_of_getElem? source
    rw [List.mem_singleton] at mem
    cases mem
    exact ⟨_,_,rfl⟩
  have plain := here.booleanMatchPlain selected (by simp) all
  obtain ⟨j,m,cost,scan,_⟩ := here.path.matchScan selected plain
  exact ⟨j+1,m+2,cost,scan,(here.booleanMatch selected (.plain plain) (by omega) scan all).1⟩

-- An ordinary value can resolve a bare global name without an expected
-- type. The checker's partial read cannot use the default constructor.
example {st b mid after a : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {τ : TypedTLA.Ty}
    {d fuel i : Nat} {raw result : Check.V} {p : _root_.Surface.Path} {s : Span}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+2) b (.mk (.path p) s) none raw mid result after fuel Γ c τ)
    (hit : (Check.resolveCtorAt d p none).run b = .ok (some (raw.ty,i),a)) :
    ∃ cs, (Check.variantCtors raw.ty).run a = .ok (some cs,a) ∧ cs[i]? = some cs[i]! := by
  obtain ⟨cs,k,decl,slot⟩ := here.resolvedIndex selected hit
  exact ⟨cs,by rw [BodyStmt.Guard.variantRun,decl],by simp [getElem!_def,slot]⟩

-- In particular a recorded ordinary constructor needs no supplied
-- resolver run, payload list, index bound or target sum layout.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d n depth fuel i : Nat} {raw result : Check.V} {w : Option Check.Ty}
    {t : Check.Ty} {p : _root_.Surface.Path} {s : Span}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b (.mk (.path p) s) w raw mid result after fuel Γ c τ)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n (.value (.mk (.path p) s)))
    (tag : c.resAtRec c.unit p.span = some (.ctor t i)) :
    BodyExpr.Ready n Φ Γ c (.mk (.path p) s) τ := by
  exact here.pathReady selected scan (.inr (by simp [PendingPath,tag]))

-- A generic value path pays for the path lookup, and the recorded
-- resolution at the name cannot name a function.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {τ : TypedTLA.Ty}
    {d n fuel depth : Nat} {raw result : Check.V} {w : Option Check.Ty}
    {p : _root_.Surface.Path} {ts member} {s : Span}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b (.mk (.genericPath p ts member) s) w raw mid result after fuel Γ c τ)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n
      (.value (.mk (.genericPath p ts member) s))) :
    1 < n ∧ ∀ key, c.resAtRec c.unit p.span ≠ some (.fn key) := by
  obtain ⟨room,_,_,_,_,val,_,_,_,hit⟩ := here.pathRead selected .generic scan
  exact ⟨room,fun key bad => val key (Option.some.inj (hit.symm.trans bad))⟩

-- A local scrutinee needs neither a resolution premise nor a target
-- variable. In particular the source path and expression spans may differ.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d fuel : Nat} {raw result : Check.V} {w : Option Check.Ty}
    {p : _root_.Surface.Path} {xs : Arms} {q s : Span}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ (.mk (.path p) q) xs) s)
      w raw mid result after fuel Γ c τ)
    (seen : LocalPath b p)
    (plain : c.wantAtRec c.unit s = none)
    (arms : ∀ {i : Nat} {pat body pos}, xs[i]? = some (.mk pat body pos) →
      ∃ x sp, body = .mk (.bool x) sp) :
    ∃ k, (fuel = k ∨ fuel = k+2) ∧ ∃ t, tr k Φ Γ c
      (.mk (.match_ (.mk (.path p) q) xs) s) = .ok ⟨τ,t⟩ := by
  obtain ⟨j,m,cost,scan,_⟩ := here.path.matchScan selected plain
  exact ⟨_,cost,(here.pathMatch (Φ := Φ) selected (by omega) scan (.inl seen) arms).1⟩

-- Neither a generic member nor its injection index is supplied by the caller.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d fuel : Nat} {raw result : Check.V} {w : Option Check.Ty}
    {p : _root_.Surface.Path} {args member} {xs : Arms} {q s : Span}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ (.mk (.genericPath p args member) q) xs) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none)
    (arms : ∀ {i : Nat} {pat body pos}, xs[i]? = some (.mk pat body pos) →
      ∃ x sp, body = .mk (.bool x) sp) :
    ∃ k, (fuel = k ∨ fuel = k+2) ∧ ∃ t, tr k Φ Γ c
      (.mk (.match_ (.mk (.genericPath p args member) q) xs) s) = .ok ⟨τ,t⟩ := by
  obtain ⟨j,m,cost,scan,_⟩ := here.path.matchScan selected plain
  refine ⟨_,cost,(here.literalMatch (Φ := Φ) selected (.plain plain) (by omega) scan arms ?_).1⟩
  intro _ i a z v u σ eq sub test
  cases i with
  | zero =>
    have run := sub.body
    rw [Check.exprBodyAt] at run
    contradiction
  | succ i => exact (sub.genericReady selected test).1

-- A missing resolution at the field name leaves only the stored case,
-- even without a declaration table or restrictions on the base syntax.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d n fuel depth : Nat} {raw result : Check.V} {w : Option Check.Ty}
    {e : SExpr} {f : Ident} {s : Span}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (fits : n ≤ fuel)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) n (.value (.mk (.field e f) s)))
    (plain : c.wantAtRec c.unit s = none)
    (empty : c.resAtRec c.unit f.span = none)
    (child : SmallerValues rs Φ Γ c d) :
    BodyExpr.Ready n Φ Γ c (.mk (.field e f) s) τ := by
  refine scannedField selected here fits scan plain ?_ ?_
  · exact fun run => False.elim ((run.read here selected scan).present empty)
  · intro _ i r m v σ eq sub test
    exact child (by omega) sub (by omega) test

-- Match a stored receiver field. A source declaration and Boolean
-- literals suffice, with no receiver variable, field index, layout,
-- local scan or translation supplied for any of the subexpressions.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d fuel id : Nat} {raw result : Check.V} {w : Option Check.Ty}
    {f : Ident} {xs : Arms} {p q s : Span} {name : String} {fs : List Check.Field} {fd}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ (.mk (.field (.mk .selfValue p) f) q) xs) s)
      w raw mid result after fuel Γ c τ)
    (owner : b.body.selfTy = .def_ id)
    (row : b.types[id]? = some ⟨name,.struct fs⟩)
    (stored : fs.find? (·.name == f.text) = some fd)
    (plain : c.wantAtRec c.unit s = none)
    (field : c.wantAtRec c.unit q = none)
    (receiver : c.wantAtRec c.unit p = none)
    (arms : ∀ {i : Nat} {pat body pos}, xs[i]? = some (.mk pat body pos) →
      ∃ x sp, body = .mk (.bool x) sp) :
    ∃ k, (fuel = k ∨ fuel = k+2) ∧ ∃ t, tr k Φ Γ c
      (.mk (.match_ (.mk (.field (.mk .selfValue p) f) q) xs) s) = .ok ⟨τ,t⟩ := by
  obtain ⟨j,m,cost,scan,_⟩ := here.path.matchScan selected plain
  refine ⟨_,cost,(here.literalMatch (Φ := Φ) selected (.plain plain) (by omega) scan arms ?_).1⟩
  intro _ i a z v u σ eq sub test
  cases i with
  | zero =>
    have impossible := sub.body
    rw [Check.exprBodyAt] at impossible
    contradiction
  | succ i =>
    refine (scannedField selected sub (by omega) test field ?_ ?_).1
    · exact fun run => False.elim (run.notStoredSelf owner row stored)
    · intro _ _ _ _ _ _ _ base child
      exact scannedSelf base child receiver

-- For a match on a projected tuple containing another match, the
-- induction supplies every scrutinee at its local budget. The remaining
-- cases are shared. This control supplies no individual child translations.
example {st b mid after : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {Γ : TypedTLA.TyEnv} {Φ : TypedTLA.FnTyEnv} {τ : TypedTLA.Ty}
    {d fuel : Nat} {raw result : Check.V} {w : Option Check.Ty}
    {a x : SExpr} {inner outer : Arms} {p q r s pos : Span}
    (selected : BodyLimits.roots st = .ok rs) (laws : ScanCases rs Φ) :
    let pair := _root_.Surface.Expr.mk (.tuple [a,.mk (.match_ x inner) p]) q
    let term := _root_.Surface.Expr.mk (.match_ (.mk (.component pair 1 pos) r) outer) s
    Visit rs d b term w raw mid result after fuel Γ c τ →
    ∃ k, (fuel = k ∨ fuel = k+2) ∧ ∃ value, trAt (k+1) Φ Γ c τ term = .ok value := by
  intro pair term here
  obtain ⟨_,k,cost,_,_,value⟩ := laws.atMatch selected here
  exact ⟨k,cost,value⟩

-- Even an empty arm list must pay for its scrutinee before
-- dispatch. One unit cannot suffice for the enclosing expression.
example (s : Span) (c : Cx) (e : SExpr) (depth : Nat)
    (plain : c.wantAtRec c.unit s = none)
    (scan : BodyLimits.Scanned depth (ValueScan.scanCx c) 1
      (.value (.mk (.match_ e []) s))) : False := by
  obtain ⟨_,_,_,fuel,_⟩ := (ValueEntry.plain plain).matchStart (k := 1) scan
  omega

-- A step first translates None in the original target environment.
-- Some(None) then needs the ordered queue in the scanner's context.
example {Φ : TypedTLA.FnTyEnv} {F : TypedTLA.TyEnv → Type}
    (alg : Alg Φ F) (out : Out Φ F) (Γ : TypedTLA.TyEnv) (c : Cx) (sc : BodyLimits.ScanCx)
    (same : sc.toCx = ValueScan.scanCx c) (s : Span) (left right other : SExpr) (depth : Nat) :
    let n := Pattern.mk (.path ⟨[⟨"None",s⟩],s⟩) s
    let p := Pattern.mk (.positional ⟨[⟨"Some",s⟩],s⟩ [n]) s
    let xs : Arms := [.mk n left s,.mk p right s,.mk (.mk .wild s) other s]
    let t := Check.Ty.option (.option .bool)
    let pts : List TypedTLA.Ty := [.bool,.sum .bool .bool]
    FlatChild Γ c alg out 8 xs pts ("None",[]) 0 →
    (BodyLayout.ArmPlan.plan sc s true t 8 xs).run depth sc true t = .ok () →
    (BodyLayout.ArmPlan.ordered sc s t 8 xs).run depth sc true t = .ok () := by
  intro n p xs t pts first plan
  let cs : List Families.Matching.Constructor := [("None",[]),("Some",[⟨"0",.option .bool⟩])]
  have failure : FirstRefusal Γ c alg out 8 xs pts cs "translator: nested constructor pattern" := by
    refine ⟨[(("None",[]),0)],"Some",[⟨"0",.option .bool⟩],1,[],rfl,?_,rfl⟩
    intro ctor i mem
    cases List.mem_singleton.mp mem
    exact first
  exact failure.scan same (by decide) rfl rfl plan

-- Inference visits the third arm first. Plainness still comes from
-- index zero, even when two source arms produce equal values.
example :
    ∃ x, (sourceRows 3 [(2,7),(0,4),(1,7)])[0]? = some (0,x) ∧
      (0,x) ∈ [(2,7),(0,4),(1,7)] := by
  refine sourceRowAt ?_ (by decide)
  exact inferFirst (n := 3) (i := 2) (by decide)

-- Expanding twice costs two steps and preserves the original suffix.
-- No body or pattern check for the suffix is needed to reach the wildcard.
example {Φ : TypedTLA.FnTyEnv} {σ : TypedTLA.Ty} (input : Open Φ σ)
    (c : Cx) (t : Check.Ty) (body : SExpr) (s : Span) (rest : Arms) (k : Nat) :
    QueueAt c t input (k+2)
      (.mk (.mk (.or [.mk (.or [.mk .wild s]) s]) s) body s :: rest) k
      (.mk (.mk .wild s) body s :: rest) := by
  have first := QueueAt.expand (QueueAt.start (c := c) (t := t) (input := input)
    (n := k+2) (xs := .mk (.mk (.or [.mk (.or [.mk .wild s]) s]) s) body s :: rest))
  change QueueAt c t input (k+2) _ (k+1) (.mk (.mk (.or [.mk .wild s]) s) body s :: rest) at first
  exact QueueAt.expand first

-- The scanner and translator agree on the uncoerced scrutinee.
-- Neither lookup is assumed present in the final model.
example {Φ : TypedTLA.FnTyEnv} {F : TypedTLA.TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
    {st b u z : Check.St} {rs : BodyLimits.RequestRoots st} {v : Check.V}
    {e : SExpr} {xs : Arms} {s : Span} {n d Γ c}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e xs) s) z n Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u)) :
    BodyLimits.typed c e.sp = some v.ty := by
  have read := stepScrutineeRead selected reached expr
  unfold BodyLimits.typed
  rw [Cx.checkTy] at read
  split at read <;> cases read
  assumption

-- A Boolean action match goes straight to the ordered children.
-- The selected step supplies the expression check, its site and layout.
example {Φ : TypedTLA.FnTyEnv} {F : TypedTLA.TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
    {st b z : Check.St} {rs : BodyLimits.RequestRoots st}
    {xs : Arms} {s pos : Span} {k d Γ c}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+3+1) rs.state b []
      (.mk (.match_ (.mk (.bool true) pos) xs) s) z (k+2+2) Γ c alg out)
    (plain : c.wantAtRec c.unit pos = none)
    (branches : ∀ {v u}, (Check.exprAt (d+3) (.mk (.bool true) pos) none).run b = .ok (v,u) →
      OrderedStepChildren Γ c alg out (d+3) .bool rs.state u xs .bool (k+2)) :
    ∃ r, trA (k+2+2) Φ Γ c F alg out (.mk (.match_ (.mk (.bool true) pos) xs) s) = .ok r := by
  obtain ⟨v,u,expr,_⟩ := stepMatch selected reached
  have typed : v.ty = .bool := by
    obtain ⟨_,_,_,run,_,meet⟩ := BodyExpr.expectedRun (d := d+1) expr
    cases meet
    exact (BodyExpr.checkedBool (Φ := Φ) (Γ := Γ) (k := 2) run plain).2.1
  refine scannedStepMatch selected reached expr ?_ ?_ ?_
  · intro σ layout _ _ _ _
    rw [typed] at layout
    cases layout
    exact ⟨_,BodyExpr.boolValue (k := k+1) true plain⟩
  · intro σ layout a same cs names
    rw [typed] at names
    contradiction
  · intro σ layout
    rw [typed] at layout ⊢
    cases layout
    exact branches expr

-- The exhaustive Boolean alternative spends one step on expansion
-- and one on the first test. Its second head needs no separate layout,
-- pattern scan, first match result or action scan.
example {Φ : TypedTLA.FnTyEnv} {F : TypedTLA.TyEnv → Type}
    {alg : Alg Φ F} {out : Out Φ F} {st b u z : Check.St} {rs : BodyLimits.RequestRoots st}
    {e body : SExpr} {s pos sp first last : Span} {k d Γ c} {v : Check.V}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e [.mk (.mk (.or [.mk (.bool true) first,.mk (.bool false) last]) s)
        body pos]) sp) z (k+3+2) Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u)) (typed : v.ty = .bool) :
    Matched (Γ.extend c.matchVar .bool) c k (.mk (.bool false) last) .bool
      (fun _ => varAt (Φ := Φ) c.matchVar .bool) ∧
    ∃ a : BodyLimits.ScanCx, a.toCx = ValueScan.scanCx c ∧
      BodyLimits.Failure.visit 999 a k (.action body) = .ok () := by
  obtain ⟨σ,layout,heads⟩ := stepOrderedHead selected reached expr (by
    intro cs known
    rw [typed] at known
    contradiction)
  rw [typed] at layout heads
  cases layout
  let input : Open Φ .bool := fun _ => varAt c.matchVar .bool
  let xs : Arms := [.mk (.mk (.or [.mk (.bool true) first,.mk (.bool false) last]) s) body pos]
  have expanded : QueueAt c .bool input (k+3) xs (k+2)
      [.mk (.mk (.bool true) first) body pos,.mk (.mk (.bool false) last) body pos] :=
    .expand (ps := [.mk (.bool true) first,.mk (.bool false) last]) (s := s)
      (body := body) (pos := pos) (rest := []) .start
  obtain ⟨r,hit,test⟩ : ∃ r, matchPat .testing (k+1) c (.mk (.bool true) first) .bool .bool input =
      .ok r ∧ r.isTrue = false := by rw [matchPat]; exact ⟨_,rfl,rfl⟩
  have later := QueueAt.next expanded (fun _ _ eq => by cases eq) hit test
  exact (heads later (fun _ _ eq => by cases eq)).2.2

-- Expansion and the first test leave a queue with one unit.
-- The second pattern itself has zero fuel, so its span gets the limit.
example {Φ : TypedTLA.FnTyEnv} (input : Open Φ .bool)
    (c : Cx) (s first last : Span) (body : SExpr)
    (sc : BodyLimits.ScanCx) (same : sc.toCx = ValueScan.scanCx c) :
    let xs : Arms := [.mk (.mk (.or [.mk (.bool true) first,.mk .wild last]) s) body s]
    QueueLimit c s c .bool input 3 xs last .bodyFuel ∧
      BodyLayout.ArmPlan.Issue sc .bool (BodyLayout.ArmPlan.ordered sc s .bool 3 xs)
        last (.limit .bodyFuel) := by
  let xs : Arms := [.mk (.mk (.or [.mk (.bool true) first,.mk .wild last]) s) body s]
  have expanded : QueueAt c .bool input 3 xs 2
      [.mk (.mk (.bool true) first) body s,.mk (.mk .wild last) body s] := by
    exact .expand (ps := [.mk (.bool true) first,.mk .wild last]) (s := s)
      (body := body) (pos := s) (rest := []) .start
  obtain ⟨r,hit,test⟩ : ∃ r, matchPat .testing 1 c (.mk (.bool true) first) .bool .bool input =
      .ok r ∧ r.isTrue = false := by rw [matchPat]; exact ⟨_,rfl,rfl⟩
  have later := QueueAt.next expanded (fun _ _ eq => by cases eq) hit test
  have why : QueueLimit c s c .bool input 3 xs last .bodyFuel :=
    .pattern (problem := ⟨.limit .bodyFuel,c.unit,c.key,last,"pattern"⟩) later
      (fun _ _ eq => by cases eq) (by rw [BodyLimits.pattern]; rfl) ⟨rfl,rfl,rfl⟩ rfl .spent
  exact ⟨why,why.issue same same⟩

-- A nullary constructor test can fall through to a whole-value
-- binder. The value translator has entered its temporary scope.
example {Φ : TypedTLA.FnTyEnv} (input : Open Φ (.sum .bool .bool))
    (c : Cx) (s loc : Span) (left right : SExpr)
    (sc : BodyLimits.ScanCx) (same : sc.toCx = ValueScan.scanCx c) :
    let p := Pattern.mk (.path ⟨[⟨"None",s⟩],s⟩) s
    let q := Pattern.mk (.path ⟨[⟨"x",loc⟩],loc⟩) loc
    let xs : Arms := [.mk p left s,.mk q right s]
    BodyLayout.ArmPlan.Reaches (BodyLayout.ArmPlan.ordered sc s (.option .bool) 4 xs) 2 right ∧
    (∀ depth, (BodyLayout.ArmPlan.ordered sc s (.option .bool) 4 xs).run depth sc false
      (.option .bool) = .ok () → BodyLimits.pattern c false 2 (.option .bool) q = .ok ()) := by
  intro p q xs
  obtain ⟨r,hit,test⟩ : ∃ r, matchPat .testing 3 c.deeper p (.option .bool) _ input =
      .ok r ∧ r.isTrue = false := ⟨_,rfl,rfl⟩
  have later : QueueAt c.deeper (.option .bool) input 4 xs 3 [.mk q right s] :=
    .next (body := left) (pos := s) .start (fun _ _ eq => by unfold p at eq; cases eq) hit test
  have single : ∀ ps z, q ≠ Pattern.mk (.or ps) z := by intro _ _ eq; unfold q at eq; cases eq
  exact ⟨later.reaches same single,fun _ ok => later.patternPassed same same single ok⟩

-- Pick the second field by shorthand, then rename the first.
-- The second projection still reads the original pair.
example {Φ : TypedTLA.FnTyEnv} (s : Span) (c : Cx) (Γ : TypedTLA.TyEnv) :
    BodyStmt.Ready
      (fieldLets (Φ := Φ) c [.bool,.int] (generated "p") [(1,"y"),(0,"z")]).1
      (Γ.extend (generated "p") (.pair .bool .int)) := by
  let fs : List Check.Field := [⟨"x",.bool⟩,⟨"y",.int⟩]
  let pat := Pattern.mk (.named ⟨[⟨"K",s⟩],s⟩
    [(⟨"y",s⟩,none),(⟨"x",s⟩,some (.mk (.path ⟨[⟨"z",s⟩],s⟩) s))] false) s
  refine payloadReady (fs := fs) (name := "K") (k := 1) (p := pat)
    (ts := [.bool,.int]) (fun _ _ h => by unfold pat at h; cases h) rfl ?_ "p"
  intro i t got
  match i with
  | 0 => cases got; exact ⟨.bool,rfl,rfl⟩
  | 1 => cases got; exact ⟨.int,rfl,rfl⟩
  | _+2 => contradiction

-- A succeeds with one unit. B reaches the alternative with the same
-- budget but cannot afford its wildcard. The failure stays at B.
example (s : Span) (left right : SExpr) (c : Cx) (Γ : TypedTLA.TyEnv) :
    ValueRefusal c 1
      [.mk (.mk (.path ⟨[⟨"A",s⟩],s⟩) s) left s,
       .mk (.mk (.or [.mk .wild s]) s) right s] Γ
      [(("A",[]),.bool),(("B",[]),.bool)] exhausted := by
  refine ⟨Γ.extend (generated "m") .bool,("B",[]),.bool,[],?_,rfl⟩
  exact .next (ctor := ("A",[])) (p := .bool) (binds := []) (body := left) .start rfl

-- Replaying a later tuple alternative keeps the exact scope that
-- supplied every requested export, even when the suffix is nonempty.
example {d t names b pat results z} (ps : List _root_.Surface.Pattern)
    (s : Span) (q : _root_.Surface.Pattern)
    (runs : AlternativeRuns d t names b (.mk (.tuple ps) s :: q :: []) (pat::results) z) :
    ∃ a u, Check.enter.run b = .ok ((),a) ∧ top a = [] ∧
      (Check.patternAt d (.mk (.tuple ps) s) t none).run a = .ok (pat,u) ∧
      ∀ x ∈ names, ∃ ty o, (x.1,ty,o) ∈ top u := by
  obtain ⟨a,u,enter,fresh,check,exports⟩ := runs.present
  exact ⟨a,u,enter,fresh,replayPattern check,exports⟩

-- A later alternative may be a nested constructor or tuple pattern.
-- Leaving the temporary scope restores the first alternative's reads.
example {d : Nat} {a z : Check.St} {t names ps results} (key : String)
    (runs : AlternativeRuns d t names a ps results z) :
    (z.body.scopes.findSome? (·.lookup key)) = a.body.scopes.findSome? (·.lookup key) := by
  rw [runs.scope.1]

-- Permuted bindings must preserve shadowed and inherited reads on exit.
example (outer : List (List (String × Check.Ty × Check.Opaque))) (key : String) :
    let scopes := [("y",Check.Ty.bool,Check.Opaque.none),("x",.int,.none)] ::
      [("x",.int,.none),("y",.bool,.none)] :: outer
    (scopes.findSome? (·.lookup key)).map Prod.fst =
      (scopes.tail.findSome? (·.lookup key)).map Prod.fst := by
  intro scopes
  apply leaveLookup (scopes := scopes)
  intro k
  change ([("y",Check.Ty.bool,Check.Opaque.none),("x",.int,.none)].lookup k).map Prod.fst =
    [("x",Check.Ty.int),("y",.bool)].lookup k
  apply exportLookup
  · intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> decide
  · intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> rfl

#eval show Lean.CoreM Unit from do
  let names := [
    ``committedVisit, ``emptyTuple, ``tupleCons, ``emptyRecord,
    ``nullaryAt, ``constructorPath, ``component, ``storedField,
    ``boundChild, ``rangeField, ``wildcard, ``namePattern,
    ``boolPattern, ``intPattern, ``fixedPattern, ``noFields,
    ``binderWild, ``binderName, ``valueEnd, ``actionEnd,
    ``actionCons, ``guardPattern, ``expandAt, ``subCons,
    ``patternInduction, ``bodyInduction, ``letWild, ``letEmpty,
    ``freshRead, ``injectAt, ``payloadSlot, ``Arguments.tuple,
    ``positional, ``inferredSome, ``genericNullary, ``rowPayload, ``namedVariant,
    ``LiteralTree.lookups, ``structPatternLimit, ``guardPlan, ``stepMatch, ``ArmRuns.origins,
    ``inferFirst, ``sourceRowAt,
    ``InferenceOrder.perm,
    ``InferenceOrder.probes,
    ``BeforeRow.enter,
    ``InferenceOrder.patternPath,
    ``InferenceOrder.state, ``ValueRuns.indices, ``valueMatch, ``ValueRuns.source,
    ``ValueRuns.layout, ``valueArmLayout,
    ``ValueBranch.checked, ``QueueAt.branches, ``orderedValues,
    ``selectedLeaf, ``valueSelected,
    ``ArmLeaf.origin, ``ArmLeaf.valueBranch, ``spentArm, ``SpentArm.leaf,
    ``FirstRefusal.spent, ``ValueRefusal.spent,
    ``probeName, ``probeMiss, ``scannedExhaustion, ``probeExhausted,
    ``selectedPattern, ``probeSelected, ``probeRetry,
    ``ProbeAt.stepReaches, ``StepSpent.issue, ``FirstRefusal.ordered,
    ``orderedSuffix, ``FirstRefusal.scan,
    ``valuePayloadCount, ``scannedCtors, ``ProbeAt.planPrefix,
    ``scannedReplay,
    ``ArmLeaf.replayed, ``ArmLeaf.pathRole,
    ``QueueAt.leaf,
    ``replayNamed, ``replayPathRole,
    ``roleRecording,
    ``replayPositional,
    ``replayField,
    ``scannedEntry, ``Visit.replayLeaf,
    ``stepReplayLeaf,
    ``Origin.sourceRun,
    ``ArmLeaf.stepSource,
    ``ArmLeaf.valueSource,
    ``Visit.patternAtIndex,
    ``checkedPathObservation,
    ``SiblingRole.shortBool, ``ValueRuns.roleInterval,
    ``ValueRuns.patternIntervals,
    ``coverageState, ``Visit.roleIntervals,
    ``BeforeRow.frame, ``InferenceOrder.patternFrame,
    ``shortRoleResult,
    ``Visit.shortRole,
    ``AlternativeRuns.roleInterval, ``orRoleInterval,
    ``occupiedShortInterval,
    ``patternListInterval, ``PatternPath.tupleIntervals,
    ``patternListFrame,
    ``tuplePrefixFrame,
    ``tuplePrefixBudget,
    ``PatternPath.tupleReplay,
    ``ValueChain.probeAt, ``ValueChain.reaches, ``ValueChain.issue,
    ``ValueRetry.ordered, ``ValueRetry.paid, ``ValueRetry.scan,
    ``ValueEntry.matchScan, ``stepMatchScan,
    ``ValueEntry.matchStart,
    ``scanFlatNames, ``scannedValueDispatch,
    ``QueueAt.reaches, ``QueueLimit.issue,
    ``QueueAt.patternPassed,
    ``stepOrderedScan,
    ``stepOrderedHead,
    ``stepFlatHead,
    ``scannedValueQueue, ``orderedPlan, ``scannedOrderedStepMatch,
    ``scannedStepMatch,
    ``scannedValueMatch,
    ``valueScrutineeRead,
    ``Visit.target,
    ``scannedSiteLayout, ``Visit.scrutinee,
    ``Visit.operandRead, ``Visit.operand, ``Visit.rawLayout, ``scannedComponent,
    ``scannedValueSite, ``tupleBudget, ``tuplePosition, ``scannedTuple, ``scannedBool,
    ``tupleRemaining,
    ``ValueEntry.charge, ``ValueEntry.tupleBudget,
    ``ValueEntry.tupleTerm,
    ``Visit.tupleReady,
    ``QueueAt.route,
    ``QueueAt.orderedRow,
    ``ScanCases.matchTerm,
    ``ValueChain.payloadRow,
    ``ValueChain.keep,
    ``ValuePath.matchSpace,
    ``ValueChain.payloadFrame,
    ``Visit.armTrace,
    ``booleanLiteralResult,
    ``Visit.armDuring,
    ``Visit.armFree,
    ``Visit.armLocal,
    ``Visit.armDestination,
    ``Visit.convertedArm,
    ``Visit.closeArm,
    ``ArmTrace.receiver,
    ``Visit.armReceiver,
    ``Visit.armBoolean,
    ``Visit.booleanArms,
    ``Visit.booleanMatch,
    ``Visit.booleanMatchPlain,
    ``Visit.literalMatch,
    ``ArmTrace.pending,
    ``armPathScan,
    ``armSelfScan,
    ``checkedReceiver,
    ``localArmValue,
    ``localArmReady,
    ``Visit.payloadChildren,
    ``ScanCases.translate, ``ScanCases.atValue, ``ScanCases.atMatch,
    ``fieldRun, ``fieldValue, ``scannedField,
    ``fieldResolution,
    ``getterBudget,
    ``DerivedRun.site,
    ``DerivedSite.project,
    ``ValueBranch.sourceRun, ``ValueBranch.atExpected, ``closePayloadArms, ``closeOrderedArms,
    ``booleanArms,
    ``valueRoom, ``scannedSelf,
    ``DerivedRun.notStoredSelf,
    ``ScopeValue.preserves, ``closePrefix,
    ``noteScope, ``pathScope,
    ``exprMode,
    ``boundScope,
    ``genericScope,
    ``showScope, ``qualifyScope, ``resolverScope, ``scopeVariants,
    ``patternBindings, ``ValueRuns.scope, ``AlternativeRuns.scope,
    ``valueMatchTrace,
    ``RowChecks.scope, ``RowChecks.atField, ``structChecks,
    ``declaredNames, ``fieldNames,
    ``payloadNames,
    ``PublishedRows.record, ``PublishedRows.variant,
    ``ordinaryPayloadNames, ``specializedNames,
    ``declarationRun, ``genericFieldNames,
    ``freshStructNames,
    ``FieldOrigin.names, ``FieldOrigin.later,
    ``instStructOrigin, ``instGenericOrigin,
    ``Visit.updateInputs,
    ``Visit.explicitLiteral,
    ``Visit.namedPayload, ``Visit.recordInputs,
    ``Visit.payloadInputs,
    ``DistinctPrefix.later, ``reservedNames, ``definedNames, ``ordinaryNames,
    ``updateOwner, ``updateSource, ``Visit.publications,
    ``Visit.registeredNames,
    ``Visit.expectedOrigin, ``cachedGenericState,
    ``FieldPublication.names, ``PublishedRows.distinct, ``PublishedRows.push, ``PublishedRows.write, ``PublishedRows.generic,
    ``sequenceRows, ``loopRows, ``unitRows, ``sameRows, ``branchRows, ``readRows, ``pureRows, ``failRows, ``mapRows, ``checkedPublications,
    ``mappedFields, ``recordLayout, ``RowChecks.tables, ``RowFinish.tables,
    ``Visit.readDef, ``Visit.structLayout,
    ``contextOf, ``structBudget,
    ``namedBudget,
    ``RecordScan.written, ``RecordScan.inherited,
    ``scannedUnwritten,
    ``ValuePath.spreadSurvives, ``Visit.spreadScan, ``Visit.spread,
    ``spreadTerm,
    ``destinationValue, ``RecordScan.explicit, ``fieldDestination,
    ``ExplicitSite.value, ``RecordScan.explicitFields,
    ``RowStart.progress, ``RowChecks.progress, ``ExplicitSite.indexed,
    ``ExplicitSite.visit,
    ``FieldRoute.before, ``RowStart.index,
    ``ExplicitSite.computedVisit,
    ``ValuePath.writtenSurvives, ``ExplicitSite.immediateType,
    ``ExplicitSite.nestedScan,
    ``PartsAt.same, ``PartsAt.meet, ``nestedDestination,
    ``PartsAt.narrow, ``PartsAt.option, ``PartsAt.set, ``PartsAt.map,
    ``PartsAt.tuple,
    ``Visit.otherFields,
    ``Visit.indexedFields,
    ``Visit.indexedOther, ``Visit.namedReady,
    ``PartsAt.ofScan,
    ``ExplicitSite.boolean, ``ExplicitSite.sameDeclaration, ``closeExplicit, ``BooleanFields.explicit, ``BooleanFields.children,
    ``RecordScan.explicitRow, ``scannedExplicit,
    ``Visit.firstEntry, ``closeFirstEntry,
    ``closeWritten,
    ``closeComputed,
    ``Visit.flatRow,
    ``RecordScan.checkedRow, ``scannedLocalRow,
    ``scannedLocalUpdate,
    ``RecordScan.computedUpdate,
    ``RowShorts.deeper, ``RowChecks.localShorts,
    ``scannedLocalSpread,
    ``ValuePath.baseSpace, ``Visit.baseFrame,
    ``scannedStruct,
    ``destinationExpected, ``DirectBits.ofImmediate, ``ExplicitSite.bits,
    ``localPathRun, ``FieldCheck.localShort, ``RowChecks.localShort,
    ``RecordScan.shortRoom,
    ``RecordScan.shortResolution,
    ``Visit.shortWrite, ``Visit.shortLocal,
    ``nullarySlot, ``Visit.shortConstructor,
    ``Visit.rowShorts,
    ``actionPrefix, ``actionSaved,
    ``rootEnd, ``actionFrame, ``negativeInput,
    ``actionReceiverScan, ``negativeReceiverType,
    ``choiceLocal, ``notDrawn, ``LocalConflict.bound,
    ``boundRead, ``LocalConflict.dispatch,
    ``ValueDispatch.generic,
    ``ValueDispatch.exclude, ``genericAgreement,
    ``LocalConflict.remaining,
    ``ValueDispatch.direct, ``directAgreement,
    ``ValueDispatch.selfCall,
    ``ValueDispatch.primary,
    ``methodMiss,
    ``actionReceiverVisit, ``primaryAgreement,
    ``LocalConflict.special,
    ``methodReceiverLayout,
    ``OrdinaryProbe.value, ``ordinaryInput, ``LocalConflict.ordinaryDispatch,
    ``builtinArity, ``Recognized.modifier, ``Recognized.cast, ``Recognized.toInt,
    ``ValueDispatch.viaSelf, ``Builtin.Checks.builtin, ``Builtin.Checks.read, ``Builtin.Checks.halt, ``Builtin.Checks.choose, ``Builtin.Checks.before, ``Builtin.Checks.viaSelf,
    ``builtinMethod,
    ``methodMissAt, ``methodAgreement,
    ``LocalConflict.directOnly,
    ``ValueDispatch.directOrdinary,
    ``inferredAt, ``LocalConflict.inferredOnly,
    ``inferredPreserves,
    ``directCost, ``directArguments,
    ``resolutionSetup,
    ``specializedStart, ``specializedAbsent,
    ``resolutionEntry,
    ``resolutionVisit, ``resolutionInactive,
    ``resolutionDrain,
    ``resolutionPrefix, ``resolutionDirect,
    ``otherBody, ``resolutionOther,
    ``directInitial,
    ``directExit,
    ``afterModel, ``lookupAbsent,
    ``queuedUnlisted, ``queuedFormulas,
    ``queuedBeforeModel,
    ``FormulaLog.progress, ``formulaLogAtModel,
    ``directFormulas, ``modelInputs,
    ``ModelInputs.progress, ``ModelInputs.step, ``modelCallable, ``modelBehavior, ``modelActions, ``modelExpectation, ``modelNoStates,
    ``formulaFunction, ``formulaAction,
    ``ModelInputs.switch, ``ModelInputs.inUnit, ``ModelInputs.formula,
    ``ModelInputs.note, ``fairnessPath,
    ``fairnessSequence,
    ``fairnessQuantified,
    ``fairnessCall,
    ``modelFairness,
    ``modelFair,
    ``temporalPath, ``temporalClosure,
    ``temporalNot, ``temporalBlock, ``temporalWithin,
    ``temporalBinary,
    ``temporalQuantified,
    ``temporalInduction,
    ``ModelCheck.bind, ``temporalArgument, ``temporalHistory, ``temporalBranch,
    ``temporalHistoryArgs,
    ``temporalRegistered,
    ``temporalProbability,
    ``temporalCall, ``modelTemporal,
    ``ModelCheck.withBody, ``modelFairnessBody,
    ``modelProperty,
    ``ModelCheck.members, ``modelFairnessList, ``refinementFairnessList,
    ``modelProperties,
    ``ModelCheck.inUnit, ``modelSpecFairness,
    ``modelFindSpec, ``modelSpecSettings,
    ``modelRefinement,
    ``modelRefinements, ``modelFinish,
    ``modelChecks,
    ``modelSelectSpec,
    ``modelEntries,
    ``modelBehaviorChoice, ``modelStateType,
    ``modelPredicates,
    ``modelLowering,
    ``modelExit, ``ordinaryAbsent,
    ``recordedAbsent,
    ``NameHead.costSuffix, ``NameHead.suffix,
    ``NameHead.absent,
    ``inferredHead,
    ``implicitAgreement,
    ``negativeAgreement, ``noLocalConflict, ``ValuePath.reflectsLocals,
    ``Visit.uncoveredShort,
    ``RecordScan.shortParts,
    ``RecordScan.readVar,
    ``Visit.visibleShort,
    ``Visit.shortSource, ``ShortSource.deeper,
    ``RecordScan.orderedRow,
    ``Visit.orderedRecord,
    ``Visit.orderedVariant,
    ``Visit.orderedStruct,
    ``Visit.typeOverlap,
    ``nominalSource, ``ConversionSources.crossed, ``Visit.nominalOverlap,
    ``ConversionSources.joinPlain, ``ConversionSources.joinKeyed, ``ConversionSources.inner,
    ``ConversionSources.typed, ``ConversionSources.expected, ``ConversionSources.trace,
    ``ConversionSources.pattern, ``checkedSources, ``Visit.conversionSources,
    ``Visit.scannedOwner, ``Visit.structConversion,
    ``Visit.structInterval,
    ``Visit.structPlain, ``Visit.scannedStruct,
    ``Visit.convertible, ``Visit.conversionRead,
    ``ConversionPair.source, ``ConversionPair.compatible, ``ConversionPair.narrow,
    ``ConversionSources.pairOrCrossed,
    ``Visit.conversionPair, ``Visit.destination,
    ``ValuePath.slotAgreement, ``Visit.slotDestination,
    ``Visit.booleanSlot,
    ``ValueSlot.arm,
    ``Visit.conversionParts,
    ``ValuePath.marker,
    ``ValueScan.unmarkedStatements, ``ValueScan.atStatement,
    ``Visit.saved,
    ``Enclosing.more,
    ``natField, ``Visit.converted,
    ``componentBudget, ``fieldBudget,
    ``Visit.fieldBranch,
    ``Visit.projectStored, ``projectionBase, ``Visit.markedField,
    ``ProjectionBase.fromPath,
    ``ValuePath.slotOverlap, ``Visit.slotPair, ``Visit.receiverPlain,
    ``ProjectionBase.selfValue, ``Visit.convertedSelfField,
    ``Visit.localBase, ``Visit.directBase,
    ``Visit.componentBranch,
    ``Visit.projectComponent, ``Visit.markedComponent,
    ``Visit.directTuple,
    ``PartsAt.ofSite, ``Visit.tupleDestination,
    ``Visit.componentProjection,
    ``PartsAt.convert,
    ``Visit.tupleFresh,
    ``ProjectionBase.ready, ``Visit.tupleArgument,
    ``Visit.storedProjection,
    ``Visit.tupleLocal,
    ``ProjectionBase.selfInner, ``Visit.tupleSelf,
    ``Visit.freeShort, ``Visit.directRow,
    ``guardLocalsAt, ``matchingGuardLocals, ``LocalConflict.step,
    ``namedGuardChecks, ``guardNamedLocals,
    ``guardPayloadLocals, ``guardPositionalLocals,
    ``guardFieldLocals, ``guardTupleLocals,
    ``GuardLocals.trans, ``guardPathLocals,
    ``guardPrefixRead, ``guardPrefixLookups,
    ``ValuePath.localConflict, ``Visit.rowObstruction,
    ``actionLetLocal,
    ``ValuePath.localSource, ``ValuePath.localAgreement,
    ``ReflectsLocals.annotation, ``ReflectsLocals.valueMove, ``predicateLocals,
    ``ReflectsLocals.root, ``ReflectsLocals.restore, ``ReflectsLocals.sameRead,
    ``expressionScope, ``tuplePrefixScope, ``fieldScopes, ``Construction.checkedScope, ``RowChecks.checkedLocalShort,
    ``instGenericScope, ``RowStart.scope, ``Construction.scope,
    ``suffixInterval, ``Visit.during, ``Visit.survives,
    ``DerivedRun.committed, ``DerivedRun.read, ``DerivedRead.present,
    ``openScan, ``fieldCallScan,
    ``Visit.noShadow,
    ``scannedDerived,
    ``bodyInterval, ``scannedLocal, ``DerivedSite.receiver, ``DerivedSite.finish,
    ``DerivedSite.dispatch,
    ``DerivedSite.getter,
    ``DerivedSite.getterChecks,
    ``DerivedSite.inlineTerm,
    ``ScanBranches.withGetters,
    ``ValuePath.noRecBindings, ``Visit.getterRoute,
    ``DirectOperand.receiver, ``DerivedSite.receiverPlain,
    ``DerivedSite.operand,
    ``DerivedSite.receiverReady,
    ``DerivedSite.markedReceiverReady,
    ``ScanCases.pending,
    ``ScanCases.markedGetter,
    ``Visit.following, ``Visit.pathRead,
    ``Visit.finalPathWrite, ``scannedGeneric,
    ``scannedNullary,
    ``Visit.genericReady,
    ``Visit.markedPath,
    ``Visit.pathReady,
    ``Visit.pathMatch,
    ``Visit.writtenAt, ``Visit.namedRead,
    ``Visit.namedOwner,
    ``Visit.namedLayout,
    ``Visit.registry, ``Visit.resolvedIndex,
    ``registryIndex, ``registryLater, ``pathAlternatives,
    ``Visit.constantWrite, ``scannedPath,
    ``resultAt, ``ValuePath.index,
    ``suffixTables, ``Visit.tables,
    ``ValuePath.scanned, ``ValuePath.matchScan,
    ``expectedValueStart,
    ``tupleElementRun, ``firstFieldRun,
    ``ValueSlot.here, ``ValueSlot.scrutinee, ``ValueSlot.field, ``ValueSlot.component, ``ValueSlot.element, ``ValueSlot.firstField,
    ``ValueSlot.written,
    ``ValueSlot.spread,
    ``ValueChain.member, ``valuePayloads, ``valueChainResult,
    ``QueueAt.budget, ``OrderedInput.ordered, ``sequentialValue, ``flatValueDispatch,
    ``probeSlots, ``payloadReady, ``actionPayload,
    ``replayPattern,
    ``ArmContext.scan, ``AlternativeRuns.site, ``ArmContext.expand, ``QueueAt.sites, ``QueueAt.lookups, ``queuePlan,
    ``InferenceOrder.bounds, ``ValuePath.room, ``valueArmLookups,
    ``valueArmPlan,
    ``ArmScan.failure,
    ``stepSlot, ``stepScrutineeRead,
    ``stepArmLookups, ``stepArmPlan, ``QueueAt.stepLookups, ``stepQueuePlan,
    ``QueueAt.origins, ``stepQueue, ``orderedStepMatch, ``flatStepMatch, ``valueQueue,
    ``armPattern, ``orderedActions, ``sequentialStep, ``boundWrite,
    ``checkedBounds, ``scannedRange, ``predicatePlan,
    ``Short.slot, ``suppliedRow, ``flatLayouts, ``flatStep, ``flatFailure, ``retryStep,
    ``checkedAlternatives, ``AlternativeRuns.present,
    ``ProbeAt.mem, ``probeCases, ``selectedProbe, ``exportLookup, ``leaveLookup,
    ``checkedBoundName, ``AlternativeRuns.boundName, ``AlternativeRuns.product,
    ``AlternativeRuns.restore, ``AlternativeRuns.bodyReads, ``AlternativeRuns.productArm,
    ``CheckedHead.expand, ``Origin.checked, ``ArmRuns.selected, ``flatDispatch]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} records and matches axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
