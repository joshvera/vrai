import Pipeline.Surface.Tr.Collections.Index

/-! Experimental F0019 / #249. For a single named key the translator uses
the binder itself. Zip the same unfiltered image with its distinct keys,
keeping equal values at different keys. A missing key is an error. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Collections
open _root_.Surface TypedTLA Pipeline.SymEval Std.Do Domains
variable {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {Δ : TyEnv}
  {e q : SExpr} {u : Tm .empty Δ .int}
  {b : Interval} {t : Tm .empty (Δ.extend (cx.name b.name.text) .int) .int}

def entries (s : Schema) (d : Nat) (b : Interval) (e : SExpr) (ρ : Locals) :=
  (image s d b none e ρ b.values).map b.values.zip

def asMap (es : List (Int × Int)) := Val.map (es.map (Prod.map Val.int Val.int))

theorem keys (b : Interval) : IR.Inc (b.values.map Val.int) ∧ b.values.Nodup := by
  have inc := (IR.canon_rangeSet b.lo.num b.last).2
  have ord := Domains.ordered b
  rw [IR.sortVals_inc inc] at ord
  rw [ord] at inc
  refine ⟨inc, (List.pairwise_map.mp inc).imp ?_⟩
  intro a c lt eq
  subst c
  rw [(Val.cmp_eq_iff _ _).mpr rfl] at lt
  contradiction

/-- A successful comprehension has exactly one entry per key. In particular,
zipping the image cannot truncate the domain or lose repeated values. -/
theorem entryKeys {ρ : Locals} {es : List (Int × Int)}
    (hit : entries s d b e ρ = some es) :
    es.map Prod.fst = b.values ∧ (es.map Prod.fst).Nodup := by
  have exactKeys (is : List Int) (vs : List Int)
      (ok : image s d b none e ρ is = some vs) : (is.zip vs).map Prod.fst = is := by
    induction is generalizing vs with
    | nil => cases ok; rfl
    | cons i is ih =>
      rw [image, select] at ok
      cases val : number s d e (b.push ρ i) <;> cases tail : image s d b none e ρ is <;>
        simp only [val, tail] at ok <;> cases ok
      rw [List.zip_cons_cons, List.map_cons, ih _ tail]
  unfold entries at hit
  cases success : image s d b none e ρ b.values <;> rw [success] at hit <;> cases hit
  rw [exactKeys _ _ success]
  exact ⟨rfl, (keys b).2⟩

/-- Retaining keys costs no second proof of scalar evaluation. -/
private theorem pairImage (g : Val → EvalRes) (xs : List Val) :
    evalMapOfList g xs =
      (evalCompList (fun _ => .ok (.bool true)) g xs).map xs.zip := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [evalMapOfList, ih, evalCompList]
    cases g x <;> cases evalCompList (fun _ => .ok (.bool true)) g xs <;> rfl

private theorem sortedZip {xs : List Val} (inc : IR.Inc xs) (ys : List Val) :
    sortEntries (xs.zip ys) = xs.zip ys := by
  apply IR.sortEntries_incK
  induction xs generalizing ys with
  | nil => simp [IR.IncK]
  | cons x xs ih =>
    cases ys with
    | nil => simp [IR.IncK]
    | cons y ys =>
      obtain ⟨lt,tail⟩ := List.pairwise_cons.mp inc
      refine List.pairwise_cons.mpr ⟨?_, ih tail ys⟩
      intro pair mem
      exact lt _ (List.of_mem_zip mem).1

def mapExpr (b : Interval) (e : SExpr) (x : Ident) (path keySpan sp : Span) : SExpr :=
  .mk (.mapOf (.mk (.path ⟨[x], path⟩) keySpan) e [b.binder]) sp

theorem mapOf (h : Image s id key cx Δ d k b none e (Tm.boolLit true) t)
    {x : Ident} (named : x.text = b.name.text) {sp : Span}
    (site : cx.tyAt sp = .ok (.map .int .int)) (path keySpan : Span) :
    Built key cx Δ (k+5) (mapExpr b e x path keySpan sp)
      (Tm.mapOf (cx.name b.name.text) (b.term Δ) t) (entries s d b e) asMap where
  translate Q := by
    have dom := h.binder.domain
    have body := h.body
    have plain : NamedLt.Plain cx.st := h.binder.layout.target.plain
    unfold mapExpr
    rw [tr, plain.want]
    simp only [site, Interval.binder, Interval.pat, named, bne_self_eq_false]
    change Triple (do
      let (d, _, _) ← binderDom (k+4) .empty Δ cx b.pat.sp b.domain
      let set ← d.at (.set .int) "a map comprehension's domain"
      let v ← trAt (k+4) .empty (Δ.extend (cx.name b.name.text) .int) (cx.bind b.name.text) .int e
      pure (⟨.map .int .int, Tm.mapOf (cx.name b.name.text) set v⟩ : STm .empty Δ)) _ _
    mvcgen [dom]
    change (wp⟦do
      let v ← trAt (k+4) .empty (Δ.extend (cx.name b.name.text) .int) (cx.bind b.name.text) .int e
      pure (⟨.map .int .int, Tm.mapOf (cx.name b.name.text) (b.term Δ) v⟩ : STm .empty Δ)⟧ Q).down
    mvcgen [body] <;> assumption
  evaluate := by
    intro ρ η env
    obtain ⟨xs,ev,order⟩ := h.binder.enumeration η
    have inc := (keys b).1
    have canon : canonSet xs = b.values.map Val.int :=
      IR.canonSet_eq_of inc (fun _ => by rw [← order, mem_sortVals])
    have hit := h.ordered env
    simp only [Tm.boolLit, evalM] at hit
    rw [Tm.mapOf, evalM_mapOf, ev, mapOfR, canon, pairImage, hit]
    unfold entries
    cases image s d b none e ρ b.values with
    | none => rfl
    | some ns =>
      simp only [Option.map_some, sortedZip inc]
      rw [List.zip_map]
      rfl

private theorem lookupEntries (es : List (Int × Int)) (i : Int) :
    mapLookup (es.map (Prod.map Val.int Val.int)) (.int i) = (es.lookup i).map Val.int := by
  induction es with
  | nil => rfl
  | cons pair es ih =>
    rcases pair with ⟨a,v⟩
    by_cases eq : a = i
    · subst a; simp [mapLookup, List.lookup]
    · simp [mapLookup, List.lookup, eq, beq_eq_false_iff_ne.mpr (Ne.symm eq), ih]

def lookup (es : Option (List (Int × Int))) (q : Option Int) : Option Int :=
  do (← es).lookup (← q)

theorem mapLookupAt (layout : Layout s id cx key)
    (h : Image s id key cx Δ d k b none e (Tm.boolLit true) t)
    {x : Ident} (named : x.text = b.name.text) {sp : Span}
    (site : cx.tyAt sp = .ok (.map .int .int)) (path keySpan outer : Span)
    (query : Number id cx key Δ d (k+4) q u) :
    ∃ v : Tm .empty Δ .int,
      trAt (k+7) .empty Δ cx .int (.mk (.index (mapExpr b e x path keySpan sp) q) outer) = .ok v ∧
      ∀ {ρ η}, RelatedEnv key cx ρ η → evalM elabCfg .empty η v.e =
        result Val.int (lookup (entries s d b e ρ) (number s d q ρ)) := by
  have a := mapOf h named site path keySpan
  refine ⟨_, a.index .keyed layout query outer, ?_⟩
  intro ρ η env
  rw [Tm.mapIdx, evalM_mapIdx, a.evaluate env, readNumber (s := s) query env]
  cases entries s d b e ρ <;> cases number s d q ρ <;> try rfl
  rename_i es i
  simp only [result, asMap, idxR, lookupEntries]
  change ofOpt ((es.lookup i).map Val.int) = result Val.int (es.lookup i)
  cases es.lookup i <;> rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Collections
