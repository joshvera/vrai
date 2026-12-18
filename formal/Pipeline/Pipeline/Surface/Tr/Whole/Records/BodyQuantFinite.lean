import Pipeline.IR.Ops
import Pipeline.Surface.Tr.Whole.Records.BodyQuantListed

/-! F0019, #440. Count and quote the values of collection and range
fields when they occur inside a listed product or constructor. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open BodyLimits (ScanCx cap boundedPow)
open BodyLayout (Sizing)

namespace Listed
variable {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty} {xs : List Val}
  {a : ScanCx} {d n m : Nat} {t : Check.Ty} {c : Cx}

/-- A quoted element must still denote the same value when the
surrounding collection introduces a variable. -/
def Literal (τ : Ty) (x : Val) : Prop :=
  ∀ {Φ Γ}, ∃ term : Tm Φ Γ τ, quoteAt τ x = some term ∧
    ∀ ρ, evalM elabCfg .empty ρ term.e = .ok x

/-- The ordered, quotable result of the domain itself. -/
structure Enumerates (dom : Tm Φ Γ (.set τ)) (xs : List Val) : Prop where
  run : ∀ ρ, evalM elabCfg .empty ρ dom.e = .ok (.set xs)
  ordered : IR.Inc xs
  each : ∀ x ∈ xs, Literal τ x

def Domain (d : Nat) (a : ScanCx) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (t : Check.Ty) : Prop :=
  ∀ {n τ m}, Front.lay c.st Front.layDepth t = some τ →
    Counted d a (Sizing.ofType a n .typeDom t) m →
    ∃ dom xs, typeDom n Φ Γ c t = .ok ⟨.set τ,dom⟩ ∧ Enumerates dom xs ∧
      cap xs.length = cap m

def evalTerm (ρ : ValEnv) (term : Tm Φ Γ τ) := evalM elabCfg .empty ρ term.e

theorem quoteList (each : ∀ x ∈ xs, Literal τ x) :
    ∃ terms : List (Tm Φ Γ τ), quoteAllAt τ xs = some terms ∧
      terms.length = xs.length ∧ ∀ ρ, terms.map (evalTerm ρ) = xs.map EvalRes.ok := by
  induction xs with
  | nil => exact ⟨[],by rw [quoteAllAt],rfl,fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨t,head,run⟩ := each x (.head _) (Φ := Φ) (Γ := Γ)
    obtain ⟨ts,tail,len,more⟩ := ih fun y mem => each y (.tail _ mem)
    refine ⟨t :: ts,?_,by simp [len],?_⟩
    · rw [quoteAllAt,head,tail]; rfl
    · intro ρ
      rw [List.map_cons,more,List.map_cons,evalTerm,run]

theorem evalSet {terms : List (Tm Φ Γ τ)} {ρ : ValEnv}
    (run : terms.map (evalTerm ρ) = xs.map EvalRes.ok) :
    evalM elabCfg .empty ρ (setLit τ terms).e = .ok (.set (canonSet xs)) := by
  induction terms generalizing xs with
  | nil => cases xs <;> first | contradiction | rfl
  | cons t ts ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨head,tail⟩ := List.cons.inj run
      unfold evalTerm at head
      rw [setLit,Tm.setInsert,evalM,head,ih tail]
      have eq : canonSet (x :: canonSet xs) = canonSet (x :: xs) :=
        IR.canonSet_eq_of (IR.inc_canonSet _) fun z => by simp only [List.mem_cons,mem_canonSet]
      exact congrArg (fun vs => EvalRes.ok (.set vs)) eq

theorem Literal.set (ordered : IR.Inc xs) (each : ∀ x ∈ xs, Literal τ x) :
    Literal (.set τ) (.set xs) := by
  intro Φ Γ
  obtain ⟨ts,quoted,_,runs⟩ := quoteList (Φ := Φ) (Γ := Γ) each
  refine ⟨setLit τ ts,?_,fun ρ => ?_⟩
  · rw [quoteAt,quoted]; rfl
  · rw [evalSet (runs ρ),IR.canonSet_inc ordered]

theorem Enumerates.closed {dom : Tm Φ Γ (.set τ)} (h : Enumerates dom xs) (what : String) :
    ∃ ts : List (Tm Φ Γ τ), closedElems what τ dom.e = .ok ts ∧ ts.length = xs.length ∧
      ∀ ρ, ts.map (evalTerm ρ) = xs.map EvalRes.ok := by
  obtain ⟨ts,quoted,len,run⟩ := quoteList (Φ := Φ) (Γ := Γ) h.each
  exact ⟨ts,by simp only [closedElems,h.run,quoted]; rfl,len,run⟩

/-- A listed column before set canonicalization. Constructor order
need not be value order. Distinct outputs ensure that turning the
column into a domain preserves its size. -/
structure Column (ts : List (Tm Φ Γ τ)) (xs : List Val) : Prop where
  run : ∀ ρ, ts.map (evalTerm ρ) = xs.map EvalRes.ok
  unique : xs.Nodup
  each : ∀ x ∈ xs, Literal τ x

variable {ts : List (Tm Φ Γ τ)}

theorem Column.domain (h : Column ts xs) :
    Enumerates (setLit τ ts) (canonSet xs) ∧ (canonSet xs).length = xs.length := by
  refine ⟨⟨fun ρ => evalSet (h.run ρ),IR.inc_canonSet _,fun v mem =>
    h.each v (mem_canonSet.mp mem)⟩,?_⟩
  exact ((List.perm_ext_iff_of_nodup (IR.inc_canonSet _).ne h.unique).mpr
    (fun _ => mem_canonSet)).length_eq

theorem Enumerates.column {dom : Tm Φ Γ (.set τ)} (h : Enumerates dom xs) (what : String) :
    ∃ ts : List (Tm Φ Γ τ), closedElems what τ dom.e = .ok ts ∧ Column ts xs := by
  obtain ⟨ts,hit,_,run⟩ := h.closed what
  exact ⟨ts,hit,run,h.ordered.ne,h.each⟩

theorem Column.option (h : Column ts xs) :
    Column (Tm.inl τ (Tm.boolLit false) :: ts.map (Tm.inr .bool))
      (.inl (.bool false) :: xs.map Val.inr) := by
  refine ⟨?_,?_,?_⟩
  · intro ρ
    let wrap : EvalRes → EvalRes
      | .ok v => .ok (.inr v)
      | .err => .err
    have evalRight : (ts.map (Tm.inr .bool)).map (evalTerm ρ) = (ts.map (evalTerm ρ)).map wrap := by
      rw [List.map_map,List.map_map]
      apply List.map_congr_left
      intro term _
      simp only [Function.comp_apply,evalTerm,Tm.inr,evalM]
      cases evalM elabCfg .empty ρ term.e <;> rfl
    rw [List.map_cons,evalRight,h.run,List.map_cons,List.map_map,List.map_map]
    rfl
  · rw [List.nodup_cons,List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact ⟨by simp,h.unique.imp fun ne eq => ne (Val.inr.inj eq)⟩
  · intro value mem Φ Γ
    rcases List.mem_cons.mp mem with rfl | hit
    · exact ⟨Tm.inl τ (Tm.boolLit false),by rw [quoteAt,quoteAt]; rfl,fun _ => rfl⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
    have lit : Literal τ v := h.each _ hv
    obtain ⟨term,read,run⟩ := lit (Φ := Φ) (Γ := Γ)
    exact ⟨Tm.inr .bool term,by rw [quoteAt,read]; rfl,fun ρ => by rw [Tm.inr,evalM,run]⟩

/-- These three types have matching domain and value dispatch costs.
In the value branch the result of tyDom passes through closedElems. -/
inductive Direct : Check.Ty → Prop where
  | range {lo hi} : Direct (.range lo hi)
  | set {u} : Direct (.set u)
  | map {u v} : Direct (.map u v)

/-- The actual output of tyVals, before any enclosing set reorders it.
Retain the successful scan and its cap even for an empty column. -/
def Values (d : Nat) (a : ScanCx) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (t : Check.Ty) : Prop :=
  ∀ {n τ m}, Front.lay c.st Front.layDepth t = some τ →
    Counted d a (Sizing.ofType a n .tyVals t) m →
    ∃ ts xs, tyVals n Φ Γ c t τ = .ok ts ∧ Column ts xs ∧ cap xs.length = cap m

theorem Column.length (h : Column ts xs) : ts.length = xs.length := by
  simpa only [List.length_map] using congrArg List.length (h.run (fun _ => none))

theorem Values.listed (values : Values d a Φ Γ c t) : ListedValues d a Φ Γ c t := by
  intro n τ m lay scan
  obtain ⟨ts,xs,run,col,count⟩ := values lay scan
  exact ⟨ts,run,by rw [col.length,count]⟩

/-- Cases where tyVals quotes the domain at the same fuel. Atom
dispatch also reads the type declaration in both states. -/
inductive ClosedRoute (a : ScanCx) (c : Cx) : Check.Ty → Prop where
  | direct {u} : Direct u → ClosedRoute a c u
  | bool : ClosedRoute a c .bool
  | atoms {id name labels} (same : c.st = a.st)
      (decl : c.st.types[id]? = some ⟨name,.atoms labels⟩) : ClosedRoute a c (.def_ id)

theorem Domain.values (dom : Domain d a Φ Γ c t) (route : ClosedRoute a c t) :
    Values d a Φ Γ c t := by
  intro n τ m lay scan
  cases n with
  | zero => have := scan.size; contradiction
  | succ k =>
    have dispatch : Sizing.ofType a (k+1) .typeDom t = Sizing.ofType a (k+1) .tyVals t := by
      cases route with
      | direct direct => cases direct <;> rfl
      | bool => rfl
      | atoms same decl => simp only [Sizing.ofType,← same,decl]; rfl
    rw [← dispatch] at scan
    obtain ⟨term,xs,run,values,count⟩ := dom lay scan
    obtain ⟨ts,read,col⟩ := values.column "a binder over a type"
    refine ⟨ts,xs,?_,col,count⟩
    rw [typeDom.eq_def] at run
    rw [tyVals.eq_def]
    cases route with
    | direct direct => cases direct <;>
        simp only [Bool.false_eq_true,↓reduceIte] at run <;> simp only [run] <;> exact read
    | bool =>
      simp only [Bool.false_eq_true,↓reduceIte] at run
      simp only [run]; exact read
    | atoms _ decl =>
      simp only [decl,Bool.false_eq_true,↓reduceIte] at run
      simp only [decl,run]; exact read

/-- The two option branches preserve the exact column consumed by
a parent product or by a binder over these values. -/
theorem Values.option (child : Values d a Φ Γ c t) : Values d a Φ Γ c (.option t) := by
  intro n τ m lay scan
  obtain ⟨k,σ,j,rfl,rfl,layout,paid,small,rfl⟩ := optionScan lay scan
  obtain ⟨terms,xs,run,col,count⟩ := child layout paid
  have field : c.lay t = .ok σ := by rw [Cx.lay,layout]; rfl
  have fits : ¬ terms.length > maxTyVals := by
    rw [col.length]
    unfold cap at count small
    omega
  refine ⟨_,_,optionTerms field run fits,col.option,?_⟩
  rw [List.length_cons,List.length_map]
  unfold cap at count ⊢
  omega

theorem Domain.listed (dom : Domain d a Φ Γ c t) (direct : Direct t) :
    ListedValues d a Φ Γ c t :=
  Values.listed (dom.values (.direct direct))

theorem Domain.bool : Domain d a Φ Γ c .bool := by
  intro n τ m lay scan
  change some Ty.bool = some τ at lay
  cases lay
  have size := scan.size
  match n with
  | 0 | 1 => contradiction
  | k+2 =>
    change Except.ok 2 = _ at size
    cases size
    refine ⟨setLit .bool [Tm.boolLit false,Tm.boolLit true],[.bool false,.bool true],
      ?_,⟨fun _ => rfl,?_,?_⟩,rfl⟩
    · rw [typeDom.eq_def]
      change tyDom (k+1) _ _ _ _ = _
      rw [tyDom.eq_def]; rfl
    · simp [IR.Inc]; rfl
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl | rfl) Φ Γ <;> exact ⟨Tm.boolLit _,by rw [quoteAt],fun _ => rfl⟩

open Pipeline.Surface (subsets)

private theorem memberSubsets {α : Type} {ys zs : List α} :
    ys ∈ subsets zs ↔ ys.Sublist zs := by
  induction zs generalizing ys with
  | nil => simp [subsets]
  | cons z zs ih =>
    rw [subsets,List.mem_append,List.mem_map]
    constructor
    · rintro (h | ⟨ts,h,rfl⟩)
      · exact (ih.mp h).cons z
      · exact (ih.mp h).cons_cons z
    · intro h
      cases h with
      | cons _ h => exact .inl (ih.mpr h)
      | cons_cons _ h => exact .inr ⟨_,ih.mpr h,rfl⟩

private theorem subsetsUnique {α : Type} {zs : List α} (h : zs.Nodup) :
    (subsets zs).Nodup := by
  induction zs with
  | nil => simp [subsets]
  | cons z zs ih =>
    obtain ⟨fresh,more⟩ := List.nodup_cons.mp h
    have tail := ih more
    refine List.nodup_append.mpr ⟨tail,?_,?_⟩
    · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact tail.imp fun ne eq => ne (List.cons.inj eq).2
    · intro row member same prepended eq
      obtain ⟨ys,_,rfl⟩ := List.mem_map.mp prepended
      subst row
      exact fresh ((memberSubsets.mp member).subset List.mem_cons_self)

theorem canonicalSubsets (xs : List Val) :
    canonSet ((subsets xs).map Val.set) = powersetVals xs := by
  apply IR.canonSet_eq_of
  · exact IR.inc_canonSet _
  intro v
  simp only [mem_powersetVals,List.mem_map,memberSubsets]
  constructor
  · rintro ⟨ys,rfl,h⟩
    exact ⟨ys,h,rfl⟩
  · rintro ⟨ys,h,rfl⟩
    exact ⟨ys,rfl,h⟩

theorem powerCount (ordered : IR.Inc xs) : (powersetVals xs).length = 2 ^ xs.length := by
  have unique : ((subsets xs).map Val.set).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (subsetsUnique ordered.ne).imp fun ne eq => ne (Val.set.inj eq)
  have perm := (List.perm_ext_iff_of_nodup (IR.inc_canonSet _).ne unique).mpr
    (fun _ => mem_canonSet)
  rw [← canonicalSubsets xs,perm.length_eq,List.length_map]
  clear perm unique ordered
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [subsets,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ,Nat.mul_two]

theorem Enumerates.quoteSubset {dom : Tm Φ Γ (.set τ)} (h : Enumerates dom xs) :
    ∀ s ∈ powersetVals xs, Literal (.set τ) s := by
  intro s mem
  obtain ⟨ys,rfl,sub⟩ := mem_powersetVals.mp mem
  exact Literal.set (h.ordered.sublist sub) fun x hit => h.each x (sub.subset hit)

private theorem sublistsMap {α β : Type} (f : α → β) (ts : List α) :
    (subsets ts).map (List.map f) = subsets (ts.map f) := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    rw [subsets,List.map_append,ih,List.map_cons,subsets,← ih]
    simp only [List.map_map,Function.comp_def,List.map_cons]

private theorem alignRows {α β γ δ : Type} {f : α → γ} {g : β → γ}
    {lhs : α → δ} {rhs : β → δ} {ts : List α} {vs : List β}
    (same : ts.map f = vs.map g) (rows : ∀ t ∈ ts, ∀ v ∈ vs, f t = g v → lhs t = rhs v) :
    ts.map lhs = vs.map rhs := by
  induction ts generalizing vs with
  | nil => cases vs <;> first | contradiction | rfl
  | cons t ts ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨head,tail⟩ := List.cons.inj same
      rw [List.map_cons,List.map_cons,rows t (.head _) v (.head _) head,
        ih tail (fun u h w k => rows u (.tail _ h) w (.tail _ k))]

theorem Literal.pair {σ : Ty} {x y : Val} (left : Literal τ x) (right : Literal σ y) :
    Literal (.pair τ σ) (.pair x y) := by
  intro Φ Γ
  obtain ⟨u,lu,eu⟩ := left (Φ := Φ) (Γ := Γ)
  obtain ⟨v,lv,ev⟩ := right (Φ := Φ) (Γ := Γ)
  exact ⟨Tm.pair u v,by rw [quoteAt,lu,lv]; rfl,fun ρ => by rw [Tm.pair,evalM,eu,ev]⟩

/-- The first field is the outer loop of the product. Empty
columns and columns in constructor order need no special case. -/
theorem Column.pair {σ : Ty} {us : List (Tm Φ Γ σ)} {ys : List Val}
    (left : Column ts xs) (right : Column us ys) :
    Column (ts.flatMap fun t => us.map (Tm.pair t))
      (xs.flatMap fun x => ys.map (Val.pair x)) := by
  refine ⟨?_,?_,?_⟩
  · intro ρ
    simp only [List.flatMap_def,List.map_flatten,List.map_map]
    apply congrArg List.flatten
    apply alignRows (left.run ρ)
    intro u _ x _ hx
    simp only [Function.comp_apply,List.map_map]
    apply alignRows (right.run ρ)
    intro v _ y _ hy
    unfold evalTerm at hx hy
    simp only [Function.comp_apply,evalTerm,Tm.pair,evalM,hx,hy]
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    constructor
    · intro x _
      rw [List.pairwise_map]
      exact right.unique.imp fun ne eq => ne (Val.pair.inj eq).2
    · apply left.unique.imp
      intro x y ne v hv w hw eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
      exact ne (Val.pair.inj eq).1
  · intro v mem
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact Literal.pair (left.each x hx) (right.each y hy)

/-- Keep the successful child columns in the order in which
the product builder receives them. A zero-length column still
has its own layout and does not discard the later checks. -/
inductive ProductColumns : List Ty → List (List (STm Φ Γ)) → Prop where
  | nil : ProductColumns [] []
  | cons {σ : Ty} {types : List Ty} {terms : List (Tm Φ Γ σ)} {ys cols}
      (head : Column terms ys) (tail : ProductColumns types cols) :
      ProductColumns (σ :: types) ((terms.map fun v => ⟨σ,v⟩) :: cols)

/-- The empty product has one unit value. A singleton keeps its
layout, and all longer tuples are right-associated pairs. -/
theorem ProductColumns.pack {types : List Ty} {cols : List (List (STm Φ Γ))}
    (fields : ProductColumns types cols) :
    ∃ terms ys, (product cols).mapM (recordRow types (Front.tupTy types)) = .ok terms ∧
      Column terms ys := by
  induction fields with
  | nil =>
    refine ⟨[Tm.boolLit true],[.bool true],rfl,fun _ => rfl,by simp,?_⟩
    intro v mem
    cases List.mem_singleton.mp mem
    change Literal .bool (.bool true)
    intro Φ Γ
    exact ⟨Tm.boolLit true,by rw [quoteAt],fun _ => rfl⟩
  | @cons σ types terms ys cols head tail ih =>
    cases types with
    | nil =>
      cases tail
      exact ⟨_,_,singleRows terms,head⟩
    | cons u us =>
      obtain ⟨vs,zs,run,col⟩ := ih
      exact ⟨_,_,prependRows terms run,head.pair col⟩

/-- Follow the same field scans as the translator. The accumulator
is the prefix product, so no separate bound on a suffix is assumed. -/
theorem ProductColumns.ofScan {i : Nat} {cs : List Check.Ty} {types : List Ty}
    {cols : List (List (STm Φ Γ))} (layout : cs.mapM c.lay = .ok types)
    (each : ∀ u ∈ cs, Values d a Φ Γ c u)
    (scan : Counted d a (Sizing.fold (Sizing.ofType a n .tyVals)
      (fun x y => cap (x*y)) cs i) m)
    (run : (cs.zip types).mapM (column n Φ Γ c) = .ok cols) :
    ProductColumns types cols := by
  induction cs generalizing i types cols with
  | nil => cases layout; cases run; exact .nil
  | cons u cs ih =>
    rw [List.mapM_cons] at layout
    cases field : c.lay u with
    | error => rw [field] at layout; contradiction
    | ok σ =>
      rw [field] at layout
      cases tail : cs.mapM c.lay with
      | error => rw [tail] at layout; contradiction
      | ok rest =>
        rw [tail] at layout
        cases layout
        have lay : Front.lay c.st Front.layDepth u = some σ := by
          unfold Cx.lay at field
          split at field <;> first | contradiction | cases field; assumption
        rw [Sizing.fold] at scan
        obtain ⟨k,paid,more⟩ := scan.next
        obtain ⟨terms,ys,hit,col,_⟩ := each u (.head _) lay paid
        have first : column n Φ Γ c (u,σ) = .ok (terms.map fun v => ⟨σ,v⟩) := by
          simp only [column,hit]; rfl
        rw [List.zip_cons_cons,List.mapM_cons,first] at run
        cases last : (cs.zip rest).mapM (column n Φ Γ c) with
        | error => rw [last] at run; contradiction
        | ok fields =>
          rw [last] at run
          cases run
          exact .cons col (ih tail (fun t mem => each t (.tail _ mem)) more last)

/-- Lift the successful product guard and all child visits to the
actual column returned by tyVals. -/
theorem Values.tuple {cs : List Check.Ty} (each : ∀ u ∈ cs, Values d a Φ Γ c u) :
    Values d a Φ Γ c (.tuple cs) := by
  intro n τ m lay scan
  obtain ⟨types,rfl,layout,_⟩ := BodyStmt.Guard.tupleLayout (a := c) lay
  cases n with
  | zero => have := scan.size; contradiction
  | succ k =>
    rw [Sizing.ofType] at scan
    obtain ⟨cols,run,cells,small,count⟩ := rows (n := k) layout
      (fun u mem => Values.listed (each u mem)) scan
    obtain ⟨_,fields,_⟩ := scan.next
    have packed := ProductColumns.ofScan layout each fields run
    obtain ⟨terms,ys,hit,col⟩ := packed.pack
    obtain ⟨_,out,len⟩ := records cells
    rw [hit] at out
    cases out
    exact ⟨terms,ys,tupleTerms layout run small hit,col,by rw [← col.length,len,count]⟩

/-- A nominal record produces the same ordered column as the
tuple of its declared fields, including the empty record. -/
theorem Values.record {id : Nat} {name : String} {fs : List Check.Field}
    (same : c.st = a.st) (clear : c.st.opaqueTys = [])
    (decl : c.st.types[id]? = some ⟨name,.struct fs⟩)
    (each : ∀ u ∈ fs.map (·.ty), Values d a Φ Γ c u) :
    Values d a Φ Γ c (.def_ id) := by
  intro n τ m layout scan
  obtain ⟨lay,cost,terms⟩ := recordAsTuple (Φ := Φ) (Γ := Γ) (τ := τ) (n := n)
    same clear decl
  rw [lay] at layout
  rw [cost] at scan
  rw [terms]
  exact Values.tuple each layout scan

/-- Both literal and symbolic powersets have the same ordered result,
including when one branch materializes the empty set. -/
theorem Enumerates.literalPower {dom : Tm Φ Γ (.set τ)} {terms : List (Tm Φ Γ τ)}
    (h : Enumerates dom xs)
    (runs : ∀ ρ, terms.map (evalTerm ρ) = xs.map EvalRes.ok) :
    Enumerates (setLit (.set τ) ((subsets terms).map (setLit τ))) (powersetVals xs) := by
  refine ⟨fun ρ => ?_,IR.inc_canonSet _,h.quoteSubset⟩
  rw [← canonicalSubsets xs]
  apply evalSet
  rw [List.map_map,List.map_map]
  have same : (subsets terms).map (List.map (evalTerm ρ)) =
      (subsets xs).map (List.map EvalRes.ok) := by
    rw [sublistsMap,sublistsMap,runs]
  apply alignRows same
  intro ts _ vs mem run
  change evalM _ _ _ (setLit τ ts).e = .ok (.set vs)
  rw [evalSet run,IR.canonSet_inc (h.ordered.sublist (memberSubsets.mp mem))]

theorem Enumerates.symbolicPower {dom : Tm Φ Γ (.set τ)} (h : Enumerates dom xs) :
    Enumerates (Tm.powerset dom) (powersetVals xs) := by
  refine ⟨fun ρ => ?_,IR.inc_canonSet _,h.quoteSubset⟩
  rw [Tm.powerset,evalM,h.run]
  simp only [IR.canonSet_inc h.ordered]

/-- The allowance for a set field pays for both dispatches before
entering the element type. Both translator branches denote all of
its subsets, with the same saturated cardinality. -/
theorem Domain.set (child : Domain d a Φ Γ c t) : Domain d a Φ Γ c (.set t) := by
  intro n τ m lay scan
  obtain ⟨σ,rfl,layout⟩ := setLayout lay
  match n with
  | 0 | 1 => have := scan.size; contradiction
  | k+2 =>
    change Counted d a ((Sizing.ofType a k .typeDom t).next
      (fun i => Sizing.count (boundedPow 2 i))) m at scan
    obtain ⟨i,element,done⟩ := scan.next
    have size := done.size
    change Except.ok (boundedPow 2 i) = _ at size
    cases size
    obtain ⟨dom,xs,run,values,len⟩ := child layout element
    have count : cap (powersetVals xs).length = cap (boundedPow 2 i) := by
      rw [powerCount values.ordered]
      exact capPower rfl len
    obtain ⟨ts,hit,_,runs⟩ := values.closed "a binder over sets"
    rw [typeDom.eq_def]
    change ∃ u ys, tyDom (k+1) Φ Γ c (.set t) = .ok ⟨.set (.set σ),u⟩ ∧
      Enumerates u ys ∧ cap ys.length = _
    rw [tyDom.eq_def]
    simp only [run,Bind.bind,Except.bind,setElem,STm.at,Tm.at?,↓reduceDIte,Tm.cast,
      pure,Except.pure,hit]
    split
    · exact ⟨_,_,rfl,values.symbolicPower,count⟩
    · exact ⟨_,_,rfl,values.literalPower runs,count⟩

/-- Each partial map occurs in exactly one summand, the one at its
domain. Use the evaluator's total rows for that domain. -/
def partialMaps (ks vs : List Val) :=
  canonSet (((subsets ks).flatMap fun ds => mapRows ds vs).map Val.map)

theorem mem_partialMaps {ks vs : List Val} {v : Val} :
    v ∈ partialMaps ks vs ↔ ∃ es, v = Val.map es ∧
      (es.map Prod.fst).Sublist ks ∧ ∀ p ∈ es, p.2 ∈ vs := by
  simp only [partialMaps,mem_canonSet,List.mem_map,List.mem_flatMap,memberSubsets,mem_mapRows]
  constructor
  · rintro ⟨es,⟨_,sub,rfl,vals⟩,rfl⟩
    exact ⟨es,rfl,sub,vals⟩
  · rintro ⟨es,rfl,sub,vals⟩
    exact ⟨es,⟨_,sub,rfl,vals⟩,rfl⟩

private theorem rowsUnique {vs : List Val} (unique : vs.Nodup) (ks : List Val) :
    (mapRows ks vs).Nodup := by
  induction ks with
  | nil => simp [mapRows]
  | cons k ks ih =>
    rw [mapRows,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    constructor
    · intro v _
      rw [List.pairwise_map]
      exact ih.imp fun ne eq => ne (List.cons.inj eq).2
    · apply unique.imp
      intro v w ne row h row' h' eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h'
      exact ne (congrArg Prod.snd (List.cons.inj eq).1)

private theorem selectedRowsUnique {ks vs : List Val} (keys : ks.Nodup) (vals : vs.Nodup) :
    ((subsets ks).flatMap fun ds => mapRows ds vs).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
  refine ⟨fun ds _ => rowsUnique vals ds, (subsetsUnique keys).imp ?_⟩
  intro ds ds' ne row h row' h' eq
  subst row'
  exact ne ((mem_mapRows.mp h).1.symm.trans (mem_mapRows.mp h').1)

private theorem rowsConsCount (k : Val) (ks vs : List Val) :
    (mapRows (k :: ks) vs).length = vs.length * (mapRows ks vs).length := by
  rw [mapRows]
  generalize mapRows ks vs = rows
  induction vs with
  | nil => simp
  | cons v vs ih => rw [List.flatMap_cons,List.length_append,List.length_map,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem selectedRowsCount (ks vs : List Val) :
    ((subsets ks).flatMap fun ds => mapRows ds vs).length = (vs.length + 1) ^ ks.length := by
  induction ks with
  | nil => simp [subsets,mapRows]
  | cons k ks ih =>
    have head (ss : List (List Val)) :
        (ss.flatMap fun ds => mapRows (k :: ds) vs).length =
          vs.length * (ss.flatMap fun ds => mapRows ds vs).length := by
      induction ss with
      | nil => simp
      | cons ds ss step =>
        rw [List.flatMap_cons,List.length_append,rowsConsCount,step,List.flatMap_cons,
          List.length_append,Nat.mul_add]
    rw [subsets,List.flatMap_append,List.length_append,List.flatMap_map,head,ih,List.length_cons,
      Nat.pow_succ,Nat.mul_add,Nat.mul_one,Nat.add_comm,Nat.mul_comm]

theorem partialMapsCount {ks vs : List Val} (keys : IR.Inc ks) (vals : IR.Inc vs) :
    (partialMaps ks vs).length = (vs.length + 1) ^ ks.length := by
  have unique : (((subsets ks).flatMap fun ds => mapRows ds vs).map Val.map).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (selectedRowsUnique keys.ne vals.ne).imp fun ne eq => ne (Val.map.inj eq)
  unfold partialMaps
  have perm := (List.perm_ext_iff_of_nodup (IR.inc_canonSet _).ne unique).mpr
    (fun _ => mem_canonSet)
  rw [perm.length_eq,List.length_map,selectedRowsCount]

/-- Quotation builds from the tail. Strict key order ensures that
each update adds a new smallest key and keeps the suffix intact. -/
private theorem quoteEntries {kt vt : Ty} {es : List (Val × Val)}
    (ordered : IR.IncK es)
    (each : ∀ p ∈ es, Literal kt p.1 ∧ Literal vt p.2) :
    ∃ term : Tm Φ Γ (.map kt vt), quotePairsAt kt vt es = some term ∧
      ∀ ρ, evalM elabCfg .empty ρ term.e = .ok (.map es) := by
  induction es with
  | nil => exact ⟨Tm.mapEmpty kt vt,by rw [quotePairsAt],fun _ => rfl⟩
  | cons p es ih =>
    obtain ⟨k,v⟩ := p
    obtain ⟨fresh,tail⟩ := List.pairwise_cons.mp ordered
    obtain ⟨m,quoted,run⟩ := ih tail (fun q h => each q (.tail _ h))
    obtain ⟨key,val⟩ := each (k,v) (.head _)
    obtain ⟨x,kx,read⟩ := key (Φ := Φ) (Γ := Γ)
    obtain ⟨y,vy,get⟩ := val (Φ := Φ) (Γ := Γ)
    refine ⟨Tm.mapUpdate m x y,?_,fun ρ => ?_⟩
    · rw [quotePairsAt,quoted,kx,vy]; rfl
    · have keep : es.filter (fun q => decide (q.1 ≠ k)) = es := by
        apply List.filter_eq_self.mpr
        intro q mem
        apply decide_eq_true
        intro eq
        have lt : Val.lt k q.1 := fresh q mem
        exact Val.lt_irrefl k (eq ▸ lt)
      rw [Tm.mapUpdate,evalM,run,read,get]
      simp only [updateMapEntries,keep,IR.sortEntries_incK ordered]

theorem quotePartialMap {kt vt : Ty} {ks vs : List Val}
    (keys : IR.Inc ks) (key : ∀ k ∈ ks, Literal kt k) (val : ∀ v ∈ vs, Literal vt v) :
    ∀ m ∈ partialMaps ks vs, Literal (.map kt vt) m := by
  intro m mem Φ Γ
  obtain ⟨es,rfl,sub,values⟩ := mem_partialMaps.mp mem
  have ordered : IR.IncK es := List.pairwise_map.mp (keys.sublist sub)
  have each : ∀ p ∈ es, Literal kt p.1 ∧ Literal vt p.2 :=
    fun p h => ⟨key _ (sub.subset (List.mem_map.mpr ⟨p,h,rfl⟩)),val _ (values p h)⟩
  obtain ⟨term,hit,run⟩ := quoteEntries (Φ := Φ) (Γ := Γ) ordered each
  exact ⟨term,by rw [quoteAt]; exact hit,run⟩

private def mapGroup (vs : List Val) : Val → Val
  | .set ds => .set (mapsVals ds vs)
  | _ => .set []

private theorem mapGroups {ks vs : List Val} {f : Val → EvalRes}
    (run : ∀ ds, ds.Sublist ks → f (.set ds) = .ok (.set (mapsVals ds vs)))
    {domains : List Val} (all : ∀ d ∈ domains, d ∈ powersetVals ks) :
    evalCompList (fun _ => .ok (.bool true)) f domains = some (domains.map (mapGroup vs)) := by
  induction domains with
  | nil => rfl
  | cons d domains ih =>
    obtain ⟨ds,rfl,sub⟩ := mem_powersetVals.mp (all d (.head _))
    rw [evalCompList,run ds sub,ih (fun d h => all d (.tail _ h))]
    rfl

private theorem unionGroups (ks vs : List Val) :
    ∃ rows, flattenSets (canonSet ((powersetVals ks).map (mapGroup vs))) = some rows ∧
      canonSet rows = partialMaps ks vs := by
  have groups {x : Val} :
      x ∈ canonSet ((powersetVals ks).map (mapGroup vs)) ↔
        ∃ ds, ds.Sublist ks ∧ x = .set (mapsVals ds vs) := by
    rw [mem_canonSet,List.mem_map]
    constructor
    · rintro ⟨d,h,rfl⟩
      obtain ⟨ds,rfl,sub⟩ := mem_powersetVals.mp h
      exact ⟨ds,sub,rfl⟩
    · rintro ⟨ds,sub,rfl⟩
      exact ⟨_,mem_powersetVals.mpr ⟨ds,rfl,sub⟩,rfl⟩
  obtain ⟨rows,h⟩ := flattenSets_isSome (fun x hx => by
    obtain ⟨_,_,rfl⟩ := groups.mp hx
    exact ⟨_,rfl⟩)
  refine ⟨rows,h,IR.canonSet_eq_of (IR.inc_canonSet _) ?_⟩
  intro v
  rw [mem_flattenSets h,mem_partialMaps]
  symm
  constructor
  · rintro ⟨xs,hit,mem⟩
    obtain ⟨ds,sub,eq⟩ := groups.mp hit
    cases eq
    obtain ⟨es,rfl,rfl,vals⟩ := mem_mapsVals.mp mem
    exact ⟨es,rfl,sub,vals⟩
  · rintro ⟨es,rfl,sub,vals⟩
    exact ⟨_,groups.mpr ⟨_,sub,rfl⟩,mem_mapsVals.mpr ⟨_,rfl,rfl,vals⟩⟩

/-- Evaluate the same key-set comprehension as the map translator.
Only the value domain under the generated variable contributes rows. -/
theorem Enumerates.maps {kt vt : Ty} {ks vs : List Val} {x : Var}
    {keys : Tm Φ Γ (.set kt)} {values : Tm Φ (Γ.extend x (.set kt)) (.set vt)}
    {read : Tm Φ (Γ.extend x (.set kt)) (.set kt)}
    (h : Enumerates keys ks) (g : Enumerates values vs) (variableKey : read.e = .var x) :
    Enumerates (Tm.bigUnion (Tm.comp x (Tm.powerset keys) (Tm.boolLit true)
      (Tm.setMaps read values))) (partialMaps ks vs) := by
  refine ⟨?_,IR.inc_canonSet _,quotePartialMap h.ordered h.each g.each⟩
  intro ρ
  let body := fun v => evalM elabCfg .empty (ρ.extend x v) (Tm.setMaps read values).e
  have run (ds : List Val) (sub : ds.Sublist ks) :
      body (.set ds) = .ok (.set (mapsVals ds vs)) := by
    unfold body
    rw [Tm.setMaps,evalM,variableKey,evalM,g.run]
    simp only [ValEnv.extend,↓reduceIte,IR.canonSet_inc (h.ordered.sublist sub),
      IR.canonSet_inc g.ordered]
  have rows := mapGroups run (domains := powersetVals ks) (fun _ hit => hit)
  obtain ⟨zs,union,eq⟩ := unionGroups ks vs
  rw [Tm.bigUnion,evalM,Tm.comp,evalM,h.symbolicPower.run]
  change evalCompList (fun v => evalM elabCfg .empty (ρ.extend x v)
      (Tm.boolLit (Φ := Φ) (Γ := Γ.extend x (.set kt)) true).e)
    (fun v => evalM elabCfg .empty (ρ.extend x v) (Tm.setMaps read values).e)
      (powersetVals ks) = _ at rows
  simp only [rows,union,eq]

private theorem keyVariable (x : Var) (σ : Ty) :
    ∃ t : Tm Φ (Γ.extend x (.set σ)) (.set σ),
      varAt x (.set σ) = .ok t ∧ t.e = .var x := by
  unfold varAt Tm.var
  have get : Γ.extend x (.set σ) x = some (.set σ) := by simp [TyEnv.extend]
  split <;> rename_i eq <;> rw [get] at eq <;> cases eq
  simp [Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast,pure,Except.pure]

/-- The first value translation determines the layout. Reuse the
same scan for the actual value domain in the generated key scope. -/
theorem Domain.map {u : Check.Ty} (keys : Domain d a Φ Γ c t)
    (values : Domain d a Φ Γ c u)
    (body : ∀ {σ}, Front.lay c.st Front.layDepth t = some σ →
      Domain d a Φ (Γ.extend (c.temp "keys") (.set σ)) c.deeper u) :
    Domain d a Φ Γ c (.map t u) := by
  intro n τ m lay scan
  obtain ⟨kt,vt,rfl,key,val⟩ := mapLayout lay
  match n with
  | 0 | 1 => have := scan.size; contradiction
  | k+2 =>
    change Counted d a ((Sizing.ofType a k .typeDom t).next fun i =>
      (Sizing.ofType a k .typeDom u).next fun j => Sizing.count (boundedPow (j+1) i)) m at scan
    obtain ⟨i,left,rest⟩ := scan.next
    obtain ⟨j,right,done⟩ := rest.next
    have size := done.size
    change Except.ok (boundedPow (j+1) i) = _ at size
    cases size
    obtain ⟨dk,ks,first,ksRun,klen⟩ := keys key left
    obtain ⟨_,_,second,_,_⟩ := values val right
    obtain ⟨dv,vs,inner,vsRun,vlen⟩ := body key val right
    obtain ⟨var,read,term⟩ := keyVariable (Φ := Φ) (Γ := Γ) (c.temp "keys") kt
    have count : cap (partialMaps ks vs).length = cap (boundedPow (j+1) i) := by
      rw [partialMapsCount ksRun.ordered vsRun.ordered]
      apply capPower _ klen
      unfold cap at vlen ⊢
      omega
    rw [typeDom.eq_def]
    change ∃ dom xs, tyDom (k+1) Φ Γ c (.map t u) = .ok ⟨.set (.map kt vt),dom⟩ ∧
      Enumerates dom xs ∧ cap xs.length = _
    rw [tyDom.eq_def]
    simp only [first,second,Bind.bind,Except.bind,setElem,STm.at,Tm.at?,↓reduceDIte,Tm.cast,
      pure,Except.pure,read,inner]
    exact ⟨_,_,rfl,ksRun.maps vsRun term,count⟩

/-- The range translator reads integer results in checked mode.
Record the bound explicitly so every element can be quoted. -/
structure Integer (term : Tm Φ Γ .int) (v : Int) : Prop where
  fits : inI64b v = true
  run : ∀ ρ, evalM elabCfg .empty ρ term.e = .ok (.int v)

variable {l h : Int} {lo hi : Tm Φ Γ .int}

theorem Integer.lit (fits : inI64b l = true) : Integer (Tm.intLit (Φ := Φ) (Γ := Γ) l) l :=
  ⟨fits,fun _ => IntMode.chk_of _ (inI64b_iff.mp fits)⟩

theorem intervalSize (l h : Int) : (makeRangeSet l h).length = (h-l+1).toNat := by
  rw [IR.makeRangeSet_eq]
  split
  · simp only [List.length_nil]; omega
  · simp [IR.ints]

theorem Integer.range (left : Integer lo l) (right : Integer hi h) :
    Enumerates (Tm.rangeSet lo hi) (makeRangeSet l h) := by
  refine ⟨fun ρ => ?_,(IR.canon_rangeSet l h).2,?_⟩
  · rw [Tm.rangeSet,evalM,left.run,right.run]
  · intro x mem
    rw [IR.makeRangeSet_eq] at mem
    split at mem
    · contradiction
    obtain ⟨i,idx,rfl⟩ := List.mem_map.mp mem
    have fits : inI64b (l+i) = true := by
      have a := left.fits
      have b := right.fits
      rw [List.mem_range] at idx
      simp only [inI64b,Bool.and_eq_true,decide_eq_true_eq] at a b ⊢
      omega
    intro Φ Γ
    exact ⟨Tm.intLit _,by rw [quoteAt],(Integer.lit fits).run⟩

private theorem Integer.subOne (right : Integer hi h) (fits : inI64b (h-1) = true) :
    Integer (Tm.sub hi (Tm.intLit 1)) (h-1) := by
  refine ⟨fits,fun ρ => ?_⟩
  rw [Tm.sub,evalM,right.run,(Integer.lit (l := 1) (by decide)).run]
  exact IntMode.chk_of _ (inI64b_iff.mp fits)

/-- An exclusive end at MIN produces the empty interval. In
particular this does not evaluate an overflowing subtraction. -/
theorem Integer.exclusive (left : Integer lo l) (right : Integer hi h) :
    Enumerates (Tm.rangeSet (exclBounds lo hi).1 (exclBounds lo hi).2)
      (makeRangeSet l (h-1)) := by
  simp only [exclBounds,right.run,right.fits, left.run,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte]
  by_cases fits : inI64b (h-1) = true
  · simp only [fits,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    split
    · exact left.range (Integer.lit fits)
    · exact left.range (right.subOne fits)
  · have empty : h-1 < l := by
      have a := left.fits
      have b := right.fits
      simp only [inI64b,Bool.and_eq_true,decide_eq_true_eq] at a b fits
      omega
    have eq : makeRangeSet l (h-1) = makeRangeSet 1 0 := by
      simp [IR.makeRangeSet_eq,empty]
    simp only [Bool.eq_false_iff.mpr fits,Bool.not_false,↓reduceIte,eq]
    exact (Integer.lit (l := 1) (by decide)).range (Integer.lit (by decide))

/-- Compare a translated bound with the observed scanner value
at this occurrence. Only the upper endpoint uses the adjustment. -/
def Endpoint (d : Nat) (a : ScanCx) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (key : String) (upper : Bool) : Prop :=
  ∀ {k v}, EndpointVisit d (k-2) a key → BodyLimits.boundValue a key = some v →
    ∃ term dec i, trBound k Φ Γ c key = .ok (term,dec) ∧ Integer term i ∧
      (if upper && dec then i-1 else i) = v

theorem Domain.range {low high : String}
    (lower : Endpoint d a Φ Γ c low false) (upper : Endpoint d a Φ Γ c high true) :
    Domain d a Φ Γ c (.range low high) := by
  intro n τ m lay scan
  change some Ty.int = some τ at lay
  cases lay
  match n with
  | 0 | 1 => have := scan.size; contradiction
  | k+2 =>
    change Counted d a (Sizing.interval a k low high) m at scan
    unfold Sizing.interval at scan
    obtain ⟨_,left,rest⟩ := scan.next
    obtain ⟨_,right,done⟩ := rest.next
    cases l : BodyLimits.boundValue a low <;> cases h : BodyLimits.boundValue a high <;>
      rw [l,h] at done <;> try (have := done.size; contradiction)
    rename_i i j
    have size := done.size
    change Except.ok (cap (j-i+1).toNat) = _ at size
    cases size
    obtain ⟨x,_,u,first,lower,eq⟩ := lower (k := k) (left.visits (.head _)) l
    change u = i at eq
    subst u
    obtain ⟨y,dec,v,second,upper,eq⟩ := upper (k := k) (right.visits (.head _)) h
    have count : cap (makeRangeSet i j).length = cap (cap (j-i+1).toNat) := by
      rw [intervalSize]
      simp [cap]
    rw [typeDom.eq_def]
    change ∃ dom xs, tyDom (k+1) Φ Γ c (.range low high) = .ok ⟨.set .int,dom⟩ ∧
      Enumerates dom xs ∧ cap xs.length = _
    rw [tyDom.eq_def]
    cases dec <;> simp only [Bool.true_and,Bool.false_eq_true,↓reduceIte] at eq <;> subst j
    · simp only [first,second,Bind.bind,Except.bind,pure,Except.pure,Bool.false_eq_true,↓reduceIte]
      exact ⟨_,_,rfl,lower.range upper,count⟩
    · simp only [first,second,Bind.bind,Except.bind,pure,Except.pure,↓reduceIte]
      exact ⟨_,_,rfl,lower.exclusive upper,count⟩

/-- A successful integer observation rules out overflow and a
non-quotable stored type. Use the saved key and unit for both
the scanner and the translation. -/
theorem Endpoint.literal {key : String} {u : Nat} {s : Span} {i : Int} {upper dec : Bool}
    (state : c.st = a.st) (hit : c.st.boundExprs.get? key = some (.mk (.int i) s,u,dec))
    (side : dec = true → upper = true)
    (plain : PlainEndpoint (endpointCx c key u) (.mk (.int i) s)) :
    Endpoint d a Φ Γ c key upper := by
  intro k v visit value
  have enough : 3 ≤ k := by have := visit.room; omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le enough
  let site := { a.toCx with unit := u, key := a.st.boundOwner key }
  have want : site.wantAtRec u s = none := by
    have h := plain.2.1
    change (endpointCx c key u).wantAtRec u s = none at h
    simpa only [Cx.wantAtRec,endpointCx,site,state] using h
  have saved := hit
  rw [state] at saved
  rw [BodyLimits.boundValue,saved] at value
  change (do
    let .int j ← (BodyLimits.observe 1000 site [] none (.mk (.int i) s)).toOption | none
    some (if dec then j-1 else j)) = some v at value
  rw [BodyLimits.observe_mk,BodyLimits.Observation.step] at value
  by_cases fits : inI64b i = true
  · have off : site.wantAtRec site.unit s = none := want
    simp only [BodyLimits.checked,fits,↓reduceIte,Bind.bind,Except.bind,
      BodyLimits.Observation.finish,off,pure,Except.pure] at value
    have eq : (if dec then i-1 else i) = v := by
      split at value <;> first | contradiction | exact Option.some.inj value
    refine ⟨Tm.intLit i,dec,i,?_,Integer.lit fits,?_⟩
    · rw [Nat.add_comm,trBound,hit]
      have term := BodyExpr.intAt (BodyExpr.intValue (Φ := Φ) (Γ := Γ) (k := r)
        (cx := endpointCx c key u) (sp := s) i plain.2.1 plain.2.2)
      change (do return (← trAt (r+2) Φ Γ (endpointCx c key u) .int (.mk (.int i) s),dec)) = _
      rw [term]; rfl
    · cases dec with
      | false => simpa using eq
      | true => rw [side rfl]; exact eq
  · simp only [BodyLimits.checked,fits,Bind.bind,Except.bind] at value
    contradiction

/-- Nested sets or maps may evaluate atom labels under a new
variable. Their indices use the atom base from the final table. -/
theorem Domain.atoms {id : Nat} {name labels}
    (same : c.st = a.st) (clear : c.st.opaqueTys = [])
    (decl : c.st.types[id]? = some ⟨name,.atoms labels⟩) :
    Domain d a Φ Γ c (.def_ id) := by
  intro n τ m lay scan
  cases atomLayout clear decl lay
  have size := scan.size
  match n with
  | 0 => contradiction
  | 1 => simp only [Sizing.ofType] at size; contradiction
  | k+2 =>
    simp only [Sizing.ofType,← same,decl,Bool.false_eq_true,↓reduceIte,Sizing.count,Except.ok.injEq] at size
    subst m
    let base := (c.st.atomBases.lookup labels).getD 0
    let ids := (List.range labels.length).map (base + ·)
    have asc : ids.Pairwise (· < ·) :=
      List.pairwise_map.mpr (List.pairwise_lt_range.imp fun lt => Nat.add_lt_add_left lt base)
    have order := orderedAtoms asc
    refine ⟨setLit .atom (ids.map Tm.atomLit),ids.map Val.atom,?_,⟨?_,order,?_⟩,by simp [ids]⟩
    · rw [typeDom.eq_def]
      simp only [decl]
      rw [tyDom.eq_def]
      simp only [decl,ids,List.map_map,Function.comp_def,base]
      rfl
    · intro ρ
      have runs : (ids.map (Tm.atomLit (Φ := Φ) (Γ := Γ))).map (evalTerm ρ) =
          (ids.map Val.atom).map EvalRes.ok := by
        simp only [List.map_map]; rfl
      rw [evalSet runs,IR.canonSet_inc order]
    · intro v mem Φ Γ
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact ⟨Tm.atomLit i,by rw [quoteAt],fun _ => rfl⟩

/-- The endpoint annotation is read at the saved owner and unit.
A generated binder can change locals, the receiver and the temporary
depth without changing those two reads. -/
inductive LiteralBound (st : Check.St) (key : String) (upper : Bool) : Prop where
  | saved {src : Cx} {i : Int} {s : Span} {u : Nat} {dec : Bool}
      (state : src.st = st)
      (hit : src.st.boundExprs.get? key = some (.mk (.int i) s,u,dec))
      (side : dec = true → upper = true)
      (plain : PlainEndpoint (endpointCx src key u) (.mk (.int i) s))

variable {st : Check.St} {key : String} {upper : Bool}

theorem LiteralBound.read (saved : LiteralBound st key upper) (state : c.st = st) :
    ∃ i s u dec, c.st.boundExprs.get? key = some (.mk (.int i) s,u,dec) ∧
      (dec = true → upper = true) ∧ PlainEndpoint (endpointCx c key u) (.mk (.int i) s) := by
  obtain ⟨same,hit,side,plain⟩ := saved
  refine ⟨_,_,_,_,by rw [state,← same]; exact hit,side,?_⟩
  simpa only [PlainEndpoint,endpointCx,Cx.wantAtRec,bvAt,Cx.tyAtRec,state,same] using plain

theorem LiteralBound.endpoint (saved : LiteralBound st key upper)
    (state : c.st = st) (same : c.st = a.st) : Endpoint d a Φ Γ c key upper := by
  obtain ⟨_,_,_,_,hit,side,plain⟩ := saved.read state
  exact Endpoint.literal same hit side plain

theorem LiteralBound.input {base : Cx} (saved : LiteralBound st key upper)
    (state : c.st = st) : EndpointInput d n Φ Γ base c key := by
  obtain ⟨_,_,_,_,hit,_,plain⟩ := saved.read state
  intro e u adjust found _ other
  cases Option.some.inj (found.symm.trans hit)
  exact False.elim (other plain)

/-- These domains spend one step before calling tyVals. A nominal
domain also needs the same declaration at both dispatch sites. -/
inductive ColumnRoute (a : ScanCx) (c : Cx) : Check.Ty → Prop where
  | tuple {cs} : ColumnRoute a c (.tuple cs)
  | option {u} : ColumnRoute a c (.option u)
  | record {id name fs} (same : c.st = a.st)
      (decl : c.st.types[id]? = some ⟨name,.struct fs⟩) : ColumnRoute a c (.def_ id)
  | variant {id name ks} (same : c.st = a.st)
      (decl : c.st.types[id]? = some ⟨name,.variant ks⟩) : ColumnRoute a c (.def_ id)

/-- Canonicalizing the successful terms does not lose any child
values, even when constructor and value order differ. -/
theorem Values.domain (route : ColumnRoute a c t)
    (values : Values d a Φ Γ c t) : Domain d a Φ Γ c t := by
  intro n τ m lay scan
  cases n with
  | zero => have := scan.size; contradiction
  | succ k =>
    have layout : c.lay t = .ok τ := by rw [Cx.lay,lay]; rfl
    have dispatch : Sizing.ofType a (k+1) .typeDom t = Sizing.ofType a k .tyVals t := by
      cases route with
      | tuple | option => rfl
      | record same decl | variant same decl =>
        simp only [Sizing.ofType,← same,decl,↓reduceIte]
    rw [dispatch] at scan
    obtain ⟨ts,xs,run,col,count⟩ := values lay scan
    obtain ⟨dom,len⟩ := col.domain
    refine ⟨_,_,?_,dom,by rw [len,count]⟩
    rw [typeDom.eq_def]
    cases route with
    | tuple | option => simp only [↓reduceIte,layout,Bind.bind,Except.bind,run]; rfl
    | record _ decl | variant _ decl =>
      simp only [decl,↓reduceIte,layout,Bind.bind,Except.bind,run]; rfl

theorem Values.structuralDomain (shape : (∃ cs, t = .tuple cs) ∨ (∃ u, t = .option u))
    (values : Values d a Φ Γ c t) : Domain d a Φ Γ c t := by
  rcases shape with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact Values.domain .tuple values
  · exact Values.domain .option values

theorem Values.optionDomain (values : Values d a Φ Γ c (.option t)) :
    Domain d a Φ Γ c (.option t) :=
  Values.structuralDomain (.inr ⟨_,rfl⟩) values

/-- Checked types with a closed, quotable enumeration. Each map
or set can itself be a key or value of the next map. -/
inductive Quotable (st : Check.St) : Check.Ty → Prop where
  | bool : Quotable st .bool
  | atoms {id : Nat} {name labels} (decl : st.types[id]? = some ⟨name,.atoms labels⟩) :
      Quotable st (.def_ id)
  | range {low high : String} (left : LiteralBound st low false)
      (right : LiteralBound st high true) : Quotable st (.range low high)
  | tuple {cs : List Check.Ty} : (∀ u ∈ cs, Quotable st u) → Quotable st (.tuple cs)
  | option {u} : Quotable st u → Quotable st (.option u)
  | set {u} : Quotable st u → Quotable st (.set u)
  | map {u v} : Quotable st u → Quotable st v → Quotable st (.map u v)

/-- A collection needs its children's domains, while an option
reads a column directly. Derive both from the same type induction. -/
theorem Quotable.enumeration (shape : Quotable st t) (state : c.st = st)
    (same : c.st = a.st) (clear : c.st.opaqueTys = []) :
    Domain d a Φ Γ c t ∧ Values d a Φ Γ c t := by
  have direct : ∀ {u c Γ}, Domain d a Φ Γ c u → ClosedRoute a c u →
      Domain d a Φ Γ c u ∧ Values d a Φ Γ c u :=
    fun dom route => ⟨dom,Domain.values dom route⟩
  induction shape generalizing Γ c with
  | bool => exact direct Domain.bool .bool
  | atoms decl =>
    exact direct (Domain.atoms same clear (state.symm ▸ decl)) (.atoms same (state.symm ▸ decl))
  | range left right =>
    exact direct (Domain.range (left.endpoint state same) (right.endpoint state same)) (.direct .range)
  | set _ ih => exact direct (Domain.set (ih state same clear).1) (.direct .set)
  | map _ _ keys values =>
    exact direct (Domain.map (keys state same clear).1 (values state same clear).1
      (fun _ => (values (c := c.deeper) state same clear).1)) (.direct .map)
  | @tuple cs _ fields =>
    have vals : Values d a Φ Γ c (.tuple cs) :=
      Values.tuple (fun u mem => (fields u mem state same clear).2)
    exact ⟨Values.structuralDomain (.inl ⟨_,rfl⟩) vals,vals⟩
  | @option u _ ih =>
    have vals : Values d a Φ Γ c (.option u) := Values.option (ih state same clear).2
    exact ⟨Values.optionDomain vals,vals⟩

theorem Quotable.domain (shape : Quotable st t) (state : c.st = st)
    (same : c.st = a.st) (clear : c.st.opaqueTys = []) :
    Domain d a Φ Γ c t :=
  (shape.enumeration state same clear).1

theorem Quotable.values (shape : Quotable c.st t)
    (same : c.st = a.st) (clear : c.st.opaqueTys = []) :
    ListedValues d a Φ Γ c t :=
  Values.listed (shape.enumeration rfl same clear).2

theorem Quotable.inputs {base : Cx} (shape : Quotable base.st t)
    (state : c.st = base.st) (clear : base.st.opaqueTys = [])
    (layout : Front.lay c.st Front.layDepth t = some τ) :
    TypedInputs d n Φ Γ base c t τ := by
  induction shape generalizing n Γ c τ with
  | bool => rw [TypedInputs]; trivial
  | atoms decl => exact atomInputs (state.symm ▸ clear) (state.symm ▸ decl) layout
  | tuple fields _ =>
    refine listedInputs (.inl ⟨_,rfl⟩) layout ?_
    intro a owner
    rw [← state] at fields clear
    exact Quotable.values (.tuple fields) (state.trans (congrArg Cx.st owner.symm)) clear
  | option inner _ =>
    refine listedInputs (.inr ⟨_,rfl⟩) layout ?_
    intro a owner
    rw [← state] at inner clear
    exact Quotable.values (.option inner) (state.trans (congrArg Cx.st owner.symm)) clear
  | range left right =>
    rw [TypedInputs]
    exact ⟨left.input state,right.input state⟩
  | set _ ih =>
    obtain ⟨σ,rfl,child⟩ := setLayout layout
    rw [TypedInputs]
    rintro _ eq
    cases eq
    exact ih state child
  | map _ _ keys values =>
    obtain ⟨κ,ν,rfl,left,right⟩ := mapLayout layout
    rw [TypedInputs]
    rintro _ _ eq
    cases eq
    exact ⟨keys state left,values state right,values state right⟩

end Listed

variable {Φ : FnTyEnv} {Γ : TyEnv} {c base : Cx} {a : ScanCx} {d n : Nat}
  {t : Check.Ty} {τ : Ty}

/-- Listed products and sums may contain closed collections and
literal ranges. Every nominal edge uses its checked declaration. -/
inductive ListedField (st : Check.St) : Check.Ty → Prop where
  | quotable {u : Check.Ty} : Listed.Quotable st u → ListedField st u
  | bool : ListedField st .bool
  | atoms {id : Nat} {name labels} (decl : st.types[id]? = some ⟨name,.atoms labels⟩) :
      ListedField st (.def_ id)
  | tuple {cs : List Check.Ty} : (∀ t ∈ cs, ListedField st t) → ListedField st (.tuple cs)
  | option {t : Check.Ty} : ListedField st t → ListedField st (.option t)
  | record {id : Nat} {name fs} (decl : st.types[id]? = some ⟨name,.struct fs⟩)
      (each : ∀ t ∈ fs.map (·.ty), ListedField st t) : ListedField st (.def_ id)
  | variant {id : Nat} {name ks} (decl : st.types[id]? = some ⟨name,.variant ks⟩)
      (each : ∀ k ∈ ks, ∀ t ∈ k.fields.map (·.ty), ListedField st t) : ListedField st (.def_ id)

theorem ListedField.values (shape : ListedField c.st t)
    (same : c.st = a.st) (clear : c.st.opaqueTys = []) :
    ListedValues d a Φ Γ c t := by
  induction shape with
  | quotable closed => exact closed.values same clear
  | bool => exact ListedValues.bool
  | atoms decl => exact ListedValues.atoms same clear decl
  | tuple _ ih => exact ListedValues.tuple ih
  | option _ ih => exact ListedValues.option ih
  | record decl _ ih => exact ListedValues.record same clear decl ih
  | variant decl _ ih => exact ListedValues.variant same clear decl ih

theorem ListedField.inputs (shape : ListedField base.st t)
    (state : c.st = base.st) (clear : base.st.opaqueTys = [])
    (lay : Front.lay c.st Front.layDepth t = some τ) :
    TypedInputs d n Φ Γ base c t τ := by
  rw [← state] at shape clear
  have values : ∀ a : ScanCx, c.st = a.st → ListedValues d a Φ Γ c t :=
    fun _ same => shape.values same clear
  have structural : ∀ a : ScanCx, a.toCx = base → ListedValues d a Φ Γ c t :=
    fun a owner => values a (state.trans (congrArg Cx.st owner.symm))
  cases shape with
  | quotable closed =>
    rw [state] at closed clear
    exact closed.inputs state clear lay
  | bool => rw [TypedInputs]; trivial
  | atoms decl => exact atomInputs clear decl lay
  | tuple => exact listedInputs (.inl ⟨_,rfl⟩) lay structural
  | option => exact listedInputs (.inr ⟨_,rfl⟩) lay structural
  | record decl => exact nominalInputs state (.inl ⟨_,_,decl⟩) lay values
  | variant decl => exact nominalInputs state (.inr ⟨_,_,decl⟩) lay values

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
