import Pipeline.Surface.Tr.Whole.Records.BodyStmtFieldRun
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRhsSlots

/-! F0019, #440. The field declaration used by a checked initializer
survives the binding, the remaining statements and both drains. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V Field)
open BodyHistory
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit charge)
open Front (lay layDepth)

variable {st b z u : St} {c : Cx} {Γ : TyEnv} {n d : Nat} {e x : SExpr}
  {f : Ident} {s : Span} {w : Option Check.Ty} {v : V} {σ : Ty}
  {mark : Option (Nat × Nat × Nat)}

def MethodKeys (st : St) : Prop :=
  ∀ owner field key ty, (owner,field,key,ty) ∈ st.derived →
    ∃ name, (st.types[owner]?).map Check.TypeDef.name = some name ∧ key = s!"{name}::{field}"

theorem methodKeys {g model} {rs : BodyLimits.RequestRoots st}
    (w : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs) :
    MethodKeys st := by
  intro owner field key ty mem
  obtain ⟨name,hit,eq⟩ := Log.registeredFields w _ _ _ _ mem
  exact ⟨name,(Pass.registry w selected).names _ _ hit,eq⟩

structure RhsTables (c : Cx) (u : St) : Prop extends RhsSuffix c u where
  visible : c.st.opaqueTys = []
  methods : MethodKeys c.st

theorem StmtReached.rhsTables {rs : BodyLimits.RequestRoots st} {step p ann xs tail}
    (here : StmtReached rs step (if step then d+1 else d) b (.let_ p ann e s :: xs) tail n Γ c)
    (selected : BodyLimits.roots st = .ok rs)
    (start : BeforeRhs (p := p) step d b ann e w z)
    (run : (Check.exprAt d e w).run z = .ok (v,u)) : RhsTables c u := by
  obtain ⟨_,_,expr,later⟩ := here.rhsCaches selected start
  rw [run] at expr
  cases expr
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  exact ⟨later,by rw [here.finalState]; exact Pass.noOpaque history,
    by rw [here.finalState]; exact methodKeys history selected⟩

theorem RhsTables.body {raw m}
    (h : RhsTables c z)
    (run : (Check.exprAt (d+2) e w).run b = .ok (v,z))
    (body : (Check.exprBodyAt d e w).run b = .ok (raw,m)) :
    RhsTables c m := by
  obtain ⟨_,_,check,later⟩ := BodyLayout.expressionInterval run
  rw [body] at check
  cases check
  obtain ⟨i,_,_,depth,check,_,hist⟩ := Calls.valueBody run
  obtain rfl : d = i := by omega
  rw [body] at check
  cases check
  exact ⟨h.before later hist,h.visible,h.methods⟩

namespace Fields

/-- Even if more than one row matches, the checker-selected row
has the key reconstructed from the final owner's type declaration. -/
theorem methodKey {owner field key ty} (tables : RhsTables c z)
    (note : (Check.noteRes f.span (.fn key)).run u = .ok ((),z))
    (lookup : (Check.derivedField owner field).run u = .ok (some (key,ty),u)) :
    c.derivedKey (.def_ owner) field = some key := by
  have eq := tables.retained.derived.trans ((Log.Safe.noteRes _ _).run note).derived
  have hit : (c.st.derived.findSome? fun (o,n,k,t) =>
      if o == owner && n == field then some (k,t) else none) = some (key,ty) := by
    rw [eq]
    exact (Prod.mk.inj (Except.ok.inj lookup)).1
  obtain ⟨l,⟨o,n,k,t⟩,r,rows,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  simp only [Bool.and_eq_true,beq_iff_eq] at found
  split at found
  · rename_i same
    obtain ⟨rfl,rfl⟩ := same
    cases found
    have mem : (o,n,key,ty) ∈ c.st.derived := by rw [rows]; simp
    obtain ⟨name,slot,keyEq⟩ := tables.methods _ _ _ _ mem
    obtain ⟨row,decl,rfl⟩ := Option.map_eq_some_iff.mp slot
    have any : (c.st.derived.any fun (i,f,_) => i == o && f == n) = true :=
      List.any_eq_true.mpr ⟨_,mem,by simp⟩
    simp [Cx.derivedKey,any,decl,keyEq]
  · contradiction

theorem dispatch {q : ScanCx} {key : String}
    (tables : RhsTables c z)
    (frame : BodyExpr.Frame st b Γ c)
    (body : (Check.exprBodyAt (d+1) (.mk (.field x f) s) w).run b = .ok (v,z))
    (note : (Check.noteRes f.span (.fn key)).run u = .ok ((),z))
    (scanner : q.toCx = scanCx c)
    (ok : visit (999+1) q n (.value (.mk (.field x f) s)) = .ok ()) :
    c.resAtRec c.unit f.span = some (.fn key) ∧
    visit 999 q (BodyLayout.valueBudget q n s) (.value x) = .ok () ∧
    BodyLimits.Failure.inlineCall 999 q (BodyLayout.valueBudget q n s) f.span key (some x) [] =
      .ok () := by
  have effect := ((Pass.step (d+1)).exprBodyAt _ _).run (b := true) body
  have write : Calls.Written z c.key c.unit f.span (.fn key) :=
    Calls.written note (effect.record.trans frame.recording) (effect.cur.trans frame.unit)
      (fun _ => (exprBodyOwner body).trans frame.owner)
  have lookup := derivedScan (key := key) ok (by
    rw [scanner]
    exact tables.retained.resolve write)
  refine ⟨?_,lookup.2⟩
  have read := lookup.1
  rw [scanner] at read
  exact read

theorem retained {owner : Nat} {fs : List Field}
    (tables : RhsTables c z) (later : Pass.Tables b z)
    (decl : b.types[owner]!.kind = .struct fs) :
    c.st.opaqueTys.contains owner = false ∧
      ∃ name, c.st.types[owner]? = some ⟨name,.struct fs⟩ := by
  refine ⟨by simp [tables.visible],?_⟩
  by_cases lt : owner < b.types.size
  · rw [getElem!_pos b.types owner lt] at decl
    have row := (later.trans tables.during.toTables).slot (Array.getElem?_eq_getElem lt)
    generalize b.types[owner] = defn at decl row
    obtain ⟨name,k⟩ := defn
    cases decl
    exact ⟨name,row⟩
  · rw [getElem!_neg b.types owner lt] at decl
    contradiction

theorem storedTerm {owner name fs fd}
    (skip : c.wantAtRec c.unit s = none ∨ c.met = some (c.unit,s.lo,s.hi))
    (read : c.tyAtRec c.unit x.sp = some (.def_ owner))
    (visible : c.st.opaqueTys.contains owner = false)
    (decl : c.st.types[owner]? = some ⟨name,.struct fs⟩)
    (first : fs.find? (·.name == f.text) = some fd)
    (result : lay c.st layDepth fd.ty = some σ)
    {ρ : Ty} (layout : lay c.st layDepth (.def_ owner) = some ρ)
    (child : ∃ t, trAt n .empty Γ c ρ x = .ok t) :
    ∃ t, tr (n+1) .empty Γ c (.mk (.field x f) s) = .ok ⟨σ,t⟩ := by
  obtain ⟨ts,i,τ,rfl,mapped,index,hit,field⟩ := storedLayout (c := c) visible decl layout first
  cases Option.some.inj (field.symm.trans result)
  obtain ⟨t,term⟩ := child
  have check : c.checkTy x.sp = .ok (.def_ owner) := by
    simp [Cx.checkTy,read,pure,Except.pure]
  have allowed : readsHandler c (.def_ owner) = .ok () := by
    rw [readsHandler,visible]; rfl
  have fields : c.structFields (.def_ owner) = .ok fs := by
    simp [Cx.structFields,decl,pure,Except.pure]
  have bypass : c.wantAtRec c.unit s = none ∨
      ∃ dst, c.wantAtRec c.unit s = some dst ∧ (c.met != some (c.unit,s.lo,s.hi)) = false :=
    skipMeeting skip
  obtain ⟨a,slot⟩ := BodyExpr.fieldAt hit t
  refine ⟨a,?_⟩
  rcases bypass with eq | ⟨_,eq,off⟩
  · exact BodyRecords.storedField eq check allowed fields mapped index term slot
  · rw [tr,eq]
    simp only [off,Bool.false_eq_true,↓reduceIte,check,allowed,fields,mapped,index,term,slot,
      Bind.bind,Except.bind]

/-- The method induction receives the checked receiver term and the
same scanner context, including the callable's original source. -/
def Derived (a : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (x : SExpr) (f : Ident)
    (base : V) (m : St) (key : String) (σ : Ty) : Prop :=
  ∀ {q : ScanCx} {ρ}, BodyExpr.Frame a.st b Γ a →
    (Check.exprAt d x none).run b = .ok (base,m) →
    q.toCx = scanCx { a with met := none } →
    visit 999 q n (.value x) = .ok () →
    lay a.st layDepth base.ty = some ρ →
    ∃ recv, tr n .empty Γ a x = .ok ⟨ρ,recv⟩ ∧
      (a.resAtRec a.unit f.span = some (.fn key) →
       BodyLimits.Failure.inlineCall 999 q n f.span key (some x) [] = .ok () →
       ∃ t, inlineFn n .empty Γ a key (some ⟨ρ,recv⟩) (some x) [] = .ok ⟨σ,t⟩)

theorem derivedTerm {owner name fs key ρ} {recv : Tm .empty Γ ρ}
    (skip : c.wantAtRec c.unit s = none ∨ c.met = some (c.unit,s.lo,s.hi))
    (read : c.tyAtRec c.unit x.sp = some (.def_ owner))
    (visible : c.st.opaqueTys.contains owner = false)
    (decl : c.st.types[owner]? = some ⟨name,.struct fs⟩)
    (layout : lay c.st layDepth (.def_ owner) = some ρ)
    (absent : fs.find? (·.name == f.text) = none)
    (method : c.derivedKey (.def_ owner) f.text = some key)
    (child : tr n .empty Γ c x = .ok ⟨ρ,recv⟩)
    (call : ∃ t, inlineFn n .empty Γ c key (some ⟨ρ,recv⟩) (some x) [] = .ok ⟨σ,t⟩) :
    ∃ t, tr (n+1) .empty Γ c (.mk (.field x f) s) = .ok ⟨σ,t⟩ := by
  obtain ⟨_,mapped⟩ := derivedLayout (c := c) visible decl layout
  have index := missingIndex absent
  have check : c.checkTy x.sp = .ok (.def_ owner) := by
    simp [Cx.checkTy,read,pure,Except.pure]
  have allowed : readsHandler c (.def_ owner) = .ok () := by
    rw [readsHandler,visible]; rfl
  have fields : c.structFields (.def_ owner) = .ok fs := by
    simp [Cx.structFields,decl,pure,Except.pure]
  have bypass : c.wantAtRec c.unit s = none ∨
      ∃ dst, c.wantAtRec c.unit s = some dst ∧ (c.met != some (c.unit,s.lo,s.hi)) = false :=
    skipMeeting skip
  obtain ⟨t,app⟩ := call
  refine ⟨t,?_⟩
  rcases bypass with eq | ⟨_,eq,off⟩
  · rw [tr,eq]
    simp only [check,allowed,fields,mapped,index,method,child,app,Bind.bind,Except.bind]
  · rw [tr,eq]
    simp only [off,Bool.false_eq_true,↓reduceIte,check,allowed,fields,mapped,index,method,
      child,app,Bind.bind,Except.bind]

/-- Each child is indexed by the receiver check that chose the field. -/
def Inputs (a : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (x : SExpr)
    (f : Ident) (σ : Ty) : Prop :=
  ∀ {base m owner fs}, (Check.exprAt d x none).run b = .ok (base,m) →
    base.ty = .def_ owner → m.types[owner]!.kind = .struct fs →
    match fs.find? (·.name == f.text) with
    | some _ => EntryChild a Γ (n-1) d b x none
    | none => ∀ {key ty z},
        (Check.derivedField owner f.text).run m = .ok (some (key,ty),m) →
        (Check.noteRes f.span (.fn key)).run m = .ok ((),z) →
        Derived a Γ (n-1) d b x f base m key σ

open BodyHistory.Slots BodyLimits.Occurrence in
/-- Preserve a receiver recording across either the stored lookup or
the derived resolution write, then through the field's type wrappers. -/
theorem receiver {m mid raw owner fs} {y : SExpr} {post}
    (run : (Check.exprAt (d+3) (.mk (.field x f) s) w).run b = .ok (v,z))
    (body : (Check.exprBodyAt (d+1) (.mk (.field x f) s) w).run b = .ok (raw,mid))
    (kind : Selection m owner fs f raw mid)
    (child : BodyLayout.InsideValue b m x y post) :
    BodyLayout.InsideValue b z (.mk (.field x f) s) y post := by
  refine RhsSlots.insideFirst (rest := fun _ => add .resolution f.span) run body
    (fun _ => by rw [BodyLimits.Occurrence.visit.eq_def]; rfl) (fun _ => growsAdd) ?_ ?_ child
  · cases kind with
    | stored _ _ same => rw [same]; exact .refl _
    | derived _ _ note => exact ((Pass.Safe.noteRes _ _).progress (b := true) note).during
  intro _ _ _ saved
  cases kind with
  | stored _ _ same => exact same.symm ▸ saved
  | derived _ _ note => exact (Slots.Safe.noteRes _ _ (by trivial) saved note).1

theorem rhsField (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.field x f) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (tables : RhsTables c z)
    (slots : RhsSlots c b z (.mk (.field x f) s))
    (seen : Scanned 1000 (scanCx c) n (.value (.mk (.field x f) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : Inputs { c with met := mark } Γ (n-charge c s) (d-3) b x f σ) :
    ∃ t, tr (n-charge c s) .empty Γ { c with met := mark }
      (.mk (.field x f) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,room,q,scanner,budget,ok⟩ := operandScan mark fresh frame seen
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  rw [← frame.finalState] at intrinsic
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨base,m,owner,fs,child,ty,decl,kind⟩ := fieldRun body
    specialize children child ty decl
    have history := tables.body run body
    have keep := slots trivial (receiver run body kind (.here child))
    obtain ⟨_,read,_,exactType⟩ := TypeWrite.agreement child frame.recording keep
    rw [exactType rfl,ty] at read
    cases kind with
    | @derived key absent lookup note =>
      rw [absent] at children
      have method := methodKey history note lookup
      obtain ⟨visible,name,record⟩ :=
        retained history ((Pass.Safe.noteRes _ _).tables note) decl
      have scanner' : q.toCx = scanCx c := by
        have eq : ({ a with met := none } : Cx) = c := by simp [a,← fresh]
        rw [scanner,eq]
      obtain ⟨found,visit,invoke⟩ := dispatch history frame body note scanner' ok
      rw [budget] at visit invoke
      have site := (BodyLimits.Failure.valueSite (d := 998) visit).1
      rw [scanner] at site
      obtain ⟨ρ,baseLayout⟩ := BodyExpr.siteLayout (c := scanCx { a with met := none }) site read
      change lay a.st layDepth (.def_ owner) = some ρ at baseLayout
      obtain ⟨recv,term,call⟩ := children lookup note caller child scanner visit (ty.symm ▸ baseLayout)
      rw [show n-charge c s = (n-charge c s-1)+1 by omega]
      exact derivedTerm (c := a) skip read visible record baseLayout absent method term (call found invoke)
    | stored first result same =>
      rw [first] at children
      subst mid
      obtain ⟨visible,name,record⟩ := retained history (.refl _) decl
      have scan := storedScan ok (owner := owner) (name := name) (fs := fs)
        (by rw [scanner]; exact read) (by
          change q.toCx.st.types[owner]? = _
          rw [scanner]; exact record) first
      rw [budget] at scan
      have site := expectedSite scan
      rw [scanner] at site
      obtain ⟨ρ,baseLayout⟩ := BodyExpr.siteLayout (c := scanCx { a with met := none }) site read
      change lay a.st layDepth (.def_ owner) = some ρ at baseLayout
      have term := children caller child scanner scan (ty.symm ▸ baseLayout)
      rw [result] at intrinsic
      rw [show n-charge c s = (n-charge c s-1)+1 by omega]
      exact storedTerm (c := a) skip read visible record first intrinsic baseLayout term

end Fields

namespace Paths
open BodyHistory.Pass (ResFrame)
open BodyLayout.PathVisit (Form)
open BodyLimits.Failure (resolutionClash)

variable {pos : Span} {k : ExprKind}

/-- The scanner charges the inner name and checks the selected table
even when the enclosing expression has a different span. -/
theorem scan (form : Form k pos)
    (seen : Scanned 1000 (scanCx c) n (.value (.mk k s))) :
    1 < n - charge c s ∧ resolutionClash c pos = false := by
  have step {q : ScanCx} (ok : visit (999+1) q n (.value (.mk k s)) = .ok ()) :
      1 < n - charge q s ∧ resolutionClash q pos = false := by
    have room : BodyLayout.valueBudget q n s ≠ 0 := fun h =>
      (BodyLayout.PathVisit.Issue.spent h).rejects form ok
    change n - charge q s - 1 ≠ 0 at room
    exact ⟨by omega,Bool.eq_false_iff.mpr fun h =>
      (BodyLayout.PathVisit.Issue.conflict h).rejects form ok⟩
  exact step seen

/-- A clean effective read keeps the exact tag and payload, including
the local name. In ordinary mode the committed caller rules out an
instance-specific shadow of the same name span. -/
theorem read {r : Check.Res} (post : RhsSuffix c z)
    (note : (Check.noteRes pos r).run u = .ok ((),z))
    (record : z.record = true) (unit : z.cur = c.unit)
    (owner : z.within = some c.key) (clean : resolutionClash c pos = false) :
    c.resAtRec c.unit pos = some r := by
  have keep := (Pass.Safe.noteRes _ _).run (b := true) note
  have active := keep.record.symm.trans record
  have home := keep.cur.symm.trans unit
  have within := (congrArg Prod.fst (BodyLayout.PathVisit.resOwner note)).symm.trans owner
  refine BodyLayout.PathVisit.selected (c := ⟨c,Thunk.mk fun _ => none⟩) (a := u) ?_ ?_ clean
  · rw [← home]
    split
    · exact (ResFrame.specialized note active (by assumption) within).later post.during.resolutions
    · exact (ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))).later
        post.during.resolutions
  · intro off
    apply post.retained.fallback
    rw [((Log.Safe.noteRes _ _).run note).mode]
    simp [Log.owner,off]

end Paths
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
