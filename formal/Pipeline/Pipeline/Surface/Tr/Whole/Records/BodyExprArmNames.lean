import Pipeline.Surface.Tr.Whole.Records.BodyExprShort
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatScope

/-! F0019, #440. A later alternative runs above the first alternative's
exports. Compare its writes to the arm body over the caller's tail. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St)
open BodyRecords (ReflectsLocals)
open BodyStmt
open BodyStmt.MatchRhs
open BodyStmt.MatchRhs.Sibling
open BodyHistory

variable {a b z u m : St} {fs : List Check.Field} {binds : List (Nat × String)}
  {c : Cx} {d n : Nat} {arms : List _root_.Surface.Arm} {input target : Check.Ty}
  {w hint : Option Check.Ty} {pat : _root_.Surface.Pattern} {e : SExpr}

theorem Exports.absent {name} (out : Exports a u) (miss : BodyBindings.visible a name = none) :
    BodyBindings.visible u name = none := by
  cases hit : BodyBindings.visible u name with
  | none => rfl
  | some pair =>
    obtain ⟨ty,o⟩ := pair
    obtain ⟨_,present⟩ := out.names name ty o hit
    cases miss.symm.trans present

theorem FieldWrites.under (writes : FieldWrites fs binds a z) (outer : Guard.Ambient) :
    FieldWrites fs binds (Guard.under outer a) (Guard.under outer z) := by
  induction writes with
  | nil => exact .nil
  | cons hit _ ih =>
    rw [Guard.underPush] at ih
    exact .cons hit ih

/-- Reversing sibling agreement requires replacing its temporary
outer scopes. They can still contain bindings from the first pattern. -/
theorem RowAt.siblingLocals {start : St}
    (row : RowAt d arms input target b w pat e a u hint)
    (prev : ReflectsLocals b c) (writes : FieldWrites fs binds start z)
    (home : header z = header a) (agree : Agrees z u) :
    ReflectsLocals u (binds.foldl (fun scope item => scope.bind item.2) c) := by
  obtain ⟨_,run⟩ := row.pattern
  have frame := patternFrame run
  have back : Exports u (Guard.under (some a.body.scopes.tail) z) :=
    exportsOf (frame.1.trans home.symm) (fun x => (agree x).symm) frame.2
  exact (writes.under (some a.body.scopes.tail)).reflects row prev fun _ => back.absent

/-- Only a nonempty binding list can hide a missing checker name.
Follow the actual probe to a positional or named leaf, including
later siblings at any depth. -/
theorem RowAt.flatLocals {ctor : Check.Ctor} {cs}
    (row : RowAt d arms input target b w pat e a u hint)
    (prev : ReflectsLocals b c) (flat : flatPattern c input pat = true)
    (hit : patBinds ctor.name (ctor.fields.map c.patternField) n pat = some (.ok binds))
    (room : n+2 ≤ d) (valid : ArmIndices c.st input a u hint) (home : a.cur = c.unit)
    (registry : Guard.Registry c.st) (unit : c.unit < c.st.units.size)
    (clear : c.st.opaqueTys = []) (names : ConstructorNames c.st input)
    (table : c.ctorInfo input = .ok cs) (member : (ctor.name,ctor.fields) ∈ cs) :
    ReflectsLocals u (binds.foldl (fun scope item => scope.bind item.2) c) := by
  cases binds with
  | nil => exact fun name absent => prev name (row.absentBefore absent)
  | cons binding rest =>
    obtain ⟨_,_,_,_,_,_,_,_,entered⟩ := row.start
    have empty : locals a = [] := by cases entered; rfl
    obtain ⟨_,run⟩ := row.pattern
    obtain ⟨leaf,i,route,single,known,pick⟩ := flatRoute flat hit
    obtain ⟨j,s,v,last,depth,start,_,check,state,ty,post,agree⟩ :=
      route.visit empty run room valid.state valid.input valid.tables
    have cur : s.cur = a.cur := congrArg Prod.fst start
    have sites := Guard.orderedPrefixes (a := c) registry state ty check (cur.trans home) post
    have finish := (patternFrame check).1.trans start
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
    rw [Nat.add_comm 3] at check sites
    obtain ⟨kind,sp⟩ := leaf
    cases kind
    case positional =>
      rw [flatPattern] at known
      obtain ⟨_,_,writes⟩ := positionalChecked names table member known unit clear check sites pick
      exact row.siblingLocals prev writes finish agree
    case named =>
      rw [flatPattern] at known
      obtain ⟨_,_,writes⟩ := namedChecked names table member known unit clear check sites pick
      exact row.siblingLocals prev writes finish agree
    case or => exact False.elim (single _ _ rfl)
    case path =>
      rw [patBinds] at pick
      dsimp only at pick
      split at pick <;> cases pick
    all_goals rw [patBinds.eq_def] at pick; cases pick

/-- Select once, even if several source arms contain the same body.
The forward frame and reverse local check refer to this exact row. -/
theorem ArmSchedule.selectedFlat {sp result cs} {ctor : String × List Check.Field}
    (schedule : ArmSchedule d arms input sp b w result z)
    (state : Index.State (Index.extent b) b) (typed : Index.Good (Index.extent b) input)
    (dest : Index.Good (Index.extent b) w) (later : Pass.Tables z c.st)
    (home : b.cur = c.unit) (registry : Guard.Registry c.st) (unit : c.unit < c.st.units.size)
    (clear : c.st.opaqueTys = []) (names : ConstructorNames c.st input) (room : n+2 ≤ d)
    (table : c.ctorInfo input = .ok cs) (flat : flatNames c input arms = true)
    (member : ctor ∈ cs) (pick : ctorArm ctor.1 (ctor.2.map c.patternField) n arms = .ok (binds,e)) :
    ∃ p site a u hint m, _root_.Surface.Arm.mk p e site ∈ arms ∧
      patBinds ctor.1 (ctor.2.map c.patternField) n p = some (.ok binds) ∧
      RowAt d arms input result.ty b w p e a u hint ∧
      FieldWrites ctor.2 binds a m ∧ Exports m u ∧
      (ReflectsLocals b c →
        ReflectsLocals u (binds.foldl (fun scope item => scope.bind item.2) c)) := by
  obtain ⟨p,site,mem,hit⟩ := pickedArm pick
  obtain ⟨a,u,hint,row,valid⟩ := checkedRow schedule state typed dest later mem
  have known : flatPattern c input p = true := List.all_eq_true.mp flat _ mem
  obtain ⟨_,_,_,_,_,_,pre,_,entered⟩ := row.start
  have empty : locals a = [] := by cases entered; rfl
  have caller : a.cur = c.unit := by cases entered; exact pre.restore.2.1.trans home
  obtain ⟨_,run⟩ := row.pattern
  let k : Check.Ctor := ⟨ctor.1,ctor.2⟩
  obtain ⟨m,writes,out⟩ := flatWrites (k := k) known hit run room empty valid.state valid.input
    caller valid.tables registry unit clear names table member
  exact ⟨p,site,a,u,hint,m,mem,hit,row,writes,out,fun prev =>
    row.flatLocals (ctor := k) prev known hit room valid caller registry unit clear names table member⟩

theorem ArmSchedule.flatHistory {sp result t}
    (schedule : ArmSchedule d arms input sp b w result z)
    (origin : t = input ∨ (Check.narrowsToNat input .nat = true ∧ t = .nat))
    (state : Index.State (Index.extent b) b) (typed : Index.Good (Index.extent b) input)
    (dest : Index.Good (Index.extent b) w) (later : Pass.Tables z c.st)
    (home : b.cur = c.unit) (registry : Guard.Registry c.st) (unit : c.unit < c.st.units.size)
    (clear : c.st.opaqueTys = []) (names : ConstructorNames c.st input) (room : n+2 ≤ d) :
    FlatHistory c d arms input result.ty b w t n := by
  intro cs ctor binds e table flat member pick
  rcases origin with rfl | ⟨_,rfl⟩
  case inr => contradiction
  obtain ⟨p,_,a,u,hint,m,_,_,row,writes,out,_⟩ := schedule.selectedFlat
    state typed dest later home registry unit clear names room table flat member pick
  exact ⟨p,a,u,hint,m,row,writes,out⟩

open BodyBindings (visible)

/-- The first alternative's bindings are still below a later one's
private scope. Agreement excludes a new hit in the head, and the
saved caller stack excludes one below it. -/
theorem siblingAbsent {name : String} (agree : Agrees u z)
    (outer : u.body.scopes.tail = z.body.scopes) (miss : visible z name = none) :
    visible u name = none := by
  have head : (locals z).lookup name = none := by
    unfold visible at miss
    unfold locals
    cases hz : z.body.scopes with
    | nil => rfl
    | cons sc rest =>
      change sc.lookup name = none
      cases h : sc.lookup name with
      | none => rfl
      | some => rw [hz,List.findSome?_cons,h] at miss; contradiction
  have same := agree name
  rw [project,project,head] at same
  have absent : (locals u).lookup name = none := by
    cases h : (locals u).lookup name <;> simp [h] at same ⊢
  unfold visible at miss ⊢
  rw [← outer] at miss
  unfold locals at absent
  cases hu : u.body.scopes with
  | nil => rfl
  | cons sc rest =>
    rw [hu] at absent miss
    change sc.lookup name = none at absent
    rw [List.findSome?_cons,absent]
    exact miss

/-- Keep the particular later sibling's full stack for the record
guard proof. The ordinary replay exposes only its head and header. -/
theorem laterSibling {first : St} {ps}
    (steps : Sibling.Visits d input first ps b z) (mem : pat ∈ ps)
    (stack : z.body.scopes = first.body.scopes)
    (state : Index.State (Index.extent b) b) (typed : Index.Good (Index.extent b) input) :
    ∃ s ip m, s.cur = b.cur ∧ locals s = [] ∧
      (Check.patternAt d pat input none).run s = .ok (ip,m) ∧
      Index.State (Index.extent s) s ∧ Index.Good (Index.extent s) input ∧ Pass.Tables m z ∧
      ∀ name, visible z name = none → visible m name = none := by
  induction steps with
  | nil => contradiction
  | cons enter check agree leave rest ih =>
    obtain ⟨le,valid,_⟩ := Index.Safe.enter (Index.Extent.refl _) state enter
    have ty := Index.Bound.more le typed
    rcases List.mem_cons.mp mem with rfl | more
    · have tail := (Pass.Safe.leave.tables leave).trans rest.restores.2
      refine ⟨_,_,_,?_,?_,check,valid,ty,tail,?_⟩
      · cases enter; rfl
      · cases enter; rfl
      intro name miss
      apply siblingAbsent agree
      · cases leave
        exact rest.restores.1.trans stack
      unfold visible at miss ⊢
      rwa [← stack]
    obtain ⟨l₂,s₂,_⟩ := (Index.step d).patternAt _ _ none ty Index.Good.none
      (Index.Extent.refl _) valid check
    obtain ⟨l₃,s₃,_⟩ := Index.Safe.leave (Index.Extent.refl _) s₂ leave
    obtain ⟨s,ip,m,home,ok⟩ :=
      ih more stack s₃ (Index.Bound.more l₃ (Index.Bound.more l₂ ty))
    cases enter
    cases leave
    exact ⟨s,ip,m,home.trans (congrArg Prod.fst (patternFrame check).1),ok⟩

variable {leaf : _root_.Surface.Pattern} {k : Nat} {Φ : TypedTLA.FnTyEnv}
  {σ : TypedTLA.Ty} {r : PRes Φ}

/-- At the ordered leaf, the guard proof needs absence in the actual
checker stack. Each expansion follows the chosen child, never an
unrelated row with the same expression. -/
theorem orderedLookup {ip} {v : Open Φ σ}
    (route : Sibling.Route leaf k n pat) (empty : locals a = [])
    (run : (Check.patternAt d pat input none).run a = .ok (ip,u)) (room : n ≤ d)
    (state : Index.State (Index.extent a) a) (typed : Index.Good (Index.extent a) input)
    (home : a.cur = c.unit) (post : Pass.Tables u c.st) (registry : Guard.Registry c.st)
    (unit : c.unit < c.st.units.size) (clear : c.st.opaqueTys = [])
    (layout : Front.lay c.st Front.layDepth input = some σ)
    (scan : BodyLimits.pattern c false k input leaf = .ok ())
    (matched : matchPat .testing k c.deeper leaf input σ v = .ok r) :
    ∀ name, visible u name = none → r.cx.locals.lookup name = c.locals.lookup name := by
  induction route generalizing d a u ip with
  | here =>
    have sites := Guard.orderedPrefixes registry state typed run home post
    have look := sites.lookups unit clear room scan
    exact fun name miss =>
      (BodyRecords.guardLocalsAt c d run look (c := c.deeper) rfl rfl layout matched name miss).2
  | skip _ ih => exact ih empty run (by omega) state typed home post
  | @expand n child ps sp choice _ ih =>
    cases ps with
    | nil => contradiction
    | cons q qs =>
      cases d with
      | zero => omega
      | succ d =>
        obtain ⟨_,first,head,rest⟩ := Sibling.visits empty run
        obtain ⟨same,after⟩ := rest.restores
        rcases List.mem_cons.mp choice with rfl | later
        · intro name miss
          apply ih empty head (by omega) state typed home (after.trans post) name
          unfold visible at miss ⊢
          rwa [same]
        obtain ⟨le,valid,_⟩ := (Index.step d).patternAt _ _ none typed Index.Good.none
          (Index.Extent.refl _) state head
        obtain ⟨_,_,_,cur,blank,checked,ok,ty,suffix,absent⟩ :=
          laterSibling rest later same.symm valid (Index.Bound.more le typed)
        have caller : first.cur = a.cur := congrArg Prod.fst (patternFrame head).1
        exact fun name miss => ih blank checked (by omega) ok ty (cur.trans (caller.trans home))
          (suffix.trans post) name (absent name miss)

theorem RowAt.orderedLocals {t} {v : Open Φ σ}
    (row : RowAt d arms input target b w pat e a u hint) (prev : ReflectsLocals b c)
    (route : Sibling.Route leaf k n pat) (room : n ≤ d)
    (valid : ArmIndices c.st input a u hint) (home : b.cur = c.unit)
    (registry : Guard.Registry c.st) (unit : c.unit < c.st.units.size) (clear : c.st.opaqueTys = [])
    (origin : t = input ∨ (Check.narrowsToNat input .nat = true ∧ t = .nat))
    (layout : Front.lay c.st Front.layDepth input = some σ)
    (scan : BodyLimits.pattern c false k t leaf = .ok ())
    (matched : matchPat .testing k c.deeper leaf t σ v = .ok r) :
    ReflectsLocals u r.cx := by
  obtain ⟨_,_,_,_,_,_,pre,_,entered⟩ := row.start
  have empty : locals a = [] := by cases entered; rfl
  have caller : a.cur = c.unit := by cases entered; exact pre.restore.2.1.trans home
  obtain ⟨_,run⟩ := row.pattern
  rw [(narrowPattern (v := v) (c := c) (p := leaf) (n := k) origin).2] at scan
  rw [(narrowPattern (v := v) (c := c.deeper) (p := leaf) (n := k) origin).1] at matched
  have keep := orderedLookup route empty run room valid.state valid.input caller valid.tables
    registry unit clear layout scan matched
  exact fun name miss => (keep name miss).trans (prev name (row.absentBefore miss))

open TypedTLA

/-- Produce the ordered test and both scope directions at the same
row. The first alternative exports the frame to the shared body,
even if a later alternative supplied the translated pattern. -/
theorem ArmSchedule.selectedOrdered {st : St} {Γ : TyEnv} {sp result t site}
    (schedule : ArmSchedule d arms input sp b w result z)
    (state : Index.State (Index.extent b) b) (typed : Index.Good (Index.extent b) input)
    (dest : Index.Good (Index.extent b) w) (later : Pass.Tables z c.st)
    (fresh : MatchScope c) (frame : Frame st b Γ c)
    (registry : Guard.Registry c.st) (unit : c.unit < c.st.units.size) (clear : c.st.opaqueTys = [])
    (origin : t = input ∨ (Check.narrowsToNat input .nat = true ∧ t = .nat))
    (layout : Front.lay c.st Front.layDepth input = some σ)
    (mem : _root_.Surface.Arm.mk pat e site ∈ arms) (route : Sibling.Route leaf k n pat)
    (room : n ≤ d) (scan : BodyLimits.pattern c false k t leaf = .ok ()) :
    ∃ a u hint, RowAt d arms input result.ty b w pat e a u hint ∧
      ∃ r : PRes Φ, matchPat .testing k c.deeper leaf t σ (fun _ => varAt (c.temp "ms") σ) = .ok r ∧
        (∃ test, r.cond (Γ.extend (c.temp "ms") σ) = .ok test) ∧
        BodyStmt.Ready r.lets (Γ.extend (c.temp "ms") σ) ∧
        Frame st u (BodyStmt.letEnv r.lets (Γ.extend (c.temp "ms") σ)) r.cx ∧
        (ReflectsLocals b c → ReflectsLocals u r.cx) := by
  obtain ⟨a,u,hint,row,valid⟩ := checkedRow schedule state typed dest later mem
  obtain ⟨_,_,_,_,_,_,pre,_,entered⟩ := row.start
  have start := (frame.transport pre.restore).entered entered
  have empty : locals a = [] := by cases entered; rfl
  obtain ⟨_,run⟩ := row.pattern
  let v : Open Φ σ := fun _ => varAt (c.temp "ms") σ
  have seen := (narrowPattern (v := v) (c := c) (p := leaf) (n := k) origin).2.symm.trans scan
  obtain ⟨j,s,ip,m,home,blank,check,look,agree⟩ := route.checked empty run room
    valid.state valid.input start.unit valid.tables registry unit clear seen
  obtain ⟨initial,exported⟩ := Sibling.installed run home blank empty
    ((patternFrame check).1.trans (home.trans (patternFrame run).1.symm)) agree
  obtain ⟨r,hit,ok⟩ := Guard.checked c j check look (c := c.deeper) (v := v)
    rfl rfl layout (msProtected c) Guard.variableRead seen
  have matched := (narrowPattern (v := v) (c := c.deeper) (p := leaf) (n := k) origin).1.trans hit
  have read : Γ.extend (c.temp "ms") σ (c.temp "ms") = some σ := by simp [TyEnv.extend]
  obtain ⟨post,_⟩ := ok.postAt (some a.body.scopes.tail)
    (initial.frame (start.matchScope (σ := σ) fresh)) fresh.separate fresh.spare.deeper
  have out := exported.frame post
  exact ⟨a,u,hint,row,r,matched,ok.test read,ok.ready read,
    ⟨out.scope,ok.state.trans frame.finalState,out.unit,out.owner,out.recording,
      row.mode.trans start.ordinary⟩,
    fun prev => row.orderedLocals prev route room valid frame.unit registry unit clear
      origin layout scan matched⟩

/-- Lift a route from the current queue back to its original arm.
A later queue entry pays for the skipped head, while a child of an
expanded alternative pays for that expansion. -/
def RoutesFrom (arms : List _root_.Surface.Arm) (n fuel : Nat)
    (p : _root_.Surface.Pattern) (e : SExpr) : Prop :=
  ∀ {q i}, Sibling.Route q i fuel p →
    ∃ orig site, _root_.Surface.Arm.mk orig e site ∈ arms ∧ Sibling.Route q i n orig

theorem QueueScan.routed {Γ : TyEnv} {τ : Ty} {t}
    (scan : QueueScan c t n arms)
    (heads : HeadReadyAt Φ Γ c t σ τ (RoutesFrom arms n)) :
    OrderedArms Φ Γ c t σ τ n arms := by
  refine scan.orderedFrom (RoutesFrom arms n) ?_ ?_ ?_ heads
  · intro p e site mem q i route
    exact ⟨p,site,mem,route⟩
  · intro _ _ _ lift q i route
    exact lift (.skip route)
  · intro _ _ _ _ _ lift pick q i route
    exact lift (.expand pick route)

theorem routeAlternative (route : Sibling.Route leaf k n pat) : Alternative pat leaf := by
  suffices ∀ orig, Alternative orig pat → Alternative orig leaf from this _ .same
  induction route with
  | here => exact fun _ trail => trail
  | skip _ ih => exact ih
  | expand pick _ ih => exact fun orig trail => ih orig (.pick trail pick)

/-- The queue itself provides the budget and the source occurrence.
Only the body translation needs to descend to a child expression. -/
theorem QueueScan.checkedOrdered {st : St} {Γ : TyEnv} {sp result t} {τ : Ty}
    (scan : QueueScan c t n arms) (schedule : ArmSchedule d arms input sp b w result z)
    (state : Index.State (Index.extent b) b) (typed : Index.Good (Index.extent b) input)
    (dest : Index.Good (Index.extent b) w) (later : Pass.Tables z c.st)
    (fresh : MatchScope c) (frame : Frame st b Γ c)
    (registry : Guard.Registry c.st) (unit : c.unit < c.st.units.size) (clear : c.st.opaqueTys = [])
    (origin : t = input ∨ (Check.narrowsToNat input .nat = true ∧ t = .nat))
    (layout : Front.lay c.st Front.layDepth input = some σ) (room : n ≤ d)
    (child : ∀ {p e a u hint k j Δ cx},
      RowAt d arms input result.ty b w p e a u hint →
      ArmContext c t σ arms p e k cx → k < n → BodyLimits.AtTypeScan j c k e →
      Frame st u Δ cx → (ReflectsLocals b c → ReflectsLocals u cx) →
      ∃ term, trAt k Φ Δ cx τ e = .ok term) :
    OrderedArms Φ Γ c t σ τ n arms := by
  apply scan.routed
  intro leaf e k j lift _ seen scanned
  obtain ⟨p,site,mem,route⟩ := lift (Sibling.Route.here (leaf := leaf) (k := k))
  obtain ⟨a,u,hint,row,r,matched,test,ready,here,back⟩ := schedule.selectedOrdered
    (Φ := Φ) state typed dest later fresh frame registry unit clear origin layout mem route room seen
  exact ⟨r,matched,test,boundLets ready
    (child row (.ordered (routeAlternative route) matched) route.source.1 scanned here back)⟩

/-- Both dispatches now pass the child translation the selected
row and a proof that it preserves local absence. This also covers ordered retry
after the flat scan stops. -/
theorem ArmScan.checkedPlan {st : St} {Γ : TyEnv} {sp result t} {τ : Ty}
    (scan : ArmScan c t k arms) (schedule : ArmSchedule d arms input sp b w result z)
    (state : Index.State (Index.extent b) b) (typed : Index.Good (Index.extent b) input)
    (dest : Index.Good (Index.extent b) w) (later : Pass.Tables z c.st)
    (fresh : MatchScope c) (frame : Frame st b Γ c)
    (registry : Guard.Registry c.st) (unit : c.unit < c.st.units.size) (clear : c.st.opaqueTys = [])
    (names : ConstructorNames c.st input)
    (origin : t = input ∨ (Check.narrowsToNat input .nat = true ∧ t = .nat))
    (layout : Front.lay c.st Front.layDepth t = some σ) (room : k+2 ≤ d)
    (child : ∀ {p e a u hint n j Δ cx},
      RowAt d arms input result.ty b w p e a u hint →
      ArmContext c t σ arms p e n cx → n ≤ k → BodyLimits.AtTypeScan j c n e →
      Frame st u Δ cx → (ReflectsLocals b c → ReflectsLocals u cx) →
      ∃ term, trAt n Φ Δ cx τ e = .ok term)
    (term : Tm Φ Γ σ) : ArmPlan Φ Γ c t τ k arms term := by
  have original : Front.lay c.st Front.layDepth input = some σ := by
    rcases origin with rfl | ⟨narrow,rfl⟩
    · exact layout
    cases eq : input <;> rw [eq] at narrow <;> first | contradiction | exact layout
  refine scan.plan (by intro i _; rw [clear]; rfl) layout ?_ ?_ term
  · exact fun queue => queue.checkedOrdered schedule state typed dest later fresh frame
      registry unit clear origin original (by omega) (fun row cx lt => child row cx (Nat.le_of_lt_succ lt))
  intro cs table flat Δ ctor ts binds e j env member fields pick scanned
  rcases origin with rfl | ⟨_,rfl⟩
  case inr => contradiction
  obtain ⟨p,_,a,u,hint,m,_,_,row,writes,out,back⟩ := schedule.selectedFlat state typed dest
    later frame.unit registry unit clear names room table flat member pick
  obtain ⟨_,_,_,_,_,_,pre,_,entered⟩ := row.start
  have opened := (frame.transport pre.restore).entered entered
  let role := if binds.isEmpty then "ignore" else "p"
  have kind : role = "ignore" ∨ role = "p" := by unfold role; split <;> simp
  have held := opened.held fresh (env.keep fresh role kind (Front.tupTy ts))
  have read : Δ.extend (generated role) (Front.tupTy ts) (generated role) =
      some (Front.tupTy ts) := by simp [TyEnv.extend]
  obtain ⟨ready,installed,same⟩ := writes.install (Φ := Φ) fields held fresh.separate read
  have post := out.frame installed
  have body := child row (.flat table member pick) (Nat.le_refl _) scanned
    ⟨post.scope,same.trans frame.finalState,post.unit,post.owner,post.recording,
      row.mode.trans opened.ordinary⟩ back
  refine ⟨binds,e,ts,pick,fields,?_⟩
  dsimp only
  rw [show (if binds.isEmpty then generated "ignore" else generated "p") = generated role by
    unfold role; split <;> rfl]
  exact boundLets ready body

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
