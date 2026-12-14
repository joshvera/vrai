import Pipeline.Surface.Tr.Preservation.Descent

/-! # Experimental #249, alternatives in an inherited lexical scope

Siblings share the incoming scope and retain one another's recordings.
The source size charge j grows faster than consumed expression depth
when a block returns a choice. Thus d + j can exceed 15.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail
open Mixed (write)
open IntLet (inScope)

structure ScopedArm (sc : Scope) (m d k : Nat) (e : SExpr) (w : Writes) : Prop where
  fit : Fits e.sp w
  run : ∀ {s h id st}, Recording.Slots s h id st w.types → Nested.Available (sc.map Prod.fst) [] st →
    (Check.stepBranchAt (m+30) e (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names)
  form : ∀ {id cx Δ}, Visible sc cx Δ → cx.fn = "step" →
    Mixed.Reads id cx w.types → NumericSites cx → Mixed.Names cx w.names →
    Preservation.Body id "n" cx Δ d k [] e

def visitAt (m : Nat) (id : Nat) (es : List SExpr) : Check.M Unit := do
  for e in es do Check.stepBranchAt (m+30) e (.def_ id)

structure ScopedList (sc : Scope) (m d k lo hi : Nat) (es : List SExpr) (w : Writes) : Prop where
  fit : Fits ⟨lo,hi⟩ w
  run : ∀ {s h id st}, Recording.Slots s h id st w.types → Nested.Available (sc.map Prod.fst) [] st →
    (visitAt m id es).run st = .ok ((),write id (headerKey h) st w.types w.names)
  form : ∀ {id cx Δ}, Visible sc cx Δ → cx.fn = "step" →
    Mixed.Reads id cx w.types → NumericSites cx → Mixed.Names cx w.names →
    ∀ e ∈ es, Preservation.Body id "n" cx Δ d k [] e

variable {sc : Scope} {env : Env} {m d k lo hi j : Nat} {p : Span} {es : List SExpr} {w : Writes} {s : Schema}

theorem ScopedList.nil : ScopedList sc m d k lo hi [] ⟨[],[]⟩ := by
  refine ⟨⟨⟨by simp,by simp [Mixed.Distinct]⟩,by simp [Mixed.LocalRange]⟩,?_,?_⟩
  · intro s h id st a live
    simp only [visitAt,List.forIn_nil,Check.M]
    rfl
  · intro id cx Δ vis fn hits dispatch names e mem
    contradiction

theorem ScopedList.cons {e u} (first : ScopedArm sc m d k e u)
    (placed : Syntax.Inside ⟨lo,hi⟩ e.sp) (room : e.sp.hi < hi)
    (rest : ScopedList sc m d k e.sp.hi hi es w) :
    ScopedList sc m d k lo hi (e::es) (u.thenWrite w) := by
  constructor
  · exact first.fit.concat rest.fit placed
      ⟨Nat.le_trans placed.1 (Nat.le_of_lt placed.2.1),room,Nat.le_refl _⟩ (Nat.le_refl _)
  · intro s h id st a live
    obtain ⟨before,next,seen⟩ := Recording.Slots.advance (ps := w.types) u a live
    have head := first.run before live
    have tail := rest.run next seen
    simp only [Writes.thenWrite]
    rw [Mixed.write_append]
    unfold visitAt at tail ⊢
    simp only [List.forIn_cons,StateT.run_bind,head,Recording.ok_bind]
    exact tail
  · intro id cx Δ visible fn hits dispatch names a mem
    simp only [Writes.thenWrite] at hits names
    obtain ⟨later,earlier⟩ := List.forall_mem_append.mp hits
    obtain ⟨right,left⟩ := List.forall_mem_append.mp names
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first.form visible fn earlier dispatch left
    · exact rest.form visible fn later dispatch right a mem

open _root_.Surface.Check in
theorem ScopedList.runChoice (p : Span) {h id st} (all : ScopedList sc m d k lo hi es w)
    (a : Recording.Slots s h id st w.types) (live : Nested.Available (sc.map Prod.fst) [] st) :
    (stepAt (m+31) (anyAt p es) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) := by
  have run := all.run a.pushScope live.enter
  rw [Recording.write_scope] at run
  have empty : (bindersAt (m+30) [] false).run (inScope [] st) =
      .ok (([],[]),inScope [] st) := by
    rw [bindersAt]
    simp only [List.forIn_nil,StateT.run_pure,pure_bind]
    rfl
  rw [stepAt]
  simp only [anyAt,Expr.k]
  rw [arm_scope]
  unfold visitAt at run
  unfold inScope at run empty
  simp only [StateT.run_bind] at run
  simp only [StateT.run_bind,empty,Recording.ok_bind]
  rw [run]
  rfl

theorem ScopedList.choice (all : ScopedList sc m d (k+1) (p.lo+1) p.hi es w)
    (room : p.lo+1 < p.hi) :
    ScopedArm sc (m+2) (d+1) (k+3) (anyAt p es) w := by
  refine ⟨Sequential.widen all.fit ⟨Nat.le_succ _,room,Nat.le_refl _⟩,?_,?_⟩
  · intro s h id st slots live
    rw [Check.stepBranchAt]
    exact all.runChoice p slots live
  · intro id cx Δ vis fn hits disp names
    exact .any p es (all.form vis fn hits disp names)

theorem localResult_fit (pos : Nat) : Fits ⟨pos,pos+10⟩ (localResult pos) := by
  constructor <;> constructor <;>
    simp [localResult,returned,xNames,Syntax.Inside,Mixed.Distinct,Span.mk.injEq]

def InputIn (s : Schema) (env : Env) (j d : Nat) (e : SExpr) :=
  ∃ t, expr s true d env true (some .state) e = some t ∧ t.size.depth + j ≤ 11

theorem InputIn.children (input : InputIn s env j (d+1) (anyAt p es)) :
    1 ≤ es.length ∧ es.length ≤ 8 ∧ ∀ e ∈ es, InputIn s env (j+1) d e := by
  obtain ⟨_,run,size⟩ := input
  unfold anyAt at run
  rw [expr] at run
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,guarded,sizes,branches,rfl⟩ := run
  unfold guard at guarded
  split at guarded <;> try contradiction
  rename_i ok
  simp at ok
  refine ⟨List.length_pos_iff.mpr ok.1,ok.2,?_⟩
  intro e mem
  obtain ⟨_,hit,small⟩ := sized_member branches e mem
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
  obtain ⟨t,check,_,_,rfl⟩ := hit
  refine ⟨t,check,?_⟩
  change (node sizes).depth + j ≤ 11 at size
  omega

theorem InputIn.block {b} (input : InputIn s env j (d+1) (blockAt p b)) :
    ∃ t, Fragment.block s true (expr s true d) env true (some .state)
      (.mk b.1 b.2 p) = some t ∧ t.size.depth + j ≤ 10 := by
  obtain ⟨_,hit,size⟩ := input
  unfold blockAt at hit
  rw [expr] at hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
  obtain ⟨v,ok,rfl⟩ := hit
  have smaller := child_depth (x := v.size) (.head [])
  refine ⟨v,ok,?_⟩
  change (node [v.size]).depth + j ≤ 11 at size
  omega

/-- The span bounds the cost of bindings and guards. The depth pays for
entering blocks and choices. Each child is checked at the actual residual
fuel, so its siblings can independently spend that same amount. -/
def Children (s : Schema) (lo hi : Nat) (es : List SExpr) (w : Writes) :=
  ∀ {env sc j m d k}, Aligned env sc → 143 ≤ lo → hi ≤ 230 →
    (∀ e ∈ es, InputIn s env j d e) → 15 ≤ d+j → d ≤ 15 → 2*d+72 ≤ m →
    2*(230-lo)+4*d+60 ≤ k → ScopedList sc m d k lo hi es w

def ChildrenIn (ns : List String) (s : Schema) (lo hi : Nat) (es : List SExpr) (w : Writes) :=
  ∀ {env sc j m d k}, Aligned env sc → Earlier ns env → 143 ≤ lo → hi ≤ 230 →
    (∀ e ∈ es, InputIn s env j d e) → 15 ≤ d+j → d ≤ 15 → 2*d+72 ≤ m →
    2*(230-lo)+4*d+60 ≤ k → ScopedList sc m d k lo hi es w

theorem ScopedList.finish {b} (p : Span) (all : ScopedList sc m d (b+1) (p.lo+1) p.hi es w) :
    Recording.FramedTail (anyAt p es) (m+3) sc [] w.types w.names ∧
    ∀ {id cx Δ}, Visible sc cx Δ → cx.fn = "step" → Mixed.Reads id cx w.types →
      NumericSites cx → Mixed.Names cx w.names →
        Preservation.Body id "n" cx Δ (d+1) (b+3) [] (anyAt p es) := by
  constructor
  · intro s h id st frame a live
    have run := all.runChoice p (a.withFrame frame) live.enter
    rw [Recording.write_scope] at run
    refine ⟨frame,?_⟩
    simp only [Recording.visitTail,List.forIn_nil,pure_bind]
    exact run
  · intro id cx Δ visible fn hits disp names
    exact .any p es (all.form visible fn hits disp names)

theorem ScopedArm.afterIn {ns ns' ss u} (p : Span) (pre : PrefixIn p.lo u ns ns' ss lo w)
    (wide : p.lo+1 < p.hi) (room : p.hi < hi) (inner : ChildrenIn ns' s (p.lo+1) p.hi es u)
    (enums : s.enums = [("E",["A","B"])]) (ctx : Aligned env sc) (prior : Earlier ns env)
    (left : 143 ≤ lo) (right : hi ≤ 230)
    (input : InputIn s env j d (blockAt ⟨lo,hi⟩ (ss,anyAt p es)))
    (depth : 15 ≤ d+j) (cap : d ≤ 15) (check : 2*d+72 ≤ m)
    (fuel : 2*(230-lo)+4*d+60 ≤ k) :
    ScopedArm sc m d k (blockAt ⟨lo,hi⟩ (ss,anyAt p es)) w := by
  have bound : j ≤ 11 := by obtain ⟨_,_,h⟩ := input; omega
  obtain ⟨d,rfl⟩ : ∃ a, d = a+2 := ⟨d-2,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ a, m = a+3 := ⟨m-3,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ a, k = a+2 := ⟨k-2,by omega⟩
  obtain ⟨_,run,size⟩ := input.block
  obtain ⟨_,final,step,req,loop,limit,t,ret,small⟩ := statement_loop_tail run
  have children := (InputIn.children (j := j+2) (p := p) (es := es)
    (s := s) (env := final.1) (d := d) ⟨t,ret,by omega⟩).2.2
  have start := pre.room
  have last : ∀ {sc b}, Aligned final.1 sc → Earlier ns' final.1 → 2*(230-p.lo)+4*d+62 ≤ b →
      Fits p u ∧ Recording.FramedTail (anyAt p es) (m+3) sc [] u.types u.names ∧
      ∀ {id cx Δ}, Visible sc cx Δ → cx.fn = "step" → Mixed.Reads id cx u.types →
        NumericSites cx → Mixed.Names cx u.names →
          Preservation.Body id "n" cx Δ (d+1) b [] (anyAt p es) := by
    intro sc b aligned localNames enough
    obtain ⟨b,rfl⟩ : ∃ a, b = a+3 := ⟨b-3,by omega⟩
    have all := inner (m := m) (k := b+1) aligned localNames (by omega) (by omega) children
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨Sequential.widen all.fit ⟨Nat.le_succ _,wide,Nat.le_refl _⟩,all.finish p⟩
  obtain ⟨_,fit,frames,form⟩ := pre.derive (m := m+3) (k := k) (stop := p.hi)
    (endExpr := anyAt p es) (reserve := 2*(230-p.lo)+4*d+62) enums step req ctx prior loop
    (fun z mem => Nat.lt_of_lt_of_le (limit z mem) (by omega)) left (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) last
  refine ⟨Sequential.widen fit (by change Syntax.Inside ⟨lo,hi⟩ _; unfold Syntax.Inside; dsimp; omega),
    ?_,fun vis fn hits disp names => .block _ _ (form vis fn hits disp names)⟩
  intro s h id st slots live
  rw [Check.stepBranchAt]
  exact frames.block _ slots live

theorem ScopedArm.after {ss u} (p : Span) (pre : Prefix p.lo u ss lo w)
    (wide : p.lo+1 < p.hi) (room : p.hi < hi) (inner : Children s (p.lo+1) p.hi es u)
    (enums : s.enums = [("E",["A","B"])]) (ctx : Aligned env sc)
    (left : 143 ≤ lo) (right : hi ≤ 230)
    (input : InputIn s env j d (blockAt ⟨lo,hi⟩ (ss,anyAt p es)))
    (depth : 15 ≤ d+j) (cap : d ≤ 15) (check : 2*d+72 ≤ m)
    (fuel : 2*(230-lo)+4*d+60 ≤ k) :
    ScopedArm sc m d k (blockAt ⟨lo,hi⟩ (ss,anyAt p es)) w := by
  obtain ⟨_,indexed⟩ := pre.inScope []
  refine ScopedArm.afterIn p indexed wide room ?_ enums ctx (by simp [Earlier]) left right input depth cap check fuel
  intro env sc j m d k aligned _
  exact inner aligned

/-- An unbound constructor can resolve even with an integer expectation.
Invert the record's equality check to rule out this tag-valued fallback. -/
theorem LocalName.lookup {z pos t} (field : s.fields.lookup "n" = some .int)
    (ctx : Aligned env sc) (depth : 2 ≤ d)
    (run : expr s true d env true (some .state) (readName z pos) = some t) :
    sc.lookup z = some .int := by
  obtain ⟨d,rfl⟩ : ∃ a, d = a+2 := ⟨d-2,by omega⟩
  unfold readName Witness.ret at run
  rw [expr] at run
  simp only [record,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨_,_,_,_,_,_,_,fieldsOK,_⟩ := run
  obtain ⟨_,hit⟩ := each_success fieldsOK _ (.head _)
  simp only [Witness.ident,field,Option.bind_some,Option.bind_eq_some_iff] at hit
  obtain ⟨i,read,_,equal,_⟩ := hit
  have ty : i.ty = .int := by
    generalize i.ty = ty at equal ⊢
    cases ty <;> first | rfl | contradiction
  let r : LocalRef := ⟨Witness.ident z (pos+7),nameSpan z pos,nameSpan z pos⟩
  exact ctx.integers z (integer_path r read ty)

theorem LocalName.fit {z} (ok : LocalName z) (pos : Nat) :
    Fits ⟨pos,nameEnd z pos⟩ (nameResult z pos) := by
  have := ok.1
  constructor <;> constructor <;>
    simp [nameResult,nameTypes,nameSpan,nameEnd,Syntax.Inside,Mixed.Distinct,Span.mk.injEq] <;> omega

private theorem namedForm {z} (pos : Nat) (bound : sc.lookup z = some .int)
    (depth : 2 ≤ d) (fuel : 8 ≤ k) {id cx Δ} (vis : Visible sc cx Δ)
    (_ : cx.fn = "step") (hits : Mixed.Reads id cx (nameResult z pos).types)
    (_ : NumericSites cx) (names : Mixed.Names cx (nameResult z pos).names) :
    Preservation.Body id "n" cx Δ d k [] (readName z pos) := by
  obtain ⟨d,rfl⟩ : ∃ a, d = a+2 := ⟨d-2,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ a, k = a+8 := ⟨k-8,by omega⟩
  obtain ⟨seen,ty⟩ := vis z bound
  exact .ret _ _ rfl (hits _ (.head _))
    (.read (Witness.ident z (pos+7)) (names _ (.head _)) seen ty)

theorem ScopedArm.localRead {z} (pos : Nat) (ok : LocalName z)
    (bound : sc.lookup z = some .int) (depth : 2 ≤ d) (fuel : 8 ≤ k) :
    ScopedArm sc m d k (readName z pos) (nameResult z pos) := by
  refine ⟨ok.fit pos,?_,namedForm pos bound depth fuel⟩
  intro s h id st a live
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp bound
  rw [Check.stepBranchAt]
  exact Recording.return_named (m+20) pos z (live z (by simp [eq])) a

theorem ScopedArm.read (pos : Nat) (ctx : Aligned env sc) (depth : 2 ≤ d) (fuel : 8 ≤ k) :
    ScopedArm sc m d k (readX pos) (localResult pos) :=
  .localRead pos (by unfold LocalName; decide) ctx.returnX depth fuel

/-- Legacy sequences already carry x in every aligned scope. For any
other name use the selected field in the final source environment. -/
theorem ScopedArm.namedIn {ns ns' z pos ss} (ok : LocalName z) (pre : PrefixIn pos (nameResult z pos) ns ns' ss lo w)
    (room : nameEnd z pos < hi) (enums : s.enums = [("E",["A","B"])])
    (field : z = "x" ∨ s.fields.lookup "n" = some .int) (ctx : Aligned env sc) (prior : Earlier ns env)
    (left : 143 ≤ lo) (right : hi ≤ 230)
    (input : InputIn s env j d (blockAt ⟨lo,hi⟩ (ss,readName z pos)))
    (depth : 15 ≤ d+j) (cap : d ≤ 15) (check : 2*d+72 ≤ m)
    (fuel : 2*(230-lo)+4*d+60 ≤ k) :
    ScopedArm sc m d k (blockAt ⟨lo,hi⟩ (ss,readName z pos)) w := by
  have bound : j ≤ 11 := by obtain ⟨_,_,h⟩ := input; omega
  obtain ⟨d,rfl⟩ : ∃ a, d = a+1 := ⟨d-1,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ a, k = a+2 := ⟨k-2,by omega⟩
  obtain ⟨_,hit,size⟩ := input.block
  obtain ⟨_,final,step,req,loop,limit,_,ret,_⟩ := statement_loop_tail hit
  have span := pre.room
  have wide : pos < nameEnd z pos := by unfold nameEnd; omega
  obtain ⟨_,fit,frames,form⟩ := pre.derive (m := m) (k := k) (reserve := 48)
    (endExpr := readName z pos) enums step req ctx prior loop
    (fun z mem => Nat.lt_of_lt_of_le (limit z mem) (by omega)) left (by omega)
    (by omega) (by omega) (by omega) (by omega) wide (by
      intro sc b aligned _ enough
      have found : sc.lookup z = some .int := by
        rcases field with rfl | h
        · exact aligned.returnX
        · exact LocalName.lookup h aligned (by omega) ret
      exact ⟨ok.fit pos,Recording.FramedTail.finishName z pos m found,
        namedForm pos found (by omega) (by omega)⟩)
  refine ⟨Sequential.widen fit (by change Syntax.Inside ⟨lo,hi⟩ _; unfold Syntax.Inside; dsimp; omega),
    ?_,fun vis fn hits disp names => .block _ _ (form vis fn hits disp names)⟩
  intro s h id st slots live
  rw [Check.stepBranchAt]
  exact frames.block _ slots live

theorem ScopedArm.named {z pos ss} (ok : LocalName z) (pre : Prefix pos (nameResult z pos) ss lo w)
    (room : nameEnd z pos < hi) (enums : s.enums = [("E",["A","B"])])
    (field : z = "x" ∨ s.fields.lookup "n" = some .int) (ctx : Aligned env sc)
    (left : 143 ≤ lo) (right : hi ≤ 230)
    (input : InputIn s env j d (blockAt ⟨lo,hi⟩ (ss,readName z pos)))
    (depth : 15 ≤ d+j) (cap : d ≤ 15) (check : 2*d+72 ≤ m)
    (fuel : 2*(230-lo)+4*d+60 ≤ k) :
    ScopedArm sc m d k (blockAt ⟨lo,hi⟩ (ss,readName z pos)) w := by
  obtain ⟨_,indexed⟩ := pre.inScope []
  exact .namedIn ok indexed room enums field ctx (by simp [Earlier]) left right input depth cap check fuel

theorem ScopedArm.sequence {pos g ss} (shape : StatementsAt pos g ss lo w)
    (room : pos+10 < hi) (enums : s.enums = [("E",["A","B"])]) (ctx : Aligned env sc)
    (left : 143 ≤ lo) (right : hi ≤ 230)
    (input : InputIn s env j d (blockAt ⟨lo,hi⟩ (ss,readX pos)))
    (depth : 15 ≤ d+j) (cap : d ≤ 15) (check : 2*d+72 ≤ m)
    (fuel : 2*(230-lo)+4*d+60 ≤ k) :
    ScopedArm sc m d k (blockAt ⟨lo,hi⟩ (ss,readX pos)) w :=
  .named (z := "x") (by unfold LocalName; decide) shape.toPrefix room enums (.inl rfl) ctx
    left right input depth cap check fuel

/-- A legacy Levels layer is one prefix shift and a choice between the
inner block and a read. Its children also inherit earlier local names. -/
theorem ScopedArm.levels {start qs g ss v} (shape : Statements g ss (start+4*qs.length) v)
    (enums : s.enums = [("E",["A","B"])]) (ctx : Aligned env sc)
    (left : 143 ≤ start) (right : Levels.stop qs.length ≤ 230)
    (input : InputIn s env j d (nestedAt start ss qs))
    (depth : 15 ≤ d+j) (cap : d ≤ 15) (check : 2*d+72 ≤ m)
    (fuel : 2*(230-start)+4*d+60 ≤ k) :
    ScopedArm sc m d k (nestedAt start ss qs) (Levels.marks start v qs) := by
  induction qs generalizing start env sc j m d k with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at shape
    exact .sequence (hi := 181) shape.atReturn (by decide) enums ctx left right input depth cap check fuel
  | cons q qs ih =>
    have eq : start+4+4*qs.length = start+4*(q::qs).length := by simp; omega
    rw [← eq] at shape
    have lower := shape.room
    let n := qs.length
    have child : Children s (start+4) (Levels.site n+11)
        [nestedAt (start+4) ss qs,readX (Levels.site n)]
        (Levels.arms n (Levels.marks (start+4) v qs)) := by
      intro env sc j m d k aligned l r each size top checker gas
      have inner := ih (m := m) (k := k) shape aligned l
        (by unfold Levels.site at r; unfold n at r; omega) (each _ (.head _)) size top checker gas
      have bound : j ≤ 11 := by obtain ⟨_,_,h⟩ := each _ (.head _); omega
      refine ScopedList.cons inner ?_ ?_ (.cons (.read (Levels.site n) aligned (by omega)
        (by omega)) ?_ ?_ (.nil (lo := Levels.site n+10)))
      all_goals simp only [Expr.sp,nestedAt,blockAt,readX,Witness.ret,Syntax.Inside,Levels.site,Levels.stop,n]
      all_goals omega
    have pre := Prefix.shift (lo := start) (endWrites := Levels.arms n (Levels.marks (start+4) v qs))
      (pos := start+3) q (.finish (Nat.le_refl _))
    exact ScopedArm.after (lo := start) (hi := Levels.stop (n+1)) ⟨start+3,Levels.site n+11⟩ pre
      (by dsimp [Levels.site,Levels.stop]; omega) (by dsimp [Levels.site,Levels.stop]; omega)
      child enums ctx left right input depth cap check fuel

theorem Leaf.scoped {e} (leaf : Leaf e w) (enums : s.enums = [("E",["A","B"])])
    (field : s.fields.lookup "n" = some .int)
    (ctx : Aligned env sc) (inside : Syntax.Inside ⟨143,230⟩ e.sp)
    (input : InputIn s env j d e) (depth : 15 ≤ d+j) (cap : d ≤ 15)
    (check : 2*d+72 ≤ m) (fuel : 2*(230-e.sp.lo)+4*d+60 ≤ k) :
    ScopedArm sc m d k e w := by
  have bound : j ≤ 11 := by obtain ⟨_,_,h⟩ := input; omega
  cases leaf with
  | localRead z pos ok =>
    obtain ⟨_,run,_⟩ := input
    exact .localRead pos ok (LocalName.lookup field ctx (by omega) run) (by omega) (by omega)
  | named _ ok pre room =>
    exact .named ok pre room enums (.inr field) ctx inside.1 inside.2.2 input depth cap check fuel
  | read pos => exact .read pos ctx (by omega) (by omega)
  | literal pos n =>
    obtain ⟨d,rfl⟩ : ∃ a, d = a+2 := ⟨d-2,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ a, k = a+7 := ⟨k-7,by omega⟩
    refine ⟨⟨(localResult_fit pos).1,by simp [Mixed.LocalRange]⟩,?_,?_⟩
    · intro s h id st a _
      rw [Check.stepBranchAt]
      exact Recording.result_step (m+21) pos n a
    · intro id cx Δ _ _ hits disp _
      change Syntax.Inside ⟨143,230⟩ ⟨pos,pos+10⟩ at inside
      exact .ret _ _ rfl (hits _ (.head _)) (.lit n (disp _ (by
        unfold Syntax.Inside at inside ⊢
        dsimp at inside ⊢
        omega)))
  | @bind lo pos _ _ _ _ tree bare loc =>
    have shape := StatementsAt.bind (p := ⟨lo,lo+1⟩) (pat := ⟨lo,lo+1⟩) (stmt := ⟨lo,pos⟩)
      (Witness.ident "x" lo) (by change "x" ≠ "self"; decide) tree bare loc
      (.finish (Mixed.within loc).2.2)
    exact .sequence shape (Nat.lt_succ_self _) enums ctx inside.1 inside.2.2 input depth cap check fuel
  | @requireLt lo pos _ _ _ _ _ tree loc =>
    have shape := StatementsAt.check (stmt := ⟨lo,pos⟩) tree loc (.finish (Mixed.within loc).2.2)
    exact .sequence shape (Nat.lt_succ_self _) enums ctx inside.1 inside.2.2 input depth cap check fuel
  | sequence shape room =>
    exact .sequence shape room enums ctx inside.1 inside.2.2 input depth cap check fuel
  | levels start qs shape =>
    exact .levels (qs := qs) (start := start) shape enums ctx inside.1 inside.2.2 input depth cap check fuel

theorem DirectIn.scoped {ns} (tree : DirectIn ns lo hi es w) (enums : s.enums = [("E",["A","B"])])
    (field : s.fields.lookup "n" = some .int) : ChildrenIn ns s lo hi es w := by
  induction tree with
  | nil => intro env sc j m d k ctx prior lower upper each depth cap check fuel; exact .nil
  | cons leaf left right _ ih =>
    intro env sc j m d k ctx prior lower upper each depth cap check fuel
    have width := leaf.width
    exact .cons (leaf.scoped enums field ctx ⟨Nat.le_trans lower left,by omega,Nat.le_trans (Nat.le_of_lt right) upper⟩
      (each _ (.head _)) depth cap check (by omega))
      ⟨left,by omega,Nat.le_of_lt right⟩ right
      (ih ctx prior (by omega) upper (fun e h => each e (.tail _ h)) depth cap check (by omega))
  | named z ok pre left room right _ ih =>
    intro env sc j m d k ctx prior lower upper each depth cap check fuel
    have start := pre.room
    have width := room
    unfold nameEnd at width
    exact .cons (.namedIn ok pre room enums (.inr field) ctx prior (by omega) (by omega)
      (each _ (.head _)) depth cap check (by omega))
      ⟨left,by simp only [Expr.sp,blockAt]; omega,Nat.le_of_lt right⟩ right
      (ih ctx prior (by omega) upper (fun e h => each e (.tail _ h)) depth cap check (by omega))
  | fork p inner left right _ children tail =>
    intro env sc j m d k ctx prior lower upper each depth cap check fuel
    have wide := inner.width (by simp)
    have first := each _ (.head _)
    have bound : j ≤ 11 := by obtain ⟨_,_,h⟩ := first; omega
    obtain ⟨d,rfl⟩ : ∃ a, d = a+1 := ⟨d-1,by omega⟩
    obtain ⟨m,rfl⟩ : ∃ a, m = a+2 := ⟨m-2,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
    have body := children (m := m) (k := k+1) ctx prior (by omega) (by omega)
      first.children.2.2 (by omega) (by omega) (by omega) (by omega)
    exact .cons (body.choice (p := p) (by omega))
      (show Syntax.Inside _ p from ⟨left,by omega,Nat.le_of_lt right⟩) right
      (tail ctx prior (by omega) upper (fun e h => each e (.tail _ h)) depth cap check (by omega))
  | after p pre inner left endpt right _ children tail =>
    intro env sc j m d k ctx prior lower upper each depth cap check fuel
    have wide := inner.width (by simp)
    have start := pre.room
    exact .cons (.afterIn p pre (by omega) endpt children enums ctx prior (by omega) (by omega)
      (each _ (.head _)) depth cap check (by omega))
      ⟨left,by simp only [Expr.sp,blockAt]; omega,Nat.le_of_lt right⟩ right
      (tail ctx prior (by omega) upper (fun e h => each e (.tail _ h)) depth cap check (by omega))

theorem Direct.scoped (tree : Direct lo hi es w) (enums : s.enums = [("E",["A","B"])])
    (field : s.fields.lookup "n" = some .int) : Children s lo hi es w := by
  intro env sc j m d k ctx
  exact (tree.inScope []).scoped enums field ctx (by simp [Earlier])

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
