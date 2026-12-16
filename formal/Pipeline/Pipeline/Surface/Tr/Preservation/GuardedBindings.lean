import Pipeline.Surface.Tr.Preservation.GuardedFormula

/-! Experimental F0019. Follow lexical copies and shadowing through a
sequence of local declarations. The expression depth is the same at each
statement. The translator consumes one level per remaining statement. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Builder
open _root_.Surface LocalTail TypedTLA
open DualTail (Kind Context push target)

variable {s : Schema} {i d k : Nat} {key : String} {cx : Cx} {p : Span}
  {e : SExpr} {ss : List SStmt} {a : Series.Info} {ρ : Context} {j : Kind}
  {flags : List String} {Δ : TyEnv}

def LocalsAt (ρ : Context) (cx : Cx) (Δ : TyEnv) (flags : List String) : Prop :=
  ∀ j, ∀ x ∈ ρ j, x ∈ flags ∧ cx.locals.lookup x = some (cx.name x) ∧
    Δ (cx.name x) = some (target j)

theorem LocalsAt.pushName (h : LocalsAt ρ cx Δ flags) (x : String) (kind : Kind) :
    LocalsAt (push ρ x kind) (cx.bind x) (Δ.extend (cx.name x) (target kind)) (x :: flags) := by
  intro j y mem
  rcases DualTail.push_hit mem with ⟨rfl,rfl⟩ | ⟨ne,old⟩
  · simp [Cx.bind,Cx.bindVar,Cx.name,TyEnv.extend]
  obtain ⟨live,bound,slot⟩ := h j y old
  have apart : cx.name y ≠ cx.name x := by simp [Cx.name,ne]
  exact ⟨.tail _ live,by simpa [Cx.bind,Cx.bindVar,List.lookup,beq_eq_false_iff_ne.mpr ne,Cx.name] using bound,
    show Δ.extend _ _ (cx.name y) = _ by simp [TyEnv.extend,apart,slot]⟩

inductive Atom (ρ : Context) : Kind → SExpr → LocalWrites → Prop where
  | flag (b : Bool) (p : Span) : Atom ρ .flag (.mk (.bool b) p) []
  | num (n : Int) (p : Span) : Atom ρ .num (.mk (.int n) p) []
  | read (x : Ident) (q sp : Span) {j} (live : x.text ∈ ρ j) :
      Atom ρ j (.mk (.path ⟨[x],q⟩) sp) [(q,x.text)]

inductive Copies (result : Kind) : Context → List SStmt → SExpr → Series.Info → Prop where
  | done {ρ e : _} {a : Series.Info} (arg : Atom ρ result e a.marks.names) (size : 1 ≤ a.height) :
      Copies result ρ [] e a
  | step (b : Sequential.Binding) {ρ j ann ss e : _} {u v : Series.Info} (ok : Annotated.agrees j ann)
      (arg : Atom ρ j b.value u.marks.names) (size : 1 ≤ u.height)
      (tail : Copies result (push ρ b.binder.text j) ss e v) :
      Copies result ρ (Annotated.stmt b ann :: ss) e (Series.cons u v)

private theorem atom_flag {xs} (arg : Atom ρ .flag e xs) (locals : LocalsAt ρ cx Δ flags)
    (seen : Mixed.Names cx xs) (pos : 0 < d) (room : 2 ≤ k) :
    ∃ t, GuardAt i key cx Δ flags d k e t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨k,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
  cases arg with
  | flag b sp => exact ⟨_,.flag sp b⟩
  | read x q sp live =>
    obtain ⟨mem,bound,slot⟩ := locals _ _ live
    exact ⟨_,.flagRead x mem (seen _ (.head _)) bound slot⟩

private theorem atom_num {xs} (arg : Atom ρ .num e xs) (locals : LocalsAt ρ cx Δ flags)
    (seen : Mixed.Names cx xs) (pos : 0 < d) (room : 2 ≤ k) (safe : bvAt cx e.sp = none) :
    ∃ t, ScalarAt i key cx Δ flags .int d k e t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨k,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
  cases arg with
  | num n sp => exact ⟨_,.lit n safe⟩
  | read x q sp live =>
    obtain ⟨_,bound,slot⟩ := locals _ _ live
    exact ⟨_,.read x (seen _ (.head _)) bound slot⟩

theorem scalar_note {ann sp} (scope : PlainScope cx.st) (unit : cx.unit = 0)
    (ok : Annotated.agrees j ann) :
    ann.all (fun a => typeName a == some (Annotated.spelling j)) = true ∧
      noteAt (DualTail.checkTy j) cx sp ann = .ok (DualTail.checkTy j) := by
  rcases Annotated.shape ok with rfl | ⟨x,p,t,rfl⟩
  · exact ⟨rfl,rfl⟩
  have sub : PlainScope {cx.st with cur := cx.unit} :=
    ⟨unit,scope.root,scope.subs,scope.structs,scope.types⟩
  refine ⟨?_,?_⟩
  · cases j <;> simp [typeName,one,Annotated.spelling,show short "Bool" = true by decide,
      show short "Int" = true by decide,guard]
  cases j <;> simp [noteAt,Cx.letAnnotation,Cx.annTy,Annotated.spelling,bool_type _ sub,int_type _ sub] <;> rfl

def Scanned (s : Schema) (d : Nat) (ss : List SStmt) (e : SExpr) :=
  ∃ m env want sizes t, Sequential.scanAt d s m env false want sizes ss e = some t

theorem Scanned.step {b : Sequential.Binding} {ann}
    (run : Scanned s d (Annotated.stmt b ann :: ss) e) :
    one ⟨[b.binder],b.lhs⟩ = some b.binder.text ∧
      (∃ m env want t, expr s m d env false want b.value = some t) ∧ Scanned s d ss e := by
  obtain ⟨m,env,want,sizes,t,hit⟩ := run
  obtain ⟨_,_,init,rest⟩ := Annotated.scan_step b hit
  refine ⟨?_,⟨_,_,_,_,init⟩,_,_,_,_,_,rest⟩
  simp only [Sequential.scanAt,Annotated.stmt,List.forIn_cons,pure,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.some.injEq] at hit
  obtain ⟨_,⟨_,⟨_,name,_⟩,_⟩,_⟩ := hit
  simp only [one,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at name ⊢
  exact ⟨_,name.choose_spec.1,trivial⟩

theorem Copies.scalar {inner outer result} (tree : Copies result ρ ss e a) (locals : LocalsAt ρ cx Δ flags)
    (scope : PlainScope cx.st) (unit : cx.unit = 0) (walk : Syntax.SuffixAt d p ss e)
    (run : Scanned s d ss e) (safe : ∀ q, Syntax.Inside p q → bvAt cx q = none)
    (seen : Scope.Seen i cx a.marks) (room : 3*a.height+2 ≤ k) :
    ∃ t, ScalarAt i key cx Δ flags (target result) (d+1) k (.mk (.block (.mk ss e inner)) outer) t := by
  induction tree generalizing cx Δ flags p k with
  | @done ρ e a arg size =>
    obtain ⟨k,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
    have pos := Syntax.Visited.pos (d := d) (e := e) ⟨_,walk.choose_spec.choose_spec.1⟩
    cases result with
    | flag =>
      obtain ⟨_,g⟩ := atom_flag (i := i) (key := key) (k := k) arg locals seen.2 pos (by omega)
      exact ⟨_,.group outer inner g⟩
    | num =>
      obtain ⟨_,g⟩ := atom_num (i := i) (key := key) (k := k) arg locals seen.2 pos
        (by omega) (safe _ (Mixed.within walk.nil))
      exact ⟨_,.group outer inner g⟩
  | @step b ρ j ann ss e u v ok arg size _ ih =>
    simp only [Series.cons] at room
    obtain ⟨k,rfl⟩ : ∃ n, k = n+3 := ⟨k-3,by omega⟩
    obtain ⟨name,_,after⟩ := run.step
    obtain ⟨fresh,visit⟩ := walk.binding
    obtain ⟨here,_,sub,_,later⟩ := Annotated.location (b := b) walk
    obtain ⟨sl,sr⟩ := Scope.Seen.seq (u := u.marks) (v := v.marks) seen
    obtain ⟨_,rest⟩ := ih (k := k+2) (locals.pushName b.binder.text j) scope unit later after
      (fun _ pos => safe _ (sub.trans pos)) sr (by omega)
    obtain ⟨label,note⟩ := scalar_note (sp := b.value.sp) scope unit ok
    cases j with
    | num =>
      obtain ⟨_,n⟩ := atom_num (i := i) (key := key) (k := k) arg locals sl.2 visit.pos
        (by omega) (safe _ (Mixed.within here))
      exact ⟨_,.bindInt name fresh label note n rest⟩
    | flag =>
      obtain ⟨_,g⟩ := atom_flag (i := i) (key := key) (k := k) arg locals sl.2 visit.pos (by omega)
      exact ⟨_,.bindFlag name fresh label note g rest⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Builder
