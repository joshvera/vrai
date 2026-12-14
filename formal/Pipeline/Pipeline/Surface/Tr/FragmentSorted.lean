import Pipeline.Surface.Tr.FragmentSeriesRun
import Pipeline.Surface.Tr.FragmentTypedVisit

/-! # Experimental F0019 / #248, one typed walk for both block result sorts -/

namespace Pipeline.Surface.Tr.Fragment.Sorted
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open IntLet (inScope under write_under)
open Series (Info Parse FitsSize cons atom)
open DualTail (Kind Context push checkTy target)
open CompareGuards (view)
open Scope (Seen)

/-- At each let the same incoming scope determines both the initializer
and the sort pushed for the rest of this block. -/
def choose (num : Parse) (ρ : Context) (e : SExpr) : Option (Kind × Info) :=
  match e with
  | .mk (.bool _) sp => some (.flag,Series.literal sp)
  | .mk (.path ⟨[x],p⟩) sp =>
    if x.text ∈ ρ .flag then some (.flag,atom (Series.flag ⟨x,p,sp⟩))
    else (num ρ e).map (Prod.mk .num)
  | _ => (num ρ e).map (Prod.mk .num)

/-- A continuation needs the direct visit only. Integer operands also
carry contextual probes and a flattened visit in the arithmetic proof. -/
structure Value (k : Kind) (ρ : Context) (e : SExpr) (a : Info) : Prop where
  size : FitsSize e a
  range : ∀ {p}, Syntax.Located p e → Fits e.sp a.marks
  run : ∀ {p s h st id d want}, Syntax.Located p e →
    Lookup.Slots (Fusion.access h ρ) s (view h) id st a.marks → 6 * a.height ≤ d →
    (want = none ∨ want = some (checkTy k)) → ∃ lit negLit,
      (exprAt (d+3) e want).run st = .ok ({ty := checkTy k,lit,negLit},
        write id (headerKey (view h)) st a.marks.types a.marks.names)
  translate : ∀ {s h id Γ cx outer}, DualTail.Env h ρ Γ cx → NamedLt.Plain cx.st →
    Scalar s id cx.st → Syntax.Located outer e → (∀ p, Syntax.Inside outer p → bvAt cx p = none) →
    Seen id cx a.marks → ∀ fuel, 3 * a.height ≤ fuel →
    ∃ t : Tm .empty Γ (target k), tr fuel .empty Γ cx e = .ok ⟨target k,t⟩

inductive Line (k : Kind) : Context → List SStmt → SExpr → Info → Prop where
  | done {ρ e a} (last : Value k ρ e a) : Line k ρ [] e a
  | step (b : Sequential.Binding) {ρ j ss e u v}
      (init : Value j ρ b.value u) (tail : Line k (push ρ b.binder.text j) ss e v) :
      Line k ρ (b.stmt :: ss) e (cons u v)

variable {s : Schema} {h : Header} {k j : Kind} {ρ : Context} {ss : List SStmt}
  {e : SExpr} {a : Info} {st : St} {p outer : Span} {Γ : TyEnv} {cx : Cx} {d id : Nat}
  {sc : List (String × Check.Ty × Check.Opaque)}

theorem Value.flag (t : Fusion.Formula ρ e a.marks a.marks 1)
    (one : a.height = 1) (size : FitsSize e a) : Value .flag ρ e a where
  size := size
  range loc := (t.ranges loc).1
  run loc slots fuel ctx := by
    rw [one] at fuel
    exact ⟨none,none,((t.runs (by decide) loc).1 slots fuel ctx).1⟩
  translate env plain scalar loc safe seen fuel depth := by
    rw [one] at depth
    exact t.translate env plain scalar loc safe (.inl seen) fuel depth

theorem choose_sound {num : Parse}
    (nums : ∀ {ρ e a}, num ρ e = some a → Value .num ρ e a)
    (ok : choose num ρ e = some (j,a)) : Value j ρ e a := by
  unfold choose at ok
  split at ok
  · cases ok
    refine Value.flag (.lit _ _) rfl ?_
    intro s m depth env want t run
    cases depth with
    | zero => contradiction
    | succ =>
      rw [expr] at run
      simp only [pure,Option.some.injEq] at run
      obtain ⟨_,_,rfl⟩ := run
      simp [Series.literal,Series.atom,leaf,node]
  · rename_i x p sp
    split at ok
    · rename_i hit
      cases ok
      refine Value.flag (.path ⟨x,p,sp⟩ hit) rfl ?_
      intro s m depth env want t run
      cases depth with
      | zero => contradiction
      | succ =>
        rw [expr] at run
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
        obtain ⟨_,_,rfl⟩ := run
        simp [Series.atom,leaf,node]
    · obtain ⟨_,t,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      exact nums t
  · obtain ⟨_,t,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact nums t

/-- Both initializer languages use the same suffix and operand recursion.
The initializer is recognized before extending the incoming scope. -/
structure Initializers where
  pick : Parse → Context → SExpr → Option (Kind × Info)
  sound : ∀ {num : Parse} {ρ e j a},
    (∀ {σ x b}, num σ x = some b → Value .num σ x b) →
    pick num ρ e = some (j,a) → Value j ρ e a

def basic : Initializers := ⟨choose,fun nums ok => choose_sound nums ok⟩

def Initializers.walk (I : Initializers) (num exit : Parse) (ρ : Context) : List SStmt → SExpr → Option Info
  | [], e => exit ρ e
  | st :: ss, e =>
    match st with
    | .let_ (.mk (.path ⟨[x],_⟩) _) none a _ => do
      let (k,u) ← I.pick num ρ a
      let v ← I.walk num exit (push ρ x.text k) ss e
      return cons u v
    | _ => none

theorem Initializers.walk_sound {I : Initializers} {num exit : Parse}
    (nums : ∀ {ρ e a}, num ρ e = some a → Value .num ρ e a)
    (last : ∀ {ρ e a}, exit ρ e = some a → Value k ρ e a)
    (ok : I.walk num exit ρ ss e = some a) : Line k ρ ss e a := by
  induction ss generalizing ρ a with
  | nil => exact .done (last ok)
  | cons st ss ih =>
    simp only [Initializers.walk] at ok
    split at ok
    · rename_i x path pat value stmt
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨⟨_,_⟩,l,_,r,rfl⟩ := ok
      exact .step ⟨x,path,pat,value,stmt⟩ (I.sound nums l) (ih r)
    · contradiction

def walk := basic.walk

theorem walk_sound {num exit : Parse}
    (nums : ∀ {ρ e a}, num ρ e = some a → Value .num ρ e a)
    (last : ∀ {ρ e a}, exit ρ e = some a → Value k ρ e a)
    (ok : walk num exit ρ ss e = some a) : Line k ρ ss e a := by
  exact Initializers.walk_sound (I := basic) nums last ok

theorem Line.range (ok : Line k ρ ss e a)
    {level} (loc : Syntax.SuffixAt level p ss e) : Fits p a.marks := by
  induction ok generalizing p with
  | done t => exact widen (t.range loc.nil) (within loc.nil)
  | step b init _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_at (b := b) loc
    exact (init.range l).concat (ih r) (within l) sub sep

/-- A read in the suffix either finds the new binding of that sort
or preserves the old lookup. The other sort loses all shadowed hits. -/
theorem push_access {x y : String}
    (old : Fusion.access h ρ id (inScope sc st).body y) :
    Fusion.access h (push ρ x k) id (inScope ((x,checkTy k,.none) :: sc) st).body y := by
  have look (j) (mem : y ∈ push ρ x k j) :
      ((inScope ((x,checkTy k,.none) :: sc) st).body.scopes.findSome? fun p => p.lookup y) =
        some (checkTy j,.none) := by
    rcases DualTail.push_hit mem with ⟨rfl,rfl⟩ | ⟨ne,hit⟩
    · simp [inScope]
    · simp only [inScope,List.findSome?_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
      cases j with
      | flag => exact old.1 hit
      | num => exact old.2.1 hit
  exact ⟨look .flag,look .num,fun _ bad => by contradiction⟩

theorem Line.visit (ok : Line k ρ ss e a) {level want}
    (loc : Syntax.SuffixAt level p ss e)
    (reads : Lookup.Present (Fusion.access h ρ) id (inScope sc st) a.marks)
    (ready : Ready s (view h) id st a.marks.types) (fuel : 6 * a.height ≤ d)
    (ctx : want = none ∨ want = some (checkTy k)) :
    ∃ out, (visitAt (d+3) want ss e).run (inScope sc st) =
      .ok ({ty := checkTy k},inScope out (write id (headerKey (view h)) st a.marks.types a.marks.names)) := by
  induction ok generalizing st sc p with
  | done t =>
    obtain ⟨_,_,run⟩ := t.run loc.nil ⟨under ready _,reads⟩ fuel ctx
    rw [write_under] at run
    refine ⟨sc,?_⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b ρ j ss e u v init _ ih =>
    obtain ⟨l,_,_,_,r⟩ := binding_at (b := b) loc
    have slots : Lookup.Slots (Fusion.access h ρ) s (view h) id (inScope sc st) (u.marks.thenWrite v.marks) :=
      ⟨under ready _,reads⟩
    obtain ⟨before,after⟩ := slots.seq
    simp only [cons] at fuel
    obtain ⟨_,_,run⟩ := init.run l before (d := d) (by omega) (.inl rfl)
    rw [write_under] at run after
    have fresh : Ready s (view h) id st (v.marks.types ++ u.marks.types) := ready
    have next := (fresh.locals u.marks.names).append.2
    obtain ⟨out,tail⟩ := ih r (sc := (b.binder.text,checkTy j,.none) :: sc)
      (fun a m => push_access (after.2 a m)) next (by omega)
    refine ⟨out,?_⟩
    simp only [cons,Writes.thenWrite,write_append]
    exact TypedChain.visit_literal_cons b run tail

theorem Line.translate (ok : Line k ρ ss e a) (env : DualTail.Env h ρ Γ cx)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    {level} (sub : Syntax.Inside outer p) (loc : Syntax.SuffixAt level p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx a.marks)
    (fuel : Nat) (depth : 3 * a.height + 1 ≤ fuel) :
    ∃ t : Tm .empty Γ (target k), trBlock fuel .empty Γ cx ss e = .ok ⟨target k,t⟩ := by
  induction ok generalizing Γ cx p fuel with
  | done tail =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨t,run⟩ := tail.translate env plain scalar (raiseLoc sub loc.nil) safe saved d (by omega)
    refine ⟨t,?_⟩
    rw [trBlock.eq_def]
    exact run
  | step b init _ ih =>
    simp only [cons] at depth
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,_,inside,_,r⟩ := binding_at (b := b) loc
    obtain ⟨i,run⟩ := init.translate env plain scalar (raiseLoc sub l) safe saved.seq.1 d (by omega)
    obtain ⟨t,tail⟩ := ih (env.push b.binder.text _) plain scalar (sub.trans inside) r safe
      saved.seq.2 (d+1) (by omega)
    refine ⟨Tm.letIn (cx.name b.binder.text) i t,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,tail]
    rfl

theorem Line.size (ok : Line k ρ ss e a)
    {m depth env want t sizes} (run : scanAt depth s m env false want sizes ss e = some t) :
    a.height + (sizes.map (·.nodes)).sum ≤ t.size.nodes := by
  induction ok generalizing env sizes with
  | done tail =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,val,rfl⟩ := run
    have bound := tail.size val
    simp [node]; omega
  | step b op _ ih =>
    obtain ⟨_,val,rest⟩ := scanAt_step b run
    have left := op.size val
    have right := ih rest
    simp [node,leaf] at right
    simp only [cons]
    omega

end Pipeline.Surface.Tr.Fragment.Sorted
