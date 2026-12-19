import SubstringWords

namespace F0029.Cohort.Substring
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def lengths := (List.range 9).map (fun (k : Nat) => Val.int k)
def ready : ValEnv := ((ValEnv.extend (fun _ => none) "#const.CHAR_SET_SIZE" (.int 3)).extend
  "#const.MAX_STRING_LENGTH" (.int 8)).extend "#const.NIL" (.int (-1))
def outer (v : Val) := ready.extend "len" v
def load (b : Step) :=
  medium.source.plan.constants.foldr
    (fun f s => Step.letVal ("#const." ++ f.key) (.ascribe f.result f.body) s) b

theorem loaded (b : Step) : (load b).run 0 (fun _ => none) = b.run 0 ready := by kernel_rfl

def domainTerm := match medium.source.plan.init with
  | .over _ _ (.over _ e _) => e
  | _ => Machine.Term.flag false
def makeState := match medium.source.plan.init with
  | .over _ _ (.over _ _ b) => b
  | _ => Step.give (.flag false)

def atLength (v : Val) :=
  (Step.over "b" domainTerm makeState).run 0 (outer v)

def lenTerm := match medium.source.plan.init with
  | .over _ e _ => e
  | _ => Machine.Term.flag false

theorem initial_eq : medium.source.initial = collect atLength lengths := by
  have shape : medium.source.plan.init =
      .over "len" lenTerm (.over "b" domainTerm makeState) := by kernel_rfl
  have size : medium.source.size = 0 := by kernel_rfl
  have values : lenTerm.eval 0 ready = .ok (.set lengths) := by kernel_rfl
  have sorted : sortVals lengths = lengths := by decide +kernel
  change (load medium.source.plan.init).run medium.source.size _ = _
  rw [shape,size,loaded,Step.run,values]
  change collect atLength (sortVals lengths) = _
  exact congrArg (collect atLength) sorted

def caller (v : Val) := ((outer v).extend "#actual.n" v).extend "n" v

def staged (fn : Machine.Term) : Machine.Term :=
  let actual := match domainTerm with
    | .bind _ e _ => e
    | _ => .flag false
  .bind "#actual.n" actual (.bind "n" (.name "#actual.n") (.ascribe (.set (.seq .int)) fn))

def bodies : Machine.Term × Machine.Term :=
  match medium.source.plan.functions with
  | ⟨_,_,_,.recursive _ _ _ _ body start⟩ :: _ => (body,start)
  | _ => (.flag false,.flag false)

theorem shape_eq : domainTerm =
    staged (.recursive "strings" "#args" .int (.set (.seq .int)) bodies.1 bodies.2) := by
  kernel_rfl

theorem enter (fn : Machine.Term) (v : Val) :
    (staged fn).eval 0 (outer v) = fn.eval 0 (caller v) := by kernel_rfl

-- Relate the outer call to one further unit of fuel before specializing
-- the recursion depth. No unfolding of the entire fuel budget is needed.
theorem run_eq (r b : Machine.Term) (ρ : ValEnv) (v : Val)
    (step : (Val → EvalRes) → Val → EvalRes)
    (body : (fun go w => r.evalIn 0 (Calls.bind (fun _ => none) "strings" go)
      (ρ.extend "#args" w)) = step)
    (outerCall : ∀ go, b.evalIn 0 (Calls.bind (fun _ => none) "strings" go) ρ = step go v) :
    (Machine.Term.recursive "strings" "#args" .int (.set (.seq .int)) r b).eval 0 ρ =
    runCalls step (Pipeline.Surface.recDepth+1) v := by
  rw [Machine.Term.eval,Machine.Term.evalIn,body,outerCall]
  rfl

theorem body_eq (ρ : ValEnv) :
    (fun go w => bodies.1.evalIn 0 (Calls.bind (fun _ => none) "strings" go)
      (ρ.extend "#args" w)) = generator ρ := by kernel_rfl

theorem outer_eq (v : Val) (go : Val → EvalRes) :
    bodies.2.evalIn 0 (Calls.bind (fun _ => none) "strings" go) (caller v) =
    generator (caller v) go v := by kernel_rfl

theorem domain_eq (k : Nat) :
    domainTerm.eval 0 (outer (.int k)) =
    runCalls (generator (caller (.int k))) (Pipeline.Surface.recDepth+1) (.int k) :=
  (congrArg (fun x : Machine.Term => x.eval 0 (outer (.int k))) shape_eq).trans
    ((enter _ _).trans (run_eq _ _ _ _ _ (body_eq _) (outer_eq _)))

def table (k : Nat) : Val :=
  .map ((List.range (2*k+1)).map fun (i : Nat) => (Val.int i, Val.int (-1)))
def seed (k : Nat) (v : Val) : Val :=
  .pair v (.pair (.int k) (.pair (table k)
    (.pair (.int (-1)) (.pair (.int 1) (.pair (.int 0) (.inl (.bool false)))))))

theorem give_eq (k : Nat) (hk : k ≤ 8) : ∀ v : Val,
    makeState.run 0 ((outer (.int k)).extend "b" v) = ([seed k v],false) := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro v <;> kernel_rfl

theorem mem_collect_iff {v : Val} {xs : List Val} {f : Val → Outcomes} :
    v ∈ (collect f xs).1 ↔ ∃ w ∈ xs, v ∈ (f w).1 := by
  induction xs with
  | nil => simp [collect]
  | cons a xs ih =>
    simp only [collect,together,List.mem_append,ih,List.mem_cons]
    constructor
    · rintro (h|⟨w,hw,mem⟩)
      · exact ⟨a,.inl rfl,h⟩
      · exact ⟨w,.inr hw,mem⟩
    · rintro ⟨w,rfl|hw,mem⟩
      · exact .inl mem
      · exact .inr ⟨w,hw,mem⟩

theorem at_length (k : Nat) (hk : k ≤ 8) :
    (atLength (.int k)).2 = false ∧
    ∀ s, s ∈ (atLength (.int k)).1 ↔ ∃ w ∈ words k, s = seed k (.seq w) := by
  have depth : k < Pipeline.Surface.recDepth+1 := by
    exact Nat.lt_of_le_of_lt hk (by decide)
  obtain ⟨xs,h,mem⟩ := generated (caller (.int k)) hk depth
  rw [atLength,Step.run,domain_eq,h]
  constructor
  · refine (AllResults.over (P := fun _ => True) ?_).1
    intro v _
    rw [give_eq _ hk]
    exact .give trivial
  · intro s
    rw [mem_collect_iff]
    simp only [mem_sortVals,mem,give_eq _ hk,List.mem_singleton]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨w,hw,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨_,⟨w,hw,rfl⟩,rfl⟩

theorem medium_initial :
    medium.source.initial.2 = false ∧
    ∀ s, medium.source.starts s ↔ ∃ k ≤ 8, ∃ w ∈ words k, s = seed k (.seq w) := by
  unfold Source.starts
  rw [initial_eq]
  constructor
  · refine (AllResults.over (P := fun _ => True) ?_).1
    intro v hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    exact ⟨(at_length k (Nat.le_of_lt_succ (List.mem_range.mp hk))).1,fun _ _ => trivial⟩
  · intro s
    rw [mem_collect_iff]
    constructor
    · rintro ⟨v,hv,hs⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
      have le := Nat.le_of_lt_succ (List.mem_range.mp hk)
      exact ⟨k,le,(at_length k le).2 s |>.mp hs⟩
    · rintro ⟨k,hk,hw⟩
      exact ⟨.int k,List.mem_map.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩,
        ((at_length k hk).2 s).mpr hw⟩

theorem medium_global : medium.model.Global := by
  refine ⟨?_,?_,?_⟩
  · have h : medium.model.assumes = [] := by decide +kernel
    simp [h]
  · rw [medium.initial]; exact medium_initial.1
  · refine ⟨seed 0 (.seq []),?_⟩
    rw [medium.starts]
    exact (medium_initial.2 _).mpr ⟨0,by decide,[],List.mem_cons_self,rfl⟩

#print axioms medium_initial
#print axioms medium_global
end F0029.Cohort.Substring
