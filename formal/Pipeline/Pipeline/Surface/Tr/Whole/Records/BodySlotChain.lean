import Pipeline.Surface.Tr.Whole.Records.BodySlotAssignments

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St M)
variable {s t z st : St} {g : Graph} {m : String} {w : History g m st}
  {xs ys : List Visit} {v : Visit} {q : Block} {sp : Span}

/-- The links between visits include pop, the model pass and the
restoration of the effects field. All preserve an arbitrary slot. -/
def Link (s t : St) : Prop := ∀ r, Rest r s → Rest r t

theorem Link.refl (s) : Link s s := fun _ => id
theorem Link.trans (a : Link s t) (b : Link t z) : Link s z := fun r => b r ∘ a r

inductive Chain : St → St → List Visit → Prop where
  | stop {s t : St} : Link s t → Chain s t []
  | next {s t : St} {v : Visit} {xs : List Visit} : Link s v.before → Chain v.after t xs → Chain s t (v :: xs)

theorem Chain.prepend (a : Link s t) (b : Chain t z xs) : Chain s z xs := by
  cases b with
  | stop h => exact .stop (a.trans h)
  | next h rest => exact .next (a.trans h) rest

theorem Chain.append (a : Chain s t xs) (b : Chain t z ys) : Chain s z (xs ++ ys) := by
  induction a with
  | stop h => exact Chain.prepend h b
  | next h _ ih => exact .next h (ih b)

theorem Chain.cut (h : Chain s t (xs ++ v :: ys)) :
    Chain s v.before xs ∧ Chain v.after t ys := by
  induction xs generalizing s with
  | nil =>
    cases h with
    | next l r => exact ⟨.stop l,r⟩
  | cons x xs ih =>
    cases h with
    | next l rest =>
      obtain ⟨p,q⟩ := ih rest
      exact ⟨.next l p,q⟩

private theorem chainHeaders {u hs} (run : (headers u hs).run s = .ok (xs,t)) : Chain s t xs := by
  unfold headers at run
  induction hs generalizing s xs with
  | nil => rw [List.mapM_nil] at run; cases run; exact .stop (.refl _)
  | cons h hs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨v,b,one,rest⟩ := bindRun run
    obtain ⟨vs,c,more,last⟩ := bindRun rest
    cases last
    unfold BodyHistory.visit at one
    rw [StateT.run_bind,StateT.run_get,pure_bind] at one
    obtain ⟨⟨⟩,z,_,last⟩ := bindRun one
    cases last
    exact .next (.refl _) (ih more)

private theorem chainDirect {us} (run : (ordinary us).run s = .ok (xs,t)) : Chain s t xs := by
  induction us generalizing s xs with
  | nil => rw [ordinary] at run; cases run; exact .stop (.refl _)
  | cons u us ih =>
    rw [ordinary,StateT.run_bind,Pass.localItems,okBind] at run
    obtain ⟨vs,c,one,h⟩ := bindRun run
    obtain ⟨more,d,rest,last⟩ := bindRun h
    cases last
    exact (chainHeaders one).append (ih rest)

theorem chainQueue {n} (run : (queue n).run s = .ok (xs,t)) : Chain s t xs := by
  suffices Chain s t ([] ++ xs) from this
  refine (drain (P := Chain s) (Q := fun _ => True) ?_ run (.stop (.refl _)) (by simp)).2
  intro b prev mb ms z _ pre _
  refine pre.append (.next ?_ (.stop (.refl _)))
  intro r h
  exact h.restore h.mode rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h.outside

theorem sequence (p : Phases w) : Chain p.declared st w.visits := by
  have model : Link p.defined p.lowered := fun r h => (Safe.model (quiet r) h p.model).1
  have last : Link p.drained st := by
    have eq := w.output
    rw [p.finished] at eq
    apply (show ∀ a : St, a = {p.drained with effects := st.effects} → Link p.drained a from ?_) st eq
    rintro a rfl r h
    exact h.restore h.mode rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h.outside
  rw [p.visits]
  exact ((chainDirect p.calls).append (chainQueue p.first)).append
    (.prepend model (by simpa using (chainQueue p.second).append (.stop last)))

/-- Reserve a whole recording owner. Its type address is inactive in
every visit, so the unit and span are immaterial. -/
def reserve (key : String) : Address := ⟨0,some key,⟨0,0⟩,none,some (key,none)⟩

theorem Chain.vacantAt {key : String} {u : Nat} {pos : Span} (h : Chain s t xs)
    (jobs : ∀ v ∈ xs, Completed v ∧ ∀ q, blockAt v = some q →
      (localMode v.job q.key).owner ≠ some key)
    (input : Rest {reserve key with unit := u, span := pos} s) :
    Rest {reserve key with unit := u, span := pos} t := by
  induction h with
  | stop link => exact link _ input
  | @next b c v vs link _ ih =>
    obtain ⟨run,away⟩ := jobs _ (.head _)
    apply ih (fun x i => jobs x (.tail _ i))
    apply preserveWhen run (link _ input)
    · intro q hit name eq
      cases Option.some.inj eq
      exact away q hit
    · intro q hit
      exact .inl fun live => False.elim (away q hit live.2)

theorem Chain.vacant {key : String} (h : Chain s t xs)
    (jobs : ∀ v ∈ xs, Completed v ∧ ∀ q, blockAt v = some q →
      (localMode v.job q.key).owner ≠ some key)
    (input : Rest (reserve key) s) : Rest (reserve key) t :=
  h.vacantAt (key := key) (u := 0) (pos := ⟨0,0⟩) jobs input

/-- No specialized resolution or pattern can mask an ordinary write, even when
the name and the enclosing expression use different spans. -/
theorem ordinaryTables (p : Phases w) (inj : BodyLimits.SpanInjective st) (uniq : Pass.Unique st)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (plain : (localMode v.job q.key).owner = none) :
    Vacant (some (q.key,none)) st := by
  let a := reserve q.key
  have source : Rest a w.source := by
    apply startAt (k := quiet a) w.input rfl
    · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact inj
    · intro bad; contradiction
  have first := BodyLayout.ConstantRows.setupSlots (a := quiet a) p inj (by simp [a,reserve,quiet]) source
  have post := (sequence p).vacant (key := q.key)
    (fun j other => ⟨w.completed j other,fun _ body => ordinaryExcludes p uniq mem hit plain other body⟩) first
  exact post.vacant

/-- No specialized resolution can mask an ordinary write, even when
the name and the enclosing expression use different spans. -/
theorem ordinaryVacant (p : Phases w) (inj : BodyLimits.SpanInjective st) (uniq : Pass.Unique st)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (plain : (localMode v.job q.key).owner = none) :
    ∀ site, st.monoRes.get? (q.key,site) = none := by
  exact (ordinaryTables p inj uniq mem hit plain).owner

/-- An ordinary entry cannot be an instance or a law copy. This
direction uses only the mode set by Job.mark, even if the earlier
parameter and receiver checks traversed other declarations. -/
private theorem ordinaryEntry (hit : blockAt v = some q)
    (off : (q.start.inMono || q.start.synthetic) = false) :
    (localMode v.job q.key).owner = none := by
  unfold blockAt at hit
  cases found : lookup v with
  | error => rw [found] at hit; contradiction
  | ok row =>
    obtain ⟨key,sg,a⟩ := row
    rw [found] at hit
    cases sg with
    | none => contradiction
    | some sg =>
      change (enter v.job key sg a).toOption = some q at hit
      cases result : enter v.job key sg a with
      | error => rw [result] at hit; contradiction
      | ok b =>
        rw [result] at hit
        cases hit
        unfold enter at result
        obtain ⟨⟨_,_⟩,_,rest⟩ := bindResult result
        obtain ⟨⟨_,_⟩,_,last⟩ := bindResult rest
        cases last
        cases kind : v.job <;> rw [kind] at off <;> simp [Job.mark] at off
        simp [localMode,Mode.owner,off.2]

theorem tablesAt {i} {rs : BodyLimits.RequestRoots st} (selected : BodyLimits.roots st = .ok rs)
    (pos : At w i q) (off : (q.start.inMono || q.start.synthetic) = false) :
    Vacant (some (q.key,none)) st := by
  obtain ⟨_,mem,hit⟩ := Option.bind_eq_some_iff.mp pos.position
  obtain ⟨ph⟩ := phases w
  exact ordinaryTables ph (BodyLimits.roots_spanInjective selected)
    (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
    (List.mem_of_getElem? mem) hit (ordinaryEntry hit off)

variable {a : Target} {r : Address}

theorem Chain.run (h : Chain s t xs) (addr : Tracks a st r)
    (jobs : ∀ v ∈ xs, Line st v ∧ Completed v) (none : a.total xs = 0)
    (input : Rest r s) : Rest r t := by
  induction h with
  | stop link => exact link _ input
  | @next b c v vs link _ ih =>
    change a.total ([v] ++ vs) = 0 at none
    rw [Target.add,Target.single,Nat.add_eq_zero_iff] at none
    obtain ⟨row,done⟩ := jobs _ (.head _)
    exact ih (fun x i => jobs x (.tail _ i)) none.2 (preserve addr row none.1 done (link _ input))

theorem through {before after : Address} {fact : Prop} (p : Phases w)
    (inj : BodyLimits.SpanInjective st) (uniq : Pass.Unique st)
    (mem : v ∈ w.visits) (one : a.charge v.job = 1)
    (pre : Tracks a st before) (post : Tracks a st after)
    (fresh : before.expected = none)
    (spent : before.owner = none → 1 ≤ weight before.span (sourceFns st before.unit))
    (atSite : Rest before v.before → Rest after v.after ∧ fact) :
    after.stored st ∧ fact := by
  obtain ⟨front,back,eq⟩ := List.append_of_mem mem
  have chain := sequence p
  have total := bounded (a := a) p inj uniq
  have all : ∀ v ∈ w.visits, Line st v ∧ Completed v :=
    fun v hv => ⟨lines p uniq hv,w.completed v hv⟩
  rw [eq] at chain total all
  change a.total (front ++ ([v] ++ back)) ≤ 1 at total
  rw [Target.add,Target.add,Target.single,one] at total
  obtain ⟨left,right⟩ := chain.cut
  obtain ⟨leftJobs,rightJobs⟩ := List.forall_mem_append.mp all
  have source : Rest before w.source := by
    apply startAt (k := quiet before) w.input fresh
    · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact inj
    · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact spent
  have beginPass := BodyLayout.ConstantRows.setupSlots (a := quiet before) p inj spent source
  obtain ⟨written,result⟩ := atSite (left.run pre leftJobs (by omega) beginPass)
  have endPass := right.run post (fun x i => rightJobs x (.tail _ i)) (by omega) written
  exact ⟨endPass.stored,result⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
