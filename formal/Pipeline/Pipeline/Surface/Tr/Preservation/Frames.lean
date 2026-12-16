import Pipeline.Surface.Tr.Preservation.SequenceInput
import Pipeline.Surface.Tr.FragmentNestedCheck

/-! # Experimental #249, sequential action checks over enclosing frames -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases

def readX (lo : Nat) := Witness.ret lo (lo+10) (Witness.ref "x" (lo+7))
def xNames (lo : Nat) : LocalWrites := [(⟨lo+7,lo+8⟩,"x")]

namespace Recording
open _root_.Surface _root_.Surface.Check
open Mixed (write)
open IntLet (inScope)

variable {s : Schema} {h : Header} {id d : Nat} {st : St}
  {ss : List SStmt} {ps : TypeWrites} {xs : LocalWrites} {sc : Scope}

def visitTail (tail : SExpr) (d id : Nat) (ss : List SStmt) : Check.M Unit := do
  for stmt in ss do stepStmtAt (d+28) stmt
  stepAt (d+28) tail (.def_ id)

/-- Logical integer names may live in any enclosing checker frame.
Only the current frame changes. Type and name writes survive its pop. -/
def FramedTail (tail : SExpr) (d : Nat) (sc : Scope) (ss : List SStmt) (ps : TypeWrites) (xs : LocalWrites) :=
  ∀ {s h id st frame}, Slots s h id st ps → Nested.Available (sc.map Prod.fst) frame st →
    ∃ out, (visitTail tail d id ss).run (inScope frame st) =
      .ok ((),inScope out (write id (headerKey h) st ps xs))

def visitEnding (pos d id : Nat) (ss : List SStmt) : Check.M Unit := do
  for stmt in ss do stepStmtAt (d+28) stmt
  stepAt (d+28) (readX pos) (.def_ id)

def FramedAt (pos d : Nat) (sc : Scope) (ss : List SStmt) (ps : TypeWrites) (xs : LocalWrites) :=
  ∀ {s h id st frame}, Slots s h id st ps → Nested.Available (sc.map Prod.fst) frame st →
    ∃ out, (visitEnding pos d id ss).run (inScope frame st) =
      .ok ((),inScope out (write id (headerKey h) st ps xs))

def Framed (d : Nat) (sc : Scope) (ss : List SStmt) (ps : TypeWrites) (xs : LocalWrites) :=
  ∀ {s h id st frame}, Slots s h id st ps → Nested.Available (sc.map Prod.fst) frame st →
    ∃ out, (visit d id ss).run (inScope frame st) =
      .ok ((),inScope out (write id (headerKey h) st ps xs))

private theorem mentioned {x : String} (hit : sc.lookup x = some .int) : x ∈ sc.map Prod.fst := by
  induction sc with
  | nil => contradiction
  | cons p sc ih =>
    obtain ⟨y,t⟩ := p
    simp only [List.lookup_cons] at hit
    split at hit
    · exact List.mem_cons.mpr (.inl (eq_of_beq (by assumption)))
    · exact .tail _ (ih hit)

theorem FramedTail.finishName (z : String) (pos d : Nat) (x : sc.lookup z = some .int) :
    FramedTail (readName z pos) d sc [] (nameTypes z pos) [(nameSpan z pos,z)] := by
  intro s h id st frame a live
  refine ⟨frame,?_⟩
  have run := return_named (d+19) pos z (live _ (mentioned x)) (a.withFrame frame)
  rw [write_scope] at run
  simp only [visitTail,List.forIn_nil,pure_bind]
  exact run

theorem FramedAt.finish (pos d : Nat) (x : sc.lookup "x" = some .int) :
    FramedAt pos d sc [] (returned pos) (xNames pos) :=
  FramedTail.finishName "x" pos d x

theorem FramedTail.cons {tail e w flat n} (x : Ident) (p pat stmt : Span)
    (tree : LocalTail.Operand e w flat n) (fuel : 6 * n ≤ d+24)
    (visible : ∀ u ∈ w.names, sc.lookup u.2 = some .int)
    (rest : FramedTail tail d ((x.text,.int)::sc) ss ps xs) :
    FramedTail tail d sc (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss)
      (ps ++ w.types) (xs ++ w.names) := by
  intro s h id st frame a live
  obtain ⟨before,after⟩ := a.split
  have first := bind_local x p pat stmt frame (d+24) tree before
    (fun u mem => live _ (mentioned (visible u mem))) fuel
  have next := after.afterNames w.names
  rw [Mixed.commute] at next
  obtain ⟨out,last⟩ := rest next (live.push x.text _ _ _ _)
  refine ⟨out,?_⟩
  rw [Mixed.write_append]
  unfold visitTail at last ⊢
  simp only [List.forIn_cons,StateT.run_bind,first,ok_bind]
  exact last

theorem FramedTail.block {tail} (run : FramedTail tail d sc ss ps xs) (outer : Span)
    (a : Slots s h id st ps) (live : Nested.Available (sc.map Prod.fst) [] st) :
    (stepBlockAt (d+29) (.mk ss tail outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st ps xs) := by
  obtain ⟨out,last⟩ := run a live
  rw [stepBlockAt]
  change (Check.scope (visitTail tail d id ss)).run st = _
  rw [arm_scope]
  unfold inScope at last
  rw [last]
  rfl

theorem FramedAt.cons {pos e w flat n} (x : Ident) (p pat stmt : Span)
    (tree : LocalTail.Operand e w flat n) (fuel : 6 * n ≤ d+24)
    (visible : ∀ u ∈ w.names, sc.lookup u.2 = some .int)
    (rest : FramedAt pos d ((x.text,.int)::sc) ss ps xs) :
    FramedAt pos d sc (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss)
      (ps ++ w.types) (xs ++ w.names) :=
  FramedTail.cons (tail := readX pos) x p pat stmt tree fuel visible rest

theorem FramedAt.block {pos} (run : FramedAt pos d sc ss ps xs) (outer : Span)
    (a : Slots s h id st ps) (live : Nested.Available (sc.map Prod.fst) [] st) :
    (stepBlockAt (d+29) (.mk ss (readX pos) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st ps xs) :=
  FramedTail.block (tail := readX pos) run outer a live

theorem Framed.finish (d : Nat) (x : sc.lookup "x" = some .int) :
    Framed d sc [] (returned 168) letNames :=
  FramedAt.finish 168 d x

theorem Framed.cons {e w flat n} (x : Ident) (p pat stmt : Span)
    (tree : LocalTail.Operand e w flat n) (fuel : 6 * n ≤ d+24)
    (visible : ∀ u ∈ w.names, sc.lookup u.2 = some .int)
    (rest : Framed d ((x.text,.int)::sc) ss ps xs) :
    Framed d sc (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss)
      (ps ++ w.types) (xs ++ w.names) :=
  FramedAt.cons (pos := 168) x p pat stmt tree fuel visible rest

theorem Framed.block (run : Framed d sc ss ps xs) (outer : Span)
    (a : Slots s h id st ps) (live : Nested.Available (sc.map Prod.fst) [] st) :
    (stepBlockAt (d+29) (.mk ss useX outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st ps xs) :=
  FramedAt.block (pos := 168) run outer a live

end Recording
end Pipeline.Surface.Tr.Fragment.Preservation.Cases
