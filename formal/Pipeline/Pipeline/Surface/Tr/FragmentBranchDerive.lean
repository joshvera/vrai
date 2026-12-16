import Pipeline.Surface.Tr.FragmentBranchSyntax

/-! # Experimental F0019 / #248, deriving both block traces from source inference -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Branch
open _root_.Surface Variant

/-- Induct on source depth, using the same statement induction in both
branches. A variant block descends one tree level. An integer block
retains its enclosing tree for any variant initializer in its prefix.
This is why the trace index can be larger than the source depth. -/
theorem classified_traces (h : Header) (s : Schema) (d k : Nat) (room : d ≤ k) :
    Numbers (Classified h .number) h s d (Tree true s k false) ∧
    Tags (Classified h .variant) h s d k := by
  induction d generalizing k with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ bad; contradiction
    · intro _ _ _ _ _ _ _ _ bad; contradiction
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      constructor
      · intro ns env u i ag form init
        rcases class_cases form with b | ⟨ss,t,p,sp,ys,rfl,seen,last⟩
        · exact basic ag b init
        obtain ⟨num,tag⟩ := ih (k+1) (by omega)
        exact number_block num (fun a inner read => tag (sel := false) a inner read rfl)
          ag (prefix_series seen last) init
      · intro ns env e t want sel a form run ctx
        rcases class_cases form with path | ⟨ss,tail,p,sp,ys,rfl,seen,last⟩
        · exact path_tags a path run ctx
        obtain ⟨num,tag⟩ := ih k (by omega)
        exact tag_block num tag a (prefix_series seen last) run ctx

theorem schedule_recognized {g : Graph} {m : String} {src : Source} {f : SourceFile} {h : Header}
    (v : Valid g m src) (hf : g.files = [f]) (mem : h ∈ f.ast.items.flatMap headers)
    (ok : recognized h = true) : ∃ ps ws, Schedule src.layout h ps ws :=
  scheduleBy v hf mem (classified_traces h src.layout 16 16 (Nat.le_refl _)).1
    (classified_traces h src.layout 16 16 (Nat.le_refl _)).2
    (classified_traces h src.layout 15 15 (Nat.le_refl _)).2 (recognized_series ok)

end Pipeline.Surface.Tr.Fragment.TypedChain.Branch
