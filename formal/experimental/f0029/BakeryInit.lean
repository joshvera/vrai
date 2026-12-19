import BakeryLocal

namespace F0029.Cohort.Bakery
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def procs := [Val.int 1,.int 2]
def nums := [Val.int 0,.int 1,.int 2]
def flags := [Val.bool false,.bool true]
def phases := [Pc.ncs,.e1,.e2,.e3,.e4,.w1,.w2,.cs,.exit]
def draw (vs : List Val) := sortVals (mapsVals procs (canonSet vs))

-- Expose just the collectors and the final require. Do not reduce the
-- closed initial list or materialize the Cartesian product.
theorem initial : tickets.source.initial =
    collect (fun n => collect (fun f => collect (fun u => collect (fun h =>
      collect (fun q => collect (fun p =>
        let v := raw n f u h q p
        reqR (test v) ([v],false)) (draw (phases.map tag))) (draw procs))
          (draw nums)) (draw (powersetVals procs))) (draw flags)) (draw nums) := by
  kernel_rfl

theorem pair_draw {vs v} (h : v ∈ draw vs) :
    ∃ x ∈ vs, ∃ y ∈ vs, v = Draws.pairMap x y := by
  obtain ⟨es,rfl,keys,vals⟩ := mem_mapsVals.mp (mem_sortVals.mp h)
  simp only [procs,mapDomain,List.map_eq_cons_iff,List.map_eq_nil_iff] at keys
  obtain ⟨⟨a,x⟩,_,rfl,rfl,⟨b,y⟩,_,rfl,rfl,rfl⟩ := keys
  exact ⟨x,mem_canonSet.mp (vals _ List.mem_cons_self),
    y,mem_canonSet.mp (vals _ (List.mem_cons_of_mem _ List.mem_cons_self)),rfl⟩

theorem int_draw {v} (h : v ∈ nums) :
    ∃ n : Int, v = .int n ∧ 0 ≤ n ∧ n ≤ 2 := by
  simp [nums] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨0,rfl,by decide⟩
  · exact ⟨1,rfl,by decide⟩
  · exact ⟨2,rfl,by decide⟩

theorem set_draw (i : Bool) {v} (h : v ∈ powersetVals procs) :
    ∃ x y, v = todo i ⟨0,false,x,y,0,false,.ncs⟩ := by
  change v ∈ [Val.set [],.set [.int 1],.set [.int 2],.set procs] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨false,false,rfl⟩
  · exact ⟨!i,i,by cases i <;> rfl⟩
  · exact ⟨i,!i,by cases i <;> rfl⟩
  · exact ⟨true,true,rfl⟩

theorem cell_draw (i : Bool) {n f u h q p} (hn : n ∈ nums) (hf : f ∈ flags)
    (hu : u ∈ powersetVals procs) (hh : h ∈ nums) (hq : q ∈ procs) (hp : p ∈ phases.map tag) :
    ∃ a : Cell, bounds a ∧ n = .int a.num ∧ f = .bool a.flag ∧ u = todo i a ∧
      h = .int a.high ∧ q = target i a ∧ p = tag a.pc := by
  obtain ⟨num,rfl,lo,hi⟩ := int_draw hn
  obtain ⟨high,rfl,lo',hi'⟩ := int_draw hh
  obtain ⟨x,y,rfl⟩ := set_draw i hu
  obtain ⟨pc,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨flag,rfl⟩ : ∃ b, f = Val.bool b := by
    simp [flags] at hf
    rcases hf with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain ⟨other,rfl⟩ : ∃ b : Bool, q = if b then proc (!i) else proc i := by
    simp [procs] at hq
    rcases hq with rfl | rfl
    · exact ⟨i,by cases i <;> rfl⟩
    · exact ⟨!i,by cases i <;> rfl⟩
  exact ⟨⟨num,flag,x,y,high,other,pc⟩,⟨lo,hi,lo',hi'⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem starts : AllResults Valid tickets.source.initial := by
  rw [initial]
  refine .over fun n hn => .over fun f hf => .over fun u hu =>
    .over fun h hh => .over fun q hq => .over fun p hp => ?_
  obtain ⟨_,n₁,_,n₂,rfl⟩ := pair_draw hn
  obtain ⟨_,f₁,_,f₂,rfl⟩ := pair_draw hf
  obtain ⟨_,u₁,_,u₂,rfl⟩ := pair_draw hu
  obtain ⟨_,h₁,_,h₂,rfl⟩ := pair_draw hh
  obtain ⟨_,q₁,_,q₂,rfl⟩ := pair_draw hq
  obtain ⟨_,p₁,_,p₂,rfl⟩ := pair_draw hp
  obtain ⟨a,ha,rfl,rfl,rfl,rfl,rfl,rfl⟩ := cell_draw false n₁ f₁ u₁ h₁ q₁ p₁
  obtain ⟨b,hb,rfl,rfl,rfl,rfl,rfl,rfl⟩ := cell_draw true n₂ f₂ u₂ h₂ q₂ p₂
  change AllResults Valid (reqR (test (state a b)) ([state a b],false))
  rw [filter_eq]
  apply AllResults.guard
  intro ok
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
  exact .give ⟨a,b,⟨ha,hb,l,r⟩,rfl⟩

#print axioms starts
end F0029.Cohort.Bakery
