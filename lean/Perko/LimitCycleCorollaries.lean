import Perko.Paper
namespace Perko
open Set

/-- For Theorem 6.1: uniqueness of all geometric orbits in the *open*
well gives isolation among periodic orbits of the ambient plane. -/
theorem standard_unique_cycle_is_limit_cycle {s j k η ξ : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hk : 0 < k) (hη : s < η)
    (hη1 : η < 1) (hξ : 1 ≤ ξ) {C : Set Plane} (hC : InStandard s j k η ξ C) :
    IsLimitCycle (Standard.standardField s j k η ξ) C := by
  let U : Set Plane := {z | s < z.1}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_fst
  refine ⟨hC.1, U, ho, fun z hz => hC.2 z hz, ?_⟩
  intro D hD hU
  exact normalized_one hs hj hk hη hη1 hξ D C ⟨hD,fun z hz => hU hz⟩ hC

/-- Cardinal-number sharpness, with the same `encard` used for the
universal upper bound (no finite-set side hypothesis). -/
theorem sharpness_encard :
    ∃ s : System, s.quadratic ∧ ForwardBounded s.field ∧
      ({C : Set Plane | IsLimitCycle s.field C} : Set (Set Plane)).encard = 2 := by
  obtain ⟨s,hs,hb,A,B,hn,hh⟩ := sharpness
  have hset : {C : Set Plane | IsLimitCycle s.field C} = {A,B} := by
    ext C; simpa only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff] using hh C
  refine ⟨s,hs,hb,?_⟩
  rw [hset,encard_insert_of_notMem (show A ∉ ({B} : Set (Set Plane)) from hn),encard_singleton]
  norm_num
end Perko
