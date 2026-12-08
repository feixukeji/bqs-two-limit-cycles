import Perko.Main
import Perko.CanonicalWitnessAssembly
import Perko.Counts
import Perko.Sharpness
import Perko.StandardMultiplier

/-! User-facing statements. For comparison with the manuscript, see
`Dynamics.lean` for the definitions and `Main.lean` for the twelve cases. -/
namespace Perko

/-- Theorem 6.2 (count of all geometric periodic orbits in the open well). -/
theorem theorem6_2 {s j k η ξ : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hξ : η < ξ) (h1 : ξ < 1) :
    AtMostTwo (InStandard s j k η ξ) := by
  apply standard_two _ hs hj hk hη hξ h1
  intro s j k η ξ hs hj hk hη hξ h1 hsmall
  exact Standard.smallB_two_of_canonical_supply hs hj hk hη hξ h1 hsmall
    (Standard.canonicalWitnessSupply hs (hη.trans (hξ.trans h1)) hj)

/-- Sun–Li–Xia, Theorem 1.1. This theorem has no mathematical premise
other than those in the definition of a bounded plane quadratic system. -/
theorem theorem1_1 : PerkoConjecture := by
  apply main_from_standard
  intro s j k η ξ hs hj hk hη hξ h1 hsmall
  exact Standard.normalized_smallB_two hs hj hk hη hξ h1 hsmall

/-- The geometric cardinal bound in standard mathlib notation. -/
theorem limitCycles_encard_le_two (s : System) (degree : s.quadratic) (bounded : ForwardBounded s.field) :
    ({C : Set Plane | IsLimitCycle s.field C} : Set (Set Plane)).encard ≤ 2 :=
  (atMostTwo_iff_encard_le_two _).mp (theorem1_1 s degree bounded)

/-- The last assertion on p.1: the maximum two is attained. -/
theorem sharpness :
    ∃ s : System, s.quadratic ∧ ForwardBounded s.field ∧
      ∃ C D : Set Plane, C ≠ D ∧ ∀ E : Set Plane, IsLimitCycle s.field E ↔ E=C ∨ E=D :=
  sharp_from_upper theorem1_1

end Perko
