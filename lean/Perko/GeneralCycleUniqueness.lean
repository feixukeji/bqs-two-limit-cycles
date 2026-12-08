import Perko.MatchingGeometry
import Perko.Divergence
namespace Perko.Standard
open Set Filter MeasureTheory
noncomputable section

/-- The unrestricted planar-flow claim of the previous release, kept as a
proposition for comparison only. No proof of this fully general form is
claimed. For the actual single-well fields the proved replacement is
`Setup.atMostOne_of_negative_divergence` in GlobalReturnCount. -/
def ClassicalSingleEquilibriumCountStatement : Prop :=
  ∀ (X : Field) (l : ℝ), ContDiffOn ℝ 1 X (InStrip (Ioi l)) →
    (∃! e : Plane, e ∈ InStrip (Ioi l) ∧ X e = 0) →
    (∀ C, IsPeriodicOrbit X C → C ⊆ InStrip (Ioi l) →
      ∃ (γ : ℝ → Plane) (t₀ T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
        Solves X γ ∧ range γ = C ∧ (∫ t in t₀..t₀+T, divergence X (γ t)) < 0) →
    AtMostOne (fun C => IsPeriodicOrbit X C ∧ C ⊆ InStrip (Ioi l))

end
end Perko.Standard
