import Perko.Paper

/-! Independent restatement of Theorem 1.1 using Mathlib notions only,
closed by `Perko.limitCycles_encard_le_two`. -/
namespace IndepCheck

/-- Range of a nonconstant periodic solution, as a set. -/
def PeriodicOrbit (X : ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ (∀ t, γ (t + T) = γ t) ∧
    (∀ t, HasDerivAt γ (X (γ t)) t) ∧ (∃ t, γ t ≠ γ 0) ∧ Set.range γ = C

/-- Periodic orbit having an open neighbourhood containing no other periodic orbit. -/
def LimitCycle (X : ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  PeriodicOrbit X C ∧ ∃ U : Set (ℝ × ℝ), IsOpen U ∧ C ⊆ U ∧
    ∀ D, PeriodicOrbit X D → D ⊆ U → D = C

theorem perko
    (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℝ)
    (X : ℝ × ℝ → ℝ × ℝ)
    (hX : ∀ z : ℝ × ℝ, X z =
      (a0 + a1*z.1 + a2*z.2 + a3*z.1^2 + a4*z.1*z.2 + a5*z.2^2,
       b0 + b1*z.1 + b2*z.2 + b3*z.1^2 + b4*z.1*z.2 + b5*z.2^2))
    (hdeg : (a3 ≠ 0 ∨ a4 ≠ 0 ∨ a5 ≠ 0) ∨ (b3 ≠ 0 ∨ b4 ≠ 0 ∨ b5 ≠ 0))
    (hbdd : ∀ z : ℝ × ℝ,
      (∃ γ : ℝ → ℝ × ℝ, γ 0 = z ∧ ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt γ (X (γ t)) (Set.Ici 0) t) ∧
      ∀ γ : ℝ → ℝ × ℝ, (γ 0 = z ∧ ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt γ (X (γ t)) (Set.Ici 0) t) →
        ∃ R : ℝ, ∀ t : ℝ, 0 ≤ t → ‖γ t‖ ≤ R) :
    {C : Set (ℝ × ℝ) | LimitCycle X C}.encard ≤ 2 := by
  obtain rfl : X = Perko.System.field ⟨⟨a0, a1, a2, a3, a4, a5⟩, ⟨b0, b1, b2, b3, b4, b5⟩⟩ :=
    funext hX
  exact Perko.limitCycles_encard_le_two _ hdeg hbdd

end IndepCheck

#print axioms IndepCheck.perko
#print axioms Perko.theorem1_1
#print axioms Perko.theorem6_2
#print axioms Perko.Standard.theorem6_1
#print axioms Perko.sharpness
