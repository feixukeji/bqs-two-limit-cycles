import Perko.FormIIIBounded
import Perko.SharpnessIsolation

namespace Perko

/-- A concrete quadratic witness attains two isolated periodic orbits.
The two local trapping regions use exact rational polynomial bounds.
The forward boundedness follows from a global proper Lyapunov barrier. -/
theorem perko_two_cycle_example :
    ∃ s : System, s.quadratic ∧ ForwardBounded s.field ∧
      ∃ C D : Set Plane, IsLimitCycle s.field C ∧ IsLimitCycle s.field D ∧ C ≠ D := by
  apply SharpnessWitness.exists_quadratic_two_isolated
  exact NormalForms.formIII_forwardBounded_of_strict (q := 1) (by norm_num)
    (by norm_num [SharpnessWitness.c,SharpnessWitness.eps])

/-- The lower bound cannot be strengthened to one, independently of the
new upper bound. -/
theorem not_universal_at_most_one :
    ¬(∀ s : System, s.quadratic → ForwardBounded s.field → AtMostOne (IsLimitCycle s.field)) := by
  obtain ⟨s,hs,hb,C,D,hC,hD,hne⟩ := perko_two_cycle_example
  exact fun H => hne (H s hs hb C D hC hD)

/-- Once the global upper bound is available, the example attains
exactly two: all its geometric cycles are precisely the two displayed. -/
theorem sharp_from_upper (upper : PerkoConjecture) :
    ∃ s : System, s.quadratic ∧ ForwardBounded s.field ∧
      ∃ C D : Set Plane, C ≠ D ∧ ∀ E : Set Plane, IsLimitCycle s.field E ↔ E=C ∨ E=D := by
  obtain ⟨s,hs,hb,C,D,hC,hD,hne⟩ := perko_two_cycle_example
  refine ⟨s,hs,hb,C,D,hne,fun E => ⟨?_,?_⟩⟩
  · intro hE
    rcases upper s hs hb C D E hC hD hE with h|h|h
    · exact (hne h).elim
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (rfl|rfl); exact hC; exact hD
end Perko
