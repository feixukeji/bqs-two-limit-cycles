import Perko.DPAssemblyCore
import Perko.DPRayEscape

namespace Perko.NormalForms

/-- Dickson–Perko's bounded quadratic classification, with explicit affine
coordinates and positive clock. The homogeneous part is classified after
centering at a finite equilibrium; an idempotent would force escape. -/
theorem dicksonPerko (s : System) (hq : s.quadratic) (hb : ForwardBounded s.field) :
    (∃ z, Equilibrium s.field z) ∧
    ((∃ p d e, p < 0 ∧ e ≤ 0 ∧ Nonempty (AffineTime s.field (formI p d e))) ∨
    (∃ p b e, p ≤ 0 ∧ e ≤ 0 ∧ p+e < 0 ∧ Nonempty (AffineTime s.field (formII p b e))) ∨
    (∃ p b d e c, |c| < 2 ∧
      (p < 0 ∨ (p = 0 ∧ d = 0) ∨ (p = 0 ∧ d ≠ 0 ∧ b = -d ∧ e+c*d ≤ 0)) ∧
      Nonempty (AffineTime s.field (formIII p b d e c)))) :=
  dicksonPerko_of_normalizedRayEscape Homogeneous.normalized_idempotent_escape s hq hb

/-- Reduce the remaining global theorem to the three-height case, using
internally proved counts for the two other Form III branches. -/
theorem conditional_reduction_with_direct_branches (hthree : ThreeHeightBound)
    (hp0 : ∀ d e c : ℝ, d ≠ 0 → e+c*d < 0 →
      AtMostOne (IsLimitCycle (formIII 0 (-d) d e c)))
    (hSmall : ∀ p b d e c : ℝ, p < 0 → |c| < 2 →
      AtMostTwo (Equilibrium (formIII p b d e c)) →
      AtMostOne (IsLimitCycle (formIII p b d e c))) : PerkoConjecture := by
  intro s hq hb
  obtain ⟨_,hforms⟩ := dicksonPerko s hq hb
  rcases hforms with ⟨p,d,e,hp,he',⟨h⟩⟩ |
    ⟨p,b,e,hp,he',hpe,⟨h⟩⟩ | ⟨p,b,d,e,c,hc,hcases,⟨h⟩⟩
  · apply h.count_le_two
    intro a _ _ ha _ _
    exact (formI_no_periodic p d e a ha.1).elim
  · apply h.count_le_two
    intro a _ _ ha _ _
    exact (formII_no_periodic p b e a ha.1).elim
  · rcases hcases with hp | ⟨rfl, rfl⟩ | ⟨rfl, hd, rfl, hE⟩
    · by_cases hsmall : AtMostTwo (Equilibrium (formIII p b d e c))
      · exact h.count_le_two (hSmall p b d e c hp hc hsmall).atMostTwo
      · have hq' : 0 < -p := neg_pos.2 hp
        apply h.count_le_two
        simpa only [neg_neg] using formIII_three_height hthree (-p) b d e c hq' hc
          (by simpa only [neg_neg] using hsmall)
    · apply h.count_le_two
      intro a _ _ ha _ _
      exact (formIII_p0_d0_no_cycle b e c a ha).elim
    · by_cases hz : e+c*d = 0
      · apply h.count_le_two
        intro a _ _ ha _ _
        exact (formIII_p0_shift_no_cycle d e c hz a ha).elim
      · exact h.count_le_two (hp0 d e c hd (lt_of_le_of_ne hE hz)).atMostTwo

end Perko.NormalForms
