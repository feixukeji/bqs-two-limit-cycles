import Perko.DPAssembly
import Perko.EdgeCases
import Perko.CGLREZero
import Perko.CGLREClassification
import Perko.CaseNine
import Perko.LargeBUniqueness
import Perko.SmallBOne
import Perko.FiniteCapCount
import Perko.CanonicalReturnCount

/-! End-to-end dependency boundary for Theorem 1.1. The propositions in
this file which are inputs are *not* declared as axioms or given by sorry. -/
namespace Perko
open Set Chart NormalForms Transport Residues

def InStandard (s j k η ξ : ℝ) (Γ : Set Plane) :=
  IsPeriodicOrbit (Standard.standardField s j k η ξ) Γ ∧ ∀ z ∈ Γ, s < z.1

/-- The residual B<Cθ² half of Theorem 6.2, at the original parameter quantifiers. -/
def SmallBTwo : Prop :=
  ∀ s j k η ξ : ℝ, 0 < s → 0 < j → 0 < k → s < η → η < ξ → ξ < 1 →
    residueB s j k η ξ < residueC s j k η ξ*(theta s j)^2 →
    AtMostTwo (InStandard s j k η ξ)

/-- Remaining B<Cθ² part of the counting component of Theorem 6.1. -/
def SmallBOne : Prop :=
  ∀ s j k η ξ : ℝ, 0 < s → 0 < j → 0 < k → s < η → η < 1 → 1 ≤ ξ →
    residueB s j k η ξ < residueC s j k η ξ*(theta s j)^2 →
    AtMostOne (InStandard s j k η ξ)

theorem standard_two (hsmall : SmallBTwo) {s j k η ξ : ℝ} (hs : 0 < s) (hj : 0 < j)
    (hk : 0 < k) (hη : s < η) (hξ : η < ξ) (h1 : ξ < 1) :
    AtMostTwo (InStandard s j k η ξ) := by
  by_cases h : residueB s j k η ξ < residueC s j k η ξ*(theta s j)^2
  · exact hsmall s j k η ξ hs hj hk hη hξ h1 h
  · intro A B C hA
    exact False.elim (Standard.noPeriodic_standard_largeB hs hj hk hη hξ h1
      (le_of_not_gt h) hA.2 hA.1)

theorem standard_to_original {q b d e c S B σ ℓ h r η ξ : ℝ} (row : Row d S B σ ℓ h r)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hℓh : ℓ < h) (hr : 0 < r) (hk : 0 ≤ σ*c)
    (hL : b-d-q*c = -(S+B)) (hD : -q*e-d*b = S*B)
    (hfac : ∀ z : ℝ, (σ*c)*z^2-(q/h)*z+(-σ*d*(e+c*d)/h^2) = (σ*c)*(z-η)*(z-ξ))
    (H : AtMostTwo (InStandard (ℓ/h) (r/h) (σ*c) η ξ)) :
    AtMostTwo (IsLimitCycle (formIII (-q) b d e c)) := by
  have hσ : σ ≠ 0 := by rcases row with t|t <;> rw [t.1] <;> norm_num
  let f := fun C : Set Plane => map e c d σ h '' C
  have hi : Function.Injective f := Set.image_injective.mpr (inj hσ (hℓ.trans hℓh).ne')
  have hf (C) (HC : IsLimitCycle (formIII (-q) b d e c) C) : InStandard (ℓ/h) (r/h) (σ*c) η ξ (f C) := by
    obtain ⟨hP,hR⟩ := interior_image row hq hℓ hℓh hr hk hL hD HC.1
    refine ⟨?_,hR⟩
    change IsPeriodicOrbit (lienard (normalRest (ℓ/h) (r/h))
      (fun z => (σ*c)*(z-η)*(z-ξ)/z^2)) (map e c d σ h '' C)
    simpa only [hfac] using hP
  intro X Y Z hX hY hZ
  rcases H _ _ _ (hf X hX) (hf Y hY) (hf Z hZ) with h|h|h
  · exact Or.inl (hi h)
  · exact Or.inr (Or.inl (hi h))
  · exact Or.inr (Or.inr (hi h))

theorem main_from_standard (W₂ : SmallBTwo) :
    PerkoConjecture := by
  apply conditional_reduction_with_direct_branches _
    (fun d e c hd hE => CGLRE.p0_count hd hE)
    (fun p b d e c hp hc hsmall => CGLRE.formIII_small_count hp hc hsmall)
  intro q b d e c S B hq hc hS hSB hL hD
  by_cases seam : d = 0 ∨ d = S ∨ d = B
  · exact EdgeCases.case11_original hq hS hSB hL hD seam
  by_cases ext : d < 0 ∨ B < d
  · exact EdgeCases.case12_original hq hS hSB hc ext hL hD
  have hd : 0 < d := lt_of_le_of_ne (le_of_not_gt (fun h => ext (Or.inl h))) (fun h => seam (Or.inl h.symm))
  have hdB : d < B := lt_of_le_of_ne (le_of_not_gt (fun h => ext (Or.inr h))) (fun h => seam (Or.inr (Or.inr h)))
  obtain ⟨σ,ℓ,h,r,row,hℓ,hℓh,hr⟩ := row_exists hS hSB hd hdB (fun h => seam (Or.inr (Or.inl h)))
  have hh := hℓ.trans hℓh
  rcases lt_trichotomy (σ*c) 0 with hk|hk|hk
  · have hsig : σ = 1 ∨ σ = -1 := row.elim (fun h => .inl h.1) (fun h => .inr h.1)
    have hneg : 0 < -σ*c := by linarith
    have hc2 : -σ*c < 2 := by rcases hsig with rfl|rfl <;> rcases abs_lt.mp hc with ⟨l,u⟩ <;> linarith
    by_cases hp : 0 < Section7.normalH (h/q) (ℓ/q) (r/q) (-σ*c)
    · exact original_case8 row hq hℓ hℓh hr hk hL hD hp
    have hm := le_of_not_gt hp
    by_cases ht : 0 < Section7.normalTB (h/q) (ℓ/q) (r/q) (-σ*c)
    · exact (CaseNine.original_case9 row hq hℓ hℓh hr hk hc hL hD hm ht).atMostTwo
    · intro A B C hA; exact (original_case10 row hq hℓ hℓh hr hk hc2.le hL hD hm (le_of_not_gt ht) A hA).elim
  · exact (case7_original row hq hℓ hℓh hr hk hL hD).atMostTwo
  · let m := q/h
    let w := -σ*d*(e+c*d)/h^2
    by_cases Hδ : 0 < m^2-4*(σ*c)*w
    · have hw : 0 < w := div_pos (row_w row hq hℓ hh hr hL hD) (sq_pos_of_pos hh)
      obtain ⟨η,ξ,hη,hξ,fac⟩ := Section7.quadratic_roots _ _ _ hk (div_pos hq hh) hw Hδ
      by_cases h2 : ξ ≤ ℓ/h
      · intro A B C hA; exact (original_cases124_no_periodic row hq hℓ hℓh hr hk hL hD
          (Or.inr ⟨η,ξ,hξ,fac,Or.inl h2⟩) A hA.1).elim
      by_cases h3 : η ≤ ℓ/h
      · exact (case3_original row hq hℓ hℓh hr hk hL hD h3 fac).atMostTwo
      by_cases h4 : 1 ≤ η
      · intro A B C hA; exact (original_cases124_no_periodic row hq hℓ hℓh hr hk hL hD
          (Or.inr ⟨η,ξ,hξ,fac,Or.inr h4⟩) A hA.1).elim
      apply standard_to_original row hq hℓ hℓh hr hk.le hL hD fac
      rcases lt_or_ge ξ 1 with H5|H6
      · exact standard_two W₂ (div_pos hℓ hh) (div_pos hr hh) hk (lt_of_not_ge h3) hξ H5
      · exact (Standard.atMostOne_standard_of_actual_section (div_pos hℓ hh) (div_pos hr hh)
          hk (lt_of_not_ge h3) (lt_of_not_ge h4) H6).atMostTwo
    · intro A B C hA; exact (original_cases124_no_periodic row hq hℓ hℓh hr hk hL hD
        (Or.inl (le_of_not_gt Hδ)) A hA.1).elim
/-- Theorem 6.1, counting component, over the full well including ξ=1. -/
theorem normalized_one {s j k η ξ : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hη1 : η < 1) (hξ : 1 ≤ ξ) : AtMostOne (InStandard s j k η ξ) := by
  exact Standard.atMostOne_standard_of_actual_section hs hj hk hη hη1 hξ

/-- All analytic and geometric counting is discharged once the local
physical section germs are identified with the canonical axis witnesses. -/
theorem main_from_canonical_witnesses
    (localCharts : ∀ s j k η ξ : ℝ, 0 < s → 0 < j → 0 < k → s < η → η < ξ → ξ < 1 →
      residueB s j k η ξ < residueC s j k η ξ*(theta s j)^2 →
      Standard.CanonicalWitnessSupply s j k η ξ) : PerkoConjecture := by
  apply main_from_standard
  intro s j k η ξ hs hj hk hη hξ h1 hδ
  exact Standard.smallB_two_of_canonical_supply hs hj hk hη hξ h1 hδ
    (localCharts _ _ _ _ _ hs hj hk hη hξ h1 hδ)
end Perko
