import Perko.PositiveFitAtlas
import Perko.StandardAnalyticFlow

/-! Connect the actual q and q' in the positive atlas to the rational
standard profiles of §6, without taking their signs as new assumptions. -/

namespace Perko.ArcComparison.PositiveFitAtlas

open Perko.Standard Perko.Residues
open Filter Set
open scoped Topology

/-- Pull all small-B curvature signs back to the actual Liénard profile.
The coordinates X are the fractional-linear images of the genuine
inverse potential branch on the stated finite height interval. -/
theorem standard_curvature_signs
    {cap s j k η ξ : ℝ} (A : PositiveFitAtlas cap) (X : ℝ → ℝ)
    (hs : 0 < s) (hj : 0 < j) (hk : 0 < k) (hη : s < η)
    (hξ : η < ξ) (h1 : ξ < 1)
    (hδ : residueB s j k η ξ < residueC s j k η ξ*(theta s j)^2)
    (hXdom : ∀ u ∈ Ioo 0 cap, 0 < X u ∧ X u < 1 ∧ X u ≠ theta s j)
    (hXcont : ∀ u ∈ Ioo 0 cap, ContinuousAt X u)
    (hInv : ∀ u ∈ Ioo 0 cap, potentialV s j (zOf s j (X u)) = u)
    (hφ : ∀ u ∈ Ioo 0 cap, A.profile u = -primitiveF k η ξ (zOf s j (X u))) :
    ∀ u ∈ Ioo 0 cap,
      (theta s j < X u → 0 < A.q u ∧ A.dq u < 0) ∧
      (X u < theta s j → 0 ≤ A.q u → 0 < A.dq u) := by
  let a := residueA s j k η ξ
  let b := residueB s j k η ξ
  let c := residueC s j k η ξ
  let θ := theta s j
  let r (u : ℝ) := -Rx s j θ a b c (X u)
  let Q := Qv s j θ (a*((s+j)/(1+j))^2) c (c*θ^2-b)
  have hs1 : s < 1 := hη.trans (hξ.trans h1)
  have hθ := theta_pos hs1 hj
  have eInv (u : ℝ) (hu : u ∈ Ioo 0 cap) :
      ∀ᶠ v in 𝓝 u, potentialV s j (zOf s j (X v))=v := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact hInv v hv
  have hz (u : ℝ) (hu : u ∈ Ioo 0 cap) : 0 < zOf s j (X u) := by
    have ⟨h0,h1,_⟩ := hXdom u hu
    unfold zOf
    positivity
  have hslope (u : ℝ) (hu : u ∈ Ioo 0 cap) : A.chart.slope u=r u := by
    have ⟨h0,hX1,hne⟩ := hXdom u hu
    have hD := hasDerivAt_actual_profile (k := k) (η := η) (ξ := ξ) hs hs1 hj h0 hX1 hne
      (potentialV_deriv (hz u hu)) (primitiveF_deriv (hz u hu)) (hXcont u hu) (eInv u hu)
    have he : A.profile =ᶠ[𝓝 u] (fun v => -primitiveF k η ξ (zOf s j (X v))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
      exact hφ v hv
    exact (A.profileDer u hu).unique (hD.congr_of_eventuallyEq he)
  have hQeq (u : ℝ) (hu : u ∈ Ioo 0 cap) : A.q u=Q (X u) := by
    have ⟨h0,hX1,hne⟩ := hXdom u hu
    have hx := hasDerivAt_branch hs hj h0 hX1 hne (potentialV_deriv (hz u hu))
      (hXcont u hu) (eInv u hu)
    have hD := hasDerivAt_minus_Rx_along_branch (A := a) (B := b) (C := c) hs hj h0 hX1 hθ hne hx
    have he : A.chart.slope =ᶠ[𝓝 u] r := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
      exact hslope v hv
    exact (A.slopeDer u hu).unique (hD.congr_of_eventuallyEq he)
  intro u hu
  have he : A.q =ᶠ[𝓝 u] Q ∘ X := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact hQeq v hv
  have hD : A.dq u=deriv (Q ∘ X) u := (A.qDer u hu).deriv.symm.trans he.deriv_eq
  have ⟨h0,hX1,hne⟩ := hXdom u hu
  have hh := branch_curvature_signs (V := potentialV s j) hs hj hk hη hξ h1 hδ
    h0 hX1 hne (potentialV_deriv (hz u hu)) (hXcont u hu) (eInv u hu)
  rw [hQeq u hu,hD]
  exact hh

end Perko.ArcComparison.PositiveFitAtlas
