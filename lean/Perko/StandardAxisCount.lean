import Perko.AtlasResidues
import Perko.MatchingAxisWitness

/-! Analytic small-B assembly in the standard normalized variables. The
remaining data here describe actual geometric patches and their common
interval; every curvature sign is deduced from the rational profiles. -/

namespace Perko

open Perko.Standard Perko.Residues
open Set Filter
open scoped Topology

structure NormalizedAxisWitness (s j k η ξ : ℝ) (right : Bool) (M v : ℝ → ℝ) (r : ℝ) where
  axis : CommonAxisWitness M v r
  X : ℝ → ℝ
  xDom : ∀ u ∈ Ioo 0 axis.cap, 0 < X u ∧ X u < 1
  xSide : ∀ u ∈ Ioo 0 axis.cap, if right then theta s j < X u else X u < theta s j
  xCont : ∀ u ∈ Ioo 0 axis.cap, ContinuousAt X u
  inverse : ∀ u ∈ Ioo 0 axis.cap, potentialV s j (zOf s j (X u))=u
  profile : ∀ u ∈ Ioo 0 axis.cap, axis.atlas.profile u = -primitiveF k η ξ (zOf s j (X u))

namespace NormalizedAxisWitness
variable {s j k η ξ r : ℝ} {right : Bool} {M v : ℝ → ℝ}
  (A : NormalizedAxisWitness s j k η ξ right M v r)

theorem curvature_signs (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hξ : η < ξ) (h1 : ξ < 1)
    (hδ : residueB s j k η ξ < residueC s j k η ξ * (theta s j)^2) :
    ∀ u ∈ Ioo 0 A.axis.cap,
      if right then 0 < A.axis.atlas.q u ∧ A.axis.atlas.dq u < 0
      else 0 ≤ A.axis.atlas.q u → 0 < A.axis.atlas.dq u := by
  have hSide (u : ℝ) (hu : u ∈ Ioo 0 A.axis.cap) : A.X u ≠ theta s j := by
    have h := A.xSide u hu
    cases right
    · exact h.ne
    · exact h.ne'
  have h := A.axis.atlas.standard_curvature_signs A.X hs hj hk hη hξ h1 hδ
    (fun u hu => ⟨(A.xDom u hu).1,(A.xDom u hu).2,hSide u hu⟩)
    A.xCont A.inverse A.profile
  intro u hu
  cases right
  · exact (h u hu).2 (A.xSide u hu)
  · exact (h u hu).1 (A.xSide u hu)

end NormalizedAxisWitness


noncomputable def normalizedAxisWitness_of_potential_inverse
    {s j k η ξ r : ℝ} {right : Bool} {M v : ℝ → ℝ}
    (A : CommonAxisWitness M v r) (z : ℝ → ℝ) (hs : 0 < s) (hj : 0 < j)
    (hDom : ∀ u ∈ Ioo 0 A.cap, s < z u)
    (hSide : ∀ u ∈ Ioo 0 A.cap, if right then 1 < z u else z u < 1)
    (hZ : ∀ u ∈ Ioo 0 A.cap, ContinuousAt z u)
    (hInv : ∀ u ∈ Ioo 0 A.cap, potentialV s j (z u)=u)
    (hProf : ∀ u ∈ Ioo 0 A.cap, A.atlas.profile u = -primitiveF k η ξ (z u)) :
    NormalizedAxisWitness s j k η ξ right M v r := by
  let X (u : ℝ) := (z u-s)/(z u+j)
  have J (u : ℝ) (hu : u ∈ Ioo 0 A.cap) : 0 < z u+j := add_pos (hs.trans (hDom u hu)) hj
  have xd (u : ℝ) (hu : u ∈ Ioo 0 A.cap) : 0 < X u ∧ X u < 1 := by
    refine ⟨div_pos (sub_pos.mpr (hDom u hu)) (J u hu),?_⟩
    dsimp [X]
    rw [div_lt_one (J u hu)]
    linarith
  have hz (u : ℝ) (hu : u ∈ Ioo 0 A.cap) : zOf s j (X u)=z u := by
    have hX : 1-X u ≠ 0 := (sub_pos.mpr (xd u hu).2).ne'
    apply (div_eq_iff hX).mpr
    dsimp only [X]
    field_simp [(J u hu).ne']
    ring
  refine
    { axis := A
      X := X
      xDom := xd
      xSide := ?_
      xCont := ?_
      inverse := ?_
      profile := ?_ }
  · intro u hu
    have h : X u-theta s j = (s+j)*(z u-1)/((z u+j)*(1+j)) := by
      unfold theta
      dsimp only [X]
      field_simp [(J u hu).ne', (show 0 < 1+j by positivity).ne']
      ring
    have hDen : 0 < (z u+j)*(1+j) := by have hh := J u hu; positivity
    have hSJ : 0 < s+j := add_pos hs hj
    cases right
    · have hQ : X u-theta s j < 0 := by
        rw [h]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hSJ (sub_neg.mpr (hSide u hu))) hDen
      exact sub_neg.mp hQ
    · have hQ : 0 < X u-theta s j := by
        rw [h]
        exact div_pos (mul_pos hSJ (sub_pos.mpr (hSide u hu))) hDen
      exact sub_pos.mp hQ
  · intro u hu
    exact ((hZ u hu).sub continuousAt_const).div ((hZ u hu).add continuousAt_const) (J u hu).ne'
  · intro u hu
    rw [hz u hu]
    exact hInv u hu
  · intro u hu
    rw [hz u hu]
    exact hProf u hu

/-- W2's small-B bound from an interval of common actual half-widths,
with geometric normalized axis witnesses at each width. -/
theorem normalized_smallB_count_from_axis_witnesses {I : Set ℝ} (hI : OrdConnected I) (ho : IsOpen I)
    {s j k η ξ : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : 0 < k)
    (hη : s < η) (hξ : η < ξ) (h1 : ξ < 1)
    (hδ : residueB s j k η ξ < residueC s j k η ξ * (theta s j)^2)
    {P M vp vm : ℝ → ℝ}
    (right : ∀ r ∈ I, NormalizedAxisWitness s j k η ξ true P vp r)
    (left : ∀ r ∈ I, NormalizedAxisWitness s j k η ξ false M vm r) :
    AtMostTwo (fun r => r ∈ I ∧ P r=M r) := by
  apply count_two_from_axis_witnesses hI ho (fun r hr => (right r hr).axis)
    (fun r hr => (left r hr).axis)
  · intro r hr u hu
    exact ((right r hr).curvature_signs hs hj hk hη hξ h1 hδ u hu).1
  · intro r hr u hu
    exact ((right r hr).curvature_signs hs hj hk hη hξ h1 hδ u hu).2
  · intro r hr u hu
    exact (left r hr).curvature_signs hs hj hk hη hξ h1 hδ u hu

end Perko
