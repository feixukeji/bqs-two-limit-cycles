import Perko.CanonicalAxisWitness
import Perko.FiniteCapCount
import Perko.AxisContinuity

/-! Assemble the true compact physical lift, nearby axis hit germs,
positive canonical agreement, and actual width witness. -/

namespace Perko.Standard

open Perko.StandardAnalyticFlow Perko.Residues
open Set Filter
open scoped Topology ContDiff

/-- Exact geometry-side interface for nearby positive-base endpoint
agreement of a true physical half-trajectory. -/
def PositiveCanonicalHitAgreement (s j k η ξ : ℝ) : Prop :=
  ∀ zCap : ℝ, s < zCap → ∀ side : Bool, (if side then 1 < zCap else zCap < 1) →
  let V := potentialV s j
  let φ := profile (fun z => -primitiveF k η ξ z) V (Ioi s) side
  let Z := branchInverse V (Ioi s) side
  ∀ (u : ℝ → ℝ) (t a b p0 : ℝ), t∈Ioo 0 (V zCap) →
    IsAxisArch φ u t a b → s<p0 → (if side then 1<p0 else p0<1) → V p0=t →
    ∀ (T : TimedAxisArc s j k η ξ a b p0 (Z ∘ u)) (G : PhysicalAxisGerms T),
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ q in 𝓝 (Z h,p0),
        G.lower.ordinate q=finiteLower φ (V q.1) (V q.2) ∧
        G.upper.ordinate q=finiteUpper φ (V q.1) (V q.2)

/-- All analytic and physical steps of the actual canonical supply.
The two geometry ingredients are the true axis order and positive
endpoint agreement. -/
theorem canonicalWitnessSupply_of_physical_agreement
    {s j k η ξ : ℝ} (hs : 0<s) (hs1 : s<1) (hj : 0<j)
    (hInj : ∀ zCap : ℝ, s<zCap → ∀ side : Bool, (if side then 1<zCap else zCap<1) →
      let φ := profile (fun z => -primitiveF k η ξ z) (potentialV s j) (Ioi s) side
      InjOn (axisHalfWidth φ) (transverseTops φ (potentialV s j zCap)))
    (hAgree : PositiveCanonicalHitAgreement s j k η ξ) :
    CanonicalWitnessSupply s j k η ξ := by
  intro zCap hz side hSide V φ M r hr
  obtain ⟨t,ht,hrt⟩ := hr
  have ht' : t ∈ Ioo 0 (V zCap) := ht.1
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj false
  obtain ⟨Ω,hΩ,hCover,hAnalytic⟩ := normalized_profile_open_of_top
    (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side false hSide
  have hφ : ContDiffOn ℝ 1 φ (Ioo 0 (V zCap)) :=
    (hAnalytic.of_le (by norm_num)).mono (fun _ h => hCover ⟨h.1,h.2.le⟩)
  have hφc : ContinuousOn φ (Icc 0 t) :=
    normalized_profile_contAtAxis (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side false hSide ht'
  have hφ0 : φ 0=0 := S.profile_zero side
  obtain ⟨u,hArc⟩ := axis_arch_from_transverse hφ ht' hφc hφ0 ht.2.1 ht.2.2
  obtain ⟨p0,hp,hpSide,hVp,⟨T⟩⟩ := lift_standard_axis_arch hs hs1 hj hz side hSide ht'.2 hArc
  let Z := branchInverse V (Ioi s) side
  have hEnds : (Z ∘ u) (axisLower φ t)=1 ∧ (Z ∘ u) (axisUpper φ t)=1 := by
    have h := S.branchInverse_of_one side
    change Z 0=1 at h
    simp only [Function.comp_apply,hArc.lower,hArc.upper,h,and_self]
  have hg : g s j p0≠0 := by
    cases side
    · exact (S.gLeft p0 hp hpSide).ne
    · exact (S.gRight p0 hp hpSide).ne'
  obtain ⟨G⟩ := axis_germs_of_timed_arc T hs ht.2.1 ht.2.2 hEnds hg
  have hMatch := hAgree zCap hz side hSide u t (axisLower φ t) (axisUpper φ t) p0
    ht' hArc hp hpSide hVp T G
  have Ht : potentialV s j p0 ∈ Ioo 0 (potentialV s j zCap) := by rw [hVp]; exact ht'
  have H := canonical_witness_from_positive_hit_germs hs hs1 hj hz side hSide
    (hs.trans hp) Ht G.lower.ordinateReg G.upper.ordinateReg
    (by rw [G.lowerEq]; exact ht.2.1) (by rw [G.upperEq]; exact ht.2.2)
    G.width (hInj zCap hz side hSide) hMatch
  change Nonempty (NormalizedAxisWitness s j k η ξ side M (deriv M)
    (axisHalfWidth φ (potentialV s j p0))) at H
  rw [hVp,hrt] at H
  exact H


/-- Genuine canonical witness supply for all finite normalized caps, in
the original time. This is the geometric input to the small-B count. -/
theorem canonicalWitnessSupply
    {s j k η ξ : ℝ} (hs : 0<s) (hs1 : s<1) (hj : 0<j) :
    CanonicalWitnessSupply s j k η ξ := by
  apply canonicalWitnessSupply_of_physical_agreement hs hs1 hj
  · intro zCap hz side hSide
    exact ((normalized_axis_domain (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz
      side false hSide).2.2.2.2.1).injOn
  · intro zCap hz side hSide V φ Z u t a b p0 ht hArc hp hpSide hVp T G
    exact physical_hits_eventually_canonical hs hs1 hj hz side hSide ht.2
      hp hpSide hVp hArc T G.lower G.upper G.initial G.actual G.analytic_at G.ode


/-- The small-B case of W2 for the original standard field. -/
theorem normalized_smallB_two
    {s j k η ξ : ℝ} (hs : 0<s) (hj : 0<j) (hk : 0<k)
    (hη : s<η) (hξ : η<ξ) (h1 : ξ<1)
    (hδ : residueB s j k η ξ < residueC s j k η ξ * (theta s j)^2) :
    AtMostTwo (fun C => IsPeriodicOrbit (standardField s j k η ξ) C ∧ C ⊆ InStrip (Ioi s)) :=
  smallB_two_of_canonical_supply hs hj hk hη hξ h1 hδ
    (canonicalWitnessSupply hs (hη.trans (hξ.trans h1)) hj)

end Perko.Standard
