import Perko.CanonicalAxisEndGerms
import Perko.PhysicalCanonicalAgreement

/-! Convert the analytic physical endpoint germs into the real
canonical axis fit witness. Positive-base agreement, even with
shrinking local neighborhoods, determines the axis germ by the
analytic identity theorem in the physical peak parameter. -/

namespace Perko.StandardAnalyticFlow

open Perko.Standard Perko.Residues ArcComparison
open Set Filter
open scoped Topology ContDiff

/-- The standard normalized witness after proving positive-base
endpoint germs for the actual physical hits. No separate proof of
axis equality, derivative continuity, or peak-neighborhood uniformity
is assumed. -/
theorem canonical_witness_from_positive_hit_germs
    {s j k η ξ zCap p0 : ℝ} {L U : ℝ × ℝ → ℝ}
    (hs : 0<s) (hs1 : s<1) (hj : 0<j) (hz : s<zCap)
    (side : Bool) (hSide : if side then 1<zCap else zCap<1)
    (hp : 0<p0) (ht : potentialV s j p0 ∈ Ioo 0 (potentialV s j zCap))
    (hL : ContDiffAt ℝ ω L (1,p0)) (hU : ContDiffAt ℝ ω U (1,p0))
    (hL0 : L (1,p0)<0) (hU0 : 0<U (1,p0))
    (W : PhysicalWidthGerm (primitiveF k η ξ) L U 1 p0)
    (hInj : let φ := profile (fun z => -primitiveF k η ξ z) (potentialV s j) (Ioi s) side
      InjOn (axisHalfWidth φ) (transverseTops φ (potentialV s j zCap)))
    (hMatches : let V := potentialV s j
      let Z := branchInverse V (Ioi s) side
      let φ := profile (fun z => -primitiveF k η ξ z) V (Ioi s) side
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ q in 𝓝 (Z h,p0),
        L q=finiteLower φ (V q.1) (V q.2) ∧ U q=finiteUpper φ (V q.1) (V q.2)) :
    let φ := profile (fun z => -primitiveF k η ξ z) (potentialV s j) (Ioi s) side
    let M := actualMidpoint φ (potentialV s j zCap)
    Nonempty (NormalizedAxisWitness s j k η ξ side M (deriv M)
      (axisHalfWidth φ (potentialV s j p0))) := by
  intro φ M
  let V := potentialV s j
  let cap := V zCap
  let Z := branchInverse V (Ioi s) side
  let t := V p0
  let A := canonicalPositiveAtlas (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side false hSide
  let S := normalized_setup (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj false
  have ht' : t ∈ Ioo 0 cap := ht
  have hcap : 0<cap := ht'.1.trans ht'.2
  have hZL : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hc := (S.inverse_continuousOn_closed hz side hSide).1
    have hd := (hc 0 ⟨le_rfl,hcap.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hcap)
    change Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 (Z 0)) at hd
    have h0 : Z 0=1 := S.branchInverse_of_one side
    rwa [h0] at hd
  have hZd (h : ℝ) (hh : h ∈ Ioo 0 cap) :
      s<Z h ∧ (if side then 1<Z h else Z h<1) ∧ V (Z h)=h := by
    obtain ⟨x,hx,hside,hxv⟩ := finite_profile_at (k:=k) (η:=η) (ξ:=ξ)
      hs hs1 hj hz side false hSide ⟨hh.1,hh.2.le⟩
    have hB : x ∈ Branch (Ioi s) side := ⟨hx,by cases side <;> exact hside.le⟩
    have hEq : Z h=x := by
      have he := S.branchInverse_value hB
      show Z h=x
      rw [←hxv]
      exact he
    rw [hEq]
    exact ⟨hx,hside,hxv⟩
  have hMatchP : ∀ᶠ h in 𝓝[>] (0:ℝ),
      (fun p => L (Z h,p)) =ᶠ[𝓝 p0] (fun p => finiteLower φ h (V p)) ∧
      (fun p => U (Z h,p)) =ᶠ[𝓝 p0] (fun p => finiteUpper φ h (V p)) := by
    filter_upwards [hMatches,Ioo_mem_nhdsGT hcap] with h hM hh
    have hC : ContinuousAt (fun p : ℝ => (Z h,p)) p0 := continuousAt_const.prodMk continuousAt_id
    have he := hC.eventually hM
    have hzV : potentialV s j (Z h)=h := (hZd h hh).2.2
    exact ⟨he.mono (fun p h => by simpa only [hzV] using h.1),
      he.mono (fun p h => by simpa only [hzV] using h.2)⟩
  have hAxis := canonical_axis_ends_of_positive_germs hs hs1 hj hz side hSide hp ht hL hU hZL hMatchP
  have h0 := hAxis.self_of_nhds
  let r0 := hitRadius L U (1,p0)
  have hAxisR : axisHalfWidth φ t=r0 := by
    unfold axisHalfWidth r0 hitRadius
    have hLo : L (1,p0)=axisLower φ t := h0.2.1
    have hUp : U (1,p0)=axisUpper φ t := h0.2.2
    rw [hLo,hUp]
  have hl := (normalized_axis_data (k:=k) (η:=η) (ξ:=ξ) hs hs1 hj hz side false hSide).1 t ht'
  have hRL : Tendsto (fun h => A.r h t) (𝓝[>] (0:ℝ)) (𝓝 r0) := by
    change Tendsto (fun h => finiteRadius φ h t) _ _
    rw [←hAxisR]
    exact (hl.2.1.sub hl.1).div_const 2
  have hPosPair : Tendsto (fun h => (Z h,p0)) (𝓝[>] (0:ℝ)) (𝓝 (1,p0)) :=
    hZL.prodMk_nhds tendsto_const_nhds
  have hPos : ∀ᶠ h in 𝓝[>] (0:ℝ),
      (fun s => A.chart.M (h,s)) =ᶠ[𝓝 (A.r h t)] (fun s => W.midpoint (Z h,s)) := by
    filter_upwards [hPosPair.eventually (W.eventually_recenter hL hU),
      hMatches,Ioo_mem_nhdsGT ht'.1] with h hg hM hh
    obtain ⟨W',hW',_⟩ := hg
    have hd := hZd h ⟨hh.1,hh.2.trans ht'.2⟩
    have hEnd := physical_width_matches_canonical (k:=k) (η:=η) (ξ:=ξ)
      hs hs1 hj hz side false hSide hh.1 hh.2 ht'.2 hd.1 hd.2.1 hd.2.2 (rfl : V p0=t)
      W' hM hp
    rw [hW'] at hEnd
    exact hEnd.2
  let B := common_axis_witness_from_physical_width A W hL hU hL0 hU0 ht'.1 ht'.2
    hInj hAxis Z hZL hRL hPos
  have hZC (h : ℝ) (hh : h ∈ Ioo 0 cap) : ContinuousAt Z h := by
    have hd := hZd h hh
    have hBR : Z h ∈ Branch (Ioi s) side := ⟨hd.1,by cases side <;> exact hd.2.1.le⟩
    have hne : Z h ≠ 1 := by cases side; exact hd.2.1.ne; exact hd.2.1.ne'
    have H := S.branchInverse_deriv hBR hne
    change HasDerivAt Z (g s j (Z h))⁻¹ (V (Z h)) at H
    rw [hd.2.2] at H
    exact H.continuousAt
  have Wn := normalizedAxisWitness_of_potential_inverse (k:=k) (η:=η) (ξ:=ξ) B Z hs hj
    (fun h hh => (hZd h hh).1) (fun h hh => (hZd h hh).2.1) hZC
    (fun h hh => (hZd h hh).2.2) (fun h _ => rfl)
  rw [hAxisR]
  exact ⟨Wn⟩

end Perko.StandardAnalyticFlow
