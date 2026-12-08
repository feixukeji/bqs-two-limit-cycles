import Perko.LiftStandardAxisArch
import Perko.StandardAxisCount

/-! Align the physical width chart with the canonical selected top on
the common axis domain. Only the local germ at one transverse axis
width is used. -/

namespace Perko.StandardAnalyticFlow

open Perko.Standard Perko.Residues
open OAI.QuinticLienard.PartialCalculus
open ArcComparison
open Set Filter
open scoped Topology ContDiff

/-- The physical-axis midpoint equals the canonical selected-top
midpoint as a germ in width. The inverse uses the actual canonical
axis ordering, not any extension past attainable widths. -/
theorem canonical_axis_midpoint_germ
    {s j k η ξ cap p0 : ℝ} {φ : ℝ → ℝ} {L U : ℝ × ℝ → ℝ}
    (W : PhysicalWidthGerm (primitiveF k η ξ) L U 1 p0)
    (hl : ContDiffAt ℝ ω L (1,p0)) (hu : ContDiffAt ℝ ω U (1,p0))
    (hl0 : L (1,p0)<0) (hu0 : 0<U (1,p0))
    (hInj : InjOn (axisHalfWidth φ) (transverseTops φ cap))
    (hAxis : ∀ᶠ p in 𝓝 p0, potentialV s j p ∈ Ioo 0 cap ∧
      L (1,p)=axisLower φ (potentialV s j p) ∧ U (1,p)=axisUpper φ (potentialV s j p)) :
    let r0 := hitRadius L U (1,p0)
    actualMidpoint φ cap =ᶠ[𝓝 r0] (fun r => W.midpoint (1,r)) := by
  intro r0
  let peak (r : ℝ) := W.peak (1,r)
  have hw : ContinuousAt (fun r : ℝ => ((1:ℝ),r)) r0 :=
    continuousAt_const.prodMk continuousAt_id
  have hp0 : peak r0=p0 := W.peakAt
  have hpeakC : ContinuousAt peak r0 := W.peakReg.continuousAt.comp
    (f:=fun r : ℝ => ((1:ℝ),r)) (g:=W.peak) hw
  have hP0 : (1,peak r0)=((1:ℝ),p0) := by rw [hp0]
  have hPmap : ContinuousAt (fun r : ℝ => ((1:ℝ),peak r)) r0 :=
    continuousAt_const.prodMk hpeakC
  have hAxis' : ∀ᶠ r in 𝓝 r0, potentialV s j (peak r) ∈ Ioo 0 cap ∧
      L (1,peak r)=axisLower φ (potentialV s j (peak r)) ∧
      U (1,peak r)=axisUpper φ (potentialV s j (peak r)) := by
    have h : ∀ᶠ p in 𝓝 (peak r0), potentialV s j p ∈ Ioo 0 cap ∧
        L (1,p)=axisLower φ (potentialV s j p) ∧ U (1,p)=axisUpper φ (potentialV s j p) := by
      rwa [hp0]
    exact hpeakC.eventually h
  have hL' : ∀ᶠ r in 𝓝 r0, L (1,peak r)<0 := by
    have hh : ContinuousAt L (1,peak r0) := by rw [hp0]; exact hl.continuousAt
    have hc := hh.comp (f:=fun r : ℝ => ((1:ℝ),peak r)) (g:=L) hPmap
    have hv : L (1,peak r0)<0 := by rwa [hp0]
    exact hc (gt_mem_nhds hv)
  have hU' : ∀ᶠ r in 𝓝 r0, 0<U (1,peak r) := by
    have hh : ContinuousAt U (1,peak r0) := by rw [hp0]; exact hu.continuousAt
    have hc := hh.comp (f:=fun r : ℝ => ((1:ℝ),peak r)) (g:=U) hPmap
    have hv : 0<U (1,peak r0) := by rwa [hp0]
    exact hc (lt_mem_nhds hv)
  have hB : ∀ᶠ r in 𝓝 r0,
      W.midpoint (1,hitRadius L U (1,peak r))=hitMidpoint (primitiveF k η ξ) L U (1,peak r) := by
    have he : ∀ᶠ q in 𝓝 (1,peak r0),
        W.midpoint (q.1,hitRadius L U q)=hitMidpoint (primitiveF k η ξ) L U q := by
      rw [hP0]
      exact W.midpoint_back
    exact hPmap.eventually he
  filter_upwards [hAxis',hL',hU',hw.eventually W.forward,hB] with r hAx hL hU hR hM
  have hR' : hitRadius L U (1,peak r)=r := hR
  have hT : potentialV s j (peak r) ∈ transverseTops φ cap :=
    ⟨hAx.1,hAx.2.1 ▸ hL,hAx.2.2 ▸ hU⟩
  have hRad : axisHalfWidth φ (potentialV s j (peak r))=r := by
    unfold axisHalfWidth
    rw [←hAx.2.1,←hAx.2.2]
    exact hR'
  have htop : selectedTop φ cap r=potentialV s j (peak r) := by
    have h := hInj.leftInvOn_invFunOn hT
    change selectedTop φ cap (axisHalfWidth φ (potentialV s j (peak r))) =
      potentialV s j (peak r) at h
    rwa [hRad] at h
  unfold actualMidpoint
  rw [htop]
  unfold axisMid
  rw [←hAx.2.1,←hAx.2.2]
  rw [hR'] at hM
  have he : primitiveF k η ξ 1=0 := by simp [primitiveF]
  simpa only [hitMidpoint,he,add_zero] using hM.symm

/-- A physical midpoint germ, glued to canonical axis widths and the
positive-base atlas, produces the genuine local common-axis witness. -/
noncomputable def common_axis_witness_from_physical_width
    {s j k η ξ cap p0 t : ℝ} {L U : ℝ × ℝ → ℝ}
    (A : PositiveFitAtlas cap)
    (W : PhysicalWidthGerm (primitiveF k η ξ) L U 1 p0)
    (hl : ContDiffAt ℝ ω L (1,p0)) (hu : ContDiffAt ℝ ω U (1,p0))
    (hl0 : L (1,p0)<0) (hu0 : 0<U (1,p0)) (ht : 0<t) (htc : t<cap)
    (hInj : InjOn (axisHalfWidth A.profile) (transverseTops A.profile cap))
    (hAxis : ∀ᶠ p in 𝓝 p0, potentialV s j p ∈ Ioo 0 cap ∧
      L (1,p)=axisLower A.profile (potentialV s j p) ∧ U (1,p)=axisUpper A.profile (potentialV s j p))
    (Z : ℝ → ℝ)
    (hZ : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 1))
    (hR : Tendsto (fun h => A.r h t) (𝓝[>] (0:ℝ)) (𝓝 (hitRadius L U (1,p0))))
    (hPos : ∀ᶠ h in 𝓝[>] (0:ℝ),
      (fun s => A.chart.M (h,s)) =ᶠ[𝓝 (A.r h t)] (fun s => W.midpoint (Z h,s))) :
    CommonAxisWitness (actualMidpoint A.profile cap) (deriv (actualMidpoint A.profile cap))
      (hitRadius L U (1,p0)) := by
  let r0 := hitRadius L U (1,p0)
  have hr : 0 < r0 := by dsimp [r0,hitRadius]; linarith
  have hM : |W.midpoint (1,r0)|<r0 := by
    rw [W.midpointAt,abs_lt]
    dsimp [r0,hitMidpoint,hitRadius]
    have he : primitiveF k η ξ 1=0 := by simp [primitiveF]
    rw [he]
    constructor <;> linarith
  let B := axisFitGeometry_of_physical_midpoint A ht htc Z W.midpoint hr W.midpointReg
    hM W.vDom hZ hR hPos
  have hG : actualMidpoint A.profile cap =ᶠ[𝓝 r0] (fun r => W.midpoint (1,r)) :=
    canonical_axis_midpoint_germ W hl hu hl0 hu0 hInj hAxis
  have hV : deriv (actualMidpoint A.profile cap) =ᶠ[𝓝 r0] (fun r => second W.midpoint (1,r)) := by
    have hC : ContinuousAt (fun r : ℝ => ((1:ℝ),r)) r0 := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hG.deriv,hC.eventually (W.midpointReg.eventually (by simp))] with r hr ha
    rwa [(second_hasDerivAt (ha.differentiableAt (by simp))).deriv] at hr
  exact { cap := cap
          top := t
          atlas := A
          geometry := B
          top_pos := ht
          top_lt := htc
          radius_eq := rfl
          midpoint_germ := hG
          width_derivative_germ := hV }

end Perko.StandardAnalyticFlow
