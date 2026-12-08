import Perko.FitAxisSigns

/-! Passing to the axis along actual physical base positions. Analytic
dependence on physical base position and on width is sufficient;
the potential need not have a differentiable inverse at the axis. -/

namespace Perko.ArcComparison

open OAI.QuinticLienard.PartialCalculus
open Perko.QuadraticModel
open Set Filter
open scoped Topology ContDiff

private theorem width_data_eq_of_midpoint_germ {U : Set (ℝ × ℝ)}
    (C : AnalyticFitChart U) {F : ℝ × ℝ → ℝ} {h z r : ℝ}
    (hp : (h,r) ∈ U) (hF : ContDiffAt ℝ ω F (z,r))
    (he : (fun s => C.M (h,s)) =ᶠ[𝓝 r] (fun s => F (z,s))) :
    C.M (h,r)=F (z,r) ∧ C.v (h,r)=second F (z,r) ∧
      second C.v (h,r)=second (second F) (z,r) := by
  have hc₁ : ContinuousAt (fun s : ℝ => (h,s)) r :=
    continuousAt_const.prodMk continuousAt_id
  have hc₂ : ContinuousAt (fun s : ℝ => (z,s)) r :=
    continuousAt_const.prodMk continuousAt_id
  have hv : (fun s => C.v (h,s)) =ᶠ[𝓝 r] (fun s => second F (z,s)) := by
    filter_upwards [he.deriv,hc₁.eventually (C.open_domain.mem_nhds hp),
      hc₂.eventually (hF.eventually (by simp))] with s hs hU hA
    have hC := (second_hasDerivAt ((C.Mreg _ hU).differentiableAt (by simp))).deriv
    have hF' := (second_hasDerivAt (hA.differentiableAt (by simp))).deriv
    rwa [hC,hF',C.widthEq _ hU] at hs
  refine ⟨he.self_of_nhds,hv.self_of_nhds,?_⟩
  have he' := hv.deriv_eq
  rw [(second_hasDerivAt ((C.vreg _ hp).differentiableAt (by simp))).deriv,
    (second_hasDerivAt ((second_contDiffAt hF).differentiableAt (by simp))).deriv] at he'
  exact he'

/-- A genuine physical midpoint germ at the axis yields all positive
base limits required by the fit, including the second width derivative. -/
noncomputable def axisFitGeometry_of_physical_midpoint
    {cap t z0 r0 : ℝ} (A : PositiveFitAtlas cap) (ht : 0 < t) (htc : t < cap)
    (Z : ℝ → ℝ) (F : ℝ × ℝ → ℝ)
    (hr : 0 < r0) (hF : ContDiffAt ℝ ω F (z0,r0))
    (hM : |F (z0,r0)| < r0) (hv : |second F (z0,r0)| < 1)
    (hZ : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 z0))
    (hR : Tendsto (fun h => A.r h t) (𝓝[>] (0:ℝ)) (𝓝 r0))
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ),
      (fun s => A.chart.M (h,s)) =ᶠ[𝓝 (A.r h t)] (fun s => F (Z h,s))) :
    AxisFitGeometry A t := by
  have hParam : Tendsto (fun h => (Z h,A.r h t)) (𝓝[>] (0:ℝ)) (𝓝 (z0,r0)) :=
    hZ.prodMk_nhds hR
  have hEq : ∀ᶠ h in 𝓝[>] (0:ℝ),
      A.chart.M (A.pt h t)=F (Z h,A.r h t) ∧
      A.chart.v (A.pt h t)=second F (Z h,A.r h t) ∧
      second A.chart.v (A.pt h t)=second (second F) (Z h,A.r h t) := by
    filter_upwards [Ioo_mem_nhdsGT ht,hParam.eventually (hF.eventually (by simp)),he]
      with h hh hP hE
    exact width_data_eq_of_midpoint_germ A.chart (A.regular h t hh.1 hh.2 htc) hP hE
  let f0 (s : ℝ) := F (z0,s)
  let v0 (s : ℝ) := second F (z0,s)
  refine
    { r0 := r0, midpoint0 := f0, v0 := v0, vr0 := second (second F) (z0,r0)
      rpos := hr, midpointDom := hM, vDom := hv
      midDer := second_hasDerivAt (hF.differentiableAt (by simp))
      vDer := second_hasDerivAt ((second_contDiffAt hF).differentiableAt (by simp))
      radiusLimit := hR
      midpointLimit := ?_, vLimit := ?_, vrLimit := ?_ }
  · exact (hF.continuousAt.tendsto.comp hParam).congr' (hEq.mono fun _ h => h.1.symm)
  · exact ((second_contDiffAt hF).continuousAt.tendsto.comp hParam).congr'
      (hEq.mono fun _ h => h.2.1.symm)
  · exact ((second_contDiffAt (second_contDiffAt hF)).continuousAt.tendsto.comp hParam).congr'
      (hEq.mono fun _ h => h.2.2.symm)

end Perko.ArcComparison
