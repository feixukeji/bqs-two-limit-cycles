import Perko.FitPeakLimits
import Perko.FitAxisSigns

/-! Axis intercept of the actual normalized fit under the monotone
intercept quotient. This only completes the one-sided comparison;
the reflected conditional comparison of §6 has additional data. -/

namespace Perko.ArcComparison.AxisFitGeometry

open OAI.QuinticLienard.QuadraticCoordinates
open Set Filter
open scoped Topology

variable {cap t : ℝ} {A : PositiveFitAtlas cap} (G0 : AxisFitGeometry A t)

theorem fitted_intercept_axis_limit (d : ℝ) :
    Tendsto (fun h => A.lam h t-h*A.curv h t-d) (𝓝[>] (0:ℝ)) (𝓝 (G0.axisLam G0.r0-d)) := by
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [zero_mul,sub_zero] using
    ((G0.axis_slope_limit.sub (hid.mul G0.axis_curvature_limit)).sub_const d)

theorem axis_intercept_le {d : ℝ} (ht : 0<t) (htc : t<cap)
    (hMon : MonotoneOn (fun h => (A.chart.slope h-d)/h) (Ioo 0 cap))
    (hCross : ∀ h ∈ Ioo 0 t, ∃ u ∈ Ioo h t,
      A.chart.slope u = A.lam h t + A.curv h t*(u-h)) :
    G0.axisLam G0.r0 ≤ d := by
  apply sub_nonpos.mp
  apply le_of_tendsto (G0.fitted_intercept_axis_limit d)
  filter_upwards [Ioo_mem_nhdsGT ht] with h hh
  exact A.fitted_intercept_nonpos hh.1 hh.2 htc hMon hCross

theorem axis_intercept_lt_of_positive_error {d : ℝ} (ht : 0<t) (htc : t<cap)
    (hMon : MonotoneOn (fun h => (A.chart.slope h-d)/h) (Ioo 0 cap))
    (hCross : ∀ h ∈ Ioo 0 t, ∃ u ∈ Ioo h t,
      A.chart.slope u = A.lam h t + A.curv h t*(u-h))
    (hPos : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < A.error h t) :
    G0.axisLam G0.r0 < d := by
  let coeff (h : ℝ) := (S (A.fit h t)+h*R (A.fit h t))/G (A.fit h t)*A.error h t
  apply sub_neg.mp
  refine strict_intercept_axis ht (G0.fitted_intercept_axis_limit d)
    (fun h hh => A.fitted_intercept_nonpos hh.1 hh.2 htc hMon hCross)
    (derivB := coeff) ?_ ?_
  · intro h hh
    exact A.chart.along_top_intercept_derivative
      (A.regular h t hh.1 hh.2 htc) (A.widthBaseDer h t hh.1 hh.2 htc)
  · filter_upwards [Ioo_mem_nhdsGT ht,hPos] with h hh he
    have hR := (A.chart.domain _ (A.regular _ _ hh.1 hh.2 htc)).1
    exact mul_pos (div_pos (add_pos (S_pos hR) (mul_pos hh.1 (R_pos hR))) (G_pos hR)) he

theorem axis_intercept_lt_of_pole {d : ℝ} (ht : 0<t) (htc : t<cap)
    (hMon : MonotoneOn (fun h => (A.chart.slope h-d)/h) (Ioo 0 cap))
    (hCross : ∀ h ∈ Ioo 0 t, ∃ u ∈ Ioo h t,
      A.chart.slope u = A.lam h t + A.curv h t*(u-h))
    (hPole : Tendsto A.chart.slope (𝓝[>] (0:ℝ)) atBot) :
    G0.axisLam G0.r0 < d :=
  G0.axis_intercept_lt_of_positive_error ht htc hMon hCross
    (eventual_positive_error_of_pole hPole G0.axis_slope_limit)

end Perko.ArcComparison.AxisFitGeometry
