import Perko.MatchingSecant
import Perko.FitAxisSigns

/-! End-to-end analytic count from actual fitted-axis witnesses at
each attained width. Geometry still supplies the common interval
and agrees with these local witnesses on genuine width germs. -/

namespace Perko

open OAI.QuinticLienard
open QuadraticFit QuadraticCoordinates
open ArcComparison
open Set Filter
open scoped Topology

structure CommonAxisWitness (M v : ℝ → ℝ) (r : ℝ) where
  cap : ℝ
  top : ℝ
  atlas : PositiveFitAtlas cap
  geometry : AxisFitGeometry atlas top
  top_pos : 0 < top
  top_lt : top < cap
  radius_eq : geometry.r0 = r
  midpoint_germ : M =ᶠ[𝓝 r] geometry.midpoint0
  width_derivative_germ : v =ᶠ[𝓝 r] geometry.v0

namespace CommonAxisWitness
variable {M v : ℝ → ℝ} {r : ℝ} (B : CommonAxisWitness M v r)

include B in
theorem domain : 0 < r ∧ |M r| < r ∧ |v r| < 1 := by
  have hr := B.geometry.rpos
  have hm := B.geometry.midpointDom
  have hv := B.geometry.vDom
  rw [B.radius_eq] at hr hm hv
  rw [←B.midpoint_germ.self_of_nhds] at hm
  rw [←B.width_derivative_germ.self_of_nhds] at hv
  exact ⟨hr,hm,hv⟩

include B in
theorem midpoint_derivative : HasDerivAt M (v r) r := by
  have h := B.geometry.midDer
  rw [B.radius_eq,←B.width_derivative_germ.self_of_nhds] at h
  exact h.congr_of_eventuallyEq B.midpoint_germ

theorem fitted_germ :
    (fun u => fitK ((u,M u),v u)) =ᶠ[𝓝 r] B.geometry.axisCurv := by
  filter_upwards [B.midpoint_germ,B.width_derivative_germ] with u hM hv
  simp only [AxisFitGeometry.axisCurv,hM,hv]

theorem fitted_derivative :
    HasDerivAt (fun u => fitK ((u,M u),v u))
      (deriv B.geometry.axisCurv B.geometry.r0) r := by
  have hd := B.geometry.axis_derivative_formula.differentiableAt.hasDerivAt
  rw [B.radius_eq] at hd ⊢
  exact hd.congr_of_eventuallyEq B.fitted_germ

end CommonAxisWitness

/-- Final curvature count for actual normalized half-orbits from their
common interval and geometric local axis charts. Both signs are obtained
from the local half-orbit comparison, not assumed at the axis. -/
theorem count_two_from_axis_witnesses {I : Set ℝ} (hI : OrdConnected I) (ho : IsOpen I)
    {P M vp vm : ℝ → ℝ}
    (right : ∀ r ∈ I, CommonAxisWitness P vp r)
    (left : ∀ r ∈ I, CommonAxisWitness M vm r)
    (hQpos : ∀ r (hr : r ∈ I), ∀ u ∈ Ioo 0 (right r hr).cap, 0 < (right r hr).atlas.q u)
    (hQneg : ∀ r (hr : r ∈ I), ∀ u ∈ Ioo 0 (right r hr).cap, (right r hr).atlas.dq u < 0)
    (hQleft : ∀ r (hr : r ∈ I), ∀ u ∈ Ioo 0 (left r hr).cap,
      0 ≤ (left r hr).atlas.q u → 0 < (left r hr).atlas.dq u) :
    AtMostTwo (fun r => r ∈ I ∧ P r=M r) := by
  let K (r : ℝ) := fitK ((r,P r),vp r)
  let L (r : ℝ) := fitK ((r,M r),vm r)
  refine count_two_from_axis_model hI ho (K:=K) (L:=L) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun r hr => ((right r hr).fitted_derivative.continuousAt.continuousWithinAt)
  · exact fun r hr => ((left r hr).fitted_derivative.continuousAt.continuousWithinAt)
  · intro r hr
    let A := right r hr
    have ⟨hr0,hP,hv⟩ := A.domain
    have hV : conditionalV ((K r,r),P r)=vp r := fitK_spec hr0 hP hv
    rw [hV]
    exact A.midpoint_derivative
  · intro r hr
    let A := left r hr
    have ⟨hr0,hM,hv⟩ := A.domain
    have hV : conditionalV ((L r,r),M r)=vm r := fitK_spec hr0 hM hv
    rw [hV]
    exact A.midpoint_derivative
  · intro r hr
    exact ⟨(right r hr).domain.1,(right r hr).domain.2.1,(left r hr).domain.2.1⟩
  · intro r hr hK
    let R := right r hr
    let L' := left r hr
    have hR := R.geometry.right_axis_sign R.top_pos R.top_lt (hQpos r hr) (hQneg r hr)
    have hG : L'.geometry.axisCurv L'.geometry.r0=R.geometry.axisCurv R.geometry.r0 := by
      rw [R.radius_eq,L'.radius_eq]
      change L'.geometry.axisCurv r=R.geometry.axisCurv r
      exact L'.fitted_germ.self_of_nhds.symm.trans (hK.symm.trans R.fitted_germ.self_of_nhds)
    have hL := L'.geometry.conditional_axis_sign L'.top_pos L'.top_lt (hQleft r hr)
      (hG.symm ▸ hR.1)
    exact ⟨_,_,hR.2.trans_le hL,R.fitted_derivative,L'.fitted_derivative⟩

end Perko
