import Perko.AffineArch
import Perko.AxisFixedTopCharts
namespace Perko.Standard
open Set Filter OAI.QuinticLienard
open QuadraticFit QuadraticCoordinates
open scoped Topology
noncomputable section

theorem IsAxisArch.reflect {φ u : ℝ → ℝ} {t a b : ℝ} (h : IsAxisArch φ u t a b) :
    IsAxisArch (-φ) (fun y => u (-y)) t (-b) (-a) := by
  have hm : MapsTo (fun y : ℝ => -y) (Icc (-b) (-a)) (Icc a b) :=
    fun y hy => ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have hi (y : ℝ) (hy : y ∈ Ioo (-b) (-a)) : -y ∈ Ioo a b :=
    ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have hder (y : ℝ) (hy : y ∈ Ioo (-b) (-a)) :
      HasDerivAt (fun w => u (-w)) (-deriv u (-y)) y := by
    have H := ((h.equation _ (hi y hy)).differentiableAt.hasDerivAt).comp y (hasDerivAt_neg y)
    simpa only [Function.comp_def,mul_neg,mul_one] using H
  refine ⟨h.continuous.comp continuous_neg.continuousOn hm,h.top_pos,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨neg_lt_neg h.peak_mem.2,neg_lt_neg h.peak_mem.1⟩
  · simpa using h.peak
  · simpa using h.upper
  · simpa using h.lower
  · linarith [h.upperTransverse]
  · linarith [h.lowerTransverse]
  · have hi : MapsTo (fun y : ℝ => -y) (Ici (-b)) (Iic b) := fun y hy => by
      change -y ≤ b; change -b ≤ y at hy; linarith
    have hd : HasDerivWithinAt u (-b) (Iic b) (-(-b)) := by simpa using h.upperDerivative
    simpa [Function.comp_def] using hd.comp (-b) (hasDerivAt_neg (-b)).hasDerivWithinAt hi
  · have hi : MapsTo (fun y : ℝ => -y) (Iic (-a)) (Ici a) := fun y hy => by
      change a ≤ -y; change y ≤ -a at hy; linarith
    have hd : HasDerivWithinAt u (-a) (Ici a) (-(-a)) := by simpa using h.lowerDerivative
    simpa [Function.comp_def] using hd.comp (-a) (hasDerivAt_neg (-a)).hasDerivWithinAt hi
  · intro y hy
    have H := hder y hy; rw [(h.equation _ (hi y hy)).deriv] at H
    simpa [sub_eq_add_neg, add_comm] using H
  · exact fun y hy => h.range_mem _ (hm hy)
  · intro x hx y hy hxy
    change x ∈ Icc (-b) (-φ t) at hx
    change y ∈ Icc (-b) (-φ t) at hy
    exact h.dec ⟨by linarith [hy.2],by linarith [hy.1]⟩ ⟨by linarith [hx.2],by linarith [hx.1]⟩ (neg_lt_neg hxy)
  · intro x hx y hy hxy
    change x ∈ Icc (-φ t) (-a) at hx
    change y ∈ Icc (-φ t) (-a) at hy
    exact h.inc ⟨by linarith [hy.2],by linarith [hy.1]⟩ ⟨by linarith [hx.2],by linarith [hx.1]⟩ (neg_lt_neg hxy)
  · intro y hy
    change y ∈ Ioo (-b) (-φ t) at hy
    have h₁ : -y ∈ Ioo (φ t) b := ⟨by linarith [hy.2],by linarith [hy.1]⟩
    have Hb : y ∈ Ioo (-b) (-a) := ⟨hy.1,hy.2.trans (neg_lt_neg h.peak_mem.1)⟩
    rw [(hder y Hb).deriv]
    exact neg_pos.mpr (h.decDer _ h₁)
  · intro y hy
    change y ∈ Ioo (-φ t) (-a) at hy
    have h₁ : -y ∈ Ioo a (φ t) := ⟨by linarith [hy.2],by linarith [hy.1]⟩
    have Hb : y ∈ Ioo (-b) (-a) := ⟨(neg_lt_neg h.peak_mem.2).trans hy.1,hy.2⟩
    rw [(hder y Hb).deriv]
    exact neg_lt_zero.mpr (h.incDer _ h₁)

theorem untanh_neg (z : ℝ) : FixedTopEndpoints.untanh (-z) = -FixedTopEndpoints.untanh z := by
  unfold FixedTopEndpoints.untanh
  rw [mul_neg, Real.exp_neg]
  have he := Real.exp_pos (2*z)
  field_simp; ring

theorem reflected_axis_moment (φ u : ℝ → ℝ) (a b : ℝ) :
    let moment (ψ w : ℝ → ℝ) (l r : ℝ) := FixedTopEndpoints.untanh
      (((∫ y in l..r, deriv ψ (w y))+Real.log (-l)-Real.log r)/2)
    moment (-φ) (fun y => u (-y)) (-b) (-a) = -moment φ u a b := by
  intro moment
  change FixedTopEndpoints.untanh _ = -FixedTopEndpoints.untanh _
  rw [← untanh_neg]
  congr 1
  simp only [neg_neg,deriv.neg,Pi.neg_apply,intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_neg (fun y => deriv φ (u y))]
  simp; ring

theorem fit_reflected {r m v : ℝ} (hr : 0 < r) (hm : |m| < r) (hv : |v| < 1) :
    fitD ((r,-m),-v) = -fitD ((r,m),v) ∧ fitK ((r,-m),-v) = -fitK ((r,m),v) := by
  have hf := fit_spec hr hm hv
  apply fit_unique hr (by simpa using hm) (by simpa using hv)
  · rw [reflection _ _ hr,hf.1]
  · rw [Hr_reflection _ _ hr,hf.2]
end
end Perko.Standard
