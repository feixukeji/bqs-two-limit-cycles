import Perko.DPAlgebra
import Perko.DPDiffeomorph
import Perko.DPRepellingStrip
import Perko.DPRayInward
/-! A normalized idempotent ray of the homogeneous quadratic part forces
escape for the full inhomogeneous linear perturbation. The wedge is
|y| ≤ (1+x²)^(κ/2), with 0<κ<1 and κ different from the transverse eigenvalue. -/
namespace Perko.Homogeneous
open Perko.NormalForms Set Filter
open scoped Topology
noncomputable section

def weight (κ x : ℝ) := (1 + x^2 : ℝ) ^ (κ/2)
def dweight (κ x : ℝ) := κ*x/(1+x^2)*weight κ x
private theorem wt_pos (κ x : ℝ) : 0 < weight κ x := Real.rpow_pos_of_pos (by positivity) _
private theorem wt_smooth (κ : ℝ) : ContDiff ℝ 1 (weight κ) := by
  unfold weight; fun_prop (disch := intros; positivity)
private theorem dwt_smooth (κ : ℝ) : ContDiff ℝ 1 (dweight κ) := by
  unfold dweight; apply ContDiff.mul _ (wt_smooth κ); fun_prop (disch := intros; positivity)
private theorem wt_deriv (κ x : ℝ) : HasDerivAt (weight κ) (dweight κ x) x := by
  have h0 : 0 < 1+x^2 := by positivity
  have hd : HasDerivAt (fun x : ℝ => 1+x^2) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_add 1 using 1
    · rfl
    · dsimp; ring
  have h := hd.rpow_const (p := κ/2) (Or.inl h0.ne')
  convert h using 1
  · rfl
  · change κ*x/(1+x^2)*(1+x^2)^(κ/2) = 2*x*(κ/2)*(1+x^2)^(κ/2-1)
    rw [Real.rpow_sub h0,Real.rpow_one]
    ring

private theorem weight_limits {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    Tendsto (fun x : ℝ => weight κ x/x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => (weight κ x)⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => x*dweight κ x/weight κ x) atTop (𝓝 κ) := by
  have hRat : Tendsto (fun x : ℝ => 1+x⁻¹*x⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero)
  have hpow : Tendsto (fun x : ℝ => (1+x⁻¹*x⁻¹)^(κ/2)) atTop (𝓝 1) := by
    have h := (Real.continuousAt_rpow_const (1:ℝ) (κ/2) (Or.inl one_ne_zero)).tendsto.comp hRat
    simpa only [Function.comp_def,Real.one_rpow] using h
  have wt (x : ℝ) (hx : 0 < x) : weight κ x = x^κ*(1+x⁻¹*x⁻¹)^(κ/2) := by
    unfold weight
    rw [show 1+x^2=x^2*(1+x⁻¹*x⁻¹) by field_simp; ring,Real.mul_rpow (sq_nonneg _) (by positivity)]
    rw [←Real.rpow_natCast x 2,←Real.rpow_mul hx.le]; norm_num; left; congr 1; ring
  have hneg := tendsto_rpow_neg_atTop (sub_pos.mpr hκ1)
  refine ⟨?_,?_,?_⟩
  · apply (show Tendsto (fun x : ℝ => x^(-(1-κ))*(1+x⁻¹*x⁻¹)^(κ/2)) atTop (𝓝 0) by simpa using hneg.mul hpow).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [wt _ hx,show -(1-κ)=κ-1 by ring,Real.rpow_sub hx,Real.rpow_one]; ring
  · have hAt : Tendsto (weight κ) atTop atTop := by
      have H := (tendsto_rpow_atTop hκ).atTop_mul_pos (by norm_num : (0:ℝ)<1) hpow
      apply H.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using (wt _ hx).symm
    exact hAt.inv_tendsto_atTop
  · apply (show Tendsto (fun x : ℝ => κ/(1+x⁻¹*x⁻¹)) atTop (𝓝 κ) by
      simpa [Pi.div_def] using (tendsto_const_nhds (x:=κ)).div hRat one_ne_zero).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hw := (wt_pos κ x).ne'
    unfold dweight; field_simp; ring

private def Pnorm (a b B C κ x u : ℝ) := 1+B*u*(weight κ x/x)+C*u^2*(weight κ x/x)^2+a/x+b*u*(weight κ x/x)/x
private def Y (a b d e B C E F κ : ℝ) := rayChartField (withLinear a b d e (poly 1 B C 0 E F)) (weight κ) (dweight κ)

private theorem radial_id (a b d e B C E F κ x u : ℝ) (hx : 0<x) :
    (Y a b d e B C E F κ (-x,u)).1 = -(x^2*Pnorm a b B C κ x u) := by
  dsimp [Y,rayChartField,rayChartInverse,withLinear,linearPart,poly,Pnorm]; field_simp; ring

private theorem wall_id (a b d e B C E F κ x u : ℝ) (hx : 0<x) :
    (Y a b d e B C E F κ (-x,u)).2 / x =
      E*u+F*u^2*(weight κ x/x)+d/(weight κ x)+e*u/x-u*(x*dweight κ x/weight κ x)*Pnorm a b B C κ x u := by
  have hw := (wt_pos κ x).ne'
  dsimp [Y,rayChartField,rayChartInverse,withLinear,linearPart,poly,Pnorm]; simp only [neg_neg]
  field_simp; ring

private theorem p_limit (a b B C κ u : ℝ) (hk : 0<κ) (hk1 : κ<1) :
    Tendsto (fun x => Pnorm a b B C κ x u) atTop (𝓝 1) := by
  obtain ⟨H,_,_⟩ := weight_limits hk hk1
  unfold Pnorm
  simp only [div_eq_mul_inv]
  have HI : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have Hr : Tendsto (fun x => weight κ x*x⁻¹) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using H
  convert (((((tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_const_nhds.mul Hr)).add
    (tendsto_const_nhds.mul (Hr.pow 2))).add (tendsto_const_nhds.mul HI)).add
    ((tendsto_const_nhds.mul Hr).mul HI)) using 1 <;> simp

private theorem wall_limit (a b d e B C E F κ u : ℝ) (hk : 0<κ) (hk1 : κ<1) :
    Tendsto (fun x => (Y a b d e B C E F κ (-x,u)).2 / x) atTop (𝓝 ((E-κ)*u)) := by
  obtain ⟨H,V,D⟩ := weight_limits hk hk1
  have Hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := (((((tendsto_const_nhds (x:=E*u)).add ((tendsto_const_nhds (x:=F*u^2)).mul H)).add
    ((tendsto_const_nhds (x:=d)).mul V)).add ((tendsto_const_nhds (x:=e*u)).mul Hi)).sub
    (((tendsto_const_nhds (x:=u)).mul D).mul (p_limit a b B C κ u hk hk1)))
  have hh : Tendsto (fun x => E*u+F*u^2*(weight κ x/x)+d/(weight κ x)+e*u/x-u*(x*dweight κ x/weight κ x)*Pnorm a b B C κ x u)
      atTop (𝓝 ((E-κ)*u)) := by convert h using 1 <;> simp [div_eq_mul_inv] <;> ring
  exact hh.congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using (wall_id _ _ _ _ _ _ _ _ _ _ _ hx).symm)

private theorem radial_uniform (a b d e B C E F κ : ℝ) (hk : 0<κ) (hk1 : κ<1) :
    ∀ᶠ x : ℝ in atTop, ∀ u ∈ Icc (-1:ℝ) 1, (Y a b d e B C E F κ (-x,u)).1 ≤ -1 := by
  let s := fun x : ℝ => weight κ x/x
  let err := fun x : ℝ => |B| *s x+|C| *(s x)^2+|a| *x⁻¹+|b| *(s x)*x⁻¹
  have hS := (weight_limits hk hk1).1
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have he : Tendsto err atTop (𝓝 0) := by
    unfold err; simpa using ((((tendsto_const_nhds (x:=|B|)).mul hS).add
      ((tendsto_const_nhds (x:=|C|)).mul (hS.pow 2))).add ((tendsto_const_nhds (x:=|a|)).mul hi)).add
      (((tendsto_const_nhds (x:=|b|)).mul hS).mul hi)
  filter_upwards [he.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)),eventually_gt_atTop (2:ℝ)] with x hε hx
  intro u hu
  have hx0 : 0<x := by linarith
  have hsn : (0:ℝ) ≤ s x := (div_pos (wt_pos _ _) hx0).le
  have hr : |u| ≤ 1 := abs_le.mpr hu
  have hu2 : |u^2|≤1 := by rw [abs_pow]; nlinarith [mul_nonneg (show 0≤1-|u| by linarith) (show 0≤1+|u| by positivity)]
  have bounds (a b : ℝ) (h : |b|≤1) : -|a|≤a*b := by
    have H := (abs_le.mp (show |a*b|≤|a| by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h)).1
    exact H
  have hP : 1/2 ≤ Pnorm a b B C κ x u := by
    change 1/2 ≤ 1+B*u*s x+C*u^2*(s x)^2+a/x+b*u*(s x)/x
    have H₁ := mul_le_mul_of_nonneg_right (bounds B u hr) hsn
    have H₂ := mul_le_mul_of_nonneg_right (bounds C (u^2) hu2) (sq_nonneg (s x))
    have H₃ := mul_le_mul_of_nonneg_right (neg_abs_le a) (inv_nonneg.mpr hx0.le)
    have H₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bounds b u hr) hsn) (inv_nonneg.mpr hx0.le)
    change err x < 1/2 at hε; unfold err at hε
    rw [div_eq_mul_inv a,div_eq_mul_inv (b*u*s x)]
    linarith
  rw [radial_id _ _ _ _ _ _ _ _ _ _ _ hx0]
  nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hP),sq_nonneg (x-2),hx]

/-- For every centered real quadratic field whose quadratic part fixes the
unit x-axis vector, a sufficiently large thin wedge forces escape. Choosing
the exponent avoids the degenerate transverse eigenvalue, without any
stable-manifold theorem or assumptions on the linear part. -/
theorem normalized_idempotent_escape (a b d e B C E F : ℝ) :
    ¬ForwardBounded (withLinear a b d e (poly 1 B C 0 E F)) := by
  let κ : ℝ := if E=1/2 then 1/3 else 1/2
  have hk : 0<κ := by unfold κ; split <;> norm_num
  have hk1 : κ<1 := by unfold κ; split <;> norm_num
  have hne : E ≠ κ := by
    unfold κ; split_ifs with he
    · rw [he]; norm_num
    · exact he
  let X := withLinear a b d e (poly 1 B C 0 E F)
  let Z := Y a b d e B C E F κ
  have smooth : ContDiff ℝ 1 X := by
    apply ContDiff.prodMk
    · change ContDiff ℝ 1 (fun p : Plane => (a*p.1+b*p.2)+(1*p.1^2+B*p.1*p.2+C*p.2^2))
      fun_prop
    · change ContDiff ℝ 1 (fun p : Plane => (d*p.1+e*p.2)+(0*p.1^2+E*p.1*p.2+F*p.2^2))
      fun_prop
  have hZ : ContDiff ℝ 1 Z := contDiff_rayChartField smooth (wt_smooth κ) (dwt_smooth κ) (wt_pos κ)
  have hR := radial_uniform a b d e B C E F κ hk hk1
  have hlu := wall_limit a b d e B C E F κ (-1) hk hk1
  have hhu := wall_limit a b d e B C E F κ 1 hk hk1
  intro forward
  have hfor : ForwardBounded Z := forwardBounded_rayChartField forward (wt_smooth κ) (wt_deriv κ) (wt_pos κ)
  rcases lt_or_gt_of_ne hne with h|h
  · have h₁ := hlu.eventually (Ioi_mem_nhds (show 0<(E-κ)*(-1) by linarith))
    have h₂ := hhu.eventually (Iio_mem_nhds (show (E-κ)*1<0 by linarith))
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hR.and (h₁.and (h₂.and (eventually_gt_atTop 0))))
    apply dp_attracting_halfstrip_no_forwardBounded (X:=Z) (m := -M) (a:= -1) (A:=1) (k:=1)
      (by norm_num) (by norm_num) _ _ _ hfor
    · intro x hx u hu; simpa only [neg_neg] using (hM (-x) (by linarith)).1 u hu
    · intro x hx; obtain ⟨_,lo,_,xp⟩ := hM (-x) (by linarith)
      exact (div_pos_iff_of_pos_right xp).mp (by simpa only [neg_neg] using lo)
    · intro x hx; obtain ⟨_,_,hi,xp⟩ := hM (-x) (by linarith)
      exact (div_neg_iff.mp (by simpa only [neg_neg] using hi)).resolve_left (fun h => xp.not_gt h.2) |>.1
  · have h₁ := hlu.eventually (Iio_mem_nhds (show (E-κ)*(-1)<0 by linarith))
    have h₂ := hhu.eventually (Ioi_mem_nhds (show 0<(E-κ)*1 by linarith))
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hR.and (h₁.and (h₂.and (eventually_gt_atTop 0))))
    apply dp_repelling_halfstrip_no_forwardBounded (X:=Z) hZ (m := -M) (a:= -1) (A:=1) (k:=1)
      (by norm_num) (by norm_num) _ _ _ hfor
    · intro x hx u hu; simpa only [neg_neg] using (hM (-x) (by linarith)).1 u hu
    · intro x hx; obtain ⟨_,lo,_,xp⟩ := hM (-x) (by linarith)
      exact (div_neg_iff.mp (by simpa only [neg_neg] using lo)).resolve_left (fun h => xp.not_gt h.2) |>.1
    · intro x hx; obtain ⟨_,_,hi,xp⟩ := hM (-x) (by linarith)
      exact (div_pos_iff_of_pos_right xp).mp (by simpa only [neg_neg] using hi)
end
end Perko.Homogeneous
