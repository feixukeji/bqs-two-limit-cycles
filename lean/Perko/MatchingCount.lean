import Perko.QuadraticModel
import Perko.HalfOrbits
import Perko.Dynamics

namespace Perko
open Set Filter OAI.QuinticLienard QuadraticFit QuadraticCoordinates
noncomputable section

/-- At the same half-width and midpoint, the fitted slope determines the
direction of the width-derivative crossing (end of the proof of 6.1). -/
theorem fit_slope_lt_iff_derivative_gt {r m v₁ v₂ : ℝ} (hr : 0 < r) (hm : |m| < r)
    (h₁ : |v₁| < 1) (h₂ : |v₂| < 1) :
    fitD ((r,m),v₁) < fitD ((r,m),v₂) ↔ v₂ < v₁ := by
  have hS : StrictAnti (fun k : ℝ => slope ((k,r),m)) := by
    apply strictAnti_of_deriv_neg
    intro k
    rw [(slope_curvature_deriv (k:=k) hr hm).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (QuadraticVariation.Q_pos hr)) (QuadraticVariation.P_pos hr)
  have hV := conditionalV_strictMono hr hm
  change slope ((fitK ((r,m),v₁),r),m) < slope ((fitK ((r,m),v₂),r),m) ↔ v₂ < v₁
  rw [hS.lt_iff_gt, ← hV.lt_iff_lt, fitK_spec hr hm h₂, fitK_spec hr hm h₁]

/-- Real widths of matching ends on a common interval. Only local derivatives at
matches are needed in the W1 argument; other widths need only continuous midpoints. -/
theorem count_one_from_intercepts {I : Set ℝ} (hI : OrdConnected I) {P M : ℝ → ℝ}
    (hP : ContinuousOn P I) (hM : ContinuousOn M I)
    (hm : ∀ r ∈ I, P r = M r → 0 < r ∧ |M r| < r ∧
      ∃ vp vm : ℝ, |vp| < 1 ∧ |vm| < 1 ∧ HasDerivAt P vp r ∧ HasDerivAt M vm r ∧
        fitD ((r,P r),vp) < fitD ((r,M r),vm)) :
    AtMostOne (fun r => r ∈ I ∧ P r = M r) := by
  have cross (r) (hr : r ∈ I) (h : (M-P) r = 0) : ∃ d < 0, HasDerivAt (M-P) d r := by
    have he : P r = M r := (sub_eq_zero.mp h).symm
    obtain ⟨hp,hq,vp,vm,hvp,hvm,dp,dm,hfit⟩ := hm r hr he
    rw [he] at hfit
    have hv := (fit_slope_lt_iff_derivative_gt hp hq hvp hvm).mp hfit
    exact ⟨_,sub_neg.mpr hv,dm.sub dp⟩
  intro x y hx hy
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact HalfOrbits.strictDowncross_no_two hI (hM.sub hP) cross hx.1 hy.1 h (sub_eq_zero.mpr hx.2.symm) (sub_eq_zero.mpr hy.2.symm)
  · exact HalfOrbits.strictDowncross_no_two hI (hM.sub hP) cross hy.1 hx.1 h (sub_eq_zero.mpr hy.2.symm) (sub_eq_zero.mpr hx.2.symm)

/-- An elementary alternative to (5.22): Rolle applied to a positive
integrating factor only needs a *continuous* secant in the midpoint.
At a zero of the derivative the two fitted curvatures coincide by strict
model monotonicity.  No integral over the curvature parameter is needed. -/
theorem count_two_from_curvatures {I : Set ℝ} (hI : OrdConnected I) (ho : IsOpen I)
    {P M K L a : ℝ → ℝ} (ha : ContinuousOn a I) (hK : ContinuousOn K I) (hL : ContinuousOn L I)
    (hdP : ∀ r ∈ I, HasDerivAt P (conditionalV ((K r,r), P r)) r)
    (hdM : ∀ r ∈ I, HasDerivAt M (conditionalV ((L r,r), M r)) r)
    (hdom : ∀ r ∈ I, 0 < r ∧ |M r| < r)
    (hsec : ∀ r ∈ I, conditionalV ((K r,r), P r)-conditionalV ((K r,r), M r) = a r*(P r-M r))
    (hc : ∀ r ∈ I, K r = L r → ∃ k l : ℝ, k < l ∧ HasDerivAt K k r ∧ HasDerivAt L l r) :
    AtMostTwo (fun r => r ∈ I ∧ P r = M r) := by
  let b := fun r => if K r = L r then (1:ℝ) else
    (conditionalV ((K r,r), M r)-conditionalV ((L r,r), M r))/(K r-L r)
  have hb (r) (hr : r ∈ I) : 0 < b r := by
    obtain ⟨rr,mm⟩ := hdom r hr
    dsimp [b]; split_ifs with h
    · exact zero_lt_one
    · obtain h|h := lt_or_gt_of_ne h <;>
        have H := conditionalV_strictMono rr mm h
      · exact div_pos_of_neg_of_neg (sub_neg.mpr H) (sub_neg.mpr h)
      · exact div_pos (sub_pos.mpr H) (sub_pos.mpr h)
  have hcross (r) (hr : r ∈ I) (h : (K-L) r = 0) : ∃ d < 0, HasDerivAt (K-L) d r := by
    obtain ⟨k,l,hlt,hk,hl⟩ := hc r hr (sub_eq_zero.mp h)
    exact ⟨_,sub_neg.mpr hlt,hk.sub hl⟩
  have H (r) (hr : r ∈ I) :
      HasDerivAt (P-M) (a r*((P-M) r)+b r*((K-L) r)) r := by
    have hh := (hdP r hr).sub (hdM r hr)
    convert hh using 1
    dsimp only [Pi.sub_apply,b]
    by_cases he : K r = L r
    · have H := hsec r hr
      rw [he] at H ⊢
      simpa using H.symm
    · rw [if_neg he,div_mul_cancel₀ _ (sub_ne_zero.mpr he)]; linarith [hsec r hr]
  have nope {x y z : ℝ} (hxy : x < y) (hyz : y < z)
      (hx : x ∈ I ∧ P x = M x) (hy : y ∈ I ∧ P y = M y) (hz : z ∈ I ∧ P z = M z) : False :=
    HalfOrbits.matching_ode_no_three hI ho ha (hK.sub hL) hcross H hb
      hx.1 hy.1 hz.1 hxy hyz (sub_eq_zero.mpr hx.2) (sub_eq_zero.mpr hy.2) (sub_eq_zero.mpr hz.2)
  intro x y z hx hy hz
  by_contra! hn
  rcases lt_or_gt_of_ne hn.1 with hxy|hyx <;>
    rcases lt_or_gt_of_ne hn.2.1 with hxz|hzx <;>
    rcases lt_or_gt_of_ne hn.2.2 with hyz|hzy
  all_goals first | exact nope hxy hyz hx hy hz | exact nope hxz hzy hx hz hy |
    exact nope hyx hxz hy hx hz | exact nope hyz hzx hy hz hx |
    exact nope hzx hxy hz hx hy | exact nope hzy hyx hz hy hx | linarith

end
end Perko
