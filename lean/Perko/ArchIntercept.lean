import Perko.InterceptComparison

/-! The two actual positive-base arches in the intercept argument:
the genuine specimen arc and the unrestricted fitted quadratic arc. -/

namespace Perko.ArcComparison

open OAI.QuinticLienard
open ScalarArcs QuadraticCoordinates WidthCoordinates PolynomialModel
open Set Filter
open scoped Topology ContDiff

/-- A quadratic model sharing the real half-width and relative midpoint
of a positive-base arc must have its slope cross the actual one. -/
theorem slope_cross_of_fitted_arch
    {φ slope u : ℝ → ℝ} {h t a b lam K r : ℝ}
    (hu : IsArch φ u h t a b) (hht : h<t) (hr : r=(b-a)/2)
    (hm : H ((lam,K),r)=(a+b)/2-φ h)
    (hφ : ContinuousOn φ (Icc h t))
    (hD : ∀ x ∈ Ioo h t, HasDerivAt φ (slope x) x)
    (hSlope : ContinuousOn slope (Ioo h t)) :
    ∃ x ∈ Ioo h t, slope x=lam+K*(x-h) := by
  have hab := hu.lower_lt_peak.trans hu.peak_lt_upper
  have hrp : 0 < r := by rw [hr]; linarith
  let p := (lam,K)
  let ψ (x : ℝ) := PolynomialModel.profile (p,x)
  let t' := peakAtWidth profile ((p,0),r)
  have hTop := peak_spec profile profile_contDiff model_local_flow (p := p) (h := 0) hrp
  have hDiffψ : ContDiff ℝ 1 ψ :=
    (profile_contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  let a' := lower ψ 0 t'
  let b' := upper ψ 0 t'
  let u' := archFunction ψ 0 t'
  have hArch : IsArch ψ u' 0 t' a' b' := chosen_arch (entire_arch_exists hDiffψ hTop.1)
  have hWidth : (b'-a')/2=r := hTop.2
  have hMid : (b'+a')/2=(a+b)/2-φ h := by
    have he : (b'+a')/2-ψ 0=H ((lam,K),r) := rfl
    rw [show ψ 0=0 by simp [ψ,profile],sub_zero,hm] at he
    exact he
  have hA' : a'=a-φ h := by linarith only [hWidth,hMid,hr]
  have hB' : b'=b-φ h := by linarith only [hWidth,hMid,hr]
  let za (y : ℝ) := u (y+φ h)-h
  let Φ (x : ℝ) := φ (h+x)-φ h
  let k (x : ℝ) := slope (h+x)
  have hphi0 : Φ 0=0 := by simp [Φ]
  have hPhi : ContinuousOn Φ (Icc 0 (t-h)) :=
    (hφ.comp (by fun_prop) (by intro x hx; constructor <;> linarith [hx.1,hx.2])).sub continuousOn_const
  have hS : ContinuousOn k (Ioo 0 (t-h)) :=
    hSlope.comp (by fun_prop) (by intro x hx; constructor <;> linarith [hx.1,hx.2])
  have hPD (x : ℝ) (hx : x ∈ Ioo 0 (t-h)) : HasDerivAt Φ (k x) x := by
    have hCalc := (hD (h+x) ⟨by linarith [hx.1],by linarith [hx.2]⟩).comp x
      ((hasDerivAt_id x).const_add h)
    have hh := (hCalc.sub_const (φ h))
    simpa only [Φ,k,Function.comp_def,id_eq,mul_one,add_comm h] using hh
  have hIn (y : ℝ) (hy : y ∈ Ioo a' b') : y+φ h ∈ Ioo a b := by
    constructor <;> linarith only [hy.1,hy.2,hA',hB']
  have hZA (y : ℝ) (hy : y ∈ Ioo a' b') :
      HasDerivAt za (Φ (za y)-y) y := by
    have hd := (hu.equation (y+φ h) (Ioo_subset_Icc_self (hIn y hy))).comp y
      ((hasDerivAt_id y).add_const (φ h))
    have hPH : h+za y=u (y+φ h) := by unfold za; ring
    have hCalc := hd.sub_const h
    have he : φ (u (y+φ h))-(y+φ h)=Φ (za y)-y := by unfold Φ; rw [hPH]; ring
    rw [mul_one,he] at hCalc
    simpa only [Function.comp_def,id_eq,za] using hCalc
  have hRange (y : ℝ) (hy : y ∈ Ioo a' b') : za y ∈ Ioc 0 (t-h) := by
    have hp := hIn y hy
    have hge : h < u (y+φ h) := by
      rcases le_total (y+φ h) (φ t) with hs|hs
      · simpa only [hu.lower] using hu.inc ⟨le_rfl,hu.lower_lt_peak.le⟩ ⟨hp.1.le,hs⟩ hp.1
      · simpa only [hu.upper] using hu.dec ⟨hs,hp.2.le⟩ ⟨hu.peak_lt_upper.le,le_rfl⟩ hp.2
    exact ⟨sub_pos.mpr hge,by unfold za; linarith [(hu.range_mem _ (Ioo_subset_Icc_self hp)).2]⟩
  have haU : za a'=0 := by unfold za; rw [hA',sub_add_cancel,hu.lower,sub_self]
  have hbU : za b'=0 := by unfold za; rw [hB',sub_add_cancel,hu.upper,sub_self]
  have hZAc : ContinuousOn za (Icc a' b') := by
    exact (hu.continuous.comp (continuous_id.add continuous_const)).continuousOn.sub continuousOn_const
  have hψA (y : ℝ) (hy : y ∈ Ioo a' b') :
      HasDerivAt u' (lam*u' y+K*(u' y)^2/2-y) y := by
    have hh := hArch.equation y (Ioo_subset_Icc_self hy)
    change HasDerivAt u' (PolynomialModel.profile ((lam,K),u' y)-y) y at hh
    convert hh using 1
    unfold PolynomialModel.profile
    ring
  obtain ⟨x,hx,hEq⟩ := slope_cross_of_same_endpoints
    (by linarith [hA',hB']) (sub_pos.mpr hht) hZAc hArch.continuous.continuousOn
    ⟨haU,hArch.lower⟩ ⟨hbU,hArch.upper⟩ hRange hphi0 hPhi hPD hS hZA hψA
  refine ⟨h+x,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
  dsimp [k] at hEq
  rwa [show h+x-h=x by ring]

end Perko.ArcComparison
