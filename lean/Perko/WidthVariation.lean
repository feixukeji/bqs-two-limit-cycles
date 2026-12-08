import Perko.NormalizedFixedTop
import OAI.Analysis.LienardCycles.PositiveVariation

namespace Perko.Standard
open Set Filter MeasureTheory
open scoped Topology ContDiff
open OAI.QuinticLienard.PartialCalculus OAI.QuinticLienard.ArchVariation

/-- Endpoint first variation implies the width-coordinate moment identity.
Here W is an actual local family, not a fitted model. -/
theorem FixedTopEndpoints.untanh_moment_eq_midpoint_derivative
    {φ u : ℝ → ℝ} {floor t a b h : ℝ} (U : FixedTopArc φ u floor t a b)
    (e : FixedTopEndpoints φ t floor) (hh : h ∈ Ioo floor t)
    (hends : a < e.A h ∧ e.A h < φ t ∧ φ t < e.B h ∧ e.B h < b ∧
      u (e.A h) = h ∧ u (e.B h) = h)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc floor t ⊆ Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    {W : ℝ × ℝ → ℝ}
    (Wa : ∀ y ∈ Icc (e.A h) (e.B h), ContDiffAt ℝ ω W (t,y))
    (Wu : ∀ y ∈ Icc (e.A h) (e.B h), W (t,y) = u y)
    (We : ∀ y ∈ Icc (e.A h) (e.B h), ∀ᶠ q in 𝓝 (t,y),
      HasDerivAt (fun y' => W (q.1,y')) (φ (W q)-q.2) q.2)
    (Wp : ∀ᶠ t' in 𝓝 t, W (t',φ t') = t')
    {L R : ℝ → ℝ} (hL : L t = e.A h) (hR : R t = e.B h)
    (hLd : DifferentiableAt ℝ L t) (hRd : DifferentiableAt ℝ R t)
    (hLhit : ∀ᶠ t' in 𝓝 t, W (t',L t') = h)
    (hRhit : ∀ᶠ t' in 𝓝 t, W (t',R t') = h) :
    0 < deriv (fun T => (R T-L T)/2) t ∧
      FixedTopEndpoints.untanh (e.moment u h) =
        deriv (fun T => (R T+L T)/2-φ h) t /
          deriv (fun T => (R T-L T)/2) t := by
  obtain ⟨ha,hap,hpb,hb,hA,hB⟩ := hends
  let v (y : ℝ) := first W (t,y)
  let c (y : ℝ) := deriv φ (u y)
  let p := φ t
  have hp : p ∈ Icc (e.A h) (e.B h) := ⟨hap.le,hpb.le⟩
  have hAB := hap.trans hpb
  have hmaps (y : ℝ) (hy : y ∈ Icc (e.A h) (e.B h)) : u y ∈ Ioc floor t := by
    have hsub : y ∈ Icc a b := ⟨ha.le.trans hy.1,hy.2.trans hb.le⟩
    refine ⟨?_,(U.range_mem _ hsub).2⟩
    rcases le_total y p with hl|hr
    · have hm := U.inc.monotoneOn
        (show e.A h ∈ Icc a p from ⟨ha.le,hap.le⟩)
        (show y ∈ Icc a p from ⟨hsub.1,hl⟩) hy.1
      rw [hA] at hm
      exact hh.1.trans_le hm
    · have hm := U.dec.antitoneOn
        (show y ∈ Icc p b from ⟨hr,hsub.2⟩)
        (show e.B h ∈ Icc p b from ⟨hpb.le,hb.le⟩) hy.2
      rw [hB] at hm
      exact hh.1.trans_le hm
  have hDφ (x : ℝ) (hx : x ∈ Ω) : DifferentiableAt ℝ φ x :=
    (hφ.differentiableOn (by norm_num) _ hx).differentiableAt (hΩ.mem_nhds hx)
  have hdc : ContinuousOn (deriv φ) Ω := by
    have h := (contDiffOn_succ_iff_deriv_of_isOpen hΩ).mp
      (show ContDiffOn ℝ (1+1) φ Ω from hφ)
    exact h.2.2.continuousOn
  have hc : ContinuousOn c (Icc (e.A h) (e.B h)) :=
    hdc.comp (U.continuous.mono (Icc_subset_Icc ha.le hb.le)) (fun y hy => hΩmem (hmaps y hy))
  have hv (y : ℝ) (hy : y ∈ Icc (e.A h) (e.B h)) : HasDerivAt v (c y*v y) y := by
    have hv' := fixed_profile_variation (Wa y hy)
      (by rw [Wu y hy]; exact hDφ _ (hΩmem (hmaps y hy))) (We y hy)
    simpa only [c,v,Wu y hy] using hv'
  have hv0 : v p = 1 := by
    apply moving_peak_variation (Wa _ hp) (hDφ _ (hΩmem ⟨e.base_lt_top,le_rfl⟩)) Wp
    have hh := (We _ hp).self_of_nhds
    simpa [p,Wu _ hp,U.peak] using hh
  let c₀ := IccExtend hAB.le (fun x : Icc (e.A h) (e.B h) => c x)
  have hc₀ : Continuous c₀ := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp hc)
  have hce (y : ℝ) (hy : y ∈ Icc (e.A h) (e.B h)) : c₀ y = c y := by
    simp [c₀,IccExtend,projIcc_of_mem hAB.le hy]
  have hV (y : ℝ) (hy : y ∈ Icc (e.A h) (e.B h)) :
      v y = Real.exp (∫ x in p..y, c x) := by
    have hh := positive_homogeneous hc₀
      (fun x hx => (hv x hx).continuousAt.continuousWithinAt)
      (fun y hy => by simpa only [hce y hy] using hv y hy) hp hv0 y hy
    rw [hh]
    congr 1
    exact intervalIntegral.integral_congr (fun x hx => hce x (uIcc_subset_Icc hp hy hx))
  have hA' : e.A h ∈ Icc (e.A h) (e.B h) := ⟨le_rfl,hAB.le⟩
  have hB' : e.B h ∈ Icc (e.A h) (e.B h) := ⟨hAB.le,le_rfl⟩
  have hLvar := hit_variation
    (show DifferentiableAt ℝ W (t,L t) by rw [hL]; exact (Wa _ hA').differentiableAt (by simp))
    hLd (hasDerivAt_const t h) hLhit
  have hRvar := hit_variation
    (show DifferentiableAt ℝ W (t,R t) by rw [hR]; exact (Wa _ hB').differentiableAt (by simp))
    hRd (hasDerivAt_const t h) hRhit
  have hAL : second W (t,e.A h) = φ h-e.A h := by
    have H := (We _ hA').self_of_nhds
    exact (second_hasDerivAt ((Wa _ hA').differentiableAt (by simp))).unique
      (by simpa [Wu _ hA',hA] using H)
  have hBR : second W (t,e.B h) = φ h-e.B h := by
    have H := (We _ hB').self_of_nhds
    exact (second_hasDerivAt ((Wa _ hB').differentiableAt (by simp))).unique
      (by simpa [Wu _ hB',hB] using H)
  rw [hL,hAL] at hLvar
  rw [hR,hBR] at hRvar
  let α := φ h-e.A h
  let β := e.B h-φ h
  have hα : 0 < α := sub_pos.mpr (e.lower _ hh)
  have hβ : 0 < β := sub_pos.mpr (e.upper _ hh)
  let Avel := Real.exp (∫ y in p..e.A h, c y)/α
  let Bvel := Real.exp (∫ y in p..e.B h, c y)/β
  have hApos : 0 < Avel := by unfold Avel; positivity
  have hBpos : 0 < Bvel := by unfold Bvel; positivity
  have hlD : deriv L t = -Avel := by
    have HV := hV _ hA'
    change first W (t,e.A h) = _ at HV
    rw [HV] at hLvar
    unfold Avel
    rw [← neg_div]
    apply (eq_div_iff hα.ne').mpr
    linarith
  have hrD : deriv R t = Bvel := by
    have HV := hV _ hB'
    change first W (t,e.B h) = _ at HV
    rw [HV] at hRvar
    unfold Bvel
    apply (eq_div_iff hβ.ne').mpr
    change deriv R t * (e.B h-φ h) = _
    linarith
  have hRT : HasDerivAt (fun T => (R T-L T)/2) ((Bvel+Avel)/2) t := by
    have h := ((hRd.hasDerivAt).sub hLd.hasDerivAt).div_const 2
    simpa [hrD,hlD,sub_neg_eq_add] using h
  have hMT : HasDerivAt (fun T => (R T+L T)/2-φ h) ((Bvel-Avel)/2) t := by
    have h := ((hRd.hasDerivAt.add hLd.hasDerivAt).div_const 2).sub_const (φ h)
    simpa [hrD,hlD,sub_eq_add_neg] using h
  rw [hRT.deriv,hMT.deriv]
  refine ⟨by positivity,?_⟩
  have hcA : IntervalIntegrable c volume p (e.A h) :=
    (hc.mono (uIcc_subset_Icc hp hA')).intervalIntegrable
  have hcB : IntervalIntegrable c volume p (e.B h) :=
    (hc.mono (uIcc_subset_Icc hp hB')).intervalIntegrable
  have hSplit := intervalIntegral.integral_interval_sub_left hcB hcA
  have hExp : Real.exp (2*e.moment u h) = Bvel/Avel := by
    have H : 2*e.moment u h =
        (∫ y in p..e.B h, c y)-(∫ y in p..e.A h, c y)+Real.log α-Real.log β := by
      unfold FixedTopEndpoints.moment
      change 2*(((∫ y in e.A h..e.B h, c y)+Real.log α-Real.log β)/2) = _
      rw [hSplit]
      ring
    rw [H,Real.exp_sub,Real.exp_add,Real.exp_sub,Real.exp_log hα,Real.exp_log hβ]
    unfold Avel Bvel
    field_simp [hα.ne',hβ.ne',(Real.exp_pos _).ne']
  unfold FixedTopEndpoints.untanh
  rw [hExp]
  have heq₁ : Bvel/Avel-1=(Bvel-Avel)/Avel := by field_simp
  have heq₂ : Bvel/Avel+1=(Bvel+Avel)/Avel := by field_simp
  rw [heq₁,heq₂]
  field_simp [(add_pos hBpos hApos).ne']

end Perko.Standard
