import Perko.PositiveScalarFlow

namespace Perko.Standard
open Set Filter
open scoped Topology ContDiff
open OAI.QuinticLienard OAI.QuinticLienard.ScalarArcs
open OAI.QuinticLienard.PartialCalculus OAI.QuinticLienard.ArchVariation

/-- Exact canonical endpoint family, jointly analytic on the finite
positive-height domain of the physical standard profile. -/
theorem canonical_endpoints_analytic
    {s j k η ξ zCap h t : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hj : 0 < j) (hz : s < zCap)
    (side rev : Bool) (hzside : if side then 1 < zCap else zCap < 1)
    (hh : 0 < h) (hht : h < t) (ht : t < potentialV s j zCap) :
    let φ := profile (fun z => if rev then primitiveF k η ξ z else -primitiveF k η ξ z)
      (potentialV s j) (Ioi s) side
    let L := (fun p : ℝ × ℝ => finiteLower φ p.2 p.1)
    let R := (fun p : ℝ × ℝ => finiteUpper φ p.2 p.1)
    ContDiffAt ℝ ω L (t,h) ∧ ContDiffAt ℝ ω R (t,h) ∧
      first L (t,h) < 0 ∧ 0 < first R (t,h) ∧
      second L (t,h) = 1/(φ h-L (t,h)) ∧ second R (t,h) = 1/(φ h-R (t,h)) := by
  intro φ L R
  let cap := potentialV s j zCap
  let u := (finiteArchChoices φ h t).1
  let a := L (t,h)
  let b := R (t,h)
  obtain ⟨Ω,hΩ,hΩC,hφc⟩ := normalized_profile_open_of_top (k:=k) (η:=η) (ξ:=ξ)
    hs hs1 hj hz side rev hzside
  have hΩC' : Ioc 0 cap ⊆ Ω := hΩC
  have hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap) :=
    (hφc.of_le (by norm_num)).mono (Ioo_subset_Ioc_self.trans hΩC')
  have hφa (x : ℝ) (hx : x ∈ Ioo 0 cap) : ContDiffAt ℝ ω φ x := by
    obtain ⟨z,hz',hzs,he⟩ := finite_profile_at (k:=k) (η:=η) (ξ:=ξ)
      hs hs1 hj hz side rev hzside ⟨hx.1,hx.2.le⟩
    rw [← he]
    exact StandardAnalyticFlow.normalized_profile_contDiffAt hs hs1 hj hz' side rev hzs
  have U : IsArch φ u h t a b := finiteArch_spec (positive_arch_exists_finite hφ hh hht ht)
  let h₀ := h/2
  have hh₀ : 0 < h₀ := by dsimp [h₀]; linarith
  have h₀h : h₀ < h := by dsimp [h₀]; linarith
  obtain ⟨u₀,a₀,b₀,U₀⟩ := positive_arch_exists_finite hφ hh₀ (h₀h.trans hht) ht
  obtain ⟨a₁,b₁,ha₁,hb₁,U₁⟩ := subarch_finite hφ hh₀ h₀h hht ht U₀
  obtain ⟨ha₀,hb₀,huEq⟩ := positive_arch_unique_finite hφ hh hht ht U₁ U
  subst a₁ b₁
  obtain ⟨W,hPeak,hW⟩ := analytic_family_of_positive_arch hs hs1 hj hz side rev hzside
    hh₀ (h₀h.trans hht) ht U₀
  have hsub : Icc a b ⊆ Icc a₀ b₀ := Icc_subset_Icc ha₁.le hb₁.le
  have hWuv (y : ℝ) (hy : y ∈ Icc a b) : W (t,y)=u y :=
    ((hW y (hsub hy)).1).trans (huEq hy)
  obtain ⟨hLa,hRa,hL0,hR0,hHit⟩ := finite_endpoints_eq_germs hφ hh hht ht U
    (fun y hy => (hW y hy).2.1) (fun y hy => (hW y hy).2.2)
    hWuv hPeak ha₁ hb₁ (hφa _ ⟨hh.trans hht,ht⟩).continuousAt
    (fun y hy => by
      rw [(hW y hy).1]
      exact ⟨hh₀.trans_le (U₀.range_mem y hy).1,(U₀.range_mem y hy).2.trans_lt ht⟩)
  change L (t,h)=a at hL0
  change R (t,h)=b at hR0
  change ContDiffAt ℝ ω L (t,h) at hLa
  change ContDiffAt ℝ ω R (t,h) at hRa
  change (∀ᶠ q in 𝓝 (t,h), W (q.1,L q)=q.2 ∧ W (q.1,R q)=q.2) at hHit
  have hab := U.lower_lt_peak.trans U.peak_lt_upper
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hdA : HasDerivAt (fun y => W (t,y)) (φ h-a) a := by
    have h := ((hW a (hsub ha)).2.2).self_of_nhds
    rwa [hWuv _ ha,U.lower] at h
  have hdB : HasDerivAt (fun y => W (t,y)) (φ h-b) b := by
    have h := ((hW b (hsub hb)).2.2).self_of_nhds
    rwa [hWuv _ hb,U.upper] at h
  have hLA : HasDerivAt (fun y => W (t,y)) (φ h-L (t,h)) (L (t,h)) := by rwa [hL0]
  have hLB : HasDerivAt (fun y => W (t,y)) (φ h-R (t,h)) (R (t,h)) := by rwa [hR0]
  have hAneg : 0 < φ h-L (t,h) := hL0.symm ▸ sub_pos.mpr U.lower_transverse
  have hBpos : φ h-R (t,h) < 0 := hR0.symm ▸ sub_neg.mpr U.upper_transverse
  have hCtop : ContinuousAt (fun s : ℝ => (s,h)) t := continuousAt_id.prodMk continuousAt_const
  have hCbase : ContinuousAt (fun s : ℝ => (t,s)) h := continuousAt_const.prodMk continuousAt_id
  have hLP : ∀ᶠ x in 𝓝 t, W (x,L (x,h))=h := (hCtop.eventually hHit).mono fun _ u => u.1
  have hRP : ∀ᶠ x in 𝓝 t, W (x,R (x,h))=h := (hCtop.eventually hHit).mono fun _ u => u.2
  have hLtop := first_hasDerivAt (hLa.differentiableAt (by simp))
  have hRtop := first_hasDerivAt (hRa.differentiableAt (by simp))
  have hLbase := second_hasDerivAt (hLa.differentiableAt (by simp))
  have hRbase := second_hasDerivAt (hRa.differentiableAt (by simp))
  have hLder := hit_variation
    (show DifferentiableAt ℝ W (t,L (t,h)) by rw [hL0]; exact ((hW _ (hsub ha)).2.1.differentiableAt (by simp)))
    hLtop.differentiableAt (hasDerivAt_const t h) hLP
  have hRder := hit_variation
    (show DifferentiableAt ℝ W (t,R (t,h)) by rw [hR0]; exact ((hW _ (hsub hb)).2.1.differentiableAt (by simp)))
    hRtop.differentiableAt (hasDerivAt_const t h) hRP
  have hwa (y : ℝ) (hy : y ∈ Icc a b) : ContDiffAt ℝ ω W (t,y) := (hW y (hsub hy)).2.1
  have hwe (y : ℝ) (hy : y ∈ Icc a b) : ∀ᶠ q in 𝓝 (t,y),
      HasDerivAt (fun x => W (q.1,x)) (φ (W q)-q.2) q.2 := (hW y (hsub hy)).2.2
  have hPV : ∀ y ∈ Icc a b, 0 < first W (t,y) := by
    let v (y : ℝ) := first W (t,y)
    let c (y : ℝ) := deriv φ (W (t,y))
    have hud (y : ℝ) (hy : y ∈ Icc a b) : W (t,y) ∈ Ioo 0 cap := by
      rw [hWuv _ hy]
      exact ⟨hh.trans_le (U.range_mem y hy).1,(U.range_mem y hy).2.trans_lt ht⟩
    have hD (y : ℝ) (hy : y ∈ Icc a b) : HasDerivAt v (c y*v y) y :=
      fixed_profile_variation (hwa y hy) ((hφa _ (hud y hy)).differentiableAt (by simp)) (hwe y hy)
    have hp' : φ t ∈ Icc a b := ⟨U.lower_lt_peak.le,U.peak_lt_upper.le⟩
    have hv₀ : v (φ t)=1 := by
      apply moving_peak_variation (hwa _ hp') ((hφa _ ⟨hh.trans hht,ht⟩).differentiableAt (by simp)) hPeak
      have H := (hwe _ hp').self_of_nhds
      simpa [hWuv _ hp',U.peak] using H
    have hc : ContinuousOn c (Icc a b) := by
      intro y hy
      have hψ : ContinuousAt (deriv φ) (W (t,y)) := by
        have h2 := (hφa _ (hud y hy)).of_le (show (2:ℕ∞ω) ≤ ω by norm_num)
        obtain ⟨Ω,hΩ,hmem,hreg⟩ := h2.contDiffOn' le_rfl (by norm_num)
        have hreg' : ContDiffOn ℝ (1+1) φ Ω := by
          rw [show (1+1:ℕ∞ω)=2 by rfl]
          exact hreg.mono (fun y hy => ⟨Or.inr (mem_univ y),hy⟩)
        exact ((contDiffOn_succ_iff_deriv_of_isOpen hΩ).mp hreg').2.2.continuousOn.continuousAt
          (hΩ.mem_nhds hmem)
      have hwy : ContinuousAt (fun y => W (t,y)) y :=
        (hwa y hy).continuousAt.comp (f:=fun y : ℝ => (t,y)) (continuousAt_const.prodMk continuousAt_id)
      exact (hψ.comp (f:=fun y : ℝ => W (t,y)) hwy).continuousWithinAt
    exact OAI.QuinticLienard.PositiveVariation.positive_homogeneous_on hc
      (fun y hy => (hD _ hy).continuousAt.continuousWithinAt) hD hp' hv₀
  have hsecA : second W (t,L (t,h))=φ h-L (t,h) := by
    apply (second_hasDerivAt _).unique hLA
    rw [hL0]
    exact (hwa _ ha).differentiableAt (by simp)
  have hsecB : second W (t,R (t,h))=φ h-R (t,h) := by
    apply (second_hasDerivAt _).unique hLB
    rw [hR0]
    exact (hwa _ hb).differentiableAt (by simp)
  rw [hLtop.deriv,hsecA] at hLder
  rw [hRtop.deriv,hsecB] at hRder
  have hlp : 0 < first W (t,L (t,h)) := by rw [hL0]; exact hPV _ ha
  have hrp : 0 < first W (t,R (t,h)) := by rw [hR0]; exact hPV _ hb
  have hLD : HasDerivAt (fun x => L (t,x)) (1/(φ h-L (t,h))) h := by
    rw [one_div]
    have hc : ContinuousAt (fun x => L (t,x)) h :=
      hLa.continuousAt.comp (f:=fun x : ℝ => (t,x)) hCbase
    exact HasDerivAt.of_local_left_inverse hc hLA hAneg.ne'
      ((hCbase.eventually hHit).mono fun _ H => H.1)
  have hRD : HasDerivAt (fun x => R (t,x)) (1/(φ h-R (t,h))) h := by
    rw [one_div]
    have hc : ContinuousAt (fun x => R (t,x)) h :=
      hRa.continuousAt.comp (f:=fun x : ℝ => (t,x)) hCbase
    exact HasDerivAt.of_local_left_inverse hc hLB hBpos.ne
      ((hCbase.eventually hHit).mono fun _ H => H.2)
  refine ⟨hLa,hRa,?_,?_,hLbase.unique hLD,hRbase.unique hRD⟩
  · exact neg_of_mul_neg_left (by linarith only [hLder,hlp]) hAneg.le
  · exact pos_of_mul_neg_left (by linarith only [hRder,hrp]) hBpos.le


/-- Peak positivity on an analytically varying scalar family, using only
a compact neighborhood of its reference state values. -/
theorem finite_positive_peak_variation {φ u : ℝ → ℝ} {W : ℝ × ℝ → ℝ}
    {h t a b cap : ℝ} (hh : 0 < h) (hht : h < t) (ht : t < cap)
    (U : IsArch φ u h t a b) (hφa : ∀ x ∈ Ioo 0 cap, ContDiffAt ℝ ω φ x)
    (hwa : ∀ y ∈ Icc a b, ContDiffAt ℝ ω W (t,y))
    (hWuv : ∀ y ∈ Icc a b, W (t,y)=u y)
    (hwe : ∀ y ∈ Icc a b, ∀ᶠ q in 𝓝 (t,y),
      HasDerivAt (fun x => W (q.1,x)) (φ (W q)-q.2) q.2)
    (hPeak : ∀ᶠ x in 𝓝 t, W (x,φ x)=x) :
    ∀ y ∈ Icc a b, 0 < first W (t,y) := by
  let v (y : ℝ) := first W (t,y)
  let c (y : ℝ) := deriv φ (W (t,y))
  have hud (y : ℝ) (hy : y ∈ Icc a b) : W (t,y) ∈ Ioo 0 cap := by
    rw [hWuv _ hy]
    exact ⟨hh.trans_le (U.range_mem y hy).1,(U.range_mem y hy).2.trans_lt ht⟩
  have hD (y : ℝ) (hy : y ∈ Icc a b) : HasDerivAt v (c y*v y) y :=
    fixed_profile_variation (hwa y hy) ((hφa _ (hud y hy)).differentiableAt (by simp)) (hwe y hy)
  have hp' : φ t ∈ Icc a b := ⟨U.lower_lt_peak.le,U.peak_lt_upper.le⟩
  have hv₀ : v (φ t)=1 := by
    apply moving_peak_variation (hwa _ hp') ((hφa _ ⟨hh.trans hht,ht⟩).differentiableAt (by simp)) hPeak
    have H := (hwe _ hp').self_of_nhds
    simpa [hWuv _ hp',U.peak] using H
  have hc : ContinuousOn c (Icc a b) := by
    intro y hy
    have hψ : ContinuousAt (deriv φ) (W (t,y)) := by
      have h2 := (hφa _ (hud y hy)).of_le (show (2:ℕ∞ω) ≤ ω by norm_num)
      obtain ⟨Ω,hΩ,hmem,hreg⟩ := h2.contDiffOn' le_rfl (by norm_num)
      have hreg' : ContDiffOn ℝ (1+1) φ Ω := by
        rw [show (1+1:ℕ∞ω)=2 by rfl]
        exact hreg.mono (fun y hy => ⟨Or.inr (mem_univ y),hy⟩)
      exact ((contDiffOn_succ_iff_deriv_of_isOpen hΩ).mp hreg').2.2.continuousOn.continuousAt
        (hΩ.mem_nhds hmem)
    have hwy : ContinuousAt (fun y => W (t,y)) y :=
      (hwa y hy).continuousAt.comp (f:=fun y : ℝ => (t,y)) (continuousAt_const.prodMk continuousAt_id)
    exact (hψ.comp (f:=fun y : ℝ => W (t,y)) hwy).continuousWithinAt
  exact OAI.QuinticLienard.PositiveVariation.positive_homogeneous_on hc
    (fun y hy => (hD _ hy).continuousAt.continuousWithinAt) hD hp' hv₀

end Perko.Standard
