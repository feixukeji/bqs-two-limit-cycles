import Perko.AxisDomain
import Perko.CanonicalFit

namespace Perko.Standard
open Set Filter
open scoped Topology ContDiff
open OAI.QuinticLienard.ScalarArcs MeasureTheory

private theorem cutoff_profile_continuous {φ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hc : ContinuousOn φ (Icc 0 t)) :
    Continuous (fun h => φ (max 0 (min t h))) :=
  hc.comp_continuous (by fun_prop) (fun _ => ⟨le_max_left _ _,max_le ht (min_le_left _ _)⟩)

private theorem arch_nested
    {φ : ℝ → ℝ} {t cap h k : ℝ} (hp : ContDiffOn ℝ 1 φ (Ioo 0 cap))
    (ht : t < cap) (hh : h ∈ Ioo 0 t) (hk : k ∈ Ioo 0 t) (hkh : k ≤ h) :
    Icc (finiteLower φ h t) (finiteUpper φ h t) ⊆
      Icc (finiteLower φ k t) (finiteUpper φ k t) ∧
    EqOn (finiteArchChoices φ h t).1 (finiteArchChoices φ k t).1
      (Icc (finiteLower φ h t) (finiteUpper φ h t)) := by
  rcases lt_or_eq_of_le hkh with H|rfl
  · have A := finiteArch_spec (positive_arch_exists_finite hp hk.1 hk.2 ht)
    have B := finiteArch_spec (positive_arch_exists_finite hp hh.1 hh.2 ht)
    obtain ⟨a,b,ha,hb,C⟩ := subarch_finite hp hk.1 H hh.2 ht A
    obtain ⟨rfl,rfl,h⟩ := positive_arch_unique_finite hp hh.1 hh.2 ht B C
    exact ⟨Icc_subset_Icc ha.le hb.le,h⟩
  · exact ⟨Subset.rfl,fun _ _ => rfl⟩

set_option maxHeartbeats 900000 in
/-- A canonical transverse axis top has a genuine scalar arch. Positive
subarches are glued by uniqueness; a uniform Lipschitz bound controls
the only singular limit (the two zero-height endpoints). -/
theorem axis_arch_from_transverse
    {φ : ℝ → ℝ} {cap t : ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap))
    (ht : t ∈ Ioo 0 cap) (hpc : ContinuousOn φ (Icc 0 t)) (hzero : φ 0 = 0)
    (hA : axisLower φ t < 0) (hB : 0 < axisUpper φ t) :
    ∃ u, IsAxisArch φ u t (axisLower φ t) (axisUpper φ t) := by
  classical
  let a := axisLower φ t
  let b := axisUpper φ t
  let p := φ t
  let A (h : ℝ) := finiteLower φ h t
  let B (h : ℝ) := finiteUpper φ h t
  let arch (h : ℝ) := (finiteArchChoices φ h t).1
  have hEnds := finite_end_axis_limits hφ ht hpc hzero
  have hAa : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 a) := hEnds.1
  have hBb : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 b) := hEnds.2.1
  have hN : Ioo 0 t ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT ht.1
  have hSpec (h : ℝ) (hh : h ∈ Ioo 0 t) : IsArch φ (arch h) h t (A h) (B h) :=
    finiteArch_spec (positive_arch_exists_finite hφ hh.1 hh.2 ht.2)
  have hStrict (h : ℝ) (hh : h ∈ Ioo 0 t) : a < A h ∧ B h < b := by
    obtain ⟨k,hk,hkh⟩ := exists_between hh.1
    have hk' : k ∈ Ioo 0 t := ⟨hk,hkh.trans hh.2⟩
    have hf := finite_end_order hφ ht
    have ha₀ : a ≤ A k := by
      apply le_of_tendsto hAa
      filter_upwards [Ioo_mem_nhdsGT hk] with x hx
      exact (hf.1 ⟨hx.1,hx.2.trans hk'.2⟩ hk' hx.2).le
    have hb₀ : B k ≤ b := by
      apply ge_of_tendsto hBb
      filter_upwards [Ioo_mem_nhdsGT hk] with x hx
      exact (hf.2 ⟨hx.1,hx.2.trans hk'.2⟩ hk' hx.2).le
    exact ⟨ha₀.trans_lt (hf.1 hk' hh hkh),(hf.2 hk' hh hkh).trans_le hb₀⟩
  have hAP : a < p := by
    have H := hSpec (t/2) ⟨by linarith [ht.1],by linarith [ht.1]⟩
    exact (hStrict _ ⟨by linarith [ht.1],by linarith [ht.1]⟩).1.trans H.lower_lt_peak
  have hBP : p < b := by
    have H := hSpec (t/2) ⟨by linarith [ht.1],by linarith [ht.1]⟩
    exact H.peak_lt_upper.trans (hStrict _ ⟨by linarith [ht.1],by linarith [ht.1]⟩).2
  have hab := hAP.trans hBP
  let reach (y : ℝ) := ∃ h ∈ Ioo 0 t, y ∈ Icc (A h) (B h)
  let u (y : ℝ) := if H : reach y then arch (Classical.choose H) y else 0
  have uOn (h : ℝ) (hh : h ∈ Ioo 0 t) : EqOn u (arch h) (Icc (A h) (B h)) := by
    intro y hy
    have he : reach y := ⟨h,hh,hy⟩
    obtain ⟨hk,hy'⟩ := Classical.choose_spec he
    unfold u
    rw [dite_eq_left he]
    rcases le_total h (Classical.choose he) with H|H
    · exact (arch_nested hφ ht.2 hk hh H).2 hy'
    · exact ((arch_nested hφ ht.2 hh hk H).2 hy).symm
  have hReach (y : ℝ) (hy : y ∈ Ioo a b) :
      ∃ h ∈ Ioo 0 t, y ∈ Ioo (A h) (B h) := by
    have ha : ∀ᶠ h in 𝓝[>] (0:ℝ), A h < y := hAa (Iio_mem_nhds hy.1)
    have hb : ∀ᶠ h in 𝓝[>] (0:ℝ), y < B h := hBb (Ioi_mem_nhds hy.2)
    have hN' : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 t := hN
    obtain ⟨h,ht,ha,hb⟩ := (hN'.and (ha.and hb)).exists
    exact ⟨h,ht,ha,hb⟩
  have h0a : u a = 0 := by
    have hn : ¬reach a := fun ⟨h,hh,ha⟩ => ((hStrict h hh).1.not_ge ha.1)
    simp [u,hn]
  have h0b : u b = 0 := by
    have hn : ¬reach b := fun ⟨h,hh,hb⟩ => ((hStrict h hh).2.not_ge hb.2)
    simp [u,hn]
  have hdu (y : ℝ) (hy : y ∈ Ioo a b) : HasDerivAt u (φ (u y)-y) y := by
    obtain ⟨h,hh,hy'⟩ := hReach y hy
    have H := (hSpec h hh).equation y (Ioo_subset_Icc_self hy')
    rw [← uOn h hh (Ioo_subset_Icc_self hy')] at H
    exact H.congr_of_eventuallyEq (Filter.mem_of_superset (Icc_mem_nhds hy'.1 hy'.2)
      (fun x hx => uOn h hh hx))
  have hRange (y : ℝ) (hy : y ∈ Ioo a b) : 0 < u y ∧ u y ≤ t := by
    obtain ⟨h,hh,hy'⟩ := hReach y hy
    rw [uOn h hh (Ioo_subset_Icc_self hy')]
    have H := (hSpec h hh).range_mem y (Ioo_subset_Icc_self hy')
    exact ⟨hh.1.trans_le H.1,H.2⟩
  have hpeak : u p = t := by
    obtain ⟨h,hh,hyp⟩ := hReach p ⟨hAP,hBP⟩
    rw [uOn h hh (Ioo_subset_Icc_self hyp)]
    exact (hSpec h hh).peak
  -- The derivative is uniformly bounded in ordinate on the actual arch.
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hpc
  have hbound (y : ℝ) (hy : y ∈ Ioo a b) : ‖deriv u y‖ ≤ K+max |a| |b| := by
    rw [(hdu y hy).deriv]
    have h1 : ‖φ (u y)‖ ≤ K := hK _ ⟨(hRange y hy).1.le,(hRange y hy).2⟩
    have h2 : ‖y‖ ≤ max |a| |b| := by
      rw [Real.norm_eq_abs,abs_le]
      constructor
      · linarith [neg_abs_le a,le_max_left |a| |b|,hy.1]
      · exact hy.2.le.trans ((le_abs_self b).trans (le_max_right |a| |b|))
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hLip (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
      ‖u x-u y‖ ≤ (K+max |a| |b|)*‖x-y‖ := by
    exact (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hdu z hz).differentiableAt) (fun z hz => hbound z hz) hy hx
  have hEa : ∀ᶠ h in 𝓝[>] (0:ℝ), u (A h)=h := by
    filter_upwards [hN] with h hh
    have H := hSpec h hh
    exact (uOn h hh ⟨le_rfl,(H.lower_lt_peak.trans H.peak_lt_upper).le⟩).trans H.lower
  have hEb : ∀ᶠ h in 𝓝[>] (0:ℝ), u (B h)=h := by
    filter_upwards [hN] with h hh
    have H := hSpec h hh
    exact (uOn h hh ⟨(H.lower_lt_peak.trans H.peak_lt_upper).le,le_rfl⟩).trans H.upper
  have limits (y : ℝ) (hy : y ∈ Ioo a b) :
      ‖u y‖ ≤ (K+max |a| |b|)*‖y-a‖ ∧
      ‖u y‖ ≤ (K+max |a| |b|)*‖y-b‖ := by
    constructor
    · have hl : Tendsto (fun h => ‖u y-h‖) (𝓝[>] (0:ℝ)) (𝓝 ‖u y‖) := by
        simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => u y) _ _).sub
          (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))).norm
      have hr := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => u y - u y + y) (𝓝[>] (0:ℝ)) (𝓝 (u y-u y+y))).sub hAa).norm.const_mul (K+max |a| |b|)
      have hr' : Tendsto (fun h => (K+max |a| |b|)*‖y-A h‖) (𝓝[>] (0:ℝ))
          (𝓝 ((K+max |a| |b|)*‖y-a‖)) := by simpa using hr
      apply le_of_tendsto_of_tendsto hl hr'
      filter_upwards [hN,hEa] with h hh he
      have H := hSpec h hh
      have ha := hStrict h hh
      simpa [he] using hLip _ _ hy ⟨ha.1,H.lower_lt_peak.trans (H.peak_lt_upper.trans ha.2)⟩
    · have hl : Tendsto (fun h => ‖u y-h‖) (𝓝[>] (0:ℝ)) (𝓝 ‖u y‖) := by
        simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => u y) _ _).sub
          (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))).norm
      have hr := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => y) (𝓝[>] (0:ℝ)) (𝓝 y)).sub hBb).norm.const_mul (K+max |a| |b|)
      apply le_of_tendsto_of_tendsto hl hr
      filter_upwards [hN,hEb] with h hh he
      have H := hSpec h hh
      have hb := hStrict h hh
      simpa [he] using hLip _ _ hy ⟨hb.1.trans (H.lower_lt_peak.trans H.peak_lt_upper),hb.2⟩
  have hca : ContinuousWithinAt u (Icc a b) a := by
    rw [ContinuousWithinAt,h0a]
    apply squeeze_zero_norm' (a := fun y => (K+max |a| |b|)*‖y-a‖)
    · filter_upwards [show Icc a b ∈ 𝓝[Icc a b] a from self_mem_nhdsWithin,
        (gt_mem_nhds hab).filter_mono (nhdsWithin_le_nhds : 𝓝[Icc a b] a ≤ 𝓝 a)] with y hy hyb
      rcases lt_or_eq_of_le hy.1 with ha|ha
      · exact (limits y ⟨ha,hyb⟩).1
      · subst y; simp [h0a]
    · have hh := ((continuous_id.sub (continuous_const (y:=a))).norm.continuousAt (x:=a)).tendsto.const_mul (K+max |a| |b|)
      simpa using hh.mono_left (nhdsWithin_le_nhds : 𝓝[Icc a b] a ≤ 𝓝 a)
  have hcb : ContinuousWithinAt u (Icc a b) b := by
    rw [ContinuousWithinAt,h0b]
    apply squeeze_zero_norm' (a := fun y => (K+max |a| |b|)*‖y-b‖)
    · filter_upwards [show Icc a b ∈ 𝓝[Icc a b] b from self_mem_nhdsWithin,
        (lt_mem_nhds hab).filter_mono (nhdsWithin_le_nhds : 𝓝[Icc a b] b ≤ 𝓝 b)] with y hy hya
      rcases lt_or_eq_of_le hy.2 with hb|hb
      · exact (limits y ⟨hya,hb⟩).2
      · subst y; simp [h0b]
    · have hh := ((continuous_id.sub (continuous_const (y:=b))).norm.continuousAt (x:=b)).tendsto.const_mul (K+max |a| |b|)
      simpa using hh.mono_left (nhdsWithin_le_nhds : 𝓝[Icc a b] b ≤ 𝓝 b)
  have huc : ContinuousOn u (Icc a b) := by
    intro y hy
    rcases lt_or_eq_of_le hy.1 with h₁|h₁
    · rcases lt_or_eq_of_le hy.2 with h₂|h₂
      · exact (hdu _ ⟨h₁,h₂⟩).continuousAt.continuousWithinAt
      · subst y; exact hcb
    · have Y : y=a := h₁.symm
      subst y; exact hca
  have hPhi : ContinuousOn (φ ∘ u) (Icc a b) := by
    apply hpc.comp huc
    intro y hy
    rcases lt_or_eq_of_le hy.1 with h₁|h₁
    · rcases lt_or_eq_of_le hy.2 with h₂|h₂
      · exact ⟨(hRange _ ⟨h₁,h₂⟩).1.le,(hRange _ ⟨h₁,h₂⟩).2⟩
      · subst y; rw [h0b]; exact ⟨le_rfl,ht.1.le⟩
    · have Y : y=a := h₁.symm
      subst y; exact ⟨by simp [h0a],by simp [h0a,ht.1.le]⟩
  have hdP : DifferentiableOn ℝ u (Ioo a b) := fun y hy => (hdu y hy).differentiableAt.differentiableWithinAt
  have hDa : HasDerivWithinAt u (-a) (Ici a) a := by
    have hn : Ioo a b ∈ 𝓝[>] a := Ioo_mem_nhdsGT hab
    have hf : ContinuousWithinAt (φ ∘ u) (Ioi a) a :=
      ((hPhi a ⟨le_rfl,hab.le⟩).mono Ioo_subset_Icc_self).mono_of_mem_nhdsWithin hn
    have H := hf.sub continuousWithinAt_id
    change Tendsto (fun x => φ (u x)-x) (𝓝[>] a) (𝓝 (φ (u a)-a)) at H
    rw [h0a,hzero,zero_sub] at H
    exact hasDerivWithinAt_Ici_of_tendsto_deriv hdP (hca.mono Ioo_subset_Icc_self) hn
      (H.congr' (Filter.mem_of_superset hn fun y hy => (hdu y hy).deriv.symm))
  have hDb : HasDerivWithinAt u (-b) (Iic b) b := by
    have hn : Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
    have hf : ContinuousWithinAt (φ ∘ u) (Iio b) b :=
      ((hPhi b ⟨hab.le,le_rfl⟩).mono Ioo_subset_Icc_self).mono_of_mem_nhdsWithin hn
    have H := hf.sub continuousWithinAt_id
    change Tendsto (fun x => φ (u x)-x) (𝓝[<] b) (𝓝 (φ (u b)-b)) at H
    rw [h0b,hzero,zero_sub] at H
    exact hasDerivWithinAt_Iic_of_tendsto_deriv hdP (hcb.mono Ioo_subset_Icc_self) hn
      (H.congr' (Filter.mem_of_superset hn fun y hy => (hdu y hy).deriv.symm))
  have incD (y : ℝ) (hy : y ∈ Ioo a p) : 0 < deriv u y := by
    obtain ⟨h,hh,hy'⟩ := hReach y ⟨hy.1,hy.2.trans hBP⟩
    have A' := (hSpec h hh)
    have F := fixedTopArc_of_positive hh.1 hh.2 ht.2 hφ A'
    have H := F.incDer y ⟨hy'.1,hy.2⟩
    have E : u =ᶠ[𝓝 y] arch h :=
      Filter.mem_of_superset (Icc_mem_nhds hy'.1 hy'.2) (fun x hx => uOn h hh hx)
    rwa [E.deriv_eq]
  have decD (y : ℝ) (hy : y ∈ Ioo p b) : deriv u y < 0 := by
    obtain ⟨h,hh,hy'⟩ := hReach y ⟨hAP.trans hy.1,hy.2⟩
    have A' := hSpec h hh
    have F := fixedTopArc_of_positive hh.1 hh.2 ht.2 hφ A'
    have H := F.decDer y ⟨hy.1,hy'.2⟩
    have E : u =ᶠ[𝓝 y] arch h :=
      Filter.mem_of_superset (Icc_mem_nhds hy'.1 hy'.2) (fun x hx => uOn h hh hx)
    rwa [E.deriv_eq]
  have hInc : StrictMonoOn u (Icc a p) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (huc.mono (Icc_subset_Icc_right hBP.le))
      (by simpa only [interior_Icc] using incD)
  have hDec : StrictAntiOn u (Icc p b) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (huc.mono (Icc_subset_Icc_left hAP.le))
      (by simpa only [interior_Icc] using decD)
  refine ⟨u,huc,ht.1,⟨hAP,hBP⟩,hpeak,h0a,h0b,hA,hB,hDa,hDb,hdu,?_,hInc,hDec,incD,decD⟩
  intro y hy
  rcases lt_or_eq_of_le hy.1 with h₁|h₁
  · rcases lt_or_eq_of_le hy.2 with h₂|h₂
    · exact ⟨(hRange _ ⟨h₁,h₂⟩).1.le,(hRange _ ⟨h₁,h₂⟩).2⟩
    · subst y; rw [h0b]; exact ⟨le_rfl,ht.1.le⟩
  · have Y : y=a := h₁.symm
    subst y; rw [h0a]; exact ⟨le_rfl,ht.1.le⟩


/-- All positive subarcs of a genuine axis arch can be indexed by their
actual base potential. Their endpoints approach the two axis points. -/
theorem IsAxisArch.positiveTruncations
    {φ u : ℝ → ℝ} {t a b cap : ℝ} (U : IsAxisArch φ u t a b)
    (ht : t < cap) (hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap)) :
    ∃ l r : ℝ → ℝ,
      Tendsto l (𝓝[>] (0:ℝ)) (𝓝 a) ∧ Tendsto r (𝓝[>] (0:ℝ)) (𝓝 b) ∧
      ∀ h ∈ Ioo 0 t, a < l h ∧ r h < b ∧ u (l h)=h ∧ u (r h)=h ∧
        ∃ w, IsArch φ w h t (l h) (r h) ∧ EqOn w u (Icc (l h) (r h)) := by
  let p := φ t
  obtain ⟨L,hLc,hL,hL₀,_⟩ := intervalInverse U.peak_mem.1
    (U.continuous.mono (Icc_subset_Icc_right U.peak_mem.2.le)) U.inc U.lower U.peak
  let flip (y : ℝ) := -y
  have hMap (x : ℝ) (hx : x ∈ Icc (-b) (-p)) : flip x ∈ Icc p b :=
    ⟨by change p ≤ -x; linarith [hx.2],by change -x ≤ b; linarith [hx.1]⟩
  have hC : ContinuousOn (u ∘ flip) (Icc (-b) (-p)) :=
    (U.continuous.mono (Icc_subset_Icc_left U.peak_mem.1.le)).comp continuous_neg.continuousOn hMap
  have hM : StrictMonoOn (u ∘ flip) (Icc (-b) (-p)) :=
    fun _ hx _ hy hxy => U.dec (hMap _ hy) (hMap _ hx) (neg_lt_neg hxy)
  obtain ⟨R,hRc,hR,hR₀,_⟩ := intervalInverse (neg_lt_neg U.peak_mem.2) hC hM
    (show u (flip (-b))=0 by simpa [flip] using U.upper)
    (show u (flip (-p))=t by simpa [flip] using U.peak)
  have he (h : ℝ) (hh : h ∈ Ioo 0 t) :
      ∃ w, IsArch φ w h t (L h) (-R h) ∧ EqOn w u (Icc (L h) (-R h)) := by
    obtain ⟨x,hx⟩ := hL h (Ioo_subset_Icc_self hh)
    obtain ⟨y,hy⟩ := hR h (Ioo_subset_Icc_self hh)
    have hXu' : u (L h)=h := hx
    have hyC : -R h ∈ Icc p b := hMap _ y
    have hyu : u (-R h)=h := hy
    have hxa : a < L h := lt_of_le_of_ne x.1 (fun H => by rw [← H,U.lower] at hXu'; exact hh.1.ne hXu')
    have hxp : L h < p := lt_of_le_of_ne x.2 (fun H => by rw [H,U.peak] at hXu'; exact hh.2.ne hXu'.symm)
    have hyp : p < -R h := lt_of_le_of_ne hyC.1 (fun H => by rw [← H,U.peak] at hyu; exact hh.2.ne hyu.symm)
    have hyb : -R h < b := lt_of_le_of_ne hyC.2 (fun H => by rw [H,U.upper] at hyu; exact hh.1.ne hyu)
    let A₀ := (a+L h)/2
    let B₀ := (b-R h)/2
    have hA : a < A₀ := by dsimp [A₀]; linarith
    have hA' : A₀ < L h := by dsimp [A₀]; linarith
    have hB : -R h < B₀ := by dsimp [B₀]; linarith
    have hB' : B₀ < b := by dsimp [B₀]; linarith
    let f (y : ℝ) := u (max A₀ (min B₀ y))
    have hAB₀ := hA'.trans ((hxp.trans hyp).trans hB)
    have hfC : Continuous f :=
      (U.continuous.mono (Icc_subset_Icc hA.le hB'.le)).comp_continuous
        (by fun_prop) (fun _ => ⟨le_max_left _ _,max_le hAB₀.le (min_le_left _ _)⟩)
    have hfEq (y : ℝ) (hy : y ∈ Icc (L h) (-R h)) : f =ᶠ[𝓝 y] u := by
      filter_upwards [Icc_mem_nhds (hA'.trans_le hy.1) (hy.2.trans_lt hB)] with x hx
      simp [f,min_eq_right hx.2,max_eq_right hx.1]
    have heq (y : ℝ) (hy : y ∈ Icc (L h) (-R h)) : f y=u y := (hfEq y hy).self_of_nhds
    obtain ⟨ψ,_,_,hψ,_,_,hψeq⟩ := profile_extension_on_compact hh.1 hh.2 ht hφ
    have hψt : ψ t=φ t := hψeq ⟨hh.2.le,le_rfl⟩
    have hRange (y : ℝ) (hy : y ∈ Icc (L h) (-R h)) : u y ∈ Icc h t := by
      have hz : y ∈ Icc a b := ⟨hxa.le.trans hy.1,hy.2.trans hyb.le⟩
      refine ⟨?_,(U.range_mem y hz).2⟩
      rcases le_total y p with hl|hr
      · exact hXu' ▸ U.inc.monotoneOn ⟨hxa.le,hxp.le⟩ ⟨hz.1,hl⟩ hy.1
      · exact hyu ▸ U.dec.antitoneOn ⟨hr,hz.2⟩ ⟨hyp.le,hyb.le⟩ hy.2
    have hD (y : ℝ) (hy : y ∈ Icc (L h) (-R h)) :
        HasDerivAt f (ψ (f y)-y) y := by
      have h := U.equation y ⟨hxa.trans_le hy.1,hy.2.trans_lt hyb⟩
      rw [heq _ hy,hψeq (hRange y hy)]
      exact h.congr_of_eventuallyEq (hfEq y hy)
    have hp : f (ψ t)=t := by rw [hψt,heq _ ⟨hxp.le,hyp.le⟩,U.peak]
    have hhalf : L h < -R h := hxp.trans hyp
    have H := IsArch.of_solution_and_hits hψ hfC hD (hψt.symm ▸ hxp) (hψt.symm ▸ hyp) hp
      ((heq _ ⟨le_rfl,hhalf.le⟩).trans hXu') ((heq _ ⟨hhalf.le,le_rfl⟩).trans hyu)
    have A := H.congr_profile hh.2.le hψeq.symm
    exact ⟨f,A,fun y hy => heq y hy⟩
  have hHH (h : ℝ) (hh : h ∈ Ioo 0 t) :
      a < L h ∧ -R h < b ∧ u (L h)=h ∧ u (-R h)=h := by
    have H := hL h (Ioo_subset_Icc_self hh)
    have K := hR h (Ioo_subset_Icc_self hh)
    have hK := hMap _ K.1
    have Hu : u (L h)=h := H.2
    have Ku : u (-R h)=h := K.2
    refine ⟨lt_of_le_of_ne H.1.1 ?_,lt_of_le_of_ne hK.2 ?_,Hu,Ku⟩
    · intro h; rw [← h,U.lower] at Hu; exact hh.1.ne Hu
    · intro h; rw [h,U.upper] at Ku; exact hh.1.ne Ku
  have hLlim := (hLc 0 (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,U.top_pos.le⟩)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT U.top_pos)
  have hRlim := (hRc.neg 0 (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,U.top_pos.le⟩)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT U.top_pos)
  have hL' : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 a) := by
    change Tendsto L (𝓝[>] (0:ℝ)) (𝓝 (L 0)) at hLlim
    rwa [hL₀] at hLlim
  have hR' : Tendsto (-R) (𝓝[>] (0:ℝ)) (𝓝 b) := by
    change Tendsto (-R) (𝓝[>] (0:ℝ)) (𝓝 (-R 0)) at hRlim
    rwa [hR₀,neg_neg] at hRlim
  exact ⟨L,-R,hL',hR',fun h hh => ⟨(hHH h hh).1,(hHH h hh).2.1,
    (hHH h hh).2.2.1,(hHH h hh).2.2.2,he h hh⟩⟩

/-- Conversely, any actual axis arch has the canonical axis endpoints.
Its positive truncations are the unique positive arcs and those
endpoints converge to the actual transverse axis points. -/
theorem IsAxisArch.axis_endpoints_eq
    {φ u : ℝ → ℝ} {t a b cap : ℝ} (U : IsAxisArch φ u t a b)
    (ht : t < cap) (hφ : ContDiffOn ℝ 1 φ (Ioo 0 cap))
    (hpc : ContinuousOn φ (Icc 0 t)) (hzero : φ 0 = 0) :
    axisLower φ t=a ∧ axisUpper φ t=b := by
  let p := φ t
  obtain ⟨L,hLc,hL,hL₀,_⟩ := intervalInverse U.peak_mem.1
    (U.continuous.mono (Icc_subset_Icc_right U.peak_mem.2.le)) U.inc U.lower U.peak
  let flip (y : ℝ) := -y
  have hMap (x : ℝ) (hx : x ∈ Icc (-b) (-p)) : flip x ∈ Icc p b :=
    ⟨by change p ≤ -x; linarith [hx.2],by change -x ≤ b; linarith [hx.1]⟩
  have hC : ContinuousOn (u ∘ flip) (Icc (-b) (-p)) :=
    (U.continuous.mono (Icc_subset_Icc_left U.peak_mem.1.le)).comp continuous_neg.continuousOn hMap
  have hM : StrictMonoOn (u ∘ flip) (Icc (-b) (-p)) :=
    fun _ hx _ hy hxy => U.dec (hMap _ hy) (hMap _ hx) (neg_lt_neg hxy)
  obtain ⟨R,hRc,hR,hR₀,_⟩ := intervalInverse (neg_lt_neg U.peak_mem.2) hC hM
    (show u (flip (-b))=0 by simpa [flip] using U.upper)
    (show u (flip (-p))=t by simpa [flip] using U.peak)
  have he (h : ℝ) (hh : h ∈ Ioo 0 t) :
      L h = finiteLower φ h t ∧ -R h = finiteUpper φ h t := by
    obtain ⟨x,hx⟩ := hL h (Ioo_subset_Icc_self hh)
    obtain ⟨y,hy⟩ := hR h (Ioo_subset_Icc_self hh)
    have hXu' : u (L h)=h := hx
    have hyC : -R h ∈ Icc p b := hMap _ y
    have hyu : u (-R h)=h := hy
    have hxa : a < L h := lt_of_le_of_ne x.1 (fun H => by rw [← H,U.lower] at hXu'; exact hh.1.ne hXu')
    have hxp : L h < p := lt_of_le_of_ne x.2 (fun H => by rw [H,U.peak] at hXu'; exact hh.2.ne hXu'.symm)
    have hyp : p < -R h := lt_of_le_of_ne hyC.1 (fun H => by rw [← H,U.peak] at hyu; exact hh.2.ne hyu.symm)
    have hyb : -R h < b := lt_of_le_of_ne hyC.2 (fun H => by rw [H,U.upper] at hyu; exact hh.1.ne hyu)
    let A₀ := (a+L h)/2
    let B₀ := (b-R h)/2
    have hA : a < A₀ := by dsimp [A₀]; linarith
    have hA' : A₀ < L h := by dsimp [A₀]; linarith
    have hB : -R h < B₀ := by dsimp [B₀]; linarith
    have hB' : B₀ < b := by dsimp [B₀]; linarith
    let f (y : ℝ) := u (max A₀ (min B₀ y))
    have hAB₀ := hA'.trans ((hxp.trans hyp).trans hB)
    have hfC : Continuous f :=
      (U.continuous.mono (Icc_subset_Icc hA.le hB'.le)).comp_continuous
        (by fun_prop) (fun _ => ⟨le_max_left _ _,max_le hAB₀.le (min_le_left _ _)⟩)
    have hfEq (y : ℝ) (hy : y ∈ Icc (L h) (-R h)) : f =ᶠ[𝓝 y] u := by
      filter_upwards [Icc_mem_nhds (hA'.trans_le hy.1) (hy.2.trans_lt hB)] with x hx
      simp [f,min_eq_right hx.2,max_eq_right hx.1]
    have heq (y : ℝ) (hy : y ∈ Icc (L h) (-R h)) : f y=u y := (hfEq y hy).self_of_nhds
    obtain ⟨ψ,_,_,hψ,_,_,hψeq⟩ := profile_extension_on_compact hh.1 hh.2 ht hφ
    have hψt : ψ t=φ t := hψeq ⟨hh.2.le,le_rfl⟩
    have hRange (y : ℝ) (hy : y ∈ Icc (L h) (-R h)) : u y ∈ Icc h t := by
      have hz : y ∈ Icc a b := ⟨hxa.le.trans hy.1,hy.2.trans hyb.le⟩
      refine ⟨?_,(U.range_mem y hz).2⟩
      rcases le_total y p with hl|hr
      · exact hXu' ▸ U.inc.monotoneOn ⟨hxa.le,hxp.le⟩ ⟨hz.1,hl⟩ hy.1
      · exact hyu ▸ U.dec.antitoneOn ⟨hr,hz.2⟩ ⟨hyp.le,hyb.le⟩ hy.2
    have hD (y : ℝ) (hy : y ∈ Icc (L h) (-R h)) :
        HasDerivAt f (ψ (f y)-y) y := by
      have h := U.equation y ⟨hxa.trans_le hy.1,hy.2.trans_lt hyb⟩
      rw [heq _ hy,hψeq (hRange y hy)]
      exact h.congr_of_eventuallyEq (hfEq y hy)
    have hp : f (ψ t)=t := by rw [hψt,heq _ ⟨hxp.le,hyp.le⟩,U.peak]
    have hhalf : L h < -R h := hxp.trans hyp
    have H := IsArch.of_solution_and_hits hψ hfC hD (hψt.symm ▸ hxp) (hψt.symm ▸ hyp) hp
      ((heq _ ⟨le_rfl,hhalf.le⟩).trans hXu') ((heq _ ⟨hhalf.le,le_rfl⟩).trans hyu)
    have A := H.congr_profile hh.2.le hψeq.symm
    have B := finiteArch_spec (positive_arch_exists_finite hφ hh.1 hh.2 ht)
    have J := positive_arch_unique_finite hφ hh.1 hh.2 ht A B
    exact ⟨J.1,J.2.1⟩
  have hN := Ioo_mem_nhdsGT U.top_pos
  have limL := (hLc 0 (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,U.top_pos.le⟩)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT U.top_pos)
  have limR := (hRc.neg 0 (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,U.top_pos.le⟩)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT U.top_pos)
  have hL' : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 a) := by
    change Tendsto L (𝓝[>] (0:ℝ)) (𝓝 (L 0)) at limL
    rwa [hL₀] at limL
  have hR' : Tendsto (-R) (𝓝[>] (0:ℝ)) (𝓝 b) := by
    change Tendsto (-R) (𝓝[>] (0:ℝ)) (𝓝 (-R 0)) at limR
    rwa [hR₀,neg_neg] at limR
  have h := finite_end_axis_limits hφ ⟨U.top_pos,ht⟩ hpc hzero
  exact ⟨tendsto_nhds_unique h.1 (hL'.congr' (Filter.mem_of_superset hN (fun x hx => (he x hx).1))),
    tendsto_nhds_unique h.2.1 (hR'.congr' (Filter.mem_of_superset hN (fun x hx => (he x hx).2)))⟩


/-- An actual scalar arch on a finite attained height range gives a genuine
physical graph with transverse section endpoints. -/
theorem IsAxisArch.toAxisArm
    {F g V u : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {t a b zT : ℝ} {side : Bool}
    (hZT : zT ∈ I) (hside : if side then 1 < zT else zT < 1) (ht : V zT=t)
    (U : IsAxisArch (profile F V I side) u t a b) :
    ∃ arm : AxisArm F V I a b side,
      EqOn (V ∘ arm.z) u (Icc a b) ∧ arm.z (profile F V I side t)=zT := by
  obtain ⟨hc,hm⟩ := S.inverse_continuousOn_closed hZT side hside
  let Z := branchInverse V I side
  let z := Z ∘ u
  have huc (y : ℝ) (hy : y ∈ Icc a b) : u y ∈ Icc 0 (V zT) :=
    ⟨(U.range_mem y hy).1,(U.range_mem y hy).2.trans_eq ht.symm⟩
  have hBi (x : ℝ) (hx : x ∈ Icc 0 (V zT)) : V (Z x)=x := by
    have hVc : ContinuousOn V I := fun z hz => (S.potential z hz).continuousAt.continuousWithinAt
    have h01 : V 1=0 := S.v1
    have hV : ∃ y ∈ Branch I side, V y=x := by
      cases side
      · have hs : zT<1 := hside
        have hsub := S.convex.ordConnected.out hZT S.one_mem
        obtain ⟨y,hy,hvy⟩ := intermediate_value_Icc' hs.le (hVc.mono hsub)
          (show x ∈ Icc (V 1) (V zT) by rw [h01]; exact hx)
        exact ⟨y,⟨hsub hy,hy.2⟩,hvy⟩
      · have hs : 1<zT := hside
        have hsub := S.convex.ordConnected.out S.one_mem hZT
        obtain ⟨y,hy,hvy⟩ := intermediate_value_Icc hs.le (hVc.mono hsub)
          (show x ∈ Icc (V 1) (V zT) by rw [h01]; exact hx)
        exact ⟨y,⟨hsub hy,hy.1⟩,hvy⟩
    have he := Classical.choose_spec hV
    have hEq := S.branchInverse_value he.1
    rw [he.2] at hEq
    change V (branchInverse V I side x)=x
    rw [hEq,he.2]
  have hEq : EqOn (V ∘ z) u (Icc a b) :=
    fun y hy => hBi (u y) (huc _ hy)
  have hab := U.peak_mem.1.trans U.peak_mem.2
  have hSide (y : ℝ) (hy : y ∈ Ioo a b) :
      if side then 1 < z y else z y < 1 := by
    have HH : z y ∈ Branch I side := hm (huc y (Ioo_subset_Icc_self hy))
    have hn : z y ≠ 1 := by
      intro H
      have hEq := hEq (Ioo_subset_Icc_self hy)
      change V (z y)=u y at hEq
      rw [H,S.v1] at hEq
      rcases le_total y (profile F V I side t) with h|h
      · have hu := U.inc (show a ∈ Icc a (profile F V I side t) from ⟨le_rfl,U.peak_mem.1.le⟩)
          (show y ∈ Icc a (profile F V I side t) from ⟨hy.1.le,h⟩) hy.1
        rw [U.lower,← hEq] at hu
        exact lt_irrefl _ hu
      · have hu := U.dec (show y ∈ Icc (profile F V I side t) b from ⟨h,hy.2.le⟩)
          (show b ∈ Icc (profile F V I side t) b from ⟨U.peak_mem.2.le,le_rfl⟩) hy.2
        rw [U.upper,← hEq] at hu
        exact lt_irrefl _ hu
    cases side
    · exact lt_of_le_of_ne HH.2 hn
    · exact lt_of_le_of_ne HH.2 hn.symm
  let arm : AxisArm F V I a b side := {
    z := z
    z_cont := hc.comp U.continuous huc
    lives := fun y hy => (hm (huc y hy)).1
    left := by change branchInverse V I side (u a)=1; rw [U.lower,S.branchInverse_of_one]
    rightEnd := by change branchInverse V I side (u b)=1; rw [U.upper,S.branchInverse_of_one]
    side := hSide
    ode := by
      intro y hy
      have he := U.equation y hy
      have hf : profile F V I side (u y)=F (z y) := rfl
      rw [hf] at he
      exact he.congr_of_eventuallyEq
        (Filter.mem_of_superset (Icc_mem_nhds hy.1 hy.2) (fun x hx => hEq hx))
  }
  refine ⟨arm,hEq,?_⟩
  change branchInverse V I side (u (profile F V I side t))=zT
  rw [U.peak,← ht]
  exact S.branchInverse_value (show zT ∈ Branch I side from ⟨hZT,by cases side <;> exact hside.le⟩)

end Perko.Standard
