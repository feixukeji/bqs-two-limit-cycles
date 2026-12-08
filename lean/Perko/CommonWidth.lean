import Perko.FinitePositiveArcs
import Perko.ScalarMatches

/-! Compact bounds on section ordinates and the interval of attainable
transverse axis widths (§5.3). All bounds are local to the physical well. -/
namespace Perko.Standard
open Set Filter OAI.QuinticLienard.ScalarArcs
open scoped Topology
noncomputable section

/-- The estimate |endpoint| ≤ max|φ| + √(2t). Its uniformity in h is
essential when the actual potential interval has a finite end. -/
theorem endpoint_bounds {φ u : ℝ → ℝ} {h t a b c : ℝ} (hu : IsArch φ u h t a b)
    (hh : 0 ≤ h) (ht : h < t) (hb : ∀ z ∈ Icc h t, |φ z| ≤ c) :
    -c-Real.sqrt (2*t) ≤ a ∧ b ≤ c+Real.sqrt (2*t) := by
  have htop := abs_le.mp (hb t ⟨ht.le,le_rfl⟩)
  have hss := Real.sq_sqrt (show 0 ≤ 2*t by linarith)
  have hs := Real.sqrt_nonneg (2*t)
  constructor
  · by_cases ha : -c ≤ a
    · linarith
    have hap := lt_of_not_ge ha
    have hup : -c < b := htop.1.trans_lt hu.peak_lt_upper
    let W := fun x : ℝ => u x+(x+c)^2/2
    have hd (x : ℝ) (hx : x ∈ Icc a (-c)) :
        HasDerivAt W (φ (u x)+c) x := by
      have hx' : x ∈ Icc a b := ⟨hx.1,hx.2.trans hup.le⟩
      convert (hu.equation x hx').add ((((hasDerivAt_id x).add_const c).pow 2).div_const 2) using 1
      · rfl
      · dsimp; ring
    have hm : MonotoneOn W (Icc a (-c)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      intro x hx
      have H := interior_subset hx
      rw [(hd x H).deriv]
      linarith [(abs_le.mp (hb (u x) (hu.range_mem x ⟨H.1,H.2.trans hup.le⟩))).1]
    have hW := hm ⟨le_rfl,hap.le⟩ ⟨hap.le,le_rfl⟩ hap.le
    dsimp [W] at hW; rw [hu.lower] at hW
    have hbound := (hu.range_mem (-c) ⟨hap.le,hup.le⟩).2
    by_contra! hneg
    nlinarith [mul_pos (show 0 < -a-c-Real.sqrt (2*t) by linarith)
      (show 0 < -a-c+Real.sqrt (2*t) by linarith)]
  · by_cases he : b ≤ c
    · linarith
    have hcb := lt_of_not_ge he
    have hac : a < c := hu.lower_lt_peak.trans_le htop.2
    let W := fun x : ℝ => u x+(x-c)^2/2
    have hd (x : ℝ) (hx : x ∈ Icc c b) :
        HasDerivAt W (φ (u x)-c) x := by
      have hx' : x ∈ Icc a b := ⟨hac.le.trans hx.1,hx.2⟩
      convert (hu.equation x hx').add ((((hasDerivAt_id x).sub_const c).pow 2).div_const 2) using 1
      · rfl
      · dsimp; ring
    have hm : AntitoneOn W (Icc c b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      intro x hx
      have H := interior_subset hx
      rw [(hd x H).deriv]
      linarith [(abs_le.mp (hb (u x) (hu.range_mem x ⟨hac.le.trans H.1,H.2⟩))).2]
    have hW := hm ⟨le_rfl,hcb.le⟩ ⟨hcb.le,le_rfl⟩ hcb.le
    dsimp [W] at hW; rw [hu.upper] at hW
    have hbound := (hu.range_mem c ⟨hac.le,hcb.le⟩).2
    by_contra! hneg
    nlinarith [mul_pos (show 0 < b-c-Real.sqrt (2*t) by linarith)
      (show 0 < b-c+Real.sqrt (2*t) by linarith)]

/-- Given the endpoints of the positive-level arches, both one-sided
limits exist, including at a possibly nontransverse top. -/
theorem axis_limits {φ A B : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hφ : ContinuousOn φ (Icc 0 t))
    (φ₀ : φ 0 = 0) (arch : ∀ h ∈ Ioo 0 t, ∃ u, IsArch φ u h t (A h) (B h))
    (ma : MonotoneOn A (Ioo 0 t)) (mb : AntitoneOn B (Ioo 0 t)) :
    ∃ a b : ℝ, Tendsto A (𝓝[>] 0) (𝓝 a) ∧ Tendsto B (𝓝[>] 0) (𝓝 b) ∧ a ≤ 0 ∧ 0 ≤ b := by
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have low (h) (hh : h ∈ Ioo 0 t) := endpoint_bounds (arch h hh).choose_spec hh.1.le hh.2
    (fun z (hz : z ∈ Icc h t) => (show |φ z| ≤ c by simpa [Real.norm_eq_abs] using hc z ⟨hh.1.le.trans hz.1,hz.2⟩))
  have n := Set.nonempty_Ioo.mpr ht
  have hA := ma.tendsto_nhdsWithin_Ioo_right n ⟨-c-Real.sqrt (2*t), fun _ ⟨h,hh,he⟩ => he ▸ (low h hh).1⟩
  have hB := mb.tendsto_nhdsWithin_Ioo_right n ⟨c+Real.sqrt (2*t), fun _ ⟨h,hh,he⟩ => he ▸ (low h hh).2⟩
  have hlim : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have he := (hφ 0 ⟨le_rfl,ht.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT ht)
    simpa only [ContinuousWithinAt,φ₀] using he
  refine ⟨_,_,hA,hB,le_of_tendsto_of_tendsto hA hlim ?_,le_of_tendsto_of_tendsto hlim hB ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT ht] with h hh using (arch h hh).choose_spec.lower_transverse.le
  · filter_upwards [Ioo_mem_nhdsGT ht] with h hh using (arch h hh).choose_spec.upper_transverse.le

/-- Order passes to the axis. No uniform distance from a saddle or a
uniform lower bound on phase velocity is presumed. -/
theorem axis_transverse_interval {cap : ℝ} {A B : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (ha : ∀ t ∈ Ioo 0 cap, Tendsto (fun h => A h t) (𝓝[>] 0) (𝓝 (a t)))
    (hb : ∀ t ∈ Ioo 0 cap, Tendsto (fun h => B h t) (𝓝[>] 0) (𝓝 (b t)))
    (hord : ∀ t ∈ Ioo 0 cap, ∀ T ∈ Ioo t cap, ∀ h ∈ Ioo 0 t,
      A h T ≤ A h t ∧ B h t ≤ B h T) :
    OrdConnected {t | t ∈ Ioo 0 cap ∧ a t < 0 ∧ 0 < b t} := by
  constructor
  rintro x ⟨hx,hxa,hxb⟩ y ⟨hy,_,_⟩ v hv
  rcases hv.1.lt_or_eq with h | h
  · have hv' : v ∈ Ioo 0 cap := ⟨hx.1.trans h,hv.2.trans_lt hy.2⟩
    have H : ∀ᶠ u in 𝓝[>] (0:ℝ), A u v ≤ A u x ∧ B u x ≤ B u v := by
      filter_upwards [Ioo_mem_nhdsGT hx.1] with u hu using hord x hx v ⟨h,hv'.2⟩ u hu
    exact ⟨hv',(le_of_tendsto_of_tendsto (ha v hv') (ha x hx) (H.mono fun _ h => h.1)).trans_lt hxa,
      hxb.trans_le (le_of_tendsto_of_tendsto (hb x hx) (hb v hv') (H.mono fun _ h => h.2))⟩
  · simpa [← h] using (show x ∈ {t | t ∈ Ioo 0 cap ∧ a t < 0 ∧ 0 < b t} from ⟨hx,hxa,hxb⟩)

theorem common_width_interval {A B : Set ℝ} {f g : ℝ → ℝ}
    (hA : OrdConnected A) (hB : OrdConnected B)
    (hf : ContinuousOn f A) (hg : ContinuousOn g B) :
    OrdConnected ((f '' A) ∩ (g '' B)) := by
  have F := (isPreconnected_iff_ordConnected.mpr hA).image f hf
  have G := (isPreconnected_iff_ordConnected.mpr hB).image g hg
  exact (isPreconnected_iff_ordConnected.mp F).inter (isPreconnected_iff_ordConnected.mp G)

/-- Quantitative transversal endpoint estimate. Once the positive-base
left endpoint is a fixed distance below φ(0)=0 (right above it),
the remaining motion down to u=0 is at most h/distance. No derivative
of φ at 0 is used; the estimate is uniform for nearby tops. -/
theorem endpoint_extension_estimate {φ A B : ℝ → ℝ} {a b h ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε)
    (hA : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 a)) (hB : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 b))
    (hDA : ∀ u ∈ Ioc 0 h, HasDerivAt A ((φ u-A u)⁻¹) u)
    (hDB : ∀ u ∈ Ioc 0 h, HasDerivAt B (-(B u-φ u)⁻¹) u)
    (hφ : ∀ u ∈ Ioc 0 h, |φ u| ≤ ε) (ha0 : A h ≤ -(2*ε)) (hb0 : 2*ε ≤ B h)
    (hAo : MonotoneOn A (Ioc 0 h)) (hBo : AntitoneOn B (Ioc 0 h)) :
    A h-h/ε ≤ a ∧ a ≤ A h ∧ B h ≤ b ∧ b ≤ B h+h/ε := by
  have hhh : h ∈ Ioc 0 h := ⟨hh,le_rfl⟩
  have bound (u : ℝ) (hu : u ∈ Ioc 0 h) : A h-h/ε ≤ A u ∧ B u ≤ B h+h/ε := by
    rcases hu.2.lt_or_eq with hlt|heq
    · have hsub : Icc u h ⊆ Ioc 0 h := fun x hx => ⟨hu.1.trans_le hx.1,hx.2⟩
      have haI := fun x (hx : x ∈ Icc u h) => hDA x (hsub hx)
      have hbI := fun x (hx : x ∈ Icc u h) => hDB x (hsub hx)
      obtain ⟨v,hv,hs⟩ := exists_hasDerivAt_eq_slope A _ hlt
        (fun x hx => (haI x hx).continuousAt.continuousWithinAt)
        (fun x hx => haI x (Ioo_subset_Icc_self hx))
      obtain ⟨w,hw,hs'⟩ := exists_hasDerivAt_eq_slope B _ hlt
        (fun x hx => (hbI x hx).continuousAt.continuousWithinAt)
        (fun x hx => hbI x (Ioo_subset_Icc_self hx))
      have hv' := hsub (Ioo_subset_Icc_self hv)
      have hw' := hsub (Ioo_subset_Icc_self hw)
      have hva : A v ≤ A h := hAo hv' hhh hv'.2
      have hwb : B h ≤ B w := hBo hw' hhh hw'.2
      have haD : ε ≤ φ v-A v := by linarith [(abs_le.mp (hφ _ hv')).1]
      have hbD : ε ≤ B w-φ w := by linarith [(abs_le.mp (hφ _ hw')).2]
      have sA : (A h-A u)/(h-u) ≤ 1/ε := by
        rw [← hs,← one_div]; exact one_div_le_one_div_of_le hε haD
      have sB : (B h-B u)/(h-u) ≥ -(1/ε) := by
        rw [← hs',← one_div]; exact neg_le_neg (one_div_le_one_div_of_le hε hbD)
      have p := sub_pos.mpr hlt
      have dA := (div_le_iff₀ p).mp sA
      have dB := (le_div_iff₀ p).mp sB
      have hpos := div_nonneg hu.1.le hε.le
      constructor <;> linarith [show (1/ε)*(h-u) = h/ε-u/ε by ring]
    · subst u; have := div_pos hh hε; exact ⟨by linarith,by linarith⟩
  have hin : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioc 0 h := Ioc_mem_nhdsGT hh
  exact ⟨ge_of_tendsto hA (hin.mono (fun u hu => (bound u hu).1)),
    le_of_tendsto hA (hin.mono fun u hu => hAo hu hhh hu.2),
    ge_of_tendsto hB (hin.mono fun u hu => hBo hu hhh hu.2),
    le_of_tendsto hB (hin.mono (fun u hu => (bound u hu).2))⟩

/-- Continuous, strictly increasing widths on an open interval have open
range, including when the range is bounded above at a saddle. -/
theorem open_width_image {T : Set ℝ} {r : ℝ → ℝ} (ho : IsOpen T) (hc : OrdConnected T)
    (hr : ContinuousOn r T) (hm : StrictMonoOn r T) : IsOpen (r '' T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨u,v,⟨hu,hv⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds ht)
  let x := (u+t)/2
  let y := (v+t)/2
  have hx : x < t := by dsimp [x]; linarith
  have hy : t < y := by dsimp [y]; linarith
  have hxT : x ∈ T := hsub ⟨by dsimp [x]; linarith, hx.trans hv⟩
  have hyT : y ∈ T := hsub ⟨hu.trans hy,by dsimp [y]; linarith⟩
  refine mem_of_superset (Ioo_mem_nhds (hm hxT ht hx) (hm ht hyT hy)) ?_
  intro z hz
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc (hx.trans hy).le (hr.mono (hc.out hxT hyT))
    (show z ∈ Icc (r x) (r y) from ⟨hz.1.le,hz.2.le⟩)
  exact ⟨w,hc.out hxT hyT hw,he⟩

end
end Perko.Standard
