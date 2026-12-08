import Perko.ActualComparison

namespace Perko.ArcComparison
open OAI.QuinticLienard
open Set Filter
open scoped Topology
open QuadraticCoordinates QuadraticFit

private theorem local_gap_pos {a : ℝ} (ha : |a| < 1) : 0 < 1-a^2 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ha
  nlinarith [mul_pos (show 0 < 1+a by linarith) (sub_pos.mpr h₂)]

private theorem local_flux_strictMono {s : ℝ} (hs : 0 < s) :
    StrictMonoOn (angularFlux s) (Ioo (-1 : ℝ) 1) := by
  have hd (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (angularFlux s) (2*(1+a^2)/(s*(1-a^2)^2)) a := by
    have hpos := local_gap_pos (abs_lt.mpr ha)
    have hnum : HasDerivAt (fun x : ℝ => 2*x) 2 a := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id a).const_mul 2
    have hden : HasDerivAt (fun x : ℝ => s*(1-x^2)) (-2*s*a) a := by
      convert (((hasDerivAt_id a).pow 2).const_sub 1).const_mul s using 1
      · rfl
      · simp only [id_eq]; ring
    unfold angularFlux
    convert hnum.div hden (mul_pos hs hpos).ne' using 1
    · field_simp [hs.ne', hpos.ne']
      ring
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
  intro a ha
  rw [interior_Ioo] at ha
  rw [(hd a ha).deriv]
  have hg := local_gap_pos (abs_lt.mpr ha)
  positivity

private theorem local_contOn_extend_top {f : ℝ → ℝ} {t r : ℝ}
    (hc : ∀ s ∈ Ioc 0 r, ContinuousAt f s)
    (ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 t)) :
    ContinuousOn (fun s => if 0 < s then f s else t) (Icc 0 r) := by
  let g (s : ℝ) := if 0 < s then f s else t
  intro s hs
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst s
    change Tendsto g (𝓝[Icc 0 r] (0:ℝ)) (𝓝 (g 0))
    have hsub : Icc (0:ℝ) r ⊆ insert 0 (Ioi 0) := by
      intro a ha
      rcases eq_or_lt_of_le ha.1 with hl | hl
      · exact Or.inl hl.symm
      · exact Or.inr hl
    apply Tendsto.mono_left _ (nhdsWithin_mono _ hsub)
    rw [nhdsWithin_insert]
    apply tendsto_sup.mpr
    constructor
    · exact tendsto_pure_left.mpr (fun _ hs => mem_of_mem_nhds hs)
    · have hzero : g 0 = t := by simp [g]
      rw [hzero]
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (ite_eq_left (show 0 < u from hu)).symm
  · have heq : ∀ᶠ u in 𝓝 s, f u = g u := by
      filter_upwards [lt_mem_nhds h] with u hu
      exact (ite_eq_left hu).symm
    exact ((hc s ⟨h,hs.2⟩).congr heq).continuousWithinAt

private theorem local_base_zero_variable (Z : ℝ → ℝ) (K : ℝ) :
    Tendsto (fun s => ReferenceCharacteristic.base ((Z s,K),s)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun s : ℝ => -s^2/2) (h := fun _ : ℝ => (0:ℝ))
  · simpa using! (((tendsto_id.mono_left inf_le_left).pow 2).neg.div_const (2:ℝ) :
      Tendsto (fun s : ℝ => -s^2/2) (𝓝[>] (0:ℝ)) (𝓝 (-0^2/2)))
  · exact tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (ReferenceCharacteristic.base_bounds (z := Z s) (k := K) hs).1
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (ReferenceCharacteristic.base_bounds (z := Z s) (k := K) hs).2.le

private theorem local_locally_extend_deriv {f : ℝ → ℝ} {s v c : ℝ} (hs : 0 < s)
    (hd : HasDerivAt f v s) :
    HasDerivAt (fun u => if 0 < u then f u else c) v s :=
  hd.congr_of_eventuallyEq ((lt_mem_nhds hs).mono fun _ hu => ite_eq_left hu)

structure AxisFixedTop (r : ℝ) where
  ratio : ℝ → ℝ
  v : ℝ → ℝ
  height : ℝ → ℝ
  slope : ℝ → ℝ
  q : ℝ → ℝ
  rpos : 0 < r
  ratioLt : ∀ s ∈ Ioc 0 r, |ratio s| < 1
  vLt : ∀ s ∈ Ioc 0 r, |v s| < 1
  heightCont : ContinuousOn height (Icc 0 r)
  ratioAxis : ContinuousWithinAt ratio (Icc 0 r) r
  vAxis : ContinuousWithinAt v (Icc 0 r) r
  slopeTop : Tendsto slope (𝓝[>] (0:ℝ)) (𝓝 (slope 0))
  vTop : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0)
  ratioDer : ∀ s ∈ Ioo 0 r,
    HasDerivAt ratio (slope s * (1-ratio s^2)-2*ratio s/s) s
  vDer : ∀ s ∈ Ioo 0 r,
    HasDerivAt v (angularFlux s (ratio s)*(1-v s^2)) s
  heightDer : ∀ s ∈ Ioo 0 r,
    HasDerivAt height (-s*(1-ratio s^2)) s
  slopeDer : ∀ s ∈ Ioo 0 r,
    HasDerivAt slope (q (height s)*(-s*(1-ratio s^2))) s

namespace AxisFixedTop
noncomputable section
def restrictPositive {r : ℝ} (d : AxisFixedTop r) {b : ℝ} (hb : b ∈ Ioo 0 r) :
    FixedTop b where
  ratio := d.ratio
  v := d.v
  height := d.height
  slope := d.slope
  q := d.q
  rpos := hb.1
  ratioLt := fun s hs => d.ratioLt s ⟨hs.1,hs.2.trans hb.2.le⟩
  vLt := fun s hs => d.vLt s ⟨hs.1,hs.2.trans hb.2.le⟩
  heightCont := d.heightCont.mono (Icc_subset_Icc_right hb.2.le)
  slopeTop := d.slopeTop
  vTop := d.vTop
  ratioDer := fun s hs => d.ratioDer s ⟨hs.1,hs.2.trans_lt hb.2⟩
  vDer := fun s hs => d.vDer s ⟨hs.1,hs.2.trans_lt hb.2⟩
  heightDer := fun s hs => d.heightDer s ⟨hs.1,hs.2.trans_lt hb.2⟩
  slopeDer := fun s hs => d.slopeDer s ⟨hs.1,hs.2.trans_lt hb.2⟩

private theorem strict_ode_sign {E a f : ℝ → ℝ} {r : ℝ}
    (hE : ContinuousOn E (Icc 0 r)) (h0 : E 0 = 0)
    (hDer : ∀ s ∈ Ioo 0 r, HasDerivAt E (f s-a s*E s) s)
    (ha : ∀ s ∈ Ioo 0 r, 0 ≤ a s)
    (hf : ∀ s ∈ Ioo 0 r, f s < 0) :
    ∀ s ∈ Ioo 0 r, E s < 0 := by
  have hn (s : ℝ) (hs : s ∈ Ioo 0 r) : E s ≤ 0 := by
    apply nonpos_of_deriv_nonpos_on_pos hs.1.le
      (hE.mono (fun t ht => ⟨ht.1,ht.2.trans hs.2.le⟩)) h0.le
    · intro t ht hpos
      have hmem : t ∈ Ioo 0 r := ⟨ht.1,ht.2.trans hs.2⟩
      rw [(hDer t hmem).deriv]
      linarith [hf t hmem,mul_nonneg (ha t hmem) hpos.le]
    · intro t ht
      exact (hDer t ⟨ht.1,ht.2.trans hs.2⟩).differentiableAt.differentiableWithinAt
  intro s hs
  apply lt_of_le_of_ne (hn s hs)
  intro h0'
  have hl : IsLocalMax E s := (isOpen_Ioo.eventually_mem hs).mono (fun t ht => by
    rw [h0']
    exact hn t ht)
  have hD := hl.deriv_eq_zero
  rw [(hDer s hs).deriv,h0',mul_zero,sub_zero] at hD
  exact (hf s hs).ne hD

variable {r : ℝ} (d : AxisFixedTop r)

def labels (K : ℝ) (s : ℝ) := label ((K,s),d.ratio s)
def error (K : ℝ) (s : ℝ) := d.slope s - ReferenceCharacteristic.J ((d.labels K s,K),s)
def decay (K : ℝ) (s : ℝ) :=
  ReferenceCharacteristic.Jz ((d.labels K s,K),s)*(1-d.ratio s^2)/ReferenceCharacteristic.Az ((d.labels K s,K),s)
def labelRate (K : ℝ) (s : ℝ) :=
  (1-d.ratio s^2)/ReferenceCharacteristic.Az ((d.labels K s,K),s)
def force (K : ℝ) (s : ℝ) := s*(1-d.ratio s^2)*(K-d.q (d.height s))

theorem label_spec_actual {K s : ℝ} (hs : s ∈ Ioc 0 r) :
    ReferenceCharacteristic.A ((d.labels K s,K),s) = d.ratio s :=
  label_spec hs.1 (d.ratioLt s hs)

theorem label_ode {K s : ℝ} (hs : s ∈ Ioo 0 r) :
    HasDerivAt (d.labels K) (d.labelRate K s*d.error K s) s :=
  (d.restrictPositive hs).label_ode hs.1 (d.ratioLt s ⟨hs.1,hs.2.le⟩) (d.ratioDer s hs)

theorem error_ode {K s : ℝ} (hs : s ∈ Ioo 0 r) :
    HasDerivAt (d.error K) (d.force K s-d.decay K s*d.error K s) s :=
  (d.restrictPositive hs).error_ode ⟨hs.1,le_rfl⟩

theorem actual_ratio_over_width_top :
    Tendsto (fun s => d.ratio s/s) (𝓝[>] (0:ℝ)) (𝓝 (d.slope 0/3)) :=
  (d.restrictPositive (b := r/2) ⟨by linarith [d.rpos],by linarith [d.rpos]⟩).actual_ratio_over_width_top

private theorem error_extend_continuous {K : ℝ}
    (htop : Tendsto (fun s => d.ratio s/s) (𝓝[>] (0:ℝ)) (𝓝 (d.slope 0/3))) :
    ∀ b ∈ Ioo 0 r, ContinuousOn (fun s => if 0 < s then d.error K s else 0) (Icc 0 b) := by
  intro b hb
  have hLabel : Tendsto (d.labels K) (𝓝[>] (0:ℝ)) (𝓝 (d.slope 0)) := (d.restrictPositive (b := r/2) ⟨by linarith [d.rpos],by linarith [d.rpos]⟩).labels_tendsto_top (K := K) htop
  have hJ : Tendsto (fun s => ReferenceCharacteristic.J ((d.labels K s,K),s))
      (𝓝[>] (0:ℝ)) (𝓝 (d.slope 0)) := by
    simpa only [ReferenceCharacteristic.J, mul_zero, add_zero] using
      hLabel.add (tendsto_const_nhds.mul (local_base_zero_variable (d.labels K) K))
  have he : Tendsto (d.error K) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    change Tendsto (fun s => d.slope s - ReferenceCharacteristic.J ((d.labels K s,K),s)) _ _
    simpa only [sub_self] using d.slopeTop.sub hJ
  exact local_contOn_extend_top (fun s hs => (d.error_ode ⟨hs.1,hs.2.trans_lt hb.2⟩).continuousAt) he

private theorem labels_continuousOn (K : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 r) :
    ContinuousOn (d.labels K) (Icc s r) := by
  intro u hu
  by_cases h : u = r
  · subst u
    have hL := (label_analytic (k := K) d.rpos (d.ratioLt r ⟨d.rpos,le_rfl⟩)).continuousAt
    have hG : ContinuousWithinAt (fun u => ((K,u),d.ratio u)) (Icc s r) r :=
      ((continuousWithinAt_const (b := K)).prodMk continuousWithinAt_id).prodMk
        (d.ratioAxis.mono (Icc_subset_Icc_left hs.1.le))
    exact hL.comp_continuousWithinAt (f := fun u => ((K,u),d.ratio u)) hG
  · have hmem : u ∈ Ioo 0 r := ⟨hs.1.trans_le hu.1,lt_of_le_of_ne hu.2 h⟩
    exact (d.label_ode (K := K) hmem).continuousAt.continuousWithinAt

theorem label_order_of_force_neg {K : ℝ}
    (htop : Tendsto (fun s => d.ratio s/s) (𝓝[>] (0:ℝ)) (𝓝 (d.slope 0/3)))
    (hf : ∀ s ∈ Ioo 0 r, d.force K s < 0) :
    ∀ s ∈ Ioo 0 r, d.labels K r < d.labels K s := by
  let E := fun s => if 0 < s then d.error K s else 0
  have hDer (s : ℝ) (hs : s ∈ Ioo 0 r) :
      HasDerivAt E (d.force K s-d.decay K s*E s) s := by
    have h := local_locally_extend_deriv (c := 0) hs.1 (d.error_ode (K := K) hs)
    simpa only [E,ite_eq_left hs.1] using h
  have ha (s : ℝ) (hs : s ∈ Ioo 0 r) : 0 ≤ d.decay K s := by
    unfold decay
    exact (div_pos (mul_pos (ReferenceCharacteristic.Jz_pos hs.1)
      (local_gap_pos (d.ratioLt s ⟨hs.1,hs.2.le⟩))) (ReferenceCharacteristic.Az_pos hs.1)).le
  have he (u : ℝ) (hu : u ∈ Ioo 0 r) : E u < 0 := by
    let b := (u+r)/2
    have hb : b ∈ Ioo 0 r := by dsimp [b]; exact ⟨by linarith [hu.1,hu.2],by linarith [hu.2]⟩
    have sub : Ioo 0 b ⊆ Ioo 0 r := fun v hv => ⟨hv.1,hv.2.trans hb.2⟩
    exact strict_ode_sign (error_extend_continuous d htop b hb) (by simp)
      (fun v hv => hDer v (sub hv)) (fun v hv => ha v (sub hv)) (fun v hv => hf v (sub hv))
      u ⟨hu.1,by dsimp [b]; linarith [hu.2]⟩
  intro s hs
  have hm : StrictAntiOn (d.labels K) (Icc s r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc s r)
      (d.labels_continuousOn K hs)
    intro u hu
    rw [interior_Icc] at hu
    have hu0 := hs.1.trans hu.1
    have he' : d.error K u < 0 := by simpa only [E,ite_eq_left hu0] using he u ⟨hu0,hu.2⟩
    rw [(d.label_ode (K := K) ⟨hu0,hu.2⟩).deriv]
    apply mul_neg_of_pos_of_neg _ he'
    unfold labelRate
    exact div_pos (local_gap_pos (d.ratioLt u ⟨hu0,hu.2.le⟩)) (ReferenceCharacteristic.Az_pos hu0)
  exact hm ⟨le_rfl,hs.2.le⟩ ⟨hs.2.le,le_rfl⟩ hs.2

theorem label_order_of_force_pos {K : ℝ}
    (htop : Tendsto (fun s => d.ratio s/s) (𝓝[>] (0:ℝ)) (𝓝 (d.slope 0/3)))
    (hf : ∀ s ∈ Ioo 0 r, 0 < d.force K s) :
    ∀ s ∈ Ioo 0 r, d.labels K s < d.labels K r := by
  let E := fun s => if 0 < s then d.error K s else 0
  have hDer (s : ℝ) (hs : s ∈ Ioo 0 r) :
      HasDerivAt (-E) (-d.force K s-d.decay K s*(-E s)) s := by
    have h := (local_locally_extend_deriv (c := 0) hs.1 (d.error_ode (K := K) hs).neg)
    convert h using 1
    · funext u
      by_cases hu : 0 < u <;> simp [E,hu]
    · dsimp [E]
      rw [ite_eq_left hs.1]
      ring
  have ha (s : ℝ) (hs : s ∈ Ioo 0 r) : 0 ≤ d.decay K s := by
    unfold decay
    exact (div_pos (mul_pos (ReferenceCharacteristic.Jz_pos hs.1)
      (local_gap_pos (d.ratioLt s ⟨hs.1,hs.2.le⟩))) (ReferenceCharacteristic.Az_pos hs.1)).le
  have he (u : ℝ) (hu : u ∈ Ioo 0 r) : -E u < 0 := by
    let b := (u+r)/2
    have hb : b ∈ Ioo 0 r := by dsimp [b]; exact ⟨by linarith [hu.1,hu.2],by linarith [hu.2]⟩
    have sub : Ioo 0 b ⊆ Ioo 0 r := fun v hv => ⟨hv.1,hv.2.trans hb.2⟩
    exact strict_ode_sign (error_extend_continuous d htop b hb).neg (by simp)
      (fun v hv => hDer v (sub hv)) (fun v hv => ha v (sub hv))
      (fun v hv => neg_neg_of_pos (hf v (sub hv))) u ⟨hu.1,by dsimp [b]; linarith [hu.2]⟩
  intro s hs
  have hm : StrictMonoOn (d.labels K) (Icc s r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc s r)
      (d.labels_continuousOn K hs)
    intro u hu
    rw [interior_Icc] at hu
    have hu0 := hs.1.trans hu.1
    have he' : 0 < d.error K u := by simpa only [Pi.neg_apply,E,ite_eq_left hu0,neg_lt_zero] using he u ⟨hu0,hu.2⟩
    rw [(d.label_ode (K := K) ⟨hu0,hu.2⟩).deriv]
    apply mul_pos _ he'
    unfold labelRate
    exact div_pos (local_gap_pos (d.ratioLt u ⟨hu0,hu.2.le⟩)) (ReferenceCharacteristic.Az_pos hu0)
  exact hm ⟨le_rfl,hs.2.le⟩ ⟨hs.2.le,le_rfl⟩ hs.2

/-- Under the two strict, opposite-sign fixed-curvature forcings, equal
terminal midpoints imply a strict order of the two midpoint derivatives.
Only the two top limits and the four actual chart ODEs are used. -/
theorem matching_v_order (R L : AxisFixedTop r) {K : ℝ}
    (hRt : Tendsto (fun s => R.ratio s/s) (𝓝[>] (0:ℝ)) (𝓝 (R.slope 0/3)))
    (hLt : Tendsto (fun s => L.ratio s/s) (𝓝[>] (0:ℝ)) (𝓝 (L.slope 0/3)))
    (hfR : ∀ s ∈ Ioo 0 r, R.force K s < 0)
    (hfL : ∀ s ∈ Ioo 0 r, 0 < L.force K s)
    (hm : R.ratio r = L.ratio r) :
    L.v r < R.v r := by
  have hr := R.rpos
  have hev : R.labels K r = L.labels K r := by unfold labels; rw [hm]
  have ratioOrd (s : ℝ) (hs : s ∈ Ioo 0 r) : L.ratio s < R.ratio s := by
    have hh := (label_order_of_force_pos L hLt hfL s hs).trans
      (hev ▸ label_order_of_force_neg R hRt hfR s hs)
    have hmono := reference_midpoint_strictMono K hs.1 hh
    change ReferenceCharacteristic.A ((L.labels K s,K),s) < ReferenceCharacteristic.A ((R.labels K s,K),s) at hmono
    rw [L.label_spec_actual ⟨hs.1,hs.2.le⟩,R.label_spec_actual ⟨hs.1,hs.2.le⟩] at hmono
    exact hmono
  let Δ := fun s => if 0 < s then angle (R.v s)-angle (L.v s) else 0
  have hΔ (s : ℝ) (hs : s ∈ Ioo 0 r) :
      HasDerivAt Δ (angularFlux s (R.ratio s)-angularFlux s (L.ratio s)) s := by
    have hda (d : AxisFixedTop r) : HasDerivAt (fun s => angle (d.v s)) (angularFlux s (d.ratio s)) s := by
      have hd := (angle_deriv (d.vLt s ⟨hs.1,hs.2.le⟩)).comp s (d.vDer s hs)
      convert hd using 1
      · rfl
      · field_simp [(local_gap_pos (d.vLt s ⟨hs.1,hs.2.le⟩)).ne']
    exact local_locally_extend_deriv hs.1 ((hda R).sub (hda L))
  let δ := fun s => angle (R.v s)-angle (L.v s)
  have hδ0 : Tendsto δ (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hR := (angle_analytic (by norm_num : |(0:ℝ)| < 1)).continuousAt.tendsto.comp R.vTop
    have hL := (angle_analytic (by norm_num : |(0:ℝ)| < 1)).continuousAt.tendsto.comp L.vTop
    change Tendsto (fun s => angle (R.v s)-angle (L.v s)) _ _
    simpa only [Function.comp_apply,angle_zero,sub_zero] using hR.sub hL
  have hc : ContinuousOn Δ (Icc 0 r) := by
    intro s hs
    by_cases h0 : s = 0
    · subst s
      have hh : ContinuousWithinAt Δ (Ici 0) 0 := by
        rw [← continuousWithinAt_Ioi_iff_Ici]
        change Tendsto Δ (𝓝[>] (0:ℝ)) (𝓝 (Δ 0))
        rw [show Δ 0 = 0 by simp [Δ]]
        apply hδ0.congr'
        filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with u hu
        exact (ite_eq_left hu).symm
      exact hh.mono fun _ h => h.1
    · have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
      by_cases h : s = r
      · subst s
        have hδr : ContinuousWithinAt δ (Icc 0 r) r :=
          ((angle_analytic (R.vLt r ⟨hr,le_rfl⟩)).continuousAt.comp_continuousWithinAt R.vAxis).sub
          ((angle_analytic (L.vLt r ⟨hr,le_rfl⟩)).continuousAt.comp_continuousWithinAt L.vAxis)
        have he : δ =ᶠ[𝓝[Icc 0 r] r] Δ :=
          ((lt_mem_nhds hr).filter_mono nhdsWithin_le_nhds).mono
            (fun u hu => (ite_eq_left hu).symm)
        exact hδr.congr_of_eventuallyEq he.symm (by simp [δ,Δ,hr])
      · exact (hΔ s ⟨hpos,lt_of_le_of_ne hs.2 h⟩).continuousAt.continuousWithinAt
  have hmD : StrictMonoOn Δ (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    intro s hs
    rw [interior_Icc] at hs
    rw [(hΔ s hs).deriv]
    exact sub_pos.2 (local_flux_strictMono hs.1
      ⟨abs_lt.1 (L.ratioLt s ⟨hs.1,hs.2.le⟩) |>.1,abs_lt.1 (L.ratioLt s ⟨hs.1,hs.2.le⟩) |>.2⟩
      ⟨abs_lt.1 (R.ratioLt s ⟨hs.1,hs.2.le⟩) |>.1,abs_lt.1 (R.ratioLt s ⟨hs.1,hs.2.le⟩) |>.2⟩
      (ratioOrd s hs))
  have hfin := hmD ⟨le_rfl,hr.le⟩ ⟨hr.le,le_rfl⟩ hr
  have hh : angle (L.v r) < angle (R.v r) := by
    simpa only [Δ,lt_irrefl,ite_false,ite_eq_left hr,sub_pos] using hfin
  have hl := abs_lt.1 (L.vLt r ⟨hr,le_rfl⟩)
  have hR := abs_lt.1 (R.vLt r ⟨hr,le_rfl⟩)
  exact (angle_strictMono.lt_iff_lt hl hR).1 hh

/-- Direct profile form: the four actual fixed-top ODEs supply the top
limits. Opposite inequalities concern the respective realized heights,
not extensions outside a branch. -/
theorem matching_v_of_curvatures (R L : AxisFixedTop r) {K : ℝ}
    (hR : ∀ s ∈ Ioo 0 r, K < R.q (R.height s))
    (hL : ∀ s ∈ Ioo 0 r, L.q (L.height s) < K)
    (hm : R.ratio r = L.ratio r) : L.v r < R.v r := by
  apply matching_v_order R L (K := K) R.actual_ratio_over_width_top L.actual_ratio_over_width_top _ _ hm
  · intro s hs
    unfold force
    exact mul_neg_of_pos_of_neg (mul_pos hs.1 (local_gap_pos (R.ratioLt s ⟨hs.1,hs.2.le⟩)))
      (sub_neg.2 (hR s hs))
  · intro s hs
    unfold force
    exact mul_pos (mul_pos hs.1 (local_gap_pos (L.ratioLt s ⟨hs.1,hs.2.le⟩)))
      (sub_pos.2 (hL s hs))

end
end AxisFixedTop
end Perko.ArcComparison
