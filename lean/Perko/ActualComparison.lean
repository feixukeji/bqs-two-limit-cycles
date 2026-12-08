import Perko.ArcComparison

/-! The model-side adapter for Lemma 5.14.
A chart describes a single actual top parametrized by its half-width.
No extension of the actual profile past the selected positive base
and top levels is used by the adapter. -/

namespace Perko.ArcComparison

open OAI.QuinticLienard
open QuadraticFit QuadraticCoordinates PartialCalculus
open Filter Set
open scoped Topology ContDiff

noncomputable def angularFlux (s a : ℝ) := 2*a/(s*(1-a^2))

private theorem gap_pos {a : ℝ} (ha : |a| < 1) : 0 < 1-a^2 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ha
  nlinarith [mul_pos (show 0 < 1+a by linarith) (sub_pos.mpr h₂)]

private theorem flux_strictMono {s : ℝ} (hs : 0 < s) :
    StrictMonoOn (angularFlux s) (Ioo (-1 : ℝ) 1) := by
  have hd (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (angularFlux s) (2*(1+a^2)/(s*(1-a^2)^2)) a := by
    have hpos := gap_pos (abs_lt.mpr ha)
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
  have hg := gap_pos (abs_lt.mpr ha)
  positivity

private theorem reference_path_deriv {f : (ℝ × ℝ) × ℝ → ℝ} {Z : ℝ → ℝ}
    {K s dz z₀ dr : ℝ} (hf : DifferentiableAt ℝ f ((Z s,K),s))
    (hZ : HasDerivAt Z dz s)
    (h₀ : HasDerivAt (fun z => f ((z,K),s)) z₀ (Z s))
    (h₁ : HasDerivAt (fun u => f ((Z s,K),u)) dr s) :
    HasDerivAt (fun u => f ((Z u,K),u)) (z₀*dz+dr) s := by
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt
    (f := fun u => ((Z u,K),u)) s ((hZ.prodMk (hasDerivAt_const s K)).prodMk (hasDerivAt_id s))
  rw [fderiv_model] at hcomp
  have hd₀ := (slice_d hf).unique h₀
  have hd₁ := (slice_r hf).unique h₁
  simpa only [Function.comp_def,hd₀,hd₁,mul_zero,zero_mul,add_zero,zero_add,mul_one,one_mul,mul_comm] using hcomp

theorem contOn_extend_top {f : ℝ → ℝ} {t r : ℝ}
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

private theorem base_zero_variable (Z : ℝ → ℝ) (K : ℝ) :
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

/-- An actual fixed-top chart on a positive interval of widths. The
four identities here are scalar half-orbit ODEs, not fitted-model
comparison assumptions. -/
structure FixedTop (r : ℝ) where
  ratio : ℝ → ℝ
  v : ℝ → ℝ
  height : ℝ → ℝ
  slope : ℝ → ℝ
  q : ℝ → ℝ
  rpos : 0 < r
  ratioLt : ∀ s ∈ Ioc 0 r, |ratio s| < 1
  vLt : ∀ s ∈ Ioc 0 r, |v s| < 1
  heightCont : ContinuousOn height (Icc 0 r)
  slopeTop : Tendsto slope (𝓝[>] (0:ℝ)) (𝓝 (slope 0))
  vTop : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0)
  ratioDer : ∀ s ∈ Ioc 0 r,
    HasDerivAt ratio (slope s * (1-ratio s^2)-2*ratio s/s) s
  vDer : ∀ s ∈ Ioc 0 r,
    HasDerivAt v (angularFlux s (ratio s)*(1-v s^2)) s
  heightDer : ∀ s ∈ Ioc 0 r,
    HasDerivAt height (-s*(1-ratio s^2)) s
  slopeDer : ∀ s ∈ Ioc 0 r,
    HasDerivAt slope (q (height s)*(-s*(1-ratio s^2))) s

namespace FixedTop
variable {r : ℝ} (d : FixedTop r)

theorem height_strictAnti : StrictAntiOn d.height (Icc 0 r) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 r) d.heightCont
  intro s hs
  rw [interior_Icc] at hs
  have hs' : s ∈ Ioc 0 r := ⟨hs.1,hs.2.le⟩
  rw [(d.heightDer s hs').deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs.1) (gap_pos (d.ratioLt s hs'))

noncomputable def labels (K : ℝ) (s : ℝ) := label ((K,s),d.ratio s)
noncomputable def error (K : ℝ) (s : ℝ) := d.slope s - ReferenceCharacteristic.J ((d.labels K s,K),s)
noncomputable def decay (K : ℝ) (s : ℝ) :=
  ReferenceCharacteristic.Jz ((d.labels K s,K),s)*(1-d.ratio s^2)/ReferenceCharacteristic.Az ((d.labels K s,K),s)
noncomputable def labelRate (K : ℝ) (s : ℝ) :=
  (1-d.ratio s^2)/ReferenceCharacteristic.Az ((d.labels K s,K),s)
noncomputable def momentGap (K : ℝ) (s : ℝ) :=
  angle (d.v s) - ReferenceCharacteristic.L ((d.labels K r,K),s)
noncomputable def momentRate (K : ℝ) (s : ℝ) :=
  angularFlux s (d.ratio s) - angularFlux s (ReferenceCharacteristic.A ((d.labels K r,K),s))
noncomputable def force (K : ℝ) (s : ℝ) := s*(1-d.ratio s^2)*(K-d.q (d.height s))

theorem label_spec_actual {K s : ℝ} (hs : s ∈ Ioc 0 r) :
    ReferenceCharacteristic.A ((d.labels K s,K),s) = d.ratio s :=
  label_spec hs.1 (d.ratioLt s hs)

theorem labels_differentiable {K s : ℝ} (hs : s ∈ Ioc 0 r) :
    DifferentiableAt ℝ (d.labels K) s := by
  exact ((label_analytic hs.1 (d.ratioLt s hs)).differentiableAt (by simp)).comp s
    (((differentiableAt_const (c := K)).prodMk differentiableAt_id).prodMk
      (d.ratioDer s hs).differentiableAt)

theorem label_ode {K s : ℝ}
    (hs : 0 < s) (hA : |d.ratio s| < 1)
    (hAd : HasDerivAt d.ratio (d.slope s*(1-d.ratio s^2)-2*d.ratio s/s) s) :
    HasDerivAt (d.labels K) (d.labelRate K s*d.error K s) s := by
  have hZ := ((label_analytic hs hA).differentiableAt (by simp)).comp s
    (((differentiableAt_const (c := K)).prodMk differentiableAt_id).prodMk hAd.differentiableAt)
  change DifferentiableAt ℝ (d.labels K) s at hZ
  have hF := reference_path_deriv ((ReferenceCharacteristic.A_analytic (q := ((d.labels K s,K),s)) hs).differentiableAt (by simp))
    hZ.hasDerivAt (ReferenceCharacteristic.Az_hasDerivAt hs) (ReferenceCharacteristic.A_deriv hs)
  have heq : (fun u => ReferenceCharacteristic.A ((d.labels K u,K),u)) =ᶠ[𝓝 s] d.ratio := by
    filter_upwards [lt_mem_nhds hs, hAd.continuousAt.abs.eventually_lt continuousAt_const hA] with u hu hAu
    exact label_spec hu hAu
  have hh := (hF.congr_of_eventuallyEq heq.symm).unique hAd
  have hEq : ReferenceCharacteristic.A ((d.labels K s,K),s) = d.ratio s := label_spec hs hA
  rw [hEq] at hh
  have hAz := (ReferenceCharacteristic.Az_pos (z := d.labels K s) (k := K) hs).ne'
  have he : deriv (d.labels K) s = d.labelRate K s*d.error K s := by
    unfold labelRate error
    field_simp [hAz]
    linarith only [hh]
  rw [← he]
  exact hZ.hasDerivAt

theorem error_ode {K s : ℝ} (hs : s ∈ Ioc 0 r) :
    HasDerivAt (d.error K) (d.force K s-d.decay K s*d.error K s) s := by
  have hdZ := d.label_ode (K := K) hs.1 (d.ratioLt s hs) (d.ratioDer s hs)
  have hJ := reference_path_deriv ((ReferenceCharacteristic.J_analytic (q := ((d.labels K s,K),s)) hs.1).differentiableAt (by simp))
    hdZ (ReferenceCharacteristic.Jz_hasDerivAt hs.1) (ReferenceCharacteristic.J_deriv hs.1)
  rw [d.label_spec_actual hs] at hJ
  convert (d.slopeDer s hs).sub hJ using 1
  · rfl
  · unfold force decay labelRate
    ring

theorem moment_ode {K s : ℝ} (hs : s ∈ Ioc 0 r) :
    HasDerivAt (d.momentGap K) (d.momentRate K s) s := by
  have hd := (angle_deriv (d.vLt s hs)).comp s (d.vDer s hs)
  have hmodel := ReferenceCharacteristic.L_deriv (z := d.labels K r) (k := K) hs.1
  convert hd.sub hmodel using 1
  · rfl
  · unfold momentRate angularFlux ReferenceCharacteristic.E
    have hne := (gap_pos (d.vLt s hs)).ne'
    field_simp [hne]

/-- A fit at the terminal width forces the common model and actual
width derivatives, with the terminal label used in the comparison. -/
theorem terminal_match {K lam : ℝ}
    (hM : H ((lam,K),r)=r*d.ratio r) (hv : Hr ((lam,K),r)=d.v r) :
    ReferenceCharacteristic.J ((d.labels K r,K),r)=lam ∧ ReferenceCharacteristic.D ((d.labels K r,K),r)=d.v r := by
  have hm : ReferenceCharacteristic.A ((d.labels K r,K),r)=d.ratio r :=
    d.label_spec_actual ⟨d.rpos,le_rfl⟩
  unfold ReferenceCharacteristic.A at hm
  have hJ : ReferenceCharacteristic.J ((d.labels K r,K),r)=lam := by
    apply (midpoint_strictMono K d.rpos).injective
    change H ((ReferenceCharacteristic.J ((d.labels K r,K),r),K),r) = H ((lam,K),r)
    rw [hM]
    simpa only [mul_comm] using (div_eq_iff d.rpos.ne').mp hm
  exact ⟨hJ, by rw [ReferenceCharacteristic.D,hJ,hv]⟩


private theorem moment_order {K s : ℝ} (hs : s ∈ Ioo 0 r) :
    (0 ≤ d.momentRate K s ↔ d.labels K r ≤ d.labels K s) ∧
    (0 < d.momentRate K s ↔ d.labels K r < d.labels K s) := by
  have hm : StrictMono (fun z => angularFlux s (ReferenceCharacteristic.A ((z,K),s))) := by
    intro a b hab
    exact flux_strictMono hs.1
      (abs_lt.mp (ReferenceCharacteristic.A_abs_lt hs.1))
      (abs_lt.mp (ReferenceCharacteristic.A_abs_lt hs.1))
      ((reference_midpoint_strictMono K hs.1) hab)
  unfold momentRate
  rw [← d.label_spec_actual (K := K) ⟨hs.1,hs.2.le⟩]
  exact ⟨sub_nonneg.trans hm.le_iff_le,sub_pos.trans hm.lt_iff_lt⟩

theorem locally_extend_deriv {f : ℝ → ℝ} {s v c : ℝ} (hs : 0 < s)
    (hd : HasDerivAt f v s) :
    HasDerivAt (fun u => if 0 < u then f u else c) v s :=
  hd.congr_of_eventuallyEq ((lt_mem_nhds hs).mono fun _ hu => ite_eq_left hu)

/-- Assemble all scalar comparison data from the actual half-orbit
equations and a true terminal fit. The one remaining top asymptotic is
the standard limit of the model label to the actual slope at the top. -/
noncomputable def comparison {K lam : ℝ}
    (hM : H ((lam,K),r)=r*d.ratio r) (hv : Hr ((lam,K),r)=d.v r)
    (hLabel : Tendsto (d.labels K) (𝓝[>] (0:ℝ)) (𝓝 (d.slope 0))) :
    ComparisonData r where
  E := fun s => if 0 < s then d.error K s else 0
  Z := fun s => if 0 < s then d.labels K s else d.slope 0
  Lgap := fun s => if 0 < s then d.momentGap K s else 0
  a := d.decay K
  b := d.labelRate K
  forcing := d.force K
  Lrate := d.momentRate K
  Econt := by
    apply contOn_extend_top (fun s hs => (d.error_ode hs).continuousAt)
    have hJ : Tendsto (fun s => ReferenceCharacteristic.J ((d.labels K s,K),s))
        (𝓝[>] (0:ℝ)) (𝓝 (d.slope 0)) := by
      simpa only [ReferenceCharacteristic.J, mul_zero, add_zero] using
        hLabel.add (tendsto_const_nhds.mul (base_zero_variable (d.labels K) K))
    change Tendsto (fun s => d.slope s - ReferenceCharacteristic.J ((d.labels K s,K),s)) _ _
    simpa only [sub_self] using d.slopeTop.sub hJ
  Zcont := contOn_extend_top (fun s hs => (d.labels_differentiable hs).continuousAt) hLabel
  Lcont := by
    apply contOn_extend_top (fun s hs => (d.moment_ode hs).continuousAt)
    have hv0 := (angle_analytic (by norm_num : |(0:ℝ)|<1)).continuousAt.tendsto.comp d.vTop
    change Tendsto (fun s => angle (d.v s) - ReferenceCharacteristic.L ((d.labels K r,K),s)) _ _
    simpa only [angle_zero, sub_zero, Function.comp_def] using
      hv0.sub (ReferenceCharacteristic.L_tendsto_zero (d.labels K r) K)
  E0 := by simp
  L0 := by simp
  Lr := by
    rw [ite_eq_left d.rpos]
    unfold momentGap ReferenceCharacteristic.L
    rw [(d.terminal_match hM hv).2,sub_self]
  apos := by
    intro s hs
    unfold decay
    exact (div_pos (mul_pos (ReferenceCharacteristic.Jz_pos hs.1)
      (gap_pos (d.ratioLt s ⟨hs.1,hs.2.le⟩))) (ReferenceCharacteristic.Az_pos hs.1)).le
  bpos := by
    intro s hs
    unfold labelRate
    exact div_pos (gap_pos (d.ratioLt s ⟨hs.1,hs.2.le⟩)) (ReferenceCharacteristic.Az_pos hs.1)
  Eder := by
    intro s hs
    have h := locally_extend_deriv (c := 0) hs.1 (d.error_ode (K := K) ⟨hs.1,hs.2.le⟩)
    simpa only [ite_eq_left hs.1] using h
  Zder := by
    intro s hs
    have hs' : s ∈ Ioc 0 r := ⟨hs.1,hs.2.le⟩
    have h := locally_extend_deriv (c := d.slope 0) hs.1
      (d.label_ode (K := K) hs.1 (d.ratioLt s hs') (d.ratioDer s hs'))
    simpa only [ite_eq_left hs.1] using h
  Lder := fun s hs => locally_extend_deriv (c := 0) hs.1 (d.moment_ode ⟨hs.1,hs.2.le⟩)
  Lsign := by
    intro s hs
    simpa only [ite_eq_left hs.1,ite_eq_left d.rpos] using d.moment_order (K := K) hs

theorem decay_continuousAt {K s : ℝ} (hs : s ∈ Ioc 0 r) :
    ContinuousAt (d.decay K) s := by
  have hp : ContinuousAt (fun u : ℝ => ((d.labels K u,K),u)) s :=
    (((d.labels_differentiable hs).continuousAt.prodMk continuousAt_const).prodMk continuousAt_id)
  have hJ₀ : ContinuousAt ReferenceCharacteristic.Jz ((d.labels K s,K),s) :=
    (direction_contDiffAt (ReferenceCharacteristic.J_analytic
      (q := ((d.labels K s,K),s)) hs.1) ((1,0),0)).continuousAt
  have hA₀ : ContinuousAt ReferenceCharacteristic.Az ((d.labels K s,K),s) :=
    (direction_contDiffAt (ReferenceCharacteristic.A_analytic
      (q := ((d.labels K s,K),s)) hs.1) ((1,0),0)).continuousAt
  have hJ : ContinuousAt (fun u => ReferenceCharacteristic.Jz ((d.labels K u,K),u)) s :=
    hJ₀.comp (f := fun u : ℝ => ((d.labels K u,K),u)) (g := ReferenceCharacteristic.Jz) hp
  have hA : ContinuousAt (fun u => ReferenceCharacteristic.Az ((d.labels K u,K),u)) s :=
    hA₀.comp (f := fun u : ℝ => ((d.labels K u,K),u)) (g := ReferenceCharacteristic.Az) hp
  have hR := (d.ratioDer s hs).continuousAt
  have hN : ReferenceCharacteristic.Az ((d.labels K s,K),s) ≠ 0 :=
    (ReferenceCharacteristic.Az_pos hs.1).ne'
  unfold decay
  exact (hJ.mul (continuousAt_const.sub (hR.pow 2))).div hA hN

theorem decay_bdd {K s : ℝ} (hs : s ∈ Ioo 0 r) :
    BddAbove (d.decay K '' Ioo s r) := by
  have hc : ContinuousOn (d.decay K) (Icc s r) := fun u hu =>
    (d.decay_continuousAt ⟨hs.1.trans_le hu.1,hu.2⟩).continuousWithinAt
  exact ((isCompact_Icc.image_of_continuousOn hc).bddAbove).mono
    (image_mono Ioo_subset_Icc_self)


/-- The top model's ratio divided by width tends to one third of the
label. This follows from the exact model scaling and the derivative
of the unit-width model at zero coefficients. -/
theorem model_ratio_over_width_top (z K : ℝ) :
    Tendsto (fun s => ReferenceCharacteristic.A ((z,K),s)/s)
      (𝓝[>] (0:ℝ)) (𝓝 (z/3)) := by
  let p (s : ℝ) : (ℝ × ℝ) × ℝ :=
    ((ReferenceCharacteristic.J ((z,K),s)*s,K*s^3),1)
  have hp0 : p 0 = (((0:ℝ),0),1) := by simp [p]
  have hJ : Tendsto (fun s => ReferenceCharacteristic.J ((z,K),s))
      (𝓝[>] (0:ℝ)) (𝓝 z) := by
    simpa only [ReferenceCharacteristic.J, mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul (ReferenceCharacteristic.base_tendsto_zero z K))
  have hFirst :
      HasDerivWithinAt (fun u => ReferenceCharacteristic.J ((z,K),u)*u) z (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mpr
    apply hJ.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hup : 0 < u := hu
    rw [slope_def_field]
    simp only [mul_zero, sub_zero]
    field_simp [hup.ne']
  have hSecond : HasDerivWithinAt (fun s : ℝ => K*s^3) 0 (Ioi 0) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).pow 3).const_mul K).hasDerivWithinAt
  have hp : HasDerivWithinAt p ((z,0),0) (Ioi 0) 0 :=
    (hFirst.prodMk hSecond).prodMk (hasDerivWithinAt_const _ _ _)
  have hHd := ((H_analytic (d := 0) (k := 0) (by norm_num : (0:ℝ)<1)).differentiableAt (by simp)).hasFDerivAt
  have hComp := hHd.comp_hasDerivWithinAt_of_eq 0 hp hp0.symm
  rw [fderiv_model] at hComp
  have hHderiv : HasDerivWithinAt (fun s => H (p s)) (z/3) (Ioi 0) 0 := by
    convert hComp using 1
    · rfl
    · change z/3 = z*P (((0:ℝ),0),1) + 0*Q (((0:ℝ),0),1) + 0*Hr (((0:ℝ),0),1)
      rw [QuadraticVariation.P_zero (by norm_num)]
      ring
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp hHderiv
  have hH0 : H (((0:ℝ),0),1)=0 := by
    have h := reflection 0 0 (by norm_num : (0:ℝ)<1)
    simp only [neg_zero] at h
    linarith only [h]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsp : 0 < s := hs
  rw [slope_def_field, hp0, hH0]
  simp only [sub_zero]
  unfold ReferenceCharacteristic.A
  dsimp only
  rw [scaling (ReferenceCharacteristic.J ((z,K),s)) K hsp]
  dsimp only [p]
  field_simp [hsp.ne']


/-- The actual top asymptotic follows directly from the ratio equation:
the derivative of s² A is s² times the slope times (1-A²). -/
private theorem actual_ratio_cubic_bounds {b lo hi : ℝ} (hb : 0 < b) (hbr : b ≤ r)
    (hRate : ∀ s ∈ Ioo 0 b,
      lo ≤ d.slope s*(1-d.ratio s^2) ∧ d.slope s*(1-d.ratio s^2) ≤ hi) :
    lo/3 ≤ d.ratio b/b ∧ d.ratio b/b ≤ hi/3 := by
  let w (s : ℝ) := s^2*d.ratio s
  have hD (s : ℝ) (hs : s ∈ Ioc 0 r) :
      HasDerivAt w (s^2*(d.slope s*(1-d.ratio s^2))) s := by
    convert ((hasDerivAt_id s).pow 2).mul (d.ratioDer s hs) using 1
    · rfl
    · simp only [Pi.pow_apply, id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one]
      field_simp [hs.1.ne']
      ring
  have hWt : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht1 : Tendsto (fun s : ℝ => s^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [id_eq, zero_pow (by decide : (2:ℕ) ≠ 0)] using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).pow 2)
    have ht2 : Tendsto (fun s : ℝ => -s^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [neg_zero] using ht1.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht2 ht1 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds d.rpos).filter_mono nhdsWithin_le_nhds]
        with s hs hsr
      have ha := (abs_lt.mp (d.ratioLt s ⟨hs,hsr.le⟩)).1.le
      simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left ha (sq_nonneg s)
    · filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds d.rpos).filter_mono nhdsWithin_le_nhds]
        with s hs hsr
      have ha := (abs_lt.mp (d.ratioLt s ⟨hs,hsr.le⟩)).2.le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (sq_nonneg s)
  have hwc : ContinuousOn w (Icc 0 b) := by
    have hh := contOn_extend_top (r := b)
      (fun s hs => (hD s ⟨hs.1,hs.2.trans hbr⟩).continuousAt) hWt
    apply hh.congr
    intro s hs
    rcases eq_or_lt_of_le hs.1 with hz | hp
    · subst s
      simp [w]
    · simp [hp]
  have hd3 (a s : ℝ) : HasDerivAt (fun u : ℝ => a/3*u^3) (a*s^2) s := by
    convert (((hasDerivAt_id s).pow 3).const_mul (a/3)) using 1
    · rfl
    · simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat]
      ring
  have lower : lo/3*b^3 ≤ w b := by
    let F (s : ℝ) := w s-lo/3*s^3
    have hF (s : ℝ) (hs : s ∈ Ioo 0 b) :
        HasDerivAt F (s^2*(d.slope s*(1-d.ratio s^2)-lo)) s := by
      convert (hD s ⟨hs.1,hs.2.le.trans hbr⟩).sub (hd3 lo s) using 1
      ring
    have hFc : ContinuousOn F (Icc 0 b) := hwc.sub (by fun_prop)
    have hm : MonotoneOn F (Icc 0 b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hFc
      · intro x hx
        rw [interior_Icc] at hx
        exact (hF x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hF x hx).deriv]
        exact mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (hRate x hx).1)
    have hh := hm (show (0:ℝ) ∈ Icc 0 b from ⟨le_rfl,hb.le⟩) ⟨hb.le,le_rfl⟩ hb.le
    have hF0 : F 0 = 0 := by simp [F,w]
    rw [hF0] at hh
    exact sub_nonneg.mp hh
  have upper : w b ≤ hi/3*b^3 := by
    let F (s : ℝ) := hi/3*s^3-w s
    have hF (s : ℝ) (hs : s ∈ Ioo 0 b) :
        HasDerivAt F (s^2*(hi-d.slope s*(1-d.ratio s^2))) s := by
      convert (hd3 hi s).sub (hD s ⟨hs.1,hs.2.le.trans hbr⟩) using 1
      ring
    have hFc : ContinuousOn F (Icc 0 b) := (by fun_prop : ContinuousOn (fun s : ℝ => hi/3*s^3) (Icc 0 b)).sub hwc
    have hm : MonotoneOn F (Icc 0 b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hFc
      · intro x hx
        rw [interior_Icc] at hx
        exact (hF x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hF x hx).deriv]
        exact mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (hRate x hx).2)
    have hh := hm (show (0:ℝ) ∈ Icc 0 b from ⟨le_rfl,hb.le⟩) ⟨hb.le,le_rfl⟩ hb.le
    have hF0 : F 0 = 0 := by simp [F,w]
    rw [hF0] at hh
    exact sub_nonneg.mp hh
  have hb2 := sq_pos_of_pos hb
  have h₁ : lo/3*b ≤ d.ratio b := by
    apply le_of_mul_le_mul_left _ hb2
    calc
      b^2*(lo/3*b) = lo/3*b^3 := by ring
      _ ≤ b^2*d.ratio b := lower
  have h₂ : d.ratio b ≤ hi/3*b := by
    apply le_of_mul_le_mul_left _ hb2
    calc
      b^2*d.ratio b ≤ hi/3*b^3 := upper
      _ = b^2*(hi/3*b) := by ring
  exact ⟨(le_div_iff₀ hb).mpr h₁,(div_le_iff₀ hb).mpr h₂⟩

/-- The actual midpoint ratio has the required linear coefficient at a top.
This proof uses a differential comparison at zero rather than a Taylor
expansion of the ordinate at the turning point. -/
theorem actual_ratio_over_width_top :
    Tendsto (fun s => d.ratio s/s) (𝓝[>] (0:ℝ)) (𝓝 (d.slope 0/3)) := by
  let C := |d.slope 0|+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hk : ∀ᶠ s in 𝓝[>] (0:ℝ), |d.slope s| < C :=
    d.slopeTop.abs.eventually_lt tendsto_const_nhds (by dsimp [C]; linarith)
  obtain ⟨a,ha,hak⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hk
  have hAbd : ∀ᶠ s in 𝓝[>] (0:ℝ), -(C/3)*s ≤ d.ratio s ∧ d.ratio s ≤ C/3*s := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min ha d.rpos)] with s hs
    have hsr : s < r := hs.2.trans_le (min_le_right ..)
    have hsA := d.actual_ratio_cubic_bounds (lo := -C) (hi := C) hs.1 hsr.le (by
      intro u hu
      have hu' : u ∈ Ioc 0 r := ⟨hu.1,hu.2.le.trans hsr.le⟩
      have huA := gap_pos (d.ratioLt u hu')
      have hk' : |d.slope u| < C := hak ⟨hu.1,hu.2.trans_le (hs.2.le.trans (min_le_left ..))⟩
      have hk'' : |d.slope u*(1-d.ratio u^2)| ≤ C := by
        rw [abs_mul,abs_of_pos huA]
        calc
          |d.slope u| * (1-d.ratio u^2) ≤ |d.slope u| * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (d.ratio u)]) (abs_nonneg _)
          _ ≤ C := by simpa using hk'.le
      exact abs_le.mp hk'')
    exact ⟨by simpa only [neg_div] using (le_div_iff₀ hs.1).mp hsA.1,
           (div_le_iff₀ hs.1).mp hsA.2⟩
  have hA0 : Tendsto d.ratio (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hz : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hleft : Tendsto (fun _ : ℝ => -(C/3)) (𝓝[>] (0:ℝ)) (𝓝 (-(C/3))) := tendsto_const_nhds
    have hright : Tendsto (fun _ : ℝ => C/3) (𝓝[>] (0:ℝ)) (𝓝 (C/3)) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [mul_zero] using hleft.mul hz)
      (by simpa only [mul_zero] using hright.mul hz)
      (hAbd.mono fun _ hs => hs.1) (hAbd.mono fun _ hs => hs.2)
  have hV : Tendsto (fun s => d.slope s*(1-d.ratio s^2)) (𝓝[>] (0:ℝ)) (𝓝 (d.slope 0)) := by
    have h1 : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 1) := tendsto_const_nhds
    simpa using d.slopeTop.mul (h1.sub (hA0.pow 2))
  have hEnds (lo hi : ℝ) (hl : lo < d.slope 0) (hu : d.slope 0 < hi) :
      ∀ᶠ s in 𝓝[>] (0:ℝ), lo/3 ≤ d.ratio s/s ∧ d.ratio s/s ≤ hi/3 := by
    have hh : ∀ᶠ s in 𝓝[>] (0:ℝ), d.slope s*(1-d.ratio s^2) ∈ Icc lo hi :=
      hV (Icc_mem_nhds hl hu)
    obtain ⟨b,hb,hbb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
    filter_upwards [Ioo_mem_nhdsGT (lt_min hb d.rpos)] with s hs
    exact d.actual_ratio_cubic_bounds hs.1 (hs.2.le.trans (min_le_right ..))
      (fun u hu => hbb ⟨hu.1,hu.2.trans_le (hs.2.le.trans (min_le_left ..))⟩)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hc := hEnds ((3*a+d.slope 0)/2) (d.slope 0+1) (by linarith) (by linarith)
    exact hc.mono fun _ hs => lt_of_lt_of_le (by linarith) hs.1
  · intro b hb
    have hc := hEnds (d.slope 0-1) ((3*b+d.slope 0)/2) (by linarith) (by linarith)
    exact hc.mono fun _ hs => lt_of_le_of_lt hs.2 (by linarith)

/-- Matching labels near the top converge to the actual top slope as
soon as the actual midpoint has its standard leading coefficient. -/
theorem labels_tendsto_top {K : ℝ}
    (hActual : Tendsto (fun s => d.ratio s/s) (𝓝[>] (0:ℝ)) (𝓝 (d.slope 0/3))) :
    Tendsto (d.labels K) (𝓝[>] (0:ℝ)) (𝓝 (d.slope 0)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hp := (model_ratio_over_width_top a K).eventually_lt hActual
      (show a/3 < d.slope 0/3 by linarith)
    filter_upwards [hp,self_mem_nhdsWithin,(gt_mem_nhds d.rpos).filter_mono nhdsWithin_le_nhds]
      with s hs hsp hsr
    have hs' : s ∈ Ioc 0 r := ⟨hsp,hsr.le⟩
    have hlt := (div_lt_div_iff_of_pos_right hs'.1).mp hs
    rw [← d.label_spec_actual (K := K) hs'] at hlt
    exact (reference_midpoint_strictMono K hs'.1).lt_iff_lt.mp hlt
  · intro b hb
    have hp := hActual.eventually_lt (model_ratio_over_width_top b K)
      (show d.slope 0/3 < b/3 by linarith)
    filter_upwards [hp,self_mem_nhdsWithin,(gt_mem_nhds d.rpos).filter_mono nhdsWithin_le_nhds]
      with s hs hsp hsr
    have hs' : s ∈ Ioc 0 r := ⟨hsp,hsr.le⟩
    have hlt := (div_lt_div_iff_of_pos_right hs'.1).mp hs
    rw [← d.label_spec_actual (K := K) hs'] at hlt
    exact (reference_midpoint_strictMono K hs'.1).lt_iff_lt.mp hlt

/-- Conditional left-arc comparison (Proposition 6.4, Step 2), with the
model side of the scalar hypotheses constructed, over a single local chart. -/
theorem conditional_fit {K lam : ℝ} (hK : 0 < K)
    (hM : H ((lam,K),r)=r*d.ratio r) (hv : Hr ((lam,K),r)=d.v r)
    (dq : ℝ → ℝ)
    (hQ : ∀ u ∈ Icc (d.height r) (d.height 0), HasDerivAt d.q (dq u) u)
    (hQpos : ∀ u ∈ Icc (d.height r) (d.height 0), 0 ≤ d.q u → 0 < dq u) :
    lam < d.slope r ∧ K < d.q (d.height 0) := by
  let c := d.comparison hM hv (d.labels_tendsto_top d.actual_ratio_over_width_top)
  have hc := conditional_curvature_endpoint d.rpos hK c d.height d.q dq
    (fun s => s*(1-d.ratio s^2)) d.heightCont d.height_strictAnti rfl rfl hQ hQpos
    (fun s hs => mul_pos hs.1 (gap_pos (d.ratioLt s ⟨hs.1,hs.2.le⟩)))
    (fun _ _ => rfl)
    (fun s hs => d.decay_bdd hs)
  refine ⟨?_,hc.2⟩
  have hp := hc.1
  change 0 < (if 0 < r then d.error K r else 0) at hp
  rw [ite_eq_left d.rpos] at hp
  unfold error at hp
  rw [(d.terminal_match hM hv).1] at hp
  exact sub_pos.mp hp


theorem height_mapsTo :
    MapsTo d.height (Icc 0 r) (Icc (d.height r) (d.height 0)) := by
  intro s hs
  have hA := d.height_strictAnti.antitoneOn
  exact ⟨hA hs ⟨d.rpos.le,le_rfl⟩ hs.2,hA ⟨le_rfl,d.rpos.le⟩ hs hs.1⟩

/-- Strictly concave slope on a selected arc, as in Proposition 6.4
Step 1. It is enough to know the derivative of the slope on the heights
actually reached by that arc. -/
theorem concave_fit {K lam : ℝ}
    (hM : H ((lam,K),r)=r*d.ratio r) (hv : Hr ((lam,K),r)=d.v r)
    (hq : ContinuousOn d.q (Icc (d.height r) (d.height 0)))
    (hAnti : StrictAntiOn d.q (Icc (d.height r) (d.height 0))) :
    d.q (d.height 0) < K ∧ K < d.q (d.height r) ∧ d.slope r < lam := by
  let c := d.comparison hM hv (d.labels_tendsto_top d.actual_ratio_over_width_top)
  let G (s : ℝ) := K-d.q (d.height s)
  have hGC : ContinuousOn G (Icc 0 r) :=
    continuousOn_const.sub (hq.comp d.heightCont d.height_mapsTo)
  have hGA : StrictAntiOn G (Icc 0 r) := by
    intro x hx y hy hxy
    exact sub_lt_sub_left (hAnti (d.height_mapsTo hy) (d.height_mapsTo hx)
      (d.height_strictAnti hx hy hxy)) K
  obtain ⟨he,ht,hb⟩ := monotone_force_endpoint d.rpos c G (fun s => s*(1-d.ratio s^2))
    hGC hGA (fun s hs => mul_pos hs.1 (gap_pos (d.ratioLt s ⟨hs.1,hs.2.le⟩)))
    (fun _ _ => rfl) (fun _ hs => d.decay_bdd hs)
  refine ⟨sub_pos.mp ht,sub_neg.mp hb,?_⟩
  change (if 0 < r then d.error K r else 0) < 0 at he
  rw [ite_eq_left d.rpos] at he
  unfold error at he
  rw [(d.terminal_match hM hv).1] at he
  exact sub_neg.mp he

/-- Strictly convex slope on a selected arc, with no convexity outside
the physical interval between base and top. -/
theorem convex_fit {K lam : ℝ}
    (hM : H ((lam,K),r)=r*d.ratio r) (hv : Hr ((lam,K),r)=d.v r)
    (hq : ContinuousOn d.q (Icc (d.height r) (d.height 0)))
    (hMono : StrictMonoOn d.q (Icc (d.height r) (d.height 0))) :
    d.q (d.height r) < K ∧ K < d.q (d.height 0) ∧ lam < d.slope r := by
  let c := d.comparison hM hv (d.labels_tendsto_top d.actual_ratio_over_width_top)
  let G (s : ℝ) := d.q (d.height s)-K
  have hGC : ContinuousOn G (Icc 0 r) :=
    (hq.comp d.heightCont d.height_mapsTo).sub continuousOn_const
  have hGA : StrictAntiOn G (Icc 0 r) := by
    intro x hx y hy hxy
    exact sub_lt_sub_right (hMono (d.height_mapsTo hy) (d.height_mapsTo hx)
      (d.height_strictAnti hx hy hxy)) K
  obtain ⟨he,ht,hb⟩ := monotone_force_endpoint d.rpos c.neg G (fun s => s*(1-d.ratio s^2))
    hGC hGA (fun s hs => mul_pos hs.1 (gap_pos (d.ratioLt s ⟨hs.1,hs.2.le⟩)))
    (by intro s hs; change -(s*(1-d.ratio s^2)*(K-d.q (d.height s))) = _; dsimp [G]; ring)
    (fun _ hs => d.decay_bdd hs)
  refine ⟨sub_neg.mp hb,sub_pos.mp ht,?_⟩
  change -(if 0 < r then d.error K r else 0) < 0 at he
  rw [ite_eq_left d.rpos] at he
  unfold error at he
  rw [(d.terminal_match hM hv).1] at he
  linarith only [he]

end FixedTop
end Perko.ArcComparison
