import Perko.ScalarMatches
import Perko.ActualComparison

namespace Perko.Standard
open Set Filter MeasureTheory
open scoped Topology

structure FixedTopEndpoints (φ : ℝ → ℝ) (t : ℝ) (base : ℝ := 0) where
  A : ℝ → ℝ
  B : ℝ → ℝ
  top_pos : 0 < t
  base_lt_top : base < t
  lower : ∀ h ∈ Ioo base t, A h < φ h
  upper : ∀ h ∈ Ioo base t, φ h < B h
  Ader : ∀ h ∈ Ioo base t, HasDerivAt A (1/(φ h-A h)) h
  Bder : ∀ h ∈ Ioo base t, HasDerivAt B (1/(φ h-B h)) h
  Atop : Tendsto A (𝓝[<] t) (𝓝 (φ t))
  Btop : Tendsto B (𝓝[<] t) (𝓝 (φ t))

/-- Minimal arch input for fixed-top calculus. It only specifies the shape
and equation on the real segment and allows any transverse base level. -/
structure FixedTopArc (φ u : ℝ → ℝ) (base t a b : ℝ) : Prop where
  continuous : ContinuousOn u (Icc a b)
  top_pos : 0 < t
  peak_mem : φ t ∈ Ioo a b
  peak : u (φ t)=t
  lower : u a=base
  upper : u b=base
  equation : ∀ y ∈ Ioo a b, HasDerivAt u (φ (u y)-y) y
  range_mem : ∀ y ∈ Icc a b, base ≤ u y ∧ u y ≤ t
  inc : StrictMonoOn u (Icc a (φ t))
  dec : StrictAntiOn u (Icc (φ t) b)
  incDer : ∀ y ∈ Ioo a (φ t), 0 < deriv u y
  decDer : ∀ y ∈ Ioo (φ t) b, deriv u y < 0

theorem IsAxisArch.toFixedTopArc
    {φ u : ℝ → ℝ} {t a b : ℝ} (U : IsAxisArch φ u t a b) :
    FixedTopArc φ u 0 t a b :=
  ⟨U.continuous,U.top_pos,U.peak_mem,U.peak,U.lower,U.upper,U.equation,U.range_mem,
    U.inc,U.dec,U.incDer,U.decDer⟩
/-- The inverse endpoints of a real zero-base arch. No family of global
solutions is needed to invert the base level. -/
theorem FixedTopArc.inverseEndpoints {φ u : ℝ → ℝ} {base t a b : ℝ}
    (U : FixedTopArc φ u base t a b) (ht : base < t) :
    ∃ e : FixedTopEndpoints φ t base,
      (∀ h ∈ Ioo base t, a < e.A h ∧ e.A h < φ t ∧ φ t < e.B h ∧ e.B h < b ∧
        u (e.A h) = h ∧ u (e.B h) = h) := by
  let p := φ t
  have hp₁ : a < p := U.peak_mem.1
  have hp₂ : p < b := U.peak_mem.2
  obtain ⟨A,hAc,hAi,hA0,hAt⟩ := intervalInverse hp₁
    (U.continuous.mono (Icc_subset_Icc_right hp₂.le)) U.inc U.lower U.peak
  let f (x : ℝ) := -x
  have hf : Continuous f := continuous_neg
  have hR (x : ℝ) (hx : x ∈ Icc (-b) (-p)) : f x ∈ Icc p b :=
    ⟨by change p ≤ -x; linarith [hx.2], by change -x ≤ b; linarith [hx.1]⟩
  have hcR : ContinuousOn (u ∘ f) (Icc (-b) (-p)) :=
    (U.continuous.mono (Icc_subset_Icc_left hp₁.le)).comp hf.continuousOn hR
  have hmR : StrictMonoOn (u ∘ f) (Icc (-b) (-p)) :=
    fun x hx y hy hxy => U.dec (hR y hy) (hR x hx) (neg_lt_neg hxy)
  obtain ⟨bb,hBc,hBi,hB0,hBt⟩ := intervalInverse (neg_lt_neg hp₂) hcR hmR
    (show u (f (-b))=base by simpa [f] using U.upper)
    (show u (f (-p))=t by simpa [f] using U.peak)
  let B (h : ℝ) := -bb h
  have hBc' : ContinuousOn B (Icc base t) := hBc.neg
  have hBA (h : ℝ) (hh : h ∈ Icc base t) : B h ∈ Icc p b ∧ u (B h) = h :=
    ⟨hR _ (hBi h hh).1,(hBi h hh).2⟩
  have hat : A t = p := hAt
  have hbt : B t = p := by simp [B,hBt]
  have haTop : Tendsto A (𝓝[<] t) (𝓝 p) := by
    have h := (hAc t ⟨ht.le,le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT ht)
    change Tendsto A (𝓝[<] t) (𝓝 (A t)) at h
    rwa [hat] at h
  have hbTop : Tendsto B (𝓝[<] t) (𝓝 p) := by
    have h := (hBc' t ⟨ht.le,le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT ht)
    change Tendsto B (𝓝[<] t) (𝓝 (B t)) at h
    rwa [hbt] at h
  have bounds (h : ℝ) (hh : h ∈ Ioo base t) :
      a < A h ∧ A h < p ∧ p < B h ∧ B h < b ∧ u (A h) = h ∧ u (B h) = h := by
    obtain ⟨hA,hAu⟩ := hAi h (Ioo_subset_Icc_self hh)
    obtain ⟨hB,hBu⟩ := hBA h (Ioo_subset_Icc_self hh)
    refine ⟨lt_of_le_of_ne hA.1 ?_,lt_of_le_of_ne hA.2 ?_,
      lt_of_le_of_ne hB.1 ?_,lt_of_le_of_ne hB.2 ?_,hAu,hBu⟩
    · intro H; rw [← H,U.lower] at hAu; exact hh.1.ne hAu
    · intro H; rw [H,U.peak] at hAu; exact hh.2.ne hAu.symm
    · intro H; rw [← H,U.peak] at hBu; exact hh.2.ne hBu.symm
    · intro H; rw [H,U.upper] at hBu; exact hh.1.ne hBu
  have hduA (h : ℝ) (hh : h ∈ Ioo base t) : HasDerivAt u (φ h-A h) (A h) := by
    have H := bounds h hh
    have hd := U.equation _ ⟨H.1,H.2.1.trans hp₂⟩
    rwa [H.2.2.2.2.1] at hd
  have hduB (h : ℝ) (hh : h ∈ Ioo base t) : HasDerivAt u (φ h-B h) (B h) := by
    have H := bounds h hh
    have hd := U.equation _ ⟨hp₁.trans H.2.2.1,H.2.2.2.1⟩
    rwa [H.2.2.2.2.2] at hd
  have hsgnA (h : ℝ) (hh : h ∈ Ioo base t) : A h < φ h := by
    have H := bounds h hh
    exact sub_pos.mp ((hduA h hh).deriv ▸ U.incDer _ ⟨H.1,H.2.1⟩)
  have hsgnB (h : ℝ) (hh : h ∈ Ioo base t) : φ h < B h := by
    have H := bounds h hh
    exact sub_neg.mp ((hduB h hh).deriv ▸ U.decDer _ ⟨H.2.2.1,H.2.2.2.1⟩)
  refine ⟨⟨A,B,U.top_pos,ht,hsgnA,hsgnB,?_,?_,haTop,hbTop⟩,bounds⟩
  · intro h hh
    have hN := Icc_mem_nhds hh.1 hh.2
    rw [one_div]
    exact HasDerivAt.of_local_left_inverse ((hAc h (Ioo_subset_Icc_self hh)).continuousAt hN)
      (hduA h hh) (sub_pos.mpr (hsgnA h hh)).ne'
      (Filter.mem_of_superset hN (fun x hx => (hAi x hx).2))
  · intro h hh
    have hN := Icc_mem_nhds hh.1 hh.2
    rw [one_div]
    exact HasDerivAt.of_local_left_inverse ((hBc' h (Ioo_subset_Icc_self hh)).continuousAt hN)
      (hduB h hh) (sub_neg.mpr (hsgnB h hh)).ne
      (Filter.mem_of_superset hN (fun x hx => (hBA x hx).2))


namespace FixedTopEndpoints
variable {φ : ℝ → ℝ} {t floor : ℝ} (e : FixedTopEndpoints φ t floor)

noncomputable def radius (h : ℝ) : ℝ := (e.B h-e.A h)/2
noncomputable def midpoint (h : ℝ) : ℝ := (e.B h+e.A h)/2-φ h
noncomputable def ratio (h : ℝ) : ℝ := e.midpoint h / e.radius h

theorem radius_pos {h : ℝ} (hh : h ∈ Ioo floor t) : 0 < e.radius h := by
  unfold radius
  linarith [e.lower h hh,e.upper h hh]

theorem ratio_bound {h : ℝ} (hh : h ∈ Ioo floor t) : |e.ratio h| < 1 := by
  have hr := e.radius_pos hh
  have h₁ := e.lower h hh
  have h₂ := e.upper h hh
  unfold ratio
  rw [abs_lt]
  constructor
  · apply (lt_div_iff₀ hr).mpr
    dsimp [midpoint,radius]
    linarith
  · apply (div_lt_iff₀ hr).mpr
    dsimp [midpoint,radius]
    linarith

theorem denominator_pos {h : ℝ} (hh : h ∈ Ioo floor t) : 0 < 1-e.ratio h^2 := by
  obtain ⟨hm,hp⟩ := abs_lt.mp (e.ratio_bound hh)
  nlinarith [mul_pos (show 0 < 1+e.ratio h by linarith) (sub_pos.mpr hp)]

theorem radiusDer {h : ℝ} (hh : h ∈ Ioo floor t) :
    HasDerivAt e.radius (-1/(e.radius h*(1-e.ratio h^2))) h := by
  have hα := sub_pos.mpr (e.lower h hh)
  have hβ := sub_pos.mpr (e.upper h hh)
  have hr := e.radius_pos hh
  have hq := e.denominator_pos hh
  have H := ((e.Bder _ hh).sub (e.Ader _ hh)).div_const 2
  convert H using 1
  · rfl
  · change -1/(e.radius h*(1-e.ratio h^2)) =
      (1/(φ h-e.B h)-1/(φ h-e.A h))/2
    have hEq : e.radius h ^ 2 - e.midpoint h ^ 2 =
        (φ h-e.A h)*(e.B h-φ h) := by unfold radius midpoint; ring
    have hden : e.radius h * (1-e.ratio h^2) =
        ((φ h-e.A h)*(e.B h-φ h))/e.radius h := by
      unfold ratio
      field_simp [hr.ne']
      linear_combination hEq
    rw [hden]
    have hb : φ h-e.B h ≠ 0 := (sub_neg.mpr (e.upper _ hh)).ne
    field_simp [hr.ne',hα.ne',hβ.ne',hb]
    unfold radius
    ring

theorem radius_strictAnti : StrictAntiOn e.radius (Ioo floor t) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun h hh => (e.radiusDer hh).continuousAt.continuousWithinAt)
  intro h hh
  rw [interior_Ioo] at hh
  rw [(e.radiusDer hh).deriv]
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos (e.radius_pos hh) (e.denominator_pos hh))

theorem radius_top : Tendsto e.radius (𝓝[<] t) (𝓝 0) := by
  have h := (e.Btop.sub e.Atop).div_const 2
  change Tendsto (fun a => (e.B a-e.A a)/2) (𝓝[<] t) (𝓝 0)
  simpa only [sub_self,zero_div] using h

/-- The normalized midpoint transport at a fixed top, in base coordinates. -/
theorem ratioDer_base {h k : ℝ} (hh : h ∈ Ioo floor t) (hk : HasDerivAt φ k h) :
    HasDerivAt e.ratio
      ((k*(1-e.ratio h^2)-2*e.ratio h/e.radius h) *
        (-1/(e.radius h*(1-e.ratio h^2)))) h := by
  have hα := sub_pos.mpr (e.lower h hh)
  have hβ := sub_pos.mpr (e.upper h hh)
  have hβ' := sub_neg.mpr (e.upper h hh)
  have hr := e.radius_pos hh
  have hq := e.denominator_pos hh
  have htemp := (((e.Bder _ hh).add (e.Ader _ hh)).div_const 2).sub hk
  have H := htemp.div (e.radiusDer hh) hr.ne'
  convert H using 1
  · rfl
  · change _ = (((1/(φ h-e.B h)+1/(φ h-e.A h))/2-k)*e.radius h-e.midpoint h*(-1/(e.radius h*(1-e.ratio h^2))))/e.radius h^2
    have hEq : e.radius h ^ 2 - e.midpoint h ^ 2 = (φ h-e.A h)*(e.B h-φ h) := by
      unfold radius midpoint; ring
    have hden : e.radius h * (1-e.ratio h^2) =
        ((φ h-e.A h)*(e.B h-φ h))/e.radius h := by
      unfold ratio
      field_simp [hr.ne']
      linear_combination hEq
    rw [hden]
    unfold ratio
    field_simp [hr.ne',hα.ne',hβ.ne',hβ'.ne]
    unfold radius midpoint
    ring


/-- For every positive base the fixed-top radius has a true local inverse
all the way to width zero, with the top as its one-sided limit. -/
theorem radius_inverse {base : ℝ} (hbase : base ∈ Ioo floor t) :
    ∃ H : ℝ → ℝ, H 0 = t ∧ H (e.radius base) = base ∧
      ContinuousOn H (Icc 0 (e.radius base)) ∧
      Tendsto H (𝓝[>] (0:ℝ)) (𝓝 t) ∧
      (∀ s ∈ Ioc 0 (e.radius base), H s ∈ Ioo floor t ∧ e.radius (H s) = s ∧
        HasDerivAt H (-s*(1-e.ratio (H s)^2)) s) := by
  let R (h : ℝ) := if h = t then 0 else e.radius h
  have hRtop : R t = 0 := by simp [R]
  obtain ⟨low,hlow,hbase'⟩ := exists_between hbase.1
  have hlowt := hbase'.trans hbase.2
  have hRc : ContinuousOn R (Icc low t) := by
    intro h hh
    by_cases he : h = t
    · subst h
      have h₀ : Tendsto R (𝓝[<] t) (𝓝 (R t)) := by
        rw [hRtop]
        apply e.radius_top.congr'
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : x < t := hx
        simp [R,hx'.ne]
      have H : ContinuousWithinAt R (Iic t) t := by
        rw [← continuousWithinAt_Iio_iff_Iic]
        exact h₀
      exact H.mono (fun _ hx => hx.2)
    · have hht : h < t := lt_of_le_of_ne hh.2 he
      have hρ := (e.radiusDer (show h ∈ Ioo floor t from ⟨hlow.trans_le hh.1,hht⟩)).continuousAt
      have hE : e.radius =ᶠ[𝓝 h] R := by
        filter_upwards [gt_mem_nhds hht] with x hx
        simp [R,hx.ne]
      exact (hρ.congr hE).continuousWithinAt
  have hRa : StrictAntiOn R (Icc low t) := by
    intro x hx y hy hxy
    have hx' : x ∈ Ioo floor t := ⟨hlow.trans_le hx.1,hxy.trans_le hy.2⟩
    by_cases he : y = t
    · subst y
      simpa [R,hx'.2.ne] using e.radius_pos hx'
    · have hy' : y ∈ Ioo floor t := ⟨hlow.trans_le hy.1,lt_of_le_of_ne hy.2 he⟩
      simpa [R,hx'.2.ne,he] using e.radius_strictAnti hx' hy' hxy
  let f (x : ℝ) := -x
  have hmap (x : ℝ) (hx : x ∈ Icc (-t) (-low)) : f x ∈ Icc low t :=
    ⟨by change low ≤ -x; linarith [hx.2],by change -x ≤ t; linarith [hx.1]⟩
  have hfC : ContinuousOn (R ∘ f) (Icc (-t) (-low)) :=
    hRc.comp continuous_neg.continuousOn hmap
  have hfM : StrictMonoOn (R ∘ f) (Icc (-t) (-low)) :=
    fun x hx y hy hxy => hRa (hmap y hy) (hmap x hx) (neg_lt_neg hxy)
  have Rlow : R low = e.radius low := by simp [R,hlowt.ne]
  obtain ⟨w,hwc,hwi,hw0,hwl⟩ := intervalInverse (neg_lt_neg hlowt) hfC hfM
    (show (R ∘ f) (-t)=0 by simpa [f] using hRtop)
    (show (R ∘ f) (-low)=e.radius low by simpa [f] using Rlow)
  let H (s : ℝ) := -w s
  have hH₀ : H 0 = t := by simp [H,hw0]
  have hHc : ContinuousOn H (Icc 0 (e.radius low)) := hwc.neg
  have hbR : e.radius base < e.radius low :=
    e.radius_strictAnti ⟨hlow,hlowt⟩ hbase hbase'
  have hbr := e.radius_pos hbase
  have Hprop (s : ℝ) (hs : s ∈ Icc 0 (e.radius low)) :
      H s ∈ Icc low t ∧ R (H s) = s :=
    ⟨hmap _ (hwi s hs).1,(hwi s hs).2⟩
  have hHH (s : ℝ) (hs : s ∈ Ioo 0 (e.radius low)) :
      H s ∈ Ioo floor t ∧ e.radius (H s) = s := by
    obtain ⟨hb,hr⟩ := Hprop s (Ioo_subset_Icc_self hs)
    have hN : H s ≠ t := by
      intro Ht
      rw [Ht,hRtop] at hr
      exact hs.1.ne hr
    exact ⟨⟨hlow.trans_le hb.1,lt_of_le_of_ne hb.2 hN⟩,by simpa [R,hN] using hr⟩
  have hHbase : H (e.radius base) = base :=
    e.radius_strictAnti.injOn (hHH _ ⟨hbr,hbR⟩).1 hbase (hHH _ ⟨hbr,hbR⟩).2
  refine ⟨H,hH₀,hHbase,hHc.mono (Icc_subset_Icc_right hbR.le),?_,?_⟩
  · have hc := (hHc 0 ⟨le_rfl,(hbr.trans hbR).le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT (hbr.trans hbR))
    change Tendsto H (𝓝[>] (0:ℝ)) (𝓝 (H 0)) at hc
    rwa [hH₀] at hc
  · intro s hs
    have hs' : s ∈ Ioo 0 (e.radius low) := ⟨hs.1,hs.2.trans_lt hbR⟩
    have hloc := hHH s hs'
    refine ⟨hloc.1,hloc.2,?_⟩
    have hn := Ioo_mem_nhds hs'.1 hs'.2
    have hd := e.radiusDer hloc.1
    have hdN : -1/(e.radius (H s)*(1-e.ratio (H s)^2)) ≠ 0 := by
      have H := e.radius_pos hloc.1
      have Q := e.denominator_pos hloc.1
      positivity
    have hder := HasDerivAt.of_local_left_inverse
      ((hHc s (Ioo_subset_Icc_self hs')).continuousAt (Icc_mem_nhds hs'.1 hs'.2))
      hd hdN (Filter.mem_of_superset hn fun x hx => (hHH x hx).2)
    have hed : (-1/(e.radius (H s)*(1-e.ratio (H s)^2)))⁻¹ =
        -s*(1-e.ratio (H s)^2) := by rw [hloc.2]; simp [div_eq_mul_inv,neg_mul]
    rwa [hed] at hder


/-- Base-coordinate logarithmic moment, computed on the actual arch.
It uses only the positive-height portion between the two endpoints. -/
noncomputable def moment (u : ℝ → ℝ) (h : ℝ) : ℝ :=
  ((∫ y in e.A h..e.B h, deriv φ (u y)) +
    Real.log (φ h-e.A h) - Real.log (e.B h-φ h))/2

noncomputable def untanh (x : ℝ) : ℝ :=
  (Real.exp (2*x)-1)/(Real.exp (2*x)+1)

theorem untanh_abs (x : ℝ) : |untanh x| < 1 := by
  have h := Real.exp_pos (2*x)
  have hd : 0 < Real.exp (2*x)+1 := by positivity
  rw [untanh,abs_lt]
  exact ⟨(lt_div_iff₀ hd).mpr (by linarith), (div_lt_iff₀ hd).mpr (by linarith)⟩

theorem untanh_deriv (x : ℝ) : HasDerivAt untanh (1-untanh x^2) x := by
  have h := (((hasDerivAt_id x).const_mul (2:ℝ)).exp)
  have hn : Real.exp (2*x)+1 ≠ 0 := by positivity
  unfold untanh
  convert ((h.sub_const 1).div (h.add_const 1) hn) using 1
  · rfl
  · simp only [id_eq,mul_one]
    field_simp [hn]
    ring

set_option maxHeartbeats 900000 in
theorem moment_deriv {u : ℝ → ℝ} {a b h : ℝ} (U : FixedTopArc φ u floor t a b)
    (hu : ∀ x ∈ Ioo floor t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc floor t ⊆ Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω)
    (hh : h ∈ Ioo floor t) :
    HasDerivAt (e.moment u)
      ((Perko.ArcComparison.angularFlux (e.radius h) (e.ratio h)) *
        (-1/(e.radius h*(1-e.ratio h^2)))) h := by
  obtain ⟨ha,hap,hpb,hb,hA,hB⟩ := hu h hh
  have hposA := sub_pos.mpr (e.lower h hh)
  have hposB := sub_pos.mpr (e.upper h hh)
  have hnegB := sub_neg.mpr (e.upper h hh)
  have hφcont : ContinuousOn (deriv φ) Ω := by
    have H := (contDiffOn_succ_iff_deriv_of_isOpen hΩ).mp
      (show ContDiffOn ℝ (1+1) φ Ω from hφ)
    exact H.2.2.continuousOn
  let f (y : ℝ) := deriv φ (u y)
  have huc : ContinuousOn u (Icc a b) := U.continuous
  have hmaps (y : ℝ) (hy : y ∈ Icc (e.A h) (e.B h)) : u y ∈ Ioc floor t := by
    have hsub : y ∈ Icc a b := ⟨ha.le.trans hy.1,hy.2.trans hb.le⟩
    refine ⟨?_,(U.range_mem _ hsub).2⟩
    rcases le_total y (φ t) with hl|hr
    · have hm := U.inc.monotoneOn
        (show e.A h ∈ Icc a (φ t) from ⟨ha.le,hap.le⟩)
        (show y ∈ Icc a (φ t) from ⟨hsub.1,hl⟩) hy.1
      rw [hA] at hm
      exact hh.1.trans_le hm
    · have hm := U.dec.antitoneOn
        (show y ∈ Icc (φ t) b from ⟨hr,hsub.2⟩)
        (show e.B h ∈ Icc (φ t) b from ⟨hpb.le,hb.le⟩) hy.2
      rw [hB] at hm
      exact hh.1.trans_le hm
  have hcI : ContinuousOn f (Icc (e.A h) (e.B h)) :=
    hφcont.comp (huc.mono (fun y hy => ⟨ha.le.trans hy.1,hy.2.trans hb.le⟩))
      (fun y hy => hΩmem (hmaps y hy))
  have hloc : IsOpen (Ioo a b ∩ u ⁻¹' Ω) :=
    (huc.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hΩ
  have hmemA : e.A h ∈ Ioo a b ∩ u ⁻¹' Ω :=
    ⟨⟨ha,hap.trans U.peak_mem.2⟩,by change u (e.A h) ∈ Ω; rw [hA]; exact hΩmem ⟨hh.1,hh.2.le⟩⟩
  have hmemB : e.B h ∈ Ioo a b ∩ u ⁻¹' Ω :=
    ⟨⟨U.peak_mem.1.trans hpb,hb⟩,by change u (e.B h) ∈ Ω; rw [hB]; exact hΩmem ⟨hh.1,hh.2.le⟩⟩
  have hcF : ContinuousOn f (Ioo a b ∩ u ⁻¹' Ω) :=
    hφcont.comp (huc.mono (fun y hy => Ioo_subset_Icc_self hy.1)) (fun _ hy => hy.2)
  have hAB := hap.trans hpb
  have hi : IntervalIntegrable f volume (e.A h) (e.B h) := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hAB.le] using hcI
  have hd := intervalIntegral.integral_hasFDerivAt hi
    (hcF.stronglyMeasurableAtFilter hloc _ hmemA)
    (hcF.stronglyMeasurableAtFilter hloc _ hmemB)
    (hcF.continuousAt (hloc.mem_nhds hmemA))
    (hcF.continuousAt (hloc.mem_nhds hmemB))
  have hD := hd.comp_hasDerivAt h ((e.Ader h hh).prodMk (e.Bder h hh))
  have hD' : HasDerivAt (fun x => ∫ y in e.A x..e.B x, f y)
      (deriv φ h*(1/(φ h-e.B h)) - deriv φ h*(1/(φ h-e.A h))) h := by
    simpa [f,Function.comp_def,hA,hB,ContinuousLinearMap.smulRight_apply,mul_comm] using hD
  have hφd : HasDerivAt φ (deriv φ h) h :=
    ((hφ.differentiableOn (by norm_num) h (hΩmem ⟨hh.1,hh.2.le⟩)).differentiableAt
      (hΩ.mem_nhds (hΩmem ⟨hh.1,hh.2.le⟩))).hasDerivAt
  have hLA := (Real.hasDerivAt_log hposA.ne').comp h (hφd.sub (e.Ader h hh))
  have hLB := (Real.hasDerivAt_log hposB.ne').comp h ((e.Bder h hh).sub hφd)
  have HH := ((hD'.add hLA).sub hLB).div_const 2
  convert HH using 1
  · rfl
  · have hr := e.radius_pos hh
    have hq := e.denominator_pos hh
    have hEq : e.radius h ^ 2 - e.midpoint h ^ 2 = (φ h-e.A h)*(e.B h-φ h) := by
      unfold radius midpoint; ring
    have hden : e.radius h*(1-e.ratio h^2) = (φ h-e.A h)*(e.B h-φ h)/e.radius h := by
      unfold ratio
      field_simp [hr.ne']
      linear_combination hEq
    unfold Perko.ArcComparison.angularFlux
    rw [hden]
    unfold ratio
    field_simp [hr.ne',hposA.ne',hposB.ne',hnegB.ne]
    unfold radius midpoint
    ring


private theorem local_arc_C2 {φ u : ℝ → ℝ} {floor t a b : ℝ} (U : FixedTopArc φ u floor t a b)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (htΩ : t ∈ Ω) (hφ : ContDiffOn ℝ 2 φ Ω) :
    let W := Ioo a b ∩ u ⁻¹' Ω
    IsOpen W ∧ φ t ∈ W ∧ ContDiffOn ℝ 2 u W ∧
      deriv u (φ t) = 0 ∧ deriv (deriv u) (φ t) = -1 := by
  let W := Ioo a b ∩ u ⁻¹' Ω
  have hWo : IsOpen W := (U.continuous.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hΩ
  have hWp : φ t ∈ W := ⟨U.peak_mem,by change u (φ t) ∈ Ω; rw [U.peak]; exact htΩ⟩
  have he (x : ℝ) (hx : x ∈ W) : HasDerivAt u (φ (u x)-x) x := U.equation _ hx.1
  have hd : DifferentiableOn ℝ u W := fun x hx => (he x hx).differentiableAt.differentiableWithinAt
  have hC : ContinuousOn (fun x => φ (u x)-x) W :=
    (hφ.continuousOn.comp hd.continuousOn (fun _ hx => hx.2)).sub continuousOn_id
  have hu1 : ContDiffOn ℝ 1 u W := by
    apply (contDiffOn_one_iff_derivWithin hWo.uniqueDiffOn).mpr
    exact ⟨hd,hC.congr (fun x hx => (he x hx).hasDerivWithinAt.derivWithin (hWo.uniqueDiffOn x hx))⟩
  have hprim : ContDiffOn ℝ 1 (fun x => φ (u x)-x) W :=
    ((hφ.of_le (by norm_num)).comp hu1 (fun _ hx => hx.2)).sub contDiff_id.contDiffOn
  have hu2 : ContDiffOn ℝ 2 u W := by
    change ContDiffOn ℝ (1+1) u W
    apply (contDiffOn_succ_iff_deriv_of_isOpen hWo).mpr
    refine ⟨hd,by simp,?_⟩
    exact hprim.congr (fun x hx => (he x hx).deriv)
  have hzero : HasDerivAt u 0 (φ t) := by simpa [U.peak] using U.equation _ U.peak_mem
  have hφd : DifferentiableAt ℝ φ t :=
    ((hφ.differentiableOn (by norm_num) _ htΩ).differentiableAt (hΩ.mem_nhds htΩ))
  have hφd' : HasDerivAt φ (deriv φ t) (u (φ t)) := by rw [U.peak]; exact hφd.hasDerivAt
  have hh := ((hφd'.comp _ hzero).sub (hasDerivAt_id (φ t)))
  have H : HasDerivAt (fun x => φ (u x)-x) (-1) (φ t) := by
    convert hh using 1 <;> first | rfl | norm_num
  have hhD : HasDerivAt (deriv u) (-1) (φ t) :=
    H.congr_of_eventuallyEq (Filter.mem_of_superset (hWo.mem_nhds hWp) (fun x hx => (he x hx).deriv))
  exact ⟨hWo,hWp,hu2,hzero.deriv,hhD.deriv⟩

private theorem parabola_limit {φ u : ℝ → ℝ} {floor t a b : ℝ} (U : FixedTopArc φ u floor t a b)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (htΩ : t ∈ Ω) (hφ : ContDiffOn ℝ 2 φ Ω) :
    Tendsto (fun y => (t-u y)/(y-φ t)^2) (𝓝[≠] (φ t)) (𝓝 (1/2:ℝ)) := by
  let p := φ t
  let W := Ioo a b ∩ u ⁻¹' Ω
  obtain ⟨hWo,hWp,hu2,hD0,hD2⟩ := local_arc_C2 U hΩ htΩ hφ
  have hw : W ∈ 𝓝 p := hWo.mem_nhds hWp
  obtain ⟨l,r,_,hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds hw
  have hpI : p ∈ Ioo l r := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hn
  let T := Ioo l r
  have hTo : IsOpen T := isOpen_Ioo
  have htC : ContDiffOn ℝ 2 u T := hu2.mono (Ioo_subset_Icc_self.trans hs)
  have hTaylor := Real.taylor_tendsto (n:=2) (convex_Ioo l r) hpI htC
  have hDer1 : iteratedDerivWithin 1 u T p = 0 := by
    rw [iteratedDerivWithin_one,derivWithin_of_isOpen hTo hpI]
    exact hD0
  have hDer2 : iteratedDerivWithin 2 u T p = -1 := by
    rw [iteratedDerivWithin_of_isOpen hTo hpI]
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    exact hD2
  have hEval (y : ℝ) : taylorWithinEval u 2 T p y = t-(y-p)^2/2 := by
    rw [show (2:ℕ)=1+1 by norm_num,taylorWithinEval_succ,taylorWithinEval_succ,
      taylor_within_zero_eval]
    norm_num [hDer1,hDer2,U.peak,p]
    ring
  have hTaylor' : Tendsto (fun y => (u y - (t-(y-p)^2/2))/(y-p)^2)
      (𝓝 p) (𝓝 0) := by
    rw [← nhdsWithin_eq_nhds.mpr (hTo.mem_nhds hpI)]
    change Tendsto (fun y => (u y - taylorWithinEval u 2 T p y)/(y-p)^2) (𝓝[T] p) (𝓝 0) at hTaylor
    simpa only [hEval] using hTaylor
  have ht := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1/2:ℝ)) (𝓝[≠] p) (𝓝 (1/2:ℝ))).sub (hTaylor'.mono_left nhdsWithin_le_nhds :
    Tendsto _ (𝓝[≠] p) (𝓝 (0:ℝ)))
  have hEq : (fun y => (1/2:ℝ)-(u y-(t-(y-p)^2/2))/(y-p)^2) =ᶠ[𝓝[≠] p]
      (fun y => (t-u y)/(y-p)^2) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h : y ≠ p := hy
    field_simp [sub_ne_zero.mpr h]
    ring
  simpa only [sub_zero] using ht.congr' hEq


/-- At the actual peak the two transverse gaps have ratio tending to one.
The proof uses the nondegenerate Taylor expansion of the same arch. -/
theorem transverse_ratio_top {u : ℝ → ℝ} {a b : ℝ} (U : FixedTopArc φ u floor t a b)
    (hu : ∀ x ∈ Ioo floor t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (htΩ : t ∈ Ω) (hφ : ContDiffOn ℝ 2 φ Ω) :
    Tendsto (fun h => (φ h-e.A h)/(e.B h-φ h)) (𝓝[<] t) (𝓝 1) := by
  let p := φ t
  have hN : Ioo floor t ∈ 𝓝[<] t := Ioo_mem_nhdsLT e.base_lt_top
  have hAne : Tendsto e.A (𝓝[<] t) (𝓝[≠] p) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨e.Atop,Filter.mem_of_superset hN (fun h hh => (hu h hh).2.1.ne)⟩
  have hBne : Tendsto e.B (𝓝[<] t) (𝓝[≠] p) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨e.Btop,Filter.mem_of_superset hN (fun h hh => (hu h hh).2.2.1.ne')⟩
  have hL := (parabola_limit U hΩ htΩ hφ).comp hAne
  have hR := (parabola_limit U hΩ htΩ hφ).comp hBne
  have hL' : Tendsto (fun h => (t-h)/(p-e.A h)^2) (𝓝[<] t) (𝓝 (1/2:ℝ)) := by
    apply hL.congr'
    filter_upwards [hN] with h hh
    change (t-u (e.A h))/(e.A h-p)^2 = (t-h)/(p-e.A h)^2
    rw [(hu h hh).2.2.2.2.1]
    congr 1
    ring
  have hR' : Tendsto (fun h => (t-h)/(e.B h-p)^2) (𝓝[<] t) (𝓝 (1/2:ℝ)) := by
    apply hR.congr'
    filter_upwards [hN] with h hh
    change (t-u (e.B h))/(e.B h-p)^2 = (t-h)/(e.B h-p)^2
    rw [(hu h hh).2.2.2.2.2]
  have hsq : Tendsto (fun h => ((p-e.A h)/(e.B h-p))^2) (𝓝[<] t) (𝓝 1) := by
    have hc := hR'.div hL' (show (1/2:ℝ) ≠ 0 by norm_num)
    have H : (fun h => ((t-h)/(e.B h-p)^2)/((t-h)/(p-e.A h)^2)) =ᶠ[𝓝[<] t]
        (fun h => ((p-e.A h)/(e.B h-p))^2) := by
      filter_upwards [hN] with h hh
      have h0 := (sub_pos.mpr hh.2).ne'
      have ha := (sub_pos.mpr (hu h hh).2.1).ne'
      have hb := (sub_pos.mpr (hu h hh).2.2.1).ne'
      field_simp [h0,ha,hb]
    simpa using hc.congr' H
  have hBA : Tendsto (fun h => (p-e.A h)/(e.B h-p)) (𝓝[<] t) (𝓝 1) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    have H : (fun h => Real.sqrt (((p-e.A h)/(e.B h-p))^2)) =ᶠ[𝓝[<] t]
        (fun h => (p-e.A h)/(e.B h-p)) := by
      filter_upwards [hN] with h hh
      rw [Real.sqrt_sq (div_nonneg (sub_nonneg.mpr (hu h hh).2.1.le)
        (sub_nonneg.mpr (hu h hh).2.2.1.le))]
    simpa using hsqrt.congr' H
  have hφD : DifferentiableAt ℝ φ t :=
    (hφ.differentiableOn (by norm_num) t htΩ).differentiableAt (hΩ.mem_nhds htΩ)
  have hc : Tendsto (slope φ t) (𝓝[<] t) (𝓝 (deriv φ t)) :=
    hφD.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)
  have hd : Tendsto (fun h => (φ h-p)/(e.B h-p)) (𝓝[<] t) (𝓝 0) := by
    have hp0 : Tendsto (fun _ : ℝ => p) (𝓝[<] t) (𝓝 p) := tendsto_const_nhds
    have hzero := (e.Btop.sub hp0).mul hR' 
    have H : (fun h => (e.B h-p)*((t-h)/(e.B h-p)^2)) =ᶠ[𝓝[<] t]
        (fun h => (t-h)/(e.B h-p)) := by
      filter_upwards [hN] with h hh
      have hb := (sub_pos.mpr (hu h hh).2.2.1).ne'
      field_simp [hb]
    have hZ : Tendsto (fun h => (t-h)/(e.B h-p)) (𝓝[<] t) (𝓝 0) := by
      simpa only [p,sub_self,zero_mul] using hzero.congr' H
    have hprod := hc.mul hZ.neg
    have H2 : (fun h => slope φ t h * -((t-h)/(e.B h-p))) =ᶠ[𝓝[<] t]
        (fun h => (φ h-p)/(e.B h-p)) := by
      filter_upwards [hN] with h hh
      rw [slope_def_field]
      have hb := (sub_pos.mpr (hu h hh).2.2.1).ne'
      field_simp [hb,sub_ne_zero.mpr hh.2.ne]
      ring
    simpa only [neg_zero,mul_zero] using hprod.congr' H2
  have hN' : Tendsto (fun h => (p-e.A h)/(e.B h-p)+(φ h-p)/(e.B h-p)) (𝓝[<] t) (𝓝 1) := by
    simpa only [add_zero] using hBA.add hd
  have hD' : Tendsto (fun h => (1:ℝ)-(φ h-p)/(e.B h-p)) (𝓝[<] t) (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) _ _).sub hd
  have HH := hN'.div hD' one_ne_zero
  have HE : (fun h => ((p-e.A h)/(e.B h-p)+(φ h-p)/(e.B h-p))/(1-(φ h-p)/(e.B h-p))) =ᶠ[𝓝[<] t]
      (fun h => (φ h-e.A h)/(e.B h-φ h)) := by
    filter_upwards [hN] with h hh
    have hb : e.B h-p ≠ 0 := (sub_pos.mpr (hu h hh).2.2.1).ne'
    have hc := (sub_pos.mpr (e.upper h hh)).ne'
    have hN' : (p-e.A h)/(e.B h-p)+(φ h-p)/(e.B h-p) = (φ h-e.A h)/(e.B h-p) := by
      rw [← add_div]
      congr 1
      ring
    have hD' : 1-(φ h-p)/(e.B h-p) = (e.B h-φ h)/(e.B h-p) := by
      field_simp [hb]
      ring
    rw [hN',hD']
    field_simp [hb,hc]
  simpa only [div_one] using HH.congr' HE


theorem moment_top {u : ℝ → ℝ} {a b : ℝ} (U : FixedTopArc φ u floor t a b)
    (hu : ∀ x ∈ Ioo floor t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc floor t ⊆ Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω) :
    Tendsto (e.moment u) (𝓝[<] t) (𝓝 0) := by
  let p := φ t
  let W := Ioo a b ∩ u ⁻¹' Ω
  let f (y : ℝ) := deriv φ (u y)
  have hN : Ioo floor t ∈ 𝓝[<] t := Ioo_mem_nhdsLT e.base_lt_top
  have htΩ : t ∈ Ω := hΩmem ⟨e.base_lt_top,le_rfl⟩
  obtain ⟨hw,hp,_,_,_⟩ := local_arc_C2 U hΩ htΩ hφ
  have hfφ : ContinuousOn (deriv φ) Ω := by
    have H := (contDiffOn_succ_iff_deriv_of_isOpen hΩ).mp
      (show ContDiffOn ℝ (1+1) φ Ω from hφ)
    exact H.2.2.continuousOn
  have hfc : ContinuousOn f W :=
    hfφ.comp (U.continuous.mono (fun y hy => Ioo_subset_Icc_self hy.1)) (fun _ hy => hy.2)
  let clampDom : Set ℝ := W
  obtain ⟨l,r,_,hn,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hw.mem_nhds hp)
  have hpI : p ∈ Ioo l r := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hn
  have hInt : IntervalIntegrable f volume l r :=
    ((hfc.mono hsub : ContinuousOn f (Icc l r))).intervalIntegrable_of_Icc (hpI.1.trans hpI.2).le
  have hP : ContinuousOn (fun x => ∫ y in p..x, f y) (Icc l r) := by
    have H := intervalIntegral.continuousOn_primitive_interval'
      hInt (by
        rw [uIcc_of_le (hpI.1.trans hpI.2).le]
        exact Ioo_subset_Icc_self hpI : p ∈ uIcc l r)
    rwa [uIcc_of_le (hpI.1.trans hpI.2).le] at H
  have hpc := (hP p (Ioo_subset_Icc_self hpI)).continuousAt (Icc_mem_nhds hpI.1 hpI.2)
  have hA := hpc.tendsto.comp e.Atop
  have hB := hpc.tendsto.comp e.Btop
  have hI : Tendsto (fun h => ∫ y in e.A h..e.B h, f y) (𝓝[<] t) (𝓝 0) := by
    have heq : (fun h => (∫ y in p..e.B h, f y)-(∫ y in p..e.A h, f y)) =ᶠ[𝓝[<] t]
        (fun h => ∫ y in e.A h..e.B h, f y) := by
      have ha := e.Atop (Icc_mem_nhds hpI.1 hpI.2)
      have hb := e.Btop (Icc_mem_nhds hpI.1 hpI.2)
      filter_upwards [ha,hb] with h hhA hhB
      have hhA' : e.A h ∈ Icc l r := hhA
      have hhB' : e.B h ∈ Icc l r := hhB
      have hfA := hInt.mono_set (show uIcc p (e.A h) ⊆ uIcc l r from
        by rw [uIcc_of_le (hpI.1.trans hpI.2).le]
           exact uIcc_subset_Icc (Ioo_subset_Icc_self hpI) hhA')
      have hfB := hInt.mono_set (show uIcc p (e.B h) ⊆ uIcc l r from
        by rw [uIcc_of_le (hpI.1.trans hpI.2).le]
           exact uIcc_subset_Icc (Ioo_subset_Icc_self hpI) hhB')
      exact intervalIntegral.integral_interval_sub_left hfB hfA
    simpa only [sub_self] using (hB.sub hA).congr' heq
  have hRat := e.transverse_ratio_top U hu hΩ htΩ hφ
  have hLog : Tendsto (fun h => Real.log (φ h-e.A h)-Real.log (e.B h-φ h))
      (𝓝[<] t) (𝓝 0) := by
    have hd := (Real.continuousAt_log one_ne_zero).tendsto.comp hRat
    have H : (fun h => Real.log ((φ h-e.A h)/(e.B h-φ h))) =ᶠ[𝓝[<] t]
        (fun h => Real.log (φ h-e.A h)-Real.log (e.B h-φ h)) := by
      filter_upwards [hN] with h hh
      rw [Real.log_div (sub_pos.mpr (e.lower h hh)).ne' (sub_pos.mpr (e.upper h hh)).ne']
    simpa only [Real.log_one] using hd.congr' H
  have h := (hI.add hLog).div_const 2
  have H : e.moment u = fun x => ((∫ y in e.A x..e.B x, f y)+
      (Real.log (φ x-e.A x)-Real.log (e.B x-φ x)))/2 := by
    funext x
    unfold moment
    change ((∫ y in e.A x..e.B x, f y)+Real.log (φ x-e.A x)-Real.log (e.B x-φ x))/2 = _
    ring
  simpa only [H,add_zero,zero_div] using h


/-- From an actual positive base to a fixed-top comparison chart. The
moment is computed on the true arch, with no model approximation. -/
theorem actual_chart {u : ℝ → ℝ} {a b base : ℝ} (U : FixedTopArc φ u floor t a b)
    (hu : ∀ x ∈ Ioo floor t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc floor t ⊆ Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω) (hbase : base ∈ Ioo floor t) :
    ∃ d : Perko.ArcComparison.FixedTop (e.radius base),
      d.height 0 = t ∧ d.height (e.radius base) = base ∧
      (∀ s ∈ Ioc 0 (e.radius base),
        d.height s ∈ Ioo floor t ∧ e.radius (d.height s) = s ∧
        d.ratio s = e.ratio (d.height s) ∧
        d.v s = untanh (e.moment u (d.height s))) ∧
      d.slope = deriv φ ∘ d.height ∧ d.q = deriv (deriv φ) := by
  obtain ⟨H,hH0,hHr,hHc,hHtop,hH⟩ := e.radius_inverse hbase
  have hDφ := (contDiffOn_succ_iff_deriv_of_isOpen hΩ).mp
    (show ContDiffOn ℝ (1+1) φ Ω from hφ)
  have htopΩ : t ∈ Ω := hΩmem ⟨e.base_lt_top,le_rfl⟩
  have hSlopeTop : Tendsto (deriv φ ∘ H) (𝓝[>] (0:ℝ)) (𝓝 (deriv φ (H 0))) := by
    rw [hH0]
    exact (hDφ.2.2.continuousOn.continuousAt (hΩ.mem_nhds htopΩ)).tendsto.comp hHtop
  have Hlt : Tendsto H (𝓝[>] (0:ℝ)) (𝓝[<] t) := by
    rw [tendsto_nhdsWithin_iff]
    have hN := Ioo_mem_nhdsGT (e.radius_pos hbase)
    exact ⟨hHtop,Filter.mem_of_superset hN (fun s hs => (hH s ⟨hs.1,hs.2.le⟩).1.2)⟩
  have hmTop := (e.moment_top U hu hΩ hΩmem hφ).comp Hlt
  have hvTop : Tendsto (fun s => untanh (e.moment u (H s))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (untanh_deriv 0).continuousAt.tendsto.comp hmTop
    have hzero : untanh 0 = 0 := by simp [untanh]
    rwa [hzero] at h
  let d : Perko.ArcComparison.FixedTop (e.radius base) := {
    ratio := e.ratio ∘ H
    v := untanh ∘ e.moment u ∘ H
    height := H
    slope := deriv φ ∘ H
    q := deriv (deriv φ)
    rpos := e.radius_pos hbase
    ratioLt := fun s hs => e.ratio_bound (hH s hs).1
    vLt := fun s _ => untanh_abs _
    heightCont := hHc
    slopeTop := hSlopeTop
    vTop := hvTop
    ratioDer := by
      intro s hs
      obtain ⟨hHpos,he,hhd⟩ := hH s hs
      have hmem : H s ∈ Ω := hΩmem ⟨hHpos.1,hHpos.2.le⟩
      have hD : HasDerivAt φ (deriv φ (H s)) (H s) :=
        (hDφ.1.differentiableAt (hΩ.mem_nhds hmem)).hasDerivAt
      have hh := (e.ratioDer_base hHpos hD).comp s hhd
      convert hh using 1
      change deriv φ (H s)*(1-e.ratio (H s)^2)-2*e.ratio (H s)/s = _
      rw [he]
      have hq := e.denominator_pos hHpos
      field_simp [hs.1.ne',hq.ne']
    vDer := by
      intro s hs
      obtain ⟨hHpos,he,hhd⟩ := hH s hs
      have hh := ((untanh_deriv (e.moment u (H s))).comp (H s)
        (e.moment_deriv U hu hΩ hΩmem hφ hHpos)).comp s hhd
      convert hh using 1
      · rfl
      · change Perko.ArcComparison.angularFlux s (e.ratio (H s)) *
          (1-untanh (e.moment u (H s))^2) = _
        rw [he]
        have hq := e.denominator_pos hHpos
        field_simp [hs.1.ne',hq.ne']
    heightDer := fun s hs => (hH s hs).2.2
    slopeDer := by
      intro s hs
      have hpos := (hH s hs).1
      have hm := hΩmem ⟨hpos.1,hpos.2.le⟩
      have hD := ((hDφ.2.2.differentiableOn one_ne_zero _ hm).differentiableAt
        (hΩ.mem_nhds hm)).hasDerivAt
      exact hD.comp s (hH s hs).2.2
  }
  exact ⟨d,hH0,hHr,fun s hs => ⟨(hH s hs).1,(hH s hs).2.1,rfl,rfl⟩,rfl,rfl⟩

end FixedTopEndpoints


theorem IsAxisArch.inverseEndpoints {φ u : ℝ → ℝ} {t a b : ℝ} (U : IsAxisArch φ u t a b) :
    ∃ e : FixedTopEndpoints φ t,
      (∀ h ∈ Ioo 0 t, a < e.A h ∧ e.A h < φ t ∧ φ t < e.B h ∧ e.B h < b ∧
        u (e.A h) = h ∧ u (e.B h) = h) :=
  U.toFixedTopArc.inverseEndpoints U.top_pos

/-- The height/midpoint/moment chart genuinely exists on every positive
base of a real arch when its profile is smooth on the attained interval. -/
theorem IsAxisArch.fixedTop {φ u : ℝ → ℝ} {t a b base : ℝ} (U : IsAxisArch φ u t a b)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc 0 t ⊆ Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω) (hbase : base ∈ Ioo 0 t) :
    ∃ e : FixedTopEndpoints φ t, ∃ d : Perko.ArcComparison.FixedTop (e.radius base),
      (∀ h ∈ Ioo 0 t, u (e.A h) = h ∧ u (e.B h) = h) ∧
      d.height 0 = t ∧ d.height (e.radius base) = base ∧
      (∀ s ∈ Ioc 0 (e.radius base),
        d.height s ∈ Ioo 0 t ∧ e.radius (d.height s) = s ∧
        d.ratio s = e.ratio (d.height s) ∧
        d.v s = FixedTopEndpoints.untanh (e.moment u (d.height s))) ∧
      d.slope = deriv φ ∘ d.height ∧ d.q = deriv (deriv φ) := by
  obtain ⟨e,he⟩ := U.inverseEndpoints
  obtain ⟨d,h0,h1,h2,h3,h4⟩ := e.actual_chart U.toFixedTopArc he hΩ hΩmem hφ hbase
  exact ⟨e,d,fun h hh => (he h hh).2.2.2.2,h0,h1,h2,h3,h4⟩


end Perko.Standard
