import Perko.FixedTopCharts
import Perko.AxisFixedCurvature

namespace Perko.Standard
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

/-- Extend a width-indexed chart by its one-sided geometric endpoint values.
Only the slope near the top is assumed continuous. -/
theorem FixedTopEndpoints.actual_axis_chart
    {φ u : ℝ → ℝ} {t a b : ℝ} (U : IsAxisArch φ u t a b)
    (e : FixedTopEndpoints φ t) (ha0 : a < 0) (hb0 : 0 < b)
    (hu : ∀ x ∈ Ioo 0 t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    (hA : Tendsto e.A (𝓝[>] (0:ℝ)) (𝓝 a))
    (hB : Tendsto e.B (𝓝[>] (0:ℝ)) (𝓝 b))
    (hφ0 : Tendsto φ (𝓝[>] (0:ℝ)) (𝓝 0))
    (hM : Tendsto (e.moment u) (𝓝[>] (0:ℝ)) (𝓝
      (((∫ y in a..b, deriv φ (u y)) + Real.log (-a) - Real.log b)/2)))
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc 0 t ⊆ Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω) :
    let r := (b-a)/2
    ∃ d : Perko.ArcComparison.AxisFixedTop r,
      d.height 0 = t ∧ d.height r = 0 ∧ d.ratio r = (b+a)/(b-a) ∧
      d.v r = FixedTopEndpoints.untanh
        (((∫ y in a..b, deriv φ (u y)) + Real.log (-a)-Real.log b)/2) ∧
      (∀ s ∈ Ioo 0 r, d.height s ∈ Ioo 0 t ∧ e.radius (d.height s) = s ∧
        d.ratio s = e.ratio (d.height s) ∧
        d.v s = FixedTopEndpoints.untanh (e.moment u (d.height s))) ∧
      d.slope = deriv φ ∘ d.height ∧ d.q = deriv (deriv φ) := by
  let r := (b-a)/2
  have hr : 0 < r := by dsimp [r]; linarith [ha0,hb0]
  let R := fun h : ℝ => if h = 0 then r else if h = t then 0 else e.radius h
  have hR0 : R 0 = r := by simp [R]
  have hRt : R t = 0 := by simp [R,U.top_pos.ne']
  have hRad0 : Tendsto e.radius (𝓝[>] (0:ℝ)) (𝓝 r) := by
    unfold FixedTopEndpoints.radius
    exact (hB.sub hA).div_const 2
  have hRc : ContinuousOn R (Icc 0 t) := by
    intro h hm
    by_cases he : h = 0
    · subst h
      have hx : ContinuousWithinAt R (Ici 0) 0 := by
        rw [← continuousWithinAt_Ioi_iff_Ici]
        change Tendsto R _ (𝓝 (R 0))
        rw [hR0]
        apply hRad0.congr'
        filter_upwards [Ioo_mem_nhdsGT U.top_pos] with x hx
        simp [R,hx.1.ne',hx.2.ne]
      exact hx.mono (fun _ h => h.1)
    · by_cases ht : h = t
      · subst h
        have hx : ContinuousWithinAt R (Iic t) t := by
          rw [← continuousWithinAt_Iio_iff_Iic]
          change Tendsto R _ (𝓝 (R t))
          rw [hRt]
          apply e.radius_top.congr'
          filter_upwards [Ioo_mem_nhdsLT U.top_pos] with x hx
          simp [R,hx.1.ne',hx.2.ne]
        exact hx.mono (fun _ h => h.2)
      · have hmem : h ∈ Ioo 0 t := ⟨lt_of_le_of_ne hm.1 (Ne.symm he),lt_of_le_of_ne hm.2 ht⟩
        have hi : e.radius =ᶠ[𝓝 h] R := by
          filter_upwards [isOpen_Ioo.eventually_mem hmem] with x hx
          simp [R,hx.1.ne',hx.2.ne]
        exact ((e.radiusDer hmem).continuousAt.congr hi).continuousWithinAt
  have hRanti : StrictAntiOn R (Icc 0 t) := by
    intro x hx y hy hxy
    by_cases hx0 : x = 0
    · subst x
      by_cases hyt : y = t
      · simpa [hR0,hRt,hyt] using hr
      · have hym : y ∈ Ioo 0 t := ⟨hxy,lt_of_le_of_ne hy.2 hyt⟩
        obtain ⟨z,hz,hzy⟩ := exists_between hxy
        have hzm : z ∈ Ioo 0 t := ⟨hz,hzy.trans hym.2⟩
        have hlt := e.radius_strictAnti hzm hym hzy
        have hle : e.radius z ≤ r := by
          apply ge_of_tendsto hRad0
          filter_upwards [Ioo_mem_nhdsGT hz] with w hw
          exact (e.radius_strictAnti ⟨hw.1,hw.2.trans hzm.2⟩ hzm hw.2).le
        simpa [R,hyt,hxy.ne'] using hlt.trans_le hle
    · have hxm : x ∈ Ioo 0 t := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0),hxy.trans_le hy.2⟩
      by_cases hyt : y = t
      · simpa [R,hyt,U.top_pos.ne',hx0,hxm.2.ne] using e.radius_pos hxm
      · have hym : y ∈ Ioo 0 t := ⟨hxm.1.trans hxy,lt_of_le_of_ne hy.2 hyt⟩
        simpa [R,hx0,hxm.2.ne,hyt,hym.1.ne'] using e.radius_strictAnti hxm hym hxy
  let neg := fun x : ℝ => -x
  have hneg (x : ℝ) (hx : x ∈ Icc (-t) 0) : neg x ∈ Icc 0 t :=
    ⟨by dsimp [neg]; linarith [hx.2],by dsimp [neg]; linarith [hx.1]⟩
  obtain ⟨w,hwc,hw,hw0,hwr⟩ := intervalInverse (neg_lt_zero.2 U.top_pos)
    (hRc.comp continuous_neg.continuousOn hneg)
    (show StrictMonoOn (R ∘ neg) (Icc (-t) 0) from fun x hx y hy hxy =>
      hRanti (hneg y hy) (hneg x hx) (neg_lt_neg hxy))
    (show (R ∘ neg) (-t) = 0 by simpa [neg] using hRt)
    (show (R ∘ neg) 0 = r by simpa [neg] using hR0)
  let H := fun x => -w x
  have hHc : ContinuousOn H (Icc 0 r) := hwc.neg
  have hH0 : H 0 = t := by simp [H,hw0]
  have hHr : H r = 0 := by simp [H,hwr]
  have hHR (x : ℝ) (hx : x ∈ Ioo 0 r) : H x ∈ Ioo 0 t ∧ e.radius (H x) = x := by
    obtain ⟨h1,h2⟩ := hw x (Ioo_subset_Icc_self hx)
    have hmem : H x ∈ Icc 0 t := hneg (w x) h1
    change R (H x) = x at h2
    have hn0 : H x ≠ 0 := by intro h; rw [h,hR0] at h2; exact hx.2.ne h2.symm
    have hnt : H x ≠ t := by intro h; rw [h,hRt] at h2; exact hx.1.ne' h2.symm
    exact ⟨⟨lt_of_le_of_ne hmem.1 (Ne.symm hn0),lt_of_le_of_ne hmem.2 hnt⟩,by
      simpa [R,hn0,hnt] using h2⟩
  have hHD (s : ℝ) (hs : s ∈ Ioo 0 r) :
      HasDerivAt H (-s*(1-e.ratio (H s)^2)) s := by
    have hbase := (hHR s hs).1
    have hdN : -1/(e.radius (H s)*(1-e.ratio (H s)^2)) ≠ 0 := by
      have hp := e.radius_pos hbase
      have hq := e.denominator_pos hbase
      positivity
    have h := HasDerivAt.of_local_left_inverse ((hHc s (Ioo_subset_Icc_self hs)).continuousAt
      (Icc_mem_nhds hs.1 hs.2)) (e.radiusDer hbase) hdN
      ((isOpen_Ioo.eventually_mem hs).mono (fun x hx => (hHR x hx).2))
    rw [show (-1/(e.radius (H s)*(1-e.ratio (H s)^2)))⁻¹ =
      -s*(1-e.ratio (H s)^2) by rw [(hHR s hs).2]; simp [div_eq_mul_inv,neg_mul]] at h
    exact h
  have hT : Tendsto H (𝓝[>] (0:ℝ)) (𝓝 t) := by
    have Hc := (hHc 0 ⟨le_rfl,hr.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hr)
    change Tendsto H _ (𝓝 (H 0)) at Hc
    rwa [hH0] at Hc
  have hrN : Tendsto H (𝓝[<] r) (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · have Hc := (hHc r ⟨hr.le,le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hr)
      change Tendsto H _ (𝓝 (H r)) at Hc
      rwa [hHr] at Hc
    · filter_upwards [Ioo_mem_nhdsLT hr] with x hx
      exact (hHR x hx).1.1
  have hDφ := (contDiffOn_succ_iff_deriv_of_isOpen hΩ).mp
    (show ContDiffOn ℝ (1+1) φ Ω from hφ)
  have htopΩ : t ∈ Ω := hΩmem ⟨U.top_pos,le_rfl⟩
  have hSlopeTop : Tendsto (deriv φ ∘ H) (𝓝[>] (0:ℝ)) (𝓝 (deriv φ (H 0))) := by
    rw [hH0]
    exact (hDφ.2.2.continuousOn.continuousAt (hΩ.mem_nhds htopΩ)).tendsto.comp hT
  have Hlt : Tendsto H (𝓝[>] (0:ℝ)) (𝓝[<] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hT,?_⟩
    filter_upwards [Ioo_mem_nhdsGT hr] with x hx
    exact (hHR x hx).1.2
  have hmTop := (e.moment_top U.toFixedTopArc hu hΩ hΩmem hφ).comp Hlt
  let v₀ := FixedTopEndpoints.untanh
        (((∫ y in a..b, deriv φ (u y)) + Real.log (-a)-Real.log b)/2)
  let ratio₀ := (b+a)/(b-a)
  let ratio := fun s => if s=r then ratio₀ else e.ratio (H s)
  let v := fun s => if s=r then v₀ else FixedTopEndpoints.untanh (e.moment u (H s))
  have hvTop : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (FixedTopEndpoints.untanh_deriv 0).continuousAt.tendsto.comp hmTop
    rw [show FixedTopEndpoints.untanh 0 = 0 by simp [FixedTopEndpoints.untanh]] at h
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsGT hr] with x hx
    simp [v,hx.2.ne,Function.comp_apply]
  have ratioBound : |ratio₀| < 1 := by
    have hab : 0 < b-a := sub_pos.2 (ha0.trans hb0)
    apply abs_lt.2
    exact ⟨(lt_div_iff₀ hab).2 (by linarith [hb0]),
      (div_lt_one hab).2 (by linarith [ha0])⟩
  have hratio : Tendsto e.ratio (𝓝[>] (0:ℝ)) (𝓝 ratio₀) := by
    unfold FixedTopEndpoints.ratio
    have h := ((hB.add hA).sub ((tendsto_const_nhds (x := (2:ℝ))).mul hφ0)).div
      (hB.sub hA) (sub_pos.2 (ha0.trans hb0)).ne'
    apply (show Tendsto (fun x => (e.B x + e.A x-2*φ x)/(e.B x-e.A x))
      (𝓝[>] (0:ℝ)) (𝓝 ratio₀) by simpa [ratio₀,Pi.div_def] using h).congr'
    filter_upwards [Ioo_mem_nhdsGT U.top_pos] with x hx
    unfold FixedTopEndpoints.midpoint FixedTopEndpoints.radius
    have hne : e.B x-e.A x ≠ 0 := sub_ne_zero.2 ((e.lower x hx).trans (e.upper x hx)).ne'
    field_simp
  have haC (f : ℝ → ℝ) (a₀ : ℝ) (hf : Tendsto f (𝓝[<] r) (𝓝 a₀)) :
      ContinuousWithinAt (fun s => if s=r then a₀ else f s) (Icc 0 r) r := by
    have h : ContinuousWithinAt (fun s => if s=r then a₀ else f s) (Iic r) r := by
      rw [← continuousWithinAt_Iio_iff_Iic]
      change Tendsto _ _ (𝓝 (if r=r then a₀ else f r))
      rw [ite_eq_left rfl]
      apply hf.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [(show x<r from hx).ne]
    exact h.mono (fun _ h => h.2)
  let d : Perko.ArcComparison.AxisFixedTop r :=
    { ratio := ratio, v := v, height := H, slope := deriv φ ∘ H, q := deriv (deriv φ)
      rpos := hr
      ratioLt := fun s hs => by
        by_cases h : s=r
        · simpa [ratio,h] using ratioBound
        · have hmem := hHR s ⟨hs.1,lt_of_le_of_ne hs.2 h⟩
          simpa [ratio,h] using e.ratio_bound hmem.1
      vLt := fun s hs => by
        by_cases h : s=r
        · simpa [v,h,v₀] using FixedTopEndpoints.untanh_abs
            (((∫ y in a..b, deriv φ (u y)) + Real.log (-a)-Real.log b)/2)
        · simpa [v,h] using FixedTopEndpoints.untanh_abs (e.moment u (H s))
      heightCont := hHc
      ratioAxis := haC _ _ (hratio.comp hrN)
      vAxis := haC _ _ ((FixedTopEndpoints.untanh_deriv _).continuousAt.tendsto.comp (hM.comp hrN))
      slopeTop := hSlopeTop, vTop := hvTop
      ratioDer := by
        intro s hs
        obtain ⟨hHpos,he⟩ := hHR s hs
        have hmem := hΩmem ⟨hHpos.1,hHpos.2.le⟩
        have hD : HasDerivAt φ (deriv φ (H s)) (H s) :=
          (hDφ.1.differentiableAt (hΩ.mem_nhds hmem)).hasDerivAt
        have hh := (e.ratioDer_base hHpos hD).comp s (hHD s hs)
        have heq : (e.ratio ∘ H) =ᶠ[nhds s] ratio := by
          filter_upwards [isOpen_Ioo.eventually_mem hs] with x hx
          exact (ite_eq_right hx.2.ne).symm
        have hh' := hh.congr_of_eventuallyEq heq.symm
        convert hh' using 1
        simp only [ratio,ite_eq_right hs.2.ne,Function.comp_apply]
        rw [he]
        field_simp [hs.1.ne',(e.denominator_pos hHpos).ne']
      vDer := by
        intro s hs
        obtain ⟨hHpos,he⟩ := hHR s hs
        have hh := ((FixedTopEndpoints.untanh_deriv (e.moment u (H s))).comp (H s)
          (e.moment_deriv U.toFixedTopArc hu hΩ hΩmem hφ hHpos)).comp s (hHD s hs)
        have heq : ((FixedTopEndpoints.untanh ∘ e.moment u) ∘ H) =ᶠ[nhds s] v := by
          filter_upwards [isOpen_Ioo.eventually_mem hs] with x hx
          exact (ite_eq_right hx.2.ne).symm
        have hh' := hh.congr_of_eventuallyEq heq.symm
        convert hh' using 1
        simp only [ratio,v,ite_eq_right hs.2.ne]
        rw [he]
        field_simp [hs.1.ne',(e.denominator_pos hHpos).ne']
      heightDer := fun s hs => by simpa [ratio,hs.2.ne] using hHD s hs
      slopeDer := by
        intro s hs
        have hpos := (hHR s hs).1
        have hm := hΩmem ⟨hpos.1,hpos.2.le⟩
        have hD := ((hDφ.2.2.differentiableOn one_ne_zero _ hm).differentiableAt
          (hΩ.mem_nhds hm)).hasDerivAt
        simpa [ratio,hs.2.ne] using hD.comp s (hHD s hs) }
  change ∃ d : Perko.ArcComparison.AxisFixedTop r, _
  refine ⟨d,hH0,hHr,by change ratio r = ratio₀; exact ite_eq_left rfl,
    by change v r = v₀; exact ite_eq_left rfl,?_,rfl,rfl⟩
  intro s hs
  change s ∈ Ioo 0 r at hs
  exact ⟨(hHR s hs).1,(hHR s hs).2,by simp [d,ratio,hs.2.ne],by simp [d,v,hs.2.ne]⟩


/-- The moments converge at a transverse axis whenever the actual scalar
coefficient is integrable over the whole ordinate interval. -/
theorem FixedTopEndpoints.moment_axis
    {φ u : ℝ → ℝ} {t a b : ℝ} (U : IsAxisArch φ u t a b)
    (e : FixedTopEndpoints φ t) (ha : a < 0) (hb : 0 < b)
    (hends : ∀ x ∈ Ioo 0 t, a < e.A x ∧ e.B x < b)
    (hA : Tendsto e.A (𝓝[>] (0:ℝ)) (𝓝 a))
    (hB : Tendsto e.B (𝓝[>] (0:ℝ)) (𝓝 b))
    (hφ0 : Tendsto φ (𝓝[>] (0:ℝ)) (𝓝 0))
    (hInt : IntervalIntegrable (fun y => deriv φ (u y)) volume a b) :
    Tendsto (e.moment u) (𝓝[>] (0:ℝ)) (𝓝
      (((∫ y in a..b, deriv φ (u y)) + Real.log (-a) - Real.log b)/2)) := by
  let G := fun x => ∫ y in a..x, deriv φ (u y)
  have hab := ha.trans hb
  have hGc : ContinuousOn G (Icc a b) := by
    rw [← uIcc_of_le hab.le]
    exact intervalIntegral.continuousOn_primitive_interval' hInt left_mem_uIcc
  have hmA : Tendsto e.A (𝓝[>] (0:ℝ)) (𝓝[Icc a b] a) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hA,?_⟩
    filter_upwards [Ioo_mem_nhdsGT U.top_pos] with x hx
    exact ⟨(hends x hx).1.le,((e.lower x hx).trans ((e.upper x hx).trans (hends x hx).2)).le⟩
  have hmB : Tendsto e.B (𝓝[>] (0:ℝ)) (𝓝[Icc a b] b) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hB,?_⟩
    filter_upwards [Ioo_mem_nhdsGT U.top_pos] with x hx
    exact ⟨((hends x hx).1.trans ((e.lower x hx).trans (e.upper x hx))).le,(hends x hx).2.le⟩
  have hi : Tendsto (fun x => ∫ y in e.A x..e.B x, deriv φ (u y))
      (𝓝[>] (0:ℝ)) (𝓝 (G b)) := by
    have hgb : Tendsto G (𝓝[Icc a b] b) (𝓝 (G b)) := hGc b ⟨hab.le,le_rfl⟩
    have hga : Tendsto G (𝓝[Icc a b] a) (𝓝 (G a)) := hGc a ⟨le_rfl,hab.le⟩
    have hd := (hgb.comp hmB).sub
      (hga.comp hmA)
    have h0 : G a = 0 := by simp [G]
    rw [h0,sub_zero] at hd
    apply hd.congr'
    filter_upwards [Ioo_mem_nhdsGT U.top_pos] with x hx
    have hh (v : ℝ) (hv : v ∈ Icc a b) :
        IntervalIntegrable (fun y => deriv φ (u y)) volume a v :=
      hInt.mono_set (by rw [uIcc_of_le hv.1,uIcc_of_le hab.le]; exact Icc_subset_Icc_right hv.2)
    have hAI : e.A x ∈ Icc a b :=
      ⟨(hends x hx).1.le,((e.lower x hx).trans ((e.upper x hx).trans (hends x hx).2)).le⟩
    have hBI : e.B x ∈ Icc a b :=
      ⟨((hends x hx).1.trans ((e.lower x hx).trans (e.upper x hx))).le,(hends x hx).2.le⟩
    exact intervalIntegral.integral_interval_sub_left (hh _ hBI) (hh _ hAI)
  have hla : Tendsto (fun x => Real.log (φ x-e.A x)) (𝓝[>] (0:ℝ)) (𝓝 (Real.log (-a))) := by
    have h := (Real.continuousAt_log (neg_ne_zero.2 ha.ne)).tendsto.comp (by simpa using hφ0.sub hA)
    simpa [Function.comp_def] using h
  have hlb : Tendsto (fun x => Real.log (e.B x-φ x)) (𝓝[>] (0:ℝ)) (𝓝 (Real.log b)) := by
    have h := (Real.continuousAt_log hb.ne').tendsto.comp (by simpa using hB.sub hφ0)
    simpa [Function.comp_def] using h
  exact ((hi.add hla).sub hlb).div_const 2


theorem FixedTopEndpoints.ends_tendsto_axis
    {φ u : ℝ → ℝ} {t a b : ℝ} (U : IsAxisArch φ u t a b)
    (e : FixedTopEndpoints φ t)
    (he : ∀ h ∈ Ioo 0 t, a < e.A h ∧ e.A h < φ t ∧ φ t < e.B h ∧ e.B h < b ∧
      u (e.A h) = h ∧ u (e.B h) = h) :
    Tendsto e.A (𝓝[>] (0:ℝ)) (𝓝 a) ∧ Tendsto e.B (𝓝[>] (0:ℝ)) (𝓝 b) := by
  constructor
  · apply tendsto_order.2
    constructor
    · intro x hx
      filter_upwards [Ioo_mem_nhdsGT U.top_pos] with h hh
      exact hx.trans (he h hh).1
    · intro x hx
      obtain ⟨y,hay,hy⟩ := exists_between (lt_min hx U.peak_mem.1)
      have hyp : y < φ t := hy.trans_le (min_le_right ..)
      have hyx : y < x := hy.trans_le (min_le_left ..)
      have hu : 0 < u y := by
        have hh := U.inc (show a ∈ Icc a (φ t) from ⟨le_rfl,U.peak_mem.1.le⟩)
          (show y ∈ Icc a (φ t) from ⟨hay.le,hyp.le⟩) hay
        rwa [U.lower] at hh
      filter_upwards [Ioo_mem_nhdsGT (lt_min U.top_pos hu)] with h hh
      have eh := he h ⟨hh.1,hh.2.trans_le (min_le_left ..)⟩
      have hA : e.A h < y := by
        by_contra! hl
        have h := U.inc.monotoneOn ⟨hay.le,hyp.le⟩ ⟨eh.1.le,eh.2.1.le⟩ hl
        rw [eh.2.2.2.2.1] at h
        exact (hh.2.trans_le (min_le_right ..)).not_ge h
      exact hA.trans hyx
  · apply tendsto_order.2
    constructor
    · intro x hx
      obtain ⟨y,hy,hyb⟩ := exists_between (max_lt hx U.peak_mem.2)
      have hpy := (le_max_right x (φ t)).trans_lt hy
      have hxy := (le_max_left x (φ t)).trans_lt hy
      have hu : 0 < u y := by
        have hh := U.dec (show y ∈ Icc (φ t) b from ⟨hpy.le,hyb.le⟩)
          (show b ∈ Icc (φ t) b from ⟨U.peak_mem.2.le,le_rfl⟩) hyb
        rwa [U.upper] at hh
      filter_upwards [Ioo_mem_nhdsGT (lt_min U.top_pos hu)] with h hh
      have eh := he h ⟨hh.1,hh.2.trans_le (min_le_left ..)⟩
      have hB : y < e.B h := by
        by_contra! hl
        have h := U.dec.antitoneOn ⟨eh.2.2.1.le,eh.2.2.2.1.le⟩ ⟨hpy.le,hyb.le⟩ hl
        rw [eh.2.2.2.2.2] at h
        exact (hh.2.trans_le (min_le_right ..)).not_ge h
      exact hxy.trans hB
    · intro x hx
      filter_upwards [Ioo_mem_nhdsGT U.top_pos] with h hh
      exact (he h hh).2.2.2.1.trans hx

/-- Geometric weak-axis chart of an integrable transverse arch, with
the actual endpoint moment as its width derivative candidate. -/
theorem IsAxisArch.axisFixedTop_chart
    {φ u : ℝ → ℝ} {t a b : ℝ} (U : IsAxisArch φ u t a b)
    (hφ0 : Tendsto φ (𝓝[>] (0:ℝ)) (𝓝 0))
    (hInt : IntervalIntegrable (fun y => deriv φ (u y)) volume a b)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc 0 t ⊆ Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω) :
    let r := (b-a)/2
    ∃ d : Perko.ArcComparison.AxisFixedTop r,
      d.ratio r = (b+a)/(b-a) ∧
      d.v r = FixedTopEndpoints.untanh
        (((∫ y in a..b, deriv φ (u y)) + Real.log (-a)-Real.log b)/2) ∧
      (∀ s ∈ Ioo 0 r, d.height s ∈ Ioo 0 t) ∧
      d.q = deriv (deriv φ) := by
  obtain ⟨e,he⟩ := U.inverseEndpoints
  obtain ⟨hA,hB⟩ := e.ends_tendsto_axis U he
  have hm := e.moment_axis U U.lowerTransverse U.upperTransverse
    (fun h hh => ⟨(he h hh).1,(he h hh).2.2.2.1⟩) hA hB hφ0 hInt
  obtain ⟨d,h0,hr,hra,hv,hs,hd,hq⟩ := e.actual_axis_chart U U.lowerTransverse U.upperTransverse
    he hA hB hφ0 hm hΩ hΩmem hφ
  exact ⟨d,hra,hv,fun s h => (hs s h).1,hq⟩


/-- Recover the apparently singular ordinate coefficient by substitution
in the original time clock. The clock may have zero derivative at endpoints. -/
theorem arc_integrable_of_clock {Y f v : ℝ → ℝ} {a b p q : ℝ}
    (hpq : p < q) (hYp : Y p = a) (hYq : Y q = b)
    (hYc : ContinuousOn Y (Icc p q))
    (hYd : ∀ t ∈ Ioo p q, HasDerivAt Y (v t) t)
    (hsgn : (∀ t ∈ Ioo p q, 0 ≤ v t) ∨ (∀ t ∈ Ioo p q, v t ≤ 0))
    (hInt : IntervalIntegrable (fun t => f (Y t)*v t) volume p q) :
    IntervalIntegrable f volume a b := by
  rw [← hYp,← hYq]
  have hY' : ContinuousOn Y (uIcc p q) := by simpa [uIcc_of_le hpq.le] using hYc
  have hd : ∀ x ∈ Ioo (min p q) (max p q), HasDerivAt Y (v x) x := by
    rw [min_eq_left hpq.le,max_eq_right hpq.le]
    exact hYd
  have hi : IntervalIntegrable (fun x => v x • (f ∘ Y) x) volume p q := by
    simpa [smul_eq_mul,mul_comm,Function.comp_apply] using hInt
  rcases hsgn with h | h
  · exact (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg hY' hd
      (by simpa [min_eq_left hpq.le,max_eq_right hpq.le] using h)).1 hi
  · exact (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonpos hY' hd
      (by simpa [min_eq_left hpq.le,max_eq_right hpq.le] using h)).1 hi

/-- A smooth clock product on the whole time passage establishes the
integrability needed for the true axis moment, using only interior equality. -/
theorem arc_integrable_of_continuous_clock_product {Y f v b₀ : ℝ → ℝ}
    {a b p q : ℝ}
    (hpq : p < q) (hYp : Y p = a) (hYq : Y q = b)
    (hYc : ContinuousOn Y (Icc p q))
    (hYd : ∀ t ∈ Ioo p q, HasDerivAt Y (v t) t)
    (hsgn : (∀ t ∈ Ioo p q, 0 ≤ v t) ∨ (∀ t ∈ Ioo p q, v t ≤ 0))
    (hB : ContinuousOn b₀ (Icc p q))
    (heq : ∀ t ∈ Ioo p q, f (Y t)*v t = b₀ t) :
    IntervalIntegrable f volume a b := by
  apply arc_integrable_of_clock hpq hYp hYq hYc hYd hsgn
  have hBint : IntervalIntegrable b₀ volume p q :=
    (show ContinuousOn b₀ (uIcc p q) by simpa [uIcc_of_le hpq.le] using hB).intervalIntegrable
  apply hBint.congr_ae
  rw [uIoc_of_le hpq.le]
  have hne : ∀ᵐ z : ℝ ∂volume, z ≠ q := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    (ae_mono Measure.restrict_le_self) hne] with x hx hn
  exact (heq x ⟨hx.1,lt_of_le_of_ne hx.2 hn⟩).symm


/-- The oriented substitution identity underlying the actual axis
moment. Written with time order, the right passage runs downward. -/
theorem integral_clock_product {Y f v b₀ : ℝ → ℝ} {p q : ℝ}
    (hpq : p < q) (hYc : ContinuousOn Y (Icc p q))
    (hYd : ∀ t ∈ Ioo p q, HasDerivAt Y (v t) t)
    (hsgn : (∀ t ∈ Ioo p q, 0 ≤ v t) ∨ (∀ t ∈ Ioo p q, v t ≤ 0))
    (heq : ∀ t ∈ Ioo p q, f (Y t)*v t = b₀ t) :
    (∫ x in Y p..Y q, f x) = ∫ t in p..q, b₀ t := by
  have hc : ContinuousOn Y (uIcc p q) := by simpa [uIcc_of_le hpq.le] using hYc
  have hD : ∀ x ∈ Ioo (min p q) (max p q), HasDerivAt Y (v x) x := by
    simpa [min_eq_left hpq.le,max_eq_right hpq.le] using hYd
  have hident : (∫ t in p..q, (f ∘ Y) t*v t) = ∫ t in p..q, b₀ t := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hpq.le]
    have hne : ∀ᵐ z : ℝ ∂volume, z ≠ q := by rw [ae_iff]; simp
    filter_upwards [hne] with x hn hx
    exact heq x ⟨hx.1,lt_of_le_of_ne hx.2 hn⟩
  rcases hsgn with h | h
  · rw [← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hc hD
      (by simpa [min_eq_left hpq.le,max_eq_right hpq.le] using h)]
    exact hident
  · rw [← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos hc hD
      (by simpa [min_eq_left hpq.le,max_eq_right hpq.le] using h)]
    exact hident

theorem Setup.graph_axis_integrable {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {γ : ℝ → Plane} (sol : Solves (field F g) γ)
    (hs : ∀ t, γ t ∈ InStrip I) {right : Bool} {p : Passage γ right}
    (G : PassageGraph p) {f : ℝ → ℝ} (hfc : ContinuousOn f I)
    (hF : ∀ z ∈ I, HasDerivAt F (f z) z) :
    IntervalIntegrable (fun y => deriv (profile F V I right) (V (G.x y))) volume p.lower p.upper := by
  let Y := fun t => (γ t).2
  let X := fun t => (γ t).1
  let b₀ := fun t => -f (X t)
  let J := fun y => deriv (profile F V I right) (V (G.x y))
  have hγ : Continuous γ := (show Differentiable ℝ γ from fun t => (sol t).differentiableAt).continuous
  have hY : ∀ t, HasDerivAt Y (-g (X t)) t := fun t => (sol t).snd
  have hbc : ContinuousOn b₀ (Icc p.first p.last) :=
    (hfc.comp hγ.fst.continuousOn (fun t _ => hs t)).neg
  have gsign (t : ℝ) (ht : t ∈ Ioo p.first p.last) :
      if right then 0 < g (X t) else g (X t) < 0 := by
    have hh := p.side t ht
    cases right
    · exact S.gLeft _ (hs t) hh
    · exact S.gRight _ (hs t) hh
  have hc (t : ℝ) (ht : t ∈ Ioo p.first p.last) : Y t ∈ Ioo p.lower p.upper := by
    cases right
    · have hm : StrictMonoOn Y (Icc p.first p.last) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hγ.snd.continuousOn
        intro x hx
        rw [interior_Icc] at hx
        rw [(hY x).deriv]
        exact neg_pos.2 (gsign x hx)
      exact ⟨hm ⟨le_rfl,p.before.le⟩ ⟨ht.1.le,ht.2.le⟩ ht.1,
        hm ⟨ht.1.le,ht.2.le⟩ ⟨p.before.le,le_rfl⟩ ht.2⟩
    · have hm : StrictAntiOn Y (Icc p.first p.last) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hγ.snd.continuousOn
        intro x hx
        rw [interior_Icc] at hx
        rw [(hY x).deriv]
        exact neg_neg_of_pos (gsign x hx)
      exact ⟨hm ⟨ht.1.le,ht.2.le⟩ ⟨p.before.le,le_rfl⟩ ht.2,
        hm ⟨le_rfl,p.before.le⟩ ⟨ht.1.le,ht.2.le⟩ ht.1⟩
  have heq (t : ℝ) (ht : t ∈ Ioo p.first p.last) : J (Y t)*(-g (X t)) = b₀ t := by
    obtain ⟨u,hu,he⟩ := G.witness (Y t) (Ioo_subset_Icc_self (hc t ht))
    have hh : Y u = Y t := by
      have hb := congrArg (fun p : Plane => p.2) he
      exact hb
    have hu' : u = t := by
      have hd : StrictMonoOn Y (Icc p.first p.last) ∨ StrictAntiOn Y (Icc p.first p.last) := by
        cases right
        · apply Or.inl
          apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hγ.snd.continuousOn
          intro x hx
          rw [interior_Icc] at hx
          rw [(hY x).deriv]
          exact neg_pos.2 (gsign x hx)
        · apply Or.inr
          apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hγ.snd.continuousOn
          intro x hx
          rw [interior_Icc] at hx
          rw [(hY x).deriv]
          exact neg_neg_of_pos (gsign x hx)
      exact hd.elim (fun h => h.injOn hu (Ioo_subset_Icc_self ht) hh)
        (fun h => h.injOn hu (Ioo_subset_Icc_self ht) hh)
    subst u
    have hX : G.x (Y t) = X t := (congrArg Prod.fst he).symm
    have hi : X t ∈ I := hs t
    have hfl := p.side _ ht
    have hBr : X t ∈ Branch I right := by
      refine ⟨hi,?_⟩
      cases right <;> exact hfl.le
    have hne : X t ≠ 1 := by cases right <;> first | exact hfl.ne | exact hfl.ne'
    have hn : g (X t) ≠ 0 := by cases right <;> first | exact (gsign t ht).ne | exact (gsign t ht).ne'
    have hp := S.profile_deriv hBr hne (hF _ hi)
    change deriv (profile F V I right) (V (G.x (Y t)))*(-g (X t)) = -f (X t)
    rw [hX,hp.deriv]
    field_simp
  cases right
  · exact arc_integrable_of_continuous_clock_product p.before (show Y p.first = p.lower from rfl)
      (show Y p.last = p.upper from rfl) hγ.snd.continuousOn (fun t _ => hY t)
      (Or.inl fun t ht => (neg_pos.2 (gsign t ht)).le) hbc heq
  · exact (arc_integrable_of_continuous_clock_product p.before (show Y p.first = p.upper from rfl)
      (show Y p.last = p.lower from rfl) hγ.snd.continuousOn (fun t _ => hY t)
      (Or.inr fun t ht => (neg_neg_of_pos (gsign t ht)).le) hbc heq).symm

theorem Setup.graph_axis_integral {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {γ : ℝ → Plane} (sol : Solves (field F g) γ)
    (hs : ∀ t, γ t ∈ InStrip I) {right : Bool} {p : Passage γ right}
    (G : PassageGraph p) {f : ℝ → ℝ} (hfc : ContinuousOn f I)
    (hF : ∀ z ∈ I, HasDerivAt F (f z) z) :
    (∫ y in p.lower..p.upper, deriv (profile F V I right) (V (G.x y))) =
      (if right then 1 else -1) * (∫ t in p.first..p.last, f (γ t).1) := by
  let Y := fun t => (γ t).2
  let X := fun t => (γ t).1
  let b₀ := fun t => -f (X t)
  let J := fun y => deriv (profile F V I right) (V (G.x y))
  have hγ : Continuous γ := (show Differentiable ℝ γ from fun t => (sol t).differentiableAt).continuous
  have hY : ∀ t, HasDerivAt Y (-g (X t)) t := fun t => (sol t).snd
  have hbc : ContinuousOn b₀ (Icc p.first p.last) :=
    (hfc.comp hγ.fst.continuousOn (fun t _ => hs t)).neg
  have gsign (t : ℝ) (ht : t ∈ Ioo p.first p.last) :
      if right then 0 < g (X t) else g (X t) < 0 := by
    have hh := p.side t ht
    cases right
    · exact S.gLeft _ (hs t) hh
    · exact S.gRight _ (hs t) hh
  have hc (t : ℝ) (ht : t ∈ Ioo p.first p.last) : Y t ∈ Ioo p.lower p.upper := by
    cases right
    · have hm : StrictMonoOn Y (Icc p.first p.last) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hγ.snd.continuousOn
        intro x hx
        rw [interior_Icc] at hx
        rw [(hY x).deriv]
        exact neg_pos.2 (gsign x hx)
      exact ⟨hm ⟨le_rfl,p.before.le⟩ ⟨ht.1.le,ht.2.le⟩ ht.1,
        hm ⟨ht.1.le,ht.2.le⟩ ⟨p.before.le,le_rfl⟩ ht.2⟩
    · have hm : StrictAntiOn Y (Icc p.first p.last) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hγ.snd.continuousOn
        intro x hx
        rw [interior_Icc] at hx
        rw [(hY x).deriv]
        exact neg_neg_of_pos (gsign x hx)
      exact ⟨hm ⟨ht.1.le,ht.2.le⟩ ⟨p.before.le,le_rfl⟩ ht.2,
        hm ⟨le_rfl,p.before.le⟩ ⟨ht.1.le,ht.2.le⟩ ht.1⟩
  have heq (t : ℝ) (ht : t ∈ Ioo p.first p.last) : J (Y t)*(-g (X t)) = b₀ t := by
    obtain ⟨u,hu,he⟩ := G.witness (Y t) (Ioo_subset_Icc_self (hc t ht))
    have hh : Y u = Y t := by
      have hb := congrArg (fun p : Plane => p.2) he
      exact hb
    have hu' : u = t := by
      have hd : StrictMonoOn Y (Icc p.first p.last) ∨ StrictAntiOn Y (Icc p.first p.last) := by
        cases right
        · apply Or.inl
          apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hγ.snd.continuousOn
          intro x hx
          rw [interior_Icc] at hx
          rw [(hY x).deriv]
          exact neg_pos.2 (gsign x hx)
        · apply Or.inr
          apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hγ.snd.continuousOn
          intro x hx
          rw [interior_Icc] at hx
          rw [(hY x).deriv]
          exact neg_neg_of_pos (gsign x hx)
      exact hd.elim (fun h => h.injOn hu (Ioo_subset_Icc_self ht) hh)
        (fun h => h.injOn hu (Ioo_subset_Icc_self ht) hh)
    subst u
    have hX : G.x (Y t) = X t := (congrArg Prod.fst he).symm
    have hi : X t ∈ I := hs t
    have hfl := p.side _ ht
    have hBr : X t ∈ Branch I right := by
      refine ⟨hi,?_⟩
      cases right <;> exact hfl.le
    have hne : X t ≠ 1 := by cases right <;> first | exact hfl.ne | exact hfl.ne'
    have hn : g (X t) ≠ 0 := by cases right <;> first | exact (gsign t ht).ne | exact (gsign t ht).ne'
    have hp := S.profile_deriv hBr hne (hF _ hi)
    change deriv (profile F V I right) (V (G.x (Y t)))*(-g (X t)) = -f (X t)
    rw [hX,hp.deriv]
    field_simp
  cases right
  · have hh := integral_clock_product p.before hγ.snd.continuousOn
      (fun t _ => hY t) (Or.inl fun t ht => (neg_pos.2 (gsign t ht)).le) heq
    simpa [J,b₀,X,Y,Passage.lower,Passage.upper,intervalIntegral.integral_neg] using hh
  · have hh := integral_clock_product p.before hγ.snd.continuousOn
      (fun t _ => hY t) (Or.inr fun t ht => (neg_neg_of_pos (gsign t ht)).le) heq
    have he := congrArg Neg.neg hh
    simpa [J,b₀,X,Y,Passage.lower,Passage.upper,intervalIntegral.integral_neg,
      ← intervalIntegral.integral_symm] using he

end
end Perko.Standard
