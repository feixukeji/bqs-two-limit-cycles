import Perko.AxisFixedTopCharts
import Perko.AffineArch
import Perko.InterceptComparison
import Perko.ArchIntercept
import Perko.FitTransport
import Perko.SmallBEndpoints

namespace Perko.Standard
open Set Filter MeasureTheory Perko.ArcComparison
open OAI.QuinticLienard OAI.QuinticLienard.QuadraticCoordinates
open OAI.QuinticLienard.QuadraticFit OAI.QuinticLienard.PartialCalculus
open scoped Topology ContDiff
noncomputable section

namespace FixedTopEndpoints
variable {φ u : ℝ → ℝ} {t a b : ℝ} (U : IsAxisArch φ u t a b) (e : FixedTopEndpoints φ t)

def axisSlope (h : ℝ) := fitD ((e.radius h,e.midpoint h),FixedTopEndpoints.untanh (e.moment u h))
def axisCurvature (h : ℝ) := fitK ((e.radius h,e.midpoint h),FixedTopEndpoints.untanh (e.moment u h))

theorem midpoint_base_deriv {h p : ℝ} (hh : h ∈ Ioo 0 t) (hp : HasDerivAt φ p h) :
    HasDerivAt e.midpoint (e.midpoint h/(e.radius h^2-e.midpoint h^2)-p) h := by
  have hhD := (((e.Bder _ hh).add (e.Ader _ hh)).div_const 2).sub hp
  convert hhD using 1
  · rfl
  · have hA := sub_pos.2 (e.lower _ hh)
    have hB := sub_pos.2 (e.upper _ hh)
    have hd : e.radius h^2-e.midpoint h^2 = (φ h-e.A h)*(e.B h-φ h) := by
      unfold radius midpoint; ring
    rw [hd]
    unfold midpoint
    field_simp [hA.ne', hB.ne', (sub_neg.2 (e.upper _ hh)).ne]
    ring

theorem fixed_fit_transport (U : IsAxisArch φ u t a b)
    (hu : ∀ x ∈ Ioo 0 t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc 0 t ⊆ Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω) {h : ℝ} (hh : h ∈ Ioo 0 t) :
    let l := e.axisSlope (u:=u)
    let K := e.axisCurvature (u:=u)
    let q := ((l h,K h),e.radius h)
    let err := l h-deriv φ h
    HasDerivAt l (K h+S q/G q*err) h ∧
    HasDerivAt K (-(R q/G q)*err) h := by
  intro l K q err
  let r := e.radius
  let M := e.midpoint
  let v := fun x => FixedTopEndpoints.untanh (e.moment u x)
  let p := deriv φ h
  have hr := e.radius_pos hh
  have hgap : 0 < r h^2-M h^2 := by
    have hAbs : |M h| < r h := by simpa only [ratio,abs_div,abs_of_pos hr,div_lt_one hr] using e.ratio_bound hh
    nlinarith [mul_pos (show 0 < r h-M h by linarith [(abs_lt.1 hAbs).2])
      (show 0 < r h+M h by linarith [(abs_lt.1 hAbs).1])]
  have hAbs : |M h| < r h := by
    simpa only [ratio,abs_div,abs_of_pos hr,div_lt_one hr] using e.ratio_bound hh
  have hvlt : |v h| < 1 := FixedTopEndpoints.untanh_abs _
  have hs := fit_spec hr hAbs hvlt
  change H q = M h ∧ Hr q = v h at hs
  have hRd : HasDerivAt r (-(r h/(r h^2-M h^2))) h := by
    convert e.radiusDer hh using 1
    unfold r M ratio
    field_simp [(e.radius_pos hh).ne',(e.denominator_pos hh).ne',hgap.ne']
  have hF := (contDiffOn_succ_iff_deriv_of_isOpen hΩ).mp
    (show ContDiffOn ℝ (1+1) φ Ω from hφ)
  have hp : HasDerivAt φ p h :=
    (hF.1.differentiableAt (hΩ.mem_nhds (hΩmem ⟨hh.1,hh.2.le⟩))).hasDerivAt
  have hM := e.midpoint_base_deriv hh hp
  have hv : HasDerivAt v (-2*M h*r h*(1-v h^2)/(r h^2-M h^2)^2) h := by
    have hh' := (FixedTopEndpoints.untanh_deriv (e.moment u h)).comp h
      (e.moment_deriv U.toFixedTopArc hu hΩ hΩmem hφ hh)
    convert hh' using 1
    · rfl
    · unfold v angularFlux ratio r M
      field_simp [(e.radius_pos hh).ne',(e.denominator_pos hh).ne',hgap.ne']
  have hFD : DifferentiableAt ℝ (fun h => ((r h,M h),v h)) h :=
    ((hRd.differentiableAt.prodMk hM.differentiableAt).prodMk hv.differentiableAt)
  have hl : DifferentiableAt ℝ l h :=
    ((fitD_analytic hr hAbs hvlt).differentiableAt (by simp)).comp h hFD
  have hK : DifferentiableAt ℝ K h :=
    ((fitK_analytic hr hAbs hvlt).differentiableAt (by simp)).comp h hFD
  have data (x : ℝ) (hx : x ∈ Ioo 0 t) :
      H ((l x,K x),r x) = M x ∧ Hr ((l x,K x),r x) = v x := by
    have hr' := e.radius_pos hx
    have hm : |M x| < r x := by simpa only [ratio,abs_div,abs_of_pos hr',div_lt_one hr'] using e.ratio_bound hx
    exact fit_spec hr' hm (FixedTopEndpoints.untanh_abs _)
  have hD := ((hl.hasDerivAt.prodMk hK.hasDerivAt).prodMk hRd)
  have hf := (H_analytic (d := l h) (k := K h) hr).differentiableAt (by simp)
  have hfv := (Hr_analytic (d := l h) (k := K h) hr).differentiableAt (by simp)
  have hm := hf.hasFDerivAt.comp_hasDerivAt h hD
  have hh' := hfv.hasFDerivAt.comp_hasDerivAt h hD
  rw [fderiv_model] at hm hh'
  have heM : (fun x => H ((l x,K x),r x)) =ᶠ[nhds h] M := by
    filter_upwards [isOpen_Ioo.eventually_mem hh] with x hx
    exact (data x hx).1
  have hev : (fun x => Hr ((l x,K x),r x)) =ᶠ[nhds h] v := by
    filter_upwards [isOpen_Ioo.eventually_mem hh] with x hx
    exact (data x hx).2
  have hmD := (hm.congr_of_eventuallyEq heM.symm).unique hM
  have hvD := (hh'.congr_of_eventuallyEq hev.symm).unique hv
  have hrD : direction ((1,0),0) Hr q = R q := direction_comm (H_analytic (d := l h) (k := K h) hr) _ _
  have hrK : direction ((0,1),0) Hr q = S q := direction_comm (H_analytic (d := l h) (k := K h) hr) _ _
  simp only [neg_mul,sub_eq_add_neg] at hmD hvD ⊢
  change deriv l h*P q+deriv K h*Q q+ -((r h/(r h^2-M h^2))*Hr q) =
    M h/(r h^2-M h^2)+ -p at hmD
  change deriv l h*direction ((1,0),0) Hr q+deriv K h*direction ((0,1),0) Hr q+
    -((r h/(r h^2-M h^2))*Hrr q) = -(2*M h*r h*(1-v h^2))/(r h^2-M h^2)^2 at hvD
  rw [hrD,hrK] at hvD
  have hT := transport_H (d := l h) (k := K h) hr
  have hTv := transport_Hr (d := l h) (k := K h) hr
  change K h*P q-alpha q*Hr q = H q/gap q-l h at hT
  change K h*R q-alpha q*Hrr q = -2*H q*r h*(1-Hr q^2)/(gap q)^2 at hTv
  have ha : alpha q = r h/(r h^2-M h^2) := by unfold alpha gap; rw [hs.1]
  have hg : gap q = r h^2-M h^2 := by unfold gap; rw [hs.1]
  rw [ha,hg,hs.1,hs.2] at hT hTv
  rw [hs.2] at hmD
  have h1 : P q*(deriv l h-K h)+Q q*deriv K h = err := by dsimp [err,p]; linear_combination hmD-hT
  have h2 : R q*(deriv l h-K h)+S q*deriv K h = 0 := by linear_combination hvD-hTv
  have hLa : deriv l h-K h = S q*err/G q := by
    apply (eq_div_iff (G_pos hr).ne').2
    unfold G
    linear_combination (S q)*h1-(Q q)*h2
  have hKa : deriv K h = -R q*err/G q := by
    apply (eq_div_iff (G_pos hr).ne').2
    unfold G
    linear_combination P q*h2-R q*h1
  constructor
  · convert hl.hasDerivAt using 1
    rw [sub_eq_iff_eq_add] at hLa
    rw [hLa]
    ring
  · convert hK.hasDerivAt using 1
    rw [hKa]
    ring


theorem subarch_scalar (U : IsAxisArch φ u t a b)
    (hu : ∀ x ∈ Ioo 0 t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    {h : ℝ} (hh : h ∈ Ioo 0 t) :
    ∃ w, ScalarArcs.IsArch φ w h t (e.A h) (e.B h) := by
  obtain ⟨ha,ha',hb',hb,hua,hub⟩ := hu h hh
  let w := fun y => u (max a (min b y))
  have hwEq (y : ℝ) (hy : y ∈ Icc a b) : w y = u y := by
    dsimp [w]
    rw [min_eq_right hy.2,max_eq_right hy.1]
  have hc : Continuous w := U.continuous.comp_continuous (by fun_prop) (fun x =>
    ⟨le_max_left ..,max_le (ha.trans (ha'.trans (hb'.trans hb))).le (min_le_left ..)⟩)
  have subAB : Icc (e.A h) (e.B h) ⊆ Icc a b :=
    fun _ hz => ⟨ha.le.trans hz.1,hz.2.trans hb.le⟩
  refine ⟨w,⟨hc,ha',hb',?_,?_,?_,e.lower h hh,e.upper h hh,?_,?_,?_,?_⟩⟩
  · rw [hwEq _ ⟨U.peak_mem.1.le,U.peak_mem.2.le⟩]; exact U.peak
  · rw [hwEq _ ⟨ha.le,(ha'.trans (hb'.trans hb)).le⟩]; exact hua
  · rw [hwEq _ ⟨(ha.trans (ha'.trans hb')).le,hb.le⟩]; exact hub
  · intro y hy
    have hz : y ∈ Ioo a b := ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩
    rw [hwEq _ (Ioo_subset_Icc_self hz)]
    exact (U.equation y hz).congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hz).mono
      (fun x hx => hwEq _ (Ioo_subset_Icc_self hx)))
  · intro y hy
    have hz := subAB hy
    have hi : h ≤ u y := by
      rcases le_total y (φ t) with hp|hp
      · exact hua ▸ U.inc.monotoneOn ⟨ha.le,ha'.le⟩ ⟨hz.1,hp⟩ hy.1
      · exact hub ▸ U.dec.antitoneOn ⟨hp,hz.2⟩ ⟨hb'.le,hb.le⟩ hy.2
    rw [hwEq _ hz]
    exact ⟨hi,(U.range_mem y hz).2⟩
  · intro x hx y hy hxy
    have haI (z : ℝ) (hz : z ∈ Icc (e.A h) (φ t)) : z ∈ Icc a (φ t) :=
      ⟨ha.le.trans hz.1,hz.2⟩
    have hx' := haI x hx
    have hy' := haI y hy
    rw [hwEq _ ⟨hx'.1,hx'.2.trans U.peak_mem.2.le⟩,hwEq _ ⟨hy'.1,hy'.2.trans U.peak_mem.2.le⟩]
    exact U.inc hx' hy' hxy
  · intro x hx y hy hxy
    have haI (z : ℝ) (hz : z ∈ Icc (φ t) (e.B h)) : z ∈ Icc (φ t) b :=
      ⟨hz.1,hz.2.trans hb.le⟩
    have hx' := haI x hx
    have hy' := haI y hy
    rw [hwEq _ ⟨U.peak_mem.1.le.trans hx'.1,hx'.2⟩,hwEq _ ⟨U.peak_mem.1.le.trans hy'.1,hy'.2⟩]
    exact U.dec hx' hy' hxy

theorem fitted_slope_cross (U : IsAxisArch φ u t a b)
    (hu : ∀ x ∈ Ioo 0 t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc 0 t ⊆ Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω) {h : ℝ} (hh : h ∈ Ioo 0 t) :
    ∃ x ∈ Ioo h t, deriv φ x = e.axisSlope (u:=u) h + e.axisCurvature (u:=u) h*(x-h) := by
  obtain ⟨w,hw⟩ := e.subarch_scalar U hu hh
  have hM : |e.midpoint h| < e.radius h := by
    simpa only [ratio,abs_div,abs_of_pos (e.radius_pos hh),div_lt_one (e.radius_pos hh)] using e.ratio_bound hh
  have hFit := fit_spec (e.radius_pos hh) hM (FixedTopEndpoints.untanh_abs (e.moment u h))
  have hsub : Icc h t ⊆ Ω := fun x hx => hΩmem ⟨hh.1.trans_le hx.1,hx.2⟩
  have hd := (contDiffOn_succ_iff_deriv_of_isOpen hΩ).mp (show ContDiffOn ℝ (1+1) φ Ω from hφ)
  have hMval : H ((e.axisSlope (u:=u) h,e.axisCurvature (u:=u) h),e.radius h) =
      (e.A h+e.B h)/2-φ h := by
    simpa [axisSlope,axisCurvature,midpoint,add_comm] using hFit.1
  exact Perko.ArcComparison.slope_cross_of_fitted_arch hw hh.2 rfl hMval
    (hφ.continuousOn.mono hsub)
    (fun x hx => (hd.1.differentiableAt (hΩ.mem_nhds (hsub (Ioo_subset_Icc_self hx)))).hasDerivAt)
    (hd.2.2.continuousOn.mono (Ioo_subset_Icc_self.trans hsub))


private theorem fit_bounds {r K lam lo hi : ℝ} (d : FixedTop r)
    (hM : H ((lam,K),r)=r*d.ratio r) (hv : Hr ((lam,K),r)=d.v r)
    (hq : ∀ u ∈ Icc (d.height r) (d.height 0), lo ≤ d.q u ∧ d.q u ≤ hi) :
    lo ≤ K ∧ K ≤ hi := by
  let c := d.comparison hM hv (d.labels_tendsto_top d.actual_ratio_over_width_top)
  have hfac (s : ℝ) (hs : s ∈ Ioo 0 r) : 0 < s*(1-d.ratio s^2) := by
    have h := abs_lt.mp (d.ratioLt s ⟨hs.1,hs.2.le⟩)
    have hPos : 0 < 1+d.ratio s := by linarith [h.1]
    have hh := mul_pos (sub_pos.mpr h.2) hPos
    exact mul_pos hs.1 (by nlinarith [hh])
  constructor
  · by_contra! hn
    have hstrict (s : ℝ) (hs : s ∈ Ioo 0 r) : c.forcing s < 0 := by
      have he := (hq _ (d.height_mapsTo (Ioo_subset_Icc_self hs))).1
      exact mul_neg_of_pos_of_neg (hfac s hs) (sub_neg.mpr (hn.trans_le he))
    let s := r/2
    have hs : s ∈ Ioo 0 r := ⟨half_pos d.rpos,half_lt_self d.rpos⟩
    exact (hstrict s hs).ne (force_zero_of_nonpos d.rpos c (fun s hs => (hstrict s hs).le) s hs)
  · by_contra! hn
    have hstrict (s : ℝ) (hs : s ∈ Ioo 0 r) : 0 < c.forcing s := by
      have he := (hq _ (d.height_mapsTo (Ioo_subset_Icc_self hs))).2
      exact mul_pos (hfac s hs) (sub_pos.mpr (he.trans_lt hn))
    let s := r/2
    have hs : s ∈ Ioo 0 r := ⟨half_pos d.rpos,half_lt_self d.rpos⟩
    exact (hstrict s hs).ne' (force_zero_of_nonneg d.rpos c (fun s hs => (hstrict s hs).le) s hs)

theorem fitted_peak_limits (U : IsAxisArch φ u t a b)
    (hu : ∀ x ∈ Ioo 0 t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc 0 t ⊆ Ω) (hφ : ContDiffOn ℝ 2 φ Ω) :
    Tendsto (e.axisSlope (u:=u)) (𝓝[<] t) (𝓝 (deriv φ t)) ∧
    Tendsto (e.axisCurvature (u:=u)) (𝓝[<] t) (𝓝 (deriv (deriv φ) t)) := by
  let p := deriv φ
  let q := deriv p
  let K := e.axisCurvature (u:=u)
  let l := e.axisSlope (u:=u)
  have hD := (contDiffOn_succ_iff_deriv_of_isOpen hΩ).mp (show ContDiffOn ℝ (1+1) φ Ω from hφ)
  have ht := U.top_pos
  have htΩ := hΩmem ⟨ht,le_rfl⟩
  have hQc : ContinuousAt q t := by
    have h := (contDiffOn_succ_iff_deriv_of_isOpen hΩ).mp
      (show ContDiffOn ℝ (0+1) p Ω from hD.2.2)
    exact (contDiffOn_zero.mp h.2.2).continuousAt (hΩ.mem_nhds htΩ)
  have Kbounds (h : ℝ) (hh : h ∈ Ioo 0 t) (lo hi : ℝ)
      (hB : ∀ x ∈ Icc h t, lo ≤ q x ∧ q x ≤ hi) : lo ≤ K h ∧ K h ≤ hi := by
    obtain ⟨D,h0,hR,hE,hS,hq⟩ := e.actual_chart U.toFixedTopArc hu hΩ hΩmem hφ hh
    have hM : |e.midpoint h| < e.radius h := by
      simpa only [ratio,abs_div,abs_of_pos (e.radius_pos hh),div_lt_one (e.radius_pos hh)] using e.ratio_bound hh
    have hmatch := fit_spec (e.radius_pos hh) hM (FixedTopEndpoints.untanh_abs (e.moment u h))
    have hEnd := hE _ ⟨e.radius_pos hh,le_rfl⟩
    have hr := e.radius_pos hh
    have hHM : H ((l h,K h),e.radius h)=e.radius h*D.ratio (e.radius h) := by
      rw [hEnd.2.2.1,hR]
      unfold ratio
      rw [mul_div_cancel₀ _ hr.ne']
      exact hmatch.1
    have hHV : Hr ((l h,K h),e.radius h)=D.v (e.radius h) := by
      rw [hEnd.2.2.2,hR]
      exact hmatch.2
    exact fit_bounds D hHM hHV (by rw [h0,hR,hq]; exact hB)
  have hK : Tendsto K (𝓝[<] t) (𝓝 (q t)) := by
    apply tendsto_order.2
    constructor
    · intro x hx
      let lo := (x+q t)/2
      have hN := hQc (Ioo_mem_nhds (show lo < q t by dsimp [lo]; linarith) (show q t < q t+1 by linarith))
      obtain ⟨a,b,hm,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
      filter_upwards [Ioo_mem_nhdsLT (max_lt hm.1 ht)] with h hh
      have hb := Kbounds h ⟨(le_max_right _ _).trans_lt hh.1,hh.2⟩ lo (q t+1) (fun z hz =>
        have hy := hsub (show z ∈ Ioo a b from ⟨((le_max_left _ _).trans_lt hh.1).trans_le hz.1,
          hz.2.trans_lt hm.2⟩)
        ⟨hy.1.le,hy.2.le⟩)
      exact (show x < lo by dsimp [lo]; linarith).trans_le hb.1
    · intro x hx
      let hi := (x+q t)/2
      have hN := hQc (Ioo_mem_nhds (show q t-1 < q t by linarith) (show q t < hi by dsimp [hi]; linarith))
      obtain ⟨a,b,hm,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
      filter_upwards [Ioo_mem_nhdsLT (max_lt hm.1 ht)] with h hh
      have hb := Kbounds h ⟨(le_max_right _ _).trans_lt hh.1,hh.2⟩ (q t-1) hi (fun z hz =>
        have hy := hsub (show z ∈ Ioo a b from ⟨((le_max_left _ _).trans_lt hh.1).trans_le hz.1,
          hz.2.trans_lt hm.2⟩)
        ⟨hy.1.le,hy.2.le⟩)
      exact hb.2.trans_lt (show hi < x by dsimp [hi]; linarith)
  classical
  have chooseCross (h : ℝ) (hh : h ∈ Ioo 0 t) := e.fitted_slope_cross U hu hΩ hΩmem hφ hh
  let z (h : ℝ) := if hh : h ∈ Ioo 0 t then Classical.choose (chooseCross h hh) else t
  have hZ (h : ℝ) (hh : h ∈ Ioo 0 t) : z h ∈ Ioo h t ∧ p (z h) = l h+K h*(z h-h) := by
    simpa only [z,dite_eq_left hh] using Classical.choose_spec (chooseCross h hh)
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[<] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hzT : Tendsto z (𝓝[<] t) (𝓝 t) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hid tendsto_const_nhds
    · filter_upwards [Ioo_mem_nhdsLT ht] with h hh
      exact (hZ h hh).1.1.le
    · filter_upwards [Ioo_mem_nhdsLT ht] with h hh
      exact (hZ h hh).1.2.le
  have hpc : ContinuousAt p t := hD.2.2.continuousOn.continuousAt (hΩ.mem_nhds htΩ)
  have hprod := hK.mul (hzT.sub hid)
  have hval := (hpc.tendsto.comp hzT).sub hprod
  refine ⟨?_,hK⟩
  have hV : Tendsto (fun h => p (z h)-K h*(z h-h)) (𝓝[<] t) (𝓝 (p t)) := by
    simpa only [Function.comp_apply,id_eq,sub_self,mul_zero,sub_zero] using hval
  apply hV.congr'
  filter_upwards [Ioo_mem_nhdsLT ht] with h hh
  linarith only [(hZ h hh).2]


theorem axis_data_limits (U : IsAxisArch φ u t a b)
    (hu : ∀ x ∈ Ioo 0 t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    (hφ0 : Tendsto φ (𝓝[>] (0:ℝ)) (𝓝 0))
    (hInt : IntervalIntegrable (fun y => deriv φ (u y)) volume a b) :
    let r := (b-a)/2
    let M := (b+a)/2
    let v := untanh (((∫ y in a..b, deriv φ (u y)) + Real.log (-a)-Real.log b)/2)
    Tendsto (fun h => ((e.radius h,e.midpoint h),untanh (e.moment u h)))
      (𝓝[>] (0:ℝ)) (𝓝 ((r,M),v)) := by
  intro r M v
  obtain ⟨hA,hB⟩ := e.ends_tendsto_axis U hu
  have hr : Tendsto e.radius (𝓝[>] (0:ℝ)) (𝓝 r) := (hB.sub hA).div_const 2
  have hm : Tendsto e.midpoint (𝓝[>] (0:ℝ)) (𝓝 M) := by
    have hh := ((hB.add hA).div_const 2).sub hφ0
    change Tendsto (fun h => (e.B h+e.A h)/2-φ h) _ _
    simpa only [sub_zero] using hh
  have hv := (untanh_deriv _).continuousAt.tendsto.comp
    (e.moment_axis U U.lowerTransverse U.upperTransverse
      (fun h hh => ⟨(hu h hh).1,(hu h hh).2.2.2.1⟩) hA hB hφ0 hInt)
  exact (hr.prodMk_nhds hm).prodMk_nhds hv

theorem fixed_top_axis_intercept
    (U : IsAxisArch φ u t a b)
    (hu : ∀ x ∈ Ioo 0 t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc 0 t ⊆ Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (hφ0 : Tendsto φ (𝓝[>] (0:ℝ)) (𝓝 0))
    (hInt : IntervalIntegrable (fun y => deriv φ (u y)) volume a b)
    (d : ℝ) {dist : ℝ → ℝ} {c M δ : ℝ}
    (hc : 0 < c) (hM : 0 < M) (hδ : 0 < δ)
    (hDist : ∀ h ∈ Ioo 0 δ, 0 < dist h)
    (hEnergy : ∀ h ∈ Ioo 0 δ, h ≤ M*(dist h)^2)
    (hDrop : ∀ h ∈ Ioo 0 δ, deriv φ h ≤ d-c*dist h)
    (hDist0 : Tendsto dist (𝓝[>] (0:ℝ)) (𝓝 0))
    (hB : ∀ h ∈ Ioo 0 t, e.axisSlope (u:=u) h-h*e.axisCurvature (u:=u) h-d ≤ 0) :
    let r := (b-a)/2
    let m := (b+a)/2
    let v := untanh (((∫ y in a..b, deriv φ (u y)) + Real.log (-a)-Real.log b)/2)
    fitD ((r,m),v) < d := by
  intro r m v
  have hr : 0 < r := by dsimp [r]; linarith [U.lowerTransverse,U.upperTransverse]
  have hm : |m| < r := abs_lt.2 ⟨by dsimp [m,r]; linarith [U.upperTransverse],
    by dsimp [m,r]; linarith [U.lowerTransverse]⟩
  have hv : |v| < 1 := untanh_abs _
  let l := e.axisSlope (u:=u)
  let K := e.axisCurvature (u:=u)
  let L := fitD ((r,m),v)
  let K₀ := fitK ((r,m),v)
  let p (h : ℝ) := ((l h,K h),e.radius h)
  let coef h := (S (p h)+h*R (p h))/G (p h)
  let der h := coef h*(l h-deriv φ h)
  have data := e.axis_data_limits U hu hφ0 hInt
  have hl : Tendsto l (𝓝[>] (0:ℝ)) (𝓝 L) :=
    (fitD_analytic hr hm hv).continuousAt.tendsto.comp data
  have hK : Tendsto K (𝓝[>] (0:ℝ)) (𝓝 K₀) :=
    (fitK_analytic hr hm hv).continuousAt.tendsto.comp data
  have hder (h : ℝ) (hh : h ∈ Ioo 0 t) : HasDerivAt (fun h => l h-h*K h-d) (der h) h := by
    have Hd := e.fixed_fit_transport U hu hΩ hΩmem hφ hh
    change (HasDerivAt l (K h+S (p h)/G (p h)*(l h-deriv φ h)) h ∧
      HasDerivAt K (-(R (p h)/G (p h))*(l h-deriv φ h)) h) at Hd
    have hcalc := (Hd.1.sub ((hasDerivAt_id h).mul Hd.2)).sub_const d
    convert hcalc using 1
    · rfl
    · simp only [id_eq,one_mul]
      unfold der coef
      field_simp [(G_pos (e.radius_pos hh)).ne']
      ring
  have hcoef : ∀ h ∈ Ioo 0 t, 0 < coef h := fun h hh =>
    div_pos (add_pos (S_pos (e.radius_pos hh)) (mul_pos hh.1 (R_pos (e.radius_pos hh))))
      (G_pos (e.radius_pos hh))
  have hBt : Tendsto (fun h => l h-h*K h-d) (𝓝[>] (0:ℝ)) (𝓝 (L-d)) := by
    have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] (0:ℝ)) (𝓝 0) := continuousWithinAt_id
    simpa only [id_eq,zero_mul,sub_zero] using (hl.sub (hid.mul hK)).sub_const d
  have hLd : L ≤ d := by
    apply sub_nonpos.1 (le_of_tendsto hBt _)
    filter_upwards [Ioo_mem_nhdsGT U.top_pos] with h hh
    exact hB h hh
  rcases hLd.lt_or_eq with hlt | heq
  · exact hlt
  -- Only a lower bound for λ′ is needed, and the actual transport gives
  -- it even when the actual slope diverges towards minus infinity.
  have hgerm : ∀ᶠ h in 𝓝[>] (0:ℝ), -(|K₀|+3) ≤ deriv l h := by
    have hk := hK (Ioi_mem_nhds (show -(|K₀|+2) < K₀ by linarith [neg_abs_le K₀]))
    have hc₀ : Tendsto (fun h => S (p h)/G (p h)) (𝓝[>] (0:ℝ)) (𝓝 (S ((L,K₀),r)/G ((L,K₀),r))) := by
      have hp : Tendsto p (𝓝[>] (0:ℝ)) (𝓝 ((L,K₀),r)) :=
        (hl.prodMk_nhds hK).prodMk_nhds ((show ContinuousAt (fun p : (ℝ×ℝ)×ℝ => p.1.1) ((r,m),v) by fun_prop).tendsto.comp data)
      have hc := (S_analytic (d:=L) (k:=K₀) hr).continuousAt.div
        (show ContinuousAt G ((L,K₀),r) by
          exact ((P_analytic hr).continuousAt.mul (S_analytic hr).continuousAt).sub
            ((Q_analytic hr).continuousAt.mul (R_analytic hr).continuousAt))
        (G_pos hr).ne'
      exact hc.tendsto.comp hp
    have hbd := hc₀ (Iio_mem_nhds (show S ((L,K₀),r)/G ((L,K₀),r)<S ((L,K₀),r)/G ((L,K₀),r)+1 by linarith))
    have hpos : 0 < S ((L,K₀),r)/G ((L,K₀),r)+1 := by
      linarith [div_pos (S_pos (d:=L) (k:=K₀) hr) (G_pos (d:=L) (k:=K₀) hr)]
    have hln := hl (Ioi_mem_nhds (show d-1/(S ((L,K₀),r)/G ((L,K₀),r)+1)<L by exact (sub_lt_self d (one_div_pos.2 hpos)).trans_le heq.symm.le))
    filter_upwards [Ioo_mem_nhdsGT (lt_min U.top_pos hδ),hk,hbd,hln] with h hh hkk hbd' hln'
    have hh₁ : h ∈ Ioo 0 t := ⟨hh.1,hh.2.trans_le (min_le_left ..)⟩
    have hh₂ : h ∈ Ioo 0 δ := ⟨hh.1,hh.2.trans_le (min_le_right ..)⟩
    rw [(e.fixed_fit_transport U hu hΩ hΩmem hφ hh₁).1.deriv]
    have hd' : deriv φ h < d := (hDrop h hh₂).trans_lt (by linarith [mul_pos hc (hDist h hh₂)])
    have hbb : 0 < S (p h)/G (p h) := div_pos (S_pos (e.radius_pos hh₁)) (G_pos (e.radius_pos hh₁))
    change -( |K₀|+2) < K h at hkk
    change S (p h)/G (p h) < S ((L,K₀),r)/G ((L,K₀),r)+1 at hbd'
    change d-1/(S ((L,K₀),r)/G ((L,K₀),r)+1) < l h at hln'
    have hm := mul_lt_mul_of_pos_left (show -(1/(S ((L,K₀),r)/G ((L,K₀),r)+1)) < l h-deriv φ h by linarith)
      hbb
    have hm' := mul_le_mul_of_nonpos_right hbd'.le (neg_nonpos.2 (one_div_pos.2 hpos).le)
    rw [mul_neg, mul_one_div, div_self hpos.ne'] at hm'
    linarith
  obtain ⟨δ',hδ',hp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hgerm
  let ε := min δ (min δ' t)
  have hε : 0 < ε := lt_min hδ (lt_min hδ' U.top_pos)
  have hpD : ∀ h ∈ Ioo 0 ε, -(|K₀|+3) ≤ deriv l h :=
    fun h hh => hp ⟨hh.1,hh.2.trans_le ((min_le_right ..).trans (min_le_left ..))⟩
  have hm : ∀ h ∈ Ioo 0 ε, d-(|K₀|+3)*h ≤ l h := by
    apply SmallBEndpoints.fit_from_lower_derivative hε (by positivity)
      (heq ▸ hl) _
    · exact hpD
    · intro h hh
      exact (e.fixed_fit_transport U hu hΩ hΩmem hφ
        ⟨hh.1,hh.2.trans_le ((min_le_right ..).trans (min_le_right ..))⟩).1.differentiableAt.differentiableWithinAt
  exact SmallBEndpoints.strict_axis_intercept_of_eventual_gap U.top_pos hl hK hB hder
    (fun h hh => ⟨rfl,hcoef h hh⟩)
    (SmallBEndpoints.eventual_slope_gap hc hM (by positivity) hε
      (fun h hh => hDist h ⟨hh.1,hh.2.trans_le (min_le_left ..)⟩)
      (fun h hh => hEnergy h ⟨hh.1,hh.2.trans_le (min_le_left ..)⟩)
      (fun h hh => hDrop h ⟨hh.1,hh.2.trans_le (min_le_left ..)⟩) hm hDist0)


theorem fitted_intercept_derivative (U : IsAxisArch φ u t a b)
    (hu : ∀ x ∈ Ioo 0 t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc 0 t ⊆ Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (d h : ℝ) (hh : h ∈ Ioo 0 t) :
    let l := e.axisSlope (u:=u)
    let K := e.axisCurvature (u:=u)
    let q := ((l h,K h),e.radius h)
    HasDerivAt (fun h => l h-h*K h-d) ((S q+h*R q)/G q*(l h-deriv φ h)) h := by
  intro l K q
  have H := e.fixed_fit_transport U hu hΩ hΩmem hφ hh
  have c := (H.1.sub ((hasDerivAt_id h).mul H.2)).sub_const d
  convert c using 1
  · rfl
  · simp only [id_eq,one_mul]
    change (S q+h*R q)/G q*(l h-deriv φ h) =
      K h+S q/G q*(l h-deriv φ h)-(K h+h*(-(R q/G q)*(l h-deriv φ h)))
    ring

theorem intercept_peak_limit (U : IsAxisArch φ u t a b)
    (hu : ∀ x ∈ Ioo 0 t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc 0 t ⊆ Ω) (hφ : ContDiffOn ℝ 2 φ Ω) (d : ℝ) :
    Tendsto (fun h => e.axisSlope (u:=u) h-h*e.axisCurvature (u:=u) h-d)
      (𝓝[<] t) (𝓝 (deriv φ t-t*deriv (deriv φ) t-d)) := by
  obtain ⟨hl,hK⟩ := e.fitted_peak_limits U hu hΩ hΩmem hφ
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[<] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact (hl.sub (hid.mul hK)).sub_const d

theorem fitted_intercept_nonpos_strictMono
    (U : IsAxisArch φ u t a b)
    (hu : ∀ x ∈ Ioo 0 t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc 0 t ⊆ Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (d : ℝ) (htop : deriv φ t-t*deriv (deriv φ) t-d < 0)
    (hT : StrictMonoOn (fun h => (deriv φ h-d)/h) (Ioo 0 t)) :
    ∀ h ∈ Ioo 0 t, e.axisSlope (u:=u) h-h*e.axisCurvature (u:=u) h-d ≤ 0 := by
  let l := e.axisSlope (u:=u)
  let K := e.axisCurvature (u:=u)
  let P (h : ℝ) := ((l h,K h),e.radius h)
  let f (h : ℝ) := l h-h*K h-d
  let der h := ((S (P h)+h*R (P h))/G (P h))*(l h-deriv φ h)
  have hD (h : ℝ) (hh : h ∈ Ioo 0 t) : HasDerivAt f (der h) h :=
    e.fitted_intercept_derivative U hu hΩ hΩmem hφ d h hh
  have ht := e.intercept_peak_limit U hu hΩ hΩmem hφ d
  have hcross (h : ℝ) (hh : h ∈ Ioo 0 t) (he : f h = 0) : 0 < der h := by
    obtain ⟨u',hu',heq⟩ := e.fitted_slope_cross U hu hΩ hΩmem hφ hh
    have h0 : 0 < u' := hh.1.trans hu'.1
    have hmon := hT hh ⟨h0,hu'.2⟩ hu'.1
    have hmono := (div_lt_div_iff₀ hh.1 h0).mp hmon
    have hlin : l h = h*K h+d := by dsimp [f] at he; linarith
    change deriv φ u' = l h + K h*(u'-h) at heq
    have hz : deriv φ u' = d+K h*u' := by
      rw [heq,hlin]
      ring
    rw [hz] at hmono
    have hpos : 0 < l h-deriv φ h := by
      apply pos_of_mul_pos_left _ h0.le
      rw [hlin]
      nlinarith only [hmono]
    exact mul_pos (div_pos (add_pos (S_pos (e.radius_pos hh)) (mul_pos hh.1 (R_pos (e.radius_pos hh))))
      (G_pos (e.radius_pos hh))) hpos
  intro h hh
  exact (Perko.ArcComparison.conditional_intercept_negative ht htop hD hcross h hh).le


set_option maxHeartbeats 1500000 in
theorem fitted_intercept_nonpos_threshold
    (U : IsAxisArch φ u t a b)
    (hu : ∀ x ∈ Ioo 0 t, a < e.A x ∧ e.A x < φ t ∧ φ t < e.B x ∧ e.B x < b ∧
      u (e.A x) = x ∧ u (e.B x) = x)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩmem : Ioc 0 t ⊆ Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (hφz : φ 0 = 0) (hφc : ContinuousOn φ (Icc 0 t))
    (hφ0 : Tendsto φ (𝓝[>] (0:ℝ)) (𝓝 0))
    (d : ℝ) (haxis : H ((d,0),(b-a)/2) < (a+b)/2)
    (hnear : ∀ᶠ h in 𝓝[>] (0:ℝ), deriv φ h < d)
    (hcond : ∀ x ∈ Ioc 0 t, d ≤ deriv φ x →
      0 < deriv (fun h => (deriv φ h-d)/h) x) :
    ∀ h ∈ Ioo 0 t, e.axisSlope (u:=u) h-h*e.axisCurvature (u:=u) h-d ≤ 0 := by
  let p := deriv φ
  let T := fun h => (p h-d)/h
  let l := e.axisSlope (u:=u)
  let K := e.axisCurvature (u:=u)
  let D (h : ℝ) := e.midpoint h-H ((d,0),e.radius h)
  let I (h : ℝ) := l h-h*K h-d
  let Qf (h : ℝ) := ((l h,K h),e.radius h)
  let Ider h := (S (Qf h)+h*R (Qf h))/G (Qf h)*(l h-p h)
  have ht := U.top_pos
  have hg := (contDiffOn_succ_iff_deriv_of_isOpen hΩ).mp (show ContDiffOn ℝ (1+1) φ Ω from hφ)
  have hp (h : ℝ) (hh : h ∈ Ioc 0 t) : HasDerivAt p (deriv p h) h :=
    ((hg.2.2.differentiableOn one_ne_zero h (hΩmem hh)).differentiableAt
      (hΩ.mem_nhds (hΩmem hh))).hasDerivAt
  have hp₀ (h : ℝ) (hh : h ∈ Ioc 0 t) : HasDerivAt φ (p h) h :=
    (hg.1.differentiableAt (hΩ.mem_nhds (hΩmem hh))).hasDerivAt
  have hTd (h : ℝ) (hh : h ∈ Ioc 0 t) :
      HasDerivAt T ((deriv p h*h-(p h-d))/h^2) h := by
    have hD := ((hp h hh).sub_const d).div (hasDerivAt_id h) hh.1.ne'
    simpa only [T,Pi.div_def,id_eq,mul_one] using hD
  have Tpos (h : ℝ) (hh : h ∈ Ioc 0 t) (hT : 0 ≤ T h) :
      0 < (deriv p h*h-(p h-d))/h^2 := by
    rw [← (hTd h hh).deriv]
    have he : 0 ≤ T h*h := mul_nonneg hT hh.1.le
    dsimp [T] at he
    rw [div_mul_cancel₀ _ hh.1.ne'] at he
    exact hcond h hh (sub_nonneg.1 he)
  have axis_ht : ∃ h ∈ Ioo 0 t, d < p h := by
    let r := (b-a)/2
    let m := (a+b)/2-H ((d,0),r)
    have hr : 0 < r := by dsimp [r]; linarith [U.lowerTransverse,U.upperTransverse]
    have hm : 0 < m := sub_pos.2 haxis
    obtain ⟨w,hw,hA,hB,hD⟩ := affine_arch_at_width d r hr
    let zw := fun y => w (y-m)
    have hpa : a-m = H ((d,0),r)-r := by dsimp [m,r]; ring
    have hpb : b-m = H ((d,0),r)+r := by dsimp [m,r]; ring
    have hends : u a = zw a ∧ u b = zw b := by simp [zw,U.lower,U.upper,hpa,hpb,hA,hB]
    have hW (y : ℝ) (hy : y ∈ Ioo a b) : HasDerivAt zw (d*zw y-y+m) y := by
      have h' := (hD (y-m) ⟨by rw [← hpa]; linarith [hy.1],by rw [← hpb]; linarith [hy.2]⟩).comp y
        ((hasDerivAt_id y).sub_const m)
      convert h' using 1
      · rfl
      · dsimp [zw]; ring
    have hi (y : ℝ) (hy : y ∈ Ioo a b) : u y ∈ Ioc 0 t := by
      have hh := U.range_mem y (Ioo_subset_Icc_self hy)
      refine ⟨?_,hh.2⟩
      rcases le_total y (φ t) with h|h
      · exact U.lower ▸ U.inc ⟨le_rfl,U.peak_mem.1.le⟩ ⟨hy.1.le,h⟩ hy.1
      · exact U.upper ▸ U.dec ⟨h,hy.2.le⟩ ⟨U.peak_mem.2.le,le_rfl⟩ hy.2
    exact Perko.ArcComparison.affine_midpoint_forces_slope (U.lowerTransverse.trans U.upperTransverse)
      ht hm U.continuous (show ContinuousOn zw (Icc a b) from (hw.comp (continuous_id.sub continuous_const)).continuousOn) hends hi hφz hφc
      (fun h hh => hp₀ h ⟨hh.1,hh.2.le⟩) U.equation hW
  obtain ⟨c,hc,hpc⟩ := axis_ht
  have hTc : 0 < T c := div_pos (sub_pos.2 hpc) hc.1
  obtain ⟨ε,hε,hEn⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hnear
  let c₀ := min ε c/2
  have hc₀ : c₀ ∈ Ioo 0 c := by dsimp [c₀]; constructor <;> linarith [lt_min hε hc.1,min_le_right ε c]
  have hT0 : T c₀ < 0 := div_neg_of_neg_of_pos
    (sub_neg.2 (hEn ⟨hc₀.1,by dsimp [c₀]; linarith [lt_min hε hc.1,min_le_left ε c]⟩)) hc₀.1
  have hC : ContinuousOn T (Icc c₀ c) := fun x hx => (hTd x ⟨hc₀.1.trans_le hx.1,hx.2.trans hc.2.le⟩).continuousAt.continuousWithinAt
  obtain ⟨c',hc',hcz⟩ := intermediate_value_Icc hc₀.2.le hC (show (0:ℝ) ∈ Icc (T c₀) (T c) from ⟨hT0.le,hTc.le⟩)
  have hc'm : c' ∈ Ioo 0 t := ⟨hc₀.1.trans_le hc'.1,hc'.2.trans_lt hc.2⟩
  have T_forward {x y : ℝ} (hx : x ∈ Ioo 0 t) (hy : y ∈ Ioc 0 t) (hxy : x < y)
      (hp : 0 ≤ T x) : 0 < T y := by
    have hcont : ContinuousOn T (Icc x y) := fun z hz =>
      (hTd z ⟨hx.1.trans_le hz.1,hz.2.trans hy.2⟩).continuousAt.continuousWithinAt
    apply OAI.QuinticLienard.RealAnalysis.positive_of_deriv_pos_at_zero hxy hcont
      (fun z hz => hTd z ⟨hx.1.trans_le hz.1,hz.2.trans hy.2⟩) hp
    intro z hz hzero
    exact Tpos z ⟨hx.1.trans_le hz.1,hz.2.trans hy.2⟩ hzero.ge
  have hpre (h : ℝ) (hh : h ∈ Ioo 0 c') : p h < d := by
    by_contra! hge
    exact (T_forward ⟨hh.1,hh.2.trans hc'm.2⟩ ⟨hc'm.1,hc'm.2.le⟩ hh.2
      (div_nonneg (sub_nonneg.2 hge) hh.1.le)).ne' hcz
  have hpost (h : ℝ) (hh : h ∈ Icc c' t) : 0 ≤ T h := by
    rcases hh.1.eq_or_lt with he | he
    · rw [← he,hcz]
    · exact (T_forward hc'm ⟨hc'm.1.trans_le hh.1,hh.2⟩ he hcz.ge).le
  have hMono : StrictMonoOn T (Icc c' t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun z hz => (hTd z ⟨hc'm.1.trans_le hz.1,hz.2⟩).continuousAt.continuousWithinAt)
    intro z hz
    have hz' : z ∈ Icc c' t := interior_subset hz
    rw [(hTd z ⟨hc'm.1.trans_le hz'.1,hz'.2⟩).deriv]
    exact Tpos z ⟨hc'm.1.trans_le hz'.1,hz'.2⟩ (hpost z hz')
  have hTop : p t-t*deriv p t-d < 0 := by
    have H := Tpos t ⟨ht,le_rfl⟩ (hpost _ ⟨hc'm.2.le,le_rfl⟩)
    have hp := (div_pos_iff_of_pos_right (sq_pos_of_pos ht)).1 H
    linarith
  have hDr (h : ℝ) (hh : h ∈ Ioo 0 t) :
      HasDerivAt D (e.midpoint h/(e.radius h^2-e.midpoint h^2)-p h+
        Hr ((d,0),e.radius h)/(e.radius h*(1-e.ratio h^2))) h := by
    have H := (e.midpoint_base_deriv hh (hp₀ h ⟨hh.1,hh.2.le⟩)).sub
      ((Hr_hasDerivAt (d := d) (k := 0) (e.radius_pos hh)).comp h (e.radiusDer hh))
    convert H using 1
    · rfl
    · ring
  have hD_at_zero (h : ℝ) (hh : h ∈ Ioo 0 c') (hz : D h = 0) :
      ∃ v > 0, HasDerivAt D v h := by
    have hh' : h ∈ Ioo 0 t := ⟨hh.1,hh.2.trans hc'm.2⟩
    have hh'v := hDr h hh'
    have htransport := transport_H (d := d) (k := 0) (e.radius_pos hh')
    have hzero : H ((d,0),e.radius h) = e.midpoint h := Eq.symm (sub_eq_zero.1 hz)
    have hα : alpha ((d,0),e.radius h) = e.radius h/(e.radius h^2-e.midpoint h^2) := by unfold alpha gap; rw [hzero]
    have hg : gap ((d,0),e.radius h) = e.radius h^2-e.midpoint h^2 := by unfold gap; rw [hzero]
    have hne : e.radius h^2-e.midpoint h^2 ≠ 0 := by
      have hh := e.denominator_pos hh'
      have hEq : (e.radius h)^2*(1-e.ratio h^2) = e.radius h^2-e.midpoint h^2 := by
        unfold ratio
        field_simp [(e.radius_pos hh').ne']
      rw [← hEq]
      exact mul_ne_zero (pow_ne_zero _ (e.radius_pos hh').ne') hh.ne'
    rw [hα,hg,hzero,zero_mul,zero_sub] at htransport
    have hEq : e.radius h*(1-e.ratio h^2) = (e.radius h^2-e.midpoint h^2)/e.radius h := by
      unfold ratio
      field_simp [(e.radius_pos hh').ne']
    refine ⟨d-p h,sub_pos.2 (hpre h hh),?_⟩
    convert hh'v using 1
    rw [hEq]
    field_simp [hne,(e.radius_pos hh').ne'] at htransport ⊢
    linear_combination htransport
  have hDlim : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 ((b+a)/2-H ((d,0),(b-a)/2))) := by
    obtain ⟨hA,hB⟩ := e.ends_tendsto_axis U hu
    have hr : 0 < (b-a)/2 := by linarith [U.lowerTransverse,U.upperTransverse]
    have hh := (H_analytic (d := d) (k := 0) hr).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds ((hB.sub hA).div_const 2))
    have hm := ((hB.add hA).div_const 2).sub hφ0
    simpa only [D,midpoint,radius,Function.comp_apply,sub_zero] using hm.sub hh
  have hgap (h : ℝ) (hh : h ∈ Ioo 0 c') : 0 < D h := by
    have he : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 h ∧ 0 < D x := by
      have hn := hDlim (Ioi_mem_nhds (show 0 < (b+a)/2-H ((d,0),(b-a)/2) by linarith))
      filter_upwards [Ioo_mem_nhdsGT hh.1,hn] with x hx hD
      exact ⟨hx,hD⟩
    obtain ⟨x,hx,hD⟩ := he.exists
    have hc : ContinuousOn D (Icc x h) := fun z hz =>
      (hDr z ⟨hx.1.trans_le hz.1,hz.2.trans_lt (hh.2.trans hc'm.2)⟩).continuousAt.continuousWithinAt
    obtain ⟨der,hder⟩ : ∃ der : ℝ → ℝ, ∀ z ∈ Icc x h, HasDerivAt D (der z) z :=
      ⟨deriv D,fun z hz => (hDr z ⟨hx.1.trans_le hz.1,hz.2.trans_lt (hh.2.trans hc'm.2)⟩).differentiableAt.hasDerivAt⟩
    apply OAI.QuinticLienard.RealAnalysis.positive_of_deriv_pos_at_zero hx.2 hc hder hD.le
    intro z hz ho
    obtain ⟨v,hv,hvv⟩ := hD_at_zero z ⟨hx.1.trans_le hz.1,hz.2.trans_lt hh.2⟩ ho
    exact ((hder z hz).unique hvv).symm ▸ hv
  have hI (h : ℝ) (hh : h ∈ Ioo 0 t) : HasDerivAt I (Ider h) h :=
    e.fitted_intercept_derivative U hu hΩ hΩmem hφ d h hh
  apply fun h hh => (conditional_intercept_negative (e.intercept_peak_limit U hu hΩ hΩmem hφ d)
    hTop hI ?_ h hh).le
  intro h hh hzero
  have hl : l h = h*K h+d := by change l h-h*K h-d=0 at hzero; linarith
  have hpos : 0 < l h-p h := by
    by_cases he : h < c'
    · have hH := hgap h ⟨hh.1,he⟩
      have hM : |e.midpoint h| < e.radius h := by
        simpa only [ratio,abs_div,abs_of_pos (e.radius_pos hh),div_lt_one (e.radius_pos hh)] using e.ratio_bound hh
      have hm := (fit_spec (e.radius_pos hh) hM (untanh_abs (e.moment u h))).1
      change H ((l h,K h),e.radius h)=e.midpoint h at hm
      have hKp : 0 < K h := by
        by_contra! hK
        have hL : l h ≤ d := by linarith [mul_nonpos_of_nonneg_of_nonpos hh.1.le hK]
        have hA := (midpoint_strictMono (K h) (e.radius_pos hh)).monotone hL
        have hmono : StrictMono (fun k => H ((d,k),e.radius h)) := by
          apply strictMono_of_deriv_pos
          intro k
          have hD : HasDerivAt (fun k => H ((d,k),e.radius h)) (Q ((d,k),e.radius h)) k := by
            have hc := (H_analytic (d := d) (k := k) (e.radius_pos hh)).differentiableAt (by simp)
            have hf := ((hasDerivAt_const k d).prodMk (hasDerivAt_id k)).prodMk (hasDerivAt_const k (e.radius h))
            have hd := hc.hasFDerivAt.comp_hasDerivAt k hf
            rw [fderiv_model] at hd
            convert hd using 1
            · rfl
            · simp [Q]
          rw [hD.deriv]
          exact QuadraticVariation.Q_pos (e.radius_pos hh)
        have hB := hmono.monotone hK
        dsimp [D] at hH
        rw [hm] at hA
        exact (hA.trans hB).not_gt (sub_pos.mp hH)
      linarith [hpre h ⟨hh.1,he⟩,mul_pos hh.1 hKp]
    · have hhe : c' ≤ h := le_of_not_gt he
      obtain ⟨z,hz,hEq⟩ := e.fitted_slope_cross U hu hΩ hΩmem hφ hh
      change p z = l h+K h*(z-h) at hEq
      have hT := hMono ⟨hhe,hh.2.le⟩ ⟨hhe.trans hz.1.le,hz.2.le⟩ hz.1
      have h0 := hh.1.trans hz.1
      have hle := (div_lt_div_iff₀ hh.1 h0).1 hT
      change (p h-d)*z < (p z-d)*h at hle
      rw [hEq,hl] at hle
      apply pos_of_mul_pos_left _ h0.le
      rw [hl]
      nlinarith only [hle]
  exact mul_pos (div_pos (add_pos (S_pos (e.radius_pos hh)) (mul_pos hh.1 (R_pos (e.radius_pos hh))))
    (G_pos (e.radius_pos hh))) hpos

end FixedTopEndpoints
end
end Perko.Standard
