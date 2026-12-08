import Perko.PositiveFitAtlas
import Perko.ArchIntercept

/-! Peak limits in Lemma 5.20, without requiring convexity of the
actual slope across the branch. -/

namespace Perko.ArcComparison

open OAI.QuinticLienard.QuadraticCoordinates
open Filter Set
open scoped Topology

theorem FixedTop.fit_bounds {r K lam lo hi : ℝ} (d : FixedTop r)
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

namespace PositiveFitAtlas

variable {cap : ℝ} (A : PositiveFitAtlas cap)

theorem curvature_bounds {h t lo hi : ℝ} (hh : 0 < h) (hht : h<t) (ht : t<cap)
    (hq : ∀ u ∈ Icc h t, lo≤A.q u ∧ A.q u≤hi) :
    lo ≤ A.curv h t ∧ A.curv h t ≤ hi := by
  obtain ⟨d,h0,hR,hQ,hS,hM,hV⟩ := A.fixedTop h t hh hht ht
  have hp := A.regular h t hh hht ht
  have ⟨hrp,hMd,hVd⟩ := A.chart.domain _ hp
  have hm : H (A.fit h t) = A.chart.M (A.pt h t) := (OAI.QuinticLienard.QuadraticFit.fit_spec hrp hMd hVd).1
  have hv : Hr (A.fit h t) = A.chart.v (A.pt h t) := (OAI.QuinticLienard.QuadraticFit.fit_spec hrp hMd hVd).2
  exact d.fit_bounds (K := A.curv h t) (lam := A.lam h t)
    (hm.trans hM.symm) (hv.trans hV.symm) (by rw [h0,hR,hQ]; exact hq)

theorem curvature_peak_limit {t : ℝ} (ht : 0<t) (htc : t<cap) :
    Tendsto (fun h => A.curv h t) (𝓝[<] t) (𝓝 (A.q t)) := by
  have hq := (A.qDer t ⟨ht,htc⟩).continuousAt
  have hBound (lo hi : ℝ) (hl : lo < A.q t) (hu : A.q t < hi) :
      ∀ᶠ h in 𝓝[<] t, lo ≤ A.curv h t ∧ A.curv h t ≤ hi := by
    have hN : {x | 0<x ∧ A.q x ∈ Icc lo hi} ∈ 𝓝 t := by
      filter_upwards [lt_mem_nhds ht,hq (Icc_mem_nhds hl hu)] with x hx hq'
      exact ⟨hx,hq'⟩
    obtain ⟨a,b,ht',hSub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
    filter_upwards [Ioo_mem_nhdsLT ht'.1] with h hh
    exact A.curvature_bounds ((hSub ⟨hh.1,hh.2.trans ht'.2⟩).1) hh.2 htc
      (fun x hx => (hSub ⟨hh.1.trans_le hx.1,hx.2.trans_lt ht'.2⟩).2)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have he := hBound ((a+A.q t)/2) (A.q t+1) (by linarith) (by linarith)
    exact he.mono (fun _ hx => (show a<(a+A.q t)/2 by linarith).trans_le hx.1)
  · intro b hb
    have he := hBound (A.q t-1) ((b+A.q t)/2) (by linarith) (by linarith)
    exact he.mono (fun _ hx => hx.2.trans_lt (show (b+A.q t)/2<b by linarith))

theorem fitted_slope_peak_limit_of_crossing {t : ℝ} (ht : 0<t) (htc : t<cap)
    (hCross : ∀ h ∈ Ioo 0 t, ∃ x ∈ Ioo h t,
      A.chart.slope x = A.lam h t + A.curv h t*(x-h)) :
    Tendsto (fun h => A.lam h t) (𝓝[<] t) (𝓝 (A.chart.slope t)) := by
  classical
  let u (h : ℝ) := if hh : h ∈ Ioo 0 t then Classical.choose (hCross h hh) else t
  have hChoice (h : ℝ) (hh : h∈Ioo 0 t) :
      u h ∈ Ioo h t ∧ A.chart.slope (u h)=A.lam h t + A.curv h t*(u h-h) := by
    simpa only [u,dite_eq_left hh] using Classical.choose_spec (hCross h hh)
  have hid : Tendsto (fun h : ℝ => h) (𝓝[<] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto u (𝓝[<] t) (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hid tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT ht] with h hh
      exact (hChoice h hh).1.1.le
    · filter_upwards [Ioo_mem_nhdsLT ht] with h hh
      exact (hChoice h hh).1.2.le
  have hSl : Tendsto (fun h => A.chart.slope (u h)) (𝓝[<] t) (𝓝 (A.chart.slope t)) :=
    (A.slopeDer t ⟨ht,htc⟩).continuousAt.tendsto.comp hu
  have hDiff : Tendsto (fun h => A.curv h t*(u h-h)) (𝓝[<] t) (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (A.curvature_peak_limit ht htc).mul (hu.sub hid)
  have hL := hSl.sub hDiff
  simp only [sub_zero] at hL
  apply hL.congr'
  filter_upwards [Ioo_mem_nhdsLT ht] with h hh
  linarith only [(hChoice h hh).2]


theorem intercept_peak_limit_of_crossing {t d : ℝ} (ht : 0<t) (htc : t<cap)
    (hCross : ∀ h ∈ Ioo 0 t, ∃ u ∈ Ioo h t,
      A.chart.slope u = A.lam h t + A.curv h t*(u-h)) :
    Tendsto (fun h => A.lam h t-h*A.curv h t-d) (𝓝[<] t)
      (𝓝 (A.chart.slope t-t*A.q t-d)) := by
  have h1 : Tendsto (fun h : ℝ => h) (𝓝[<] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact ((A.fitted_slope_peak_limit_of_crossing ht htc hCross).sub
    (h1.mul (A.curvature_peak_limit ht htc))).sub_const d

/-- Lemma 5.20 at positive base levels; the top endpoint is handled by
its one-sided limit, without inventing an arc of zero width. -/
theorem fitted_intercept_nonpos {t d h0 : ℝ} (h0p : 0<h0) (h0t : h0<t) (htc : t<cap)
    (hMon : MonotoneOn (fun h => (A.chart.slope h-d)/h) (Ioo 0 cap))
    (hCross : ∀ h ∈ Ioo 0 t, ∃ u ∈ Ioo h t,
      A.chart.slope u = A.lam h t + A.curv h t*(u-h)) :
    A.lam h0 t-h0*A.curv h0 t-d ≤ 0 := by
  have ht := h0p.trans h0t
  let B (h : ℝ) := A.lam h t-h*A.curv h t-d
  let Bt := A.chart.slope t-t*A.q t-d
  let f (h : ℝ) := (A.chart.slope h-d)/h
  have hfD : HasDerivAt f ((A.q t*t-(A.chart.slope t-d))/t^2) t := by
    have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    convert ((A.slopeDer t ⟨ht,htc⟩).sub_const d).div hid ht.ne' using 1
    simp only [id_eq,mul_one]
  have hfP : 0 ≤ (A.q t*t-(A.chart.slope t-d))/t^2 := by
    apply ge_of_tendsto (hfD.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t))
    filter_upwards [Ioo_mem_nhdsGT htc] with u hu
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hMon ⟨ht,htc⟩ ⟨ht.trans hu.1,hu.2⟩ hu.1.le)) (sub_nonneg.mpr hu.1.le)
  have hBtp : Bt ≤ 0 := by
    dsimp [Bt]
    have hNum := (le_div_iff₀ (sq_pos_of_pos ht)).mp hfP
    linarith only [hNum]
  have htend := A.intercept_peak_limit_of_crossing (d := d) ht htc hCross
  have hRevLim : Tendsto (fun s : ℝ => t-s) (𝓝[>] (0:ℝ)) (𝓝[<] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h1 : ContinuousAt (fun s : ℝ => t-s) 0 := by fun_prop
      simpa only [sub_zero] using h1.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_lt_self t (show 0 < s from hs)
  let g (s : ℝ) := if 0<s then B (t-s) else Bt
  have hBder (h : ℝ) (hh : h ∈ Ioo 0 t) :
      HasDerivAt B ((OAI.QuinticLienard.QuadraticCoordinates.S (A.fit h t)+
        h*OAI.QuinticLienard.QuadraticCoordinates.R (A.fit h t))/
        OAI.QuinticLienard.QuadraticCoordinates.G (A.fit h t)*A.error h t) h := by
    exact A.chart.along_top_intercept_derivative
      (A.regular h t hh.1 hh.2 htc) (A.widthBaseDer h t hh.1 hh.2 htc)
  have hgDer (s : ℝ) (hs : s ∈ Ioc 0 (t-h0)) : ∃ v, HasDerivAt g v s ∧ (0 < g s → v ≤ 0) := by
    have h : t-s ∈ Ioo 0 t := ⟨by linarith [hs.2], sub_lt_self _ hs.1⟩
    have hd : HasDerivAt (fun u : ℝ => t-u) (-1) s := by
      simpa only [id_eq] using (hasDerivAt_id s).const_sub t
    have hD := FixedTop.locally_extend_deriv (c := Bt) hs.1 ((hBder (t-s) h).comp s hd)
    refine ⟨_,hD,?_⟩
    intro hgP
    have hBP : 0 < B (t-s) := by simpa only [g,ite_eq_left hs.1] using hgP
    obtain ⟨u,hu,hEq⟩ := hCross (t-s) h
    have he : 0 < A.error (t-s) t := by
      by_contra! hE
      have hh := hMon ⟨h.1,h.2.trans htc⟩ ⟨h.1.trans hu.1,hu.2.trans htc⟩ hu.1.le
      have he' := HalfOrbits.positive_intercept_slope_gap h.1 hu.1 hh hBP (sub_nonpos.mp hE)
      exact he'.ne hEq.symm
    have hR := (A.chart.domain _ (A.regular _ _ h.1 h.2 htc)).1
    have hC : 0 < (OAI.QuinticLienard.QuadraticCoordinates.S (A.fit (t-s) t)+
        (t-s)*OAI.QuinticLienard.QuadraticCoordinates.R (A.fit (t-s) t))/
        OAI.QuinticLienard.QuadraticCoordinates.G (A.fit (t-s) t) :=
      div_pos (add_pos (S_pos hR) (mul_pos h.1 (R_pos hR))) (G_pos hR)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hC he).le (by norm_num)
  have hgc : ContinuousOn g (Icc 0 (t-h0)) :=
    contOn_extend_top (fun s hs => by
      have h : t-s ∈ Ioo 0 t := ⟨by linarith [hs.2],sub_lt_self _ hs.1⟩
      exact (hBder _ h).continuousAt.comp (f := fun u : ℝ => t-u) (g := B) (by fun_prop))
      (htend.comp hRevLim)
  have hga : g 0 ≤ 0 := by simpa [g] using hBtp
  have hg := nonpos_of_deriv_nonpos_on_pos (sub_nonneg.mpr h0t.le) hgc hga
    (fun s hs hp => by
      obtain ⟨v,hv,hn⟩ := hgDer s ⟨hs.1,hs.2.le⟩
      rw [hv.deriv]
      exact hn hp)
    (fun s hs => by
      obtain ⟨v,hv,_⟩ := hgDer s ⟨hs.1,hs.2.le⟩
      exact hv.differentiableAt.differentiableWithinAt)
  have hEq : t-(t-h0)=h0 := by ring
  simpa only [g,ite_eq_left (sub_pos.mpr h0t),hEq,B] using hg


/-- Instantiate the slope-crossing premise with the actual scalar arch
at a positive base, rather than treating it as an extra assumption. -/
theorem slope_crossing_from_arch {h t a b : ℝ} {u : ℝ → ℝ}
    (hh : 0 < h) (hht : h<t) (ht : t<cap)
    (hArch : OAI.QuinticLienard.ScalarArcs.IsArch A.profile u h t a b)
    (hR : A.r h t=(b-a)/2)
    (hM : A.chart.M (A.pt h t)=(a+b)/2-A.profile h) :
    ∃ x ∈ Ioo h t, A.chart.slope x = A.lam h t + A.curv h t*(x-h) := by
  have ⟨hr,hMd,hVd⟩ := A.chart.domain _ (A.regular h t hh hht ht)
  have hm := (OAI.QuinticLienard.QuadraticFit.fit_spec hr hMd hVd).1.trans hM
  refine slope_cross_of_fitted_arch hArch hht hR hm ?_ ?_ ?_
  · intro x hx
    exact (A.profileDer x ⟨hh.trans_le hx.1,hx.2.trans_lt ht⟩).continuousAt.continuousWithinAt
  · intro x hx
    exact A.profileDer x ⟨hh.trans hx.1,hx.2.trans ht⟩
  · intro x hx
    exact (A.slopeDer x ⟨hh.trans hx.1,hx.2.trans ht⟩).continuousAt.continuousWithinAt

end PositiveFitAtlas
end Perko.ArcComparison
