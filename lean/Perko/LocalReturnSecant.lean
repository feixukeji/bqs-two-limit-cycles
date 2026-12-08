import Perko.LocalReturnUniform
import Perko.Divergence

namespace Perko.LocalReturn

open Set Filter MeasureTheory
open scoped Topology ContDiff

private theorem transverse_reference
    {g : ℝ → Plane} {T : ℝ} {p v : Plane}
    (hp : g T = p) (hd : HasDerivAt g v T) (hv : v.1 ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 T, |area (g t-p) v| ≤ ε*|(g t).1-p.1| := by
  let n (t : ℝ) := area (g t-p) v
  let x (t : ℝ) := (g t).1-p.1
  have hn : HasDerivAt n 0 T := by
    have hF : HasDerivAt (fun t => (g t).1-p.1) v.1 T :=
      (show HasDerivAt (fun t => (g t).1) v.1 T from hd.fst).sub_const p.1
    have hS : HasDerivAt (fun t => (g t).2-p.2) v.2 T :=
      (show HasDerivAt (fun t => (g t).2) v.2 T from hd.snd).sub_const p.2
    convert (hF.mul_const v.2).sub (hS.mul_const v.1) using 1
    · rfl
    · ring
  have hx : HasDerivAt x v.1 T := hd.fst.sub_const p.1
  have hnT : n T = 0 := by simp [n,hp,area]
  have hxT : x T = 0 := by simp [x,hp]
  have hall : ∀ᶠ t in 𝓝[≠] T,
      |slope n T t| < ε*(|v.1|/2) ∧ |slope x T t-v.1| < |v.1|/2 := by
    have h1 := Metric.tendsto_nhds.mp hn.tendsto_slope _ (mul_pos hε (half_pos (abs_pos.mpr hv)))
    have h2 := Metric.tendsto_nhds.mp hx.tendsto_slope _ (half_pos (abs_pos.mpr hv))
    filter_upwards [h1,h2] with t h1 h2
    simpa [Real.dist_eq] using And.intro h1 h2
  rw [← nhdsWithin_univ (a := T), ← compl_union_self ({T} : Set ℝ),
    nhdsWithin_union, eventually_sup]
  constructor
  · filter_upwards [hall] with t ht
    have hb : |v.1|/2 ≤ |slope x T t| := by
      have h := abs_add_le (slope x T t) (-(slope x T t-v.1))
      rw [abs_neg,show slope x T t + -(slope x T t-v.1)=v.1 by ring] at h
      linarith [ht.2]
    have hh : |slope n T t| ≤ ε*|slope x T t| :=
      ht.1.le.trans (mul_le_mul_of_nonneg_left hb hε.le)
    change |(t-T)⁻¹ • (n t-n T)| ≤ ε*|(t-T)⁻¹ • (x t-x T)| at hh
    rw [hnT,hxT,sub_zero,sub_zero,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul] at hh
    have htNe : t ≠ T := by
      -- Recover the puncture by restricting the eventual assertion.
      by_contra he
      subst t
      simp [slope_same] at hb
      exact (not_le_of_gt (half_pos (abs_pos.mpr hv))) hb
    apply (mul_le_mul_iff_right₀ (abs_pos.mpr (inv_ne_zero (sub_ne_zero.mpr htNe)))).mp
    simpa only [mul_left_comm] using hh
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t=T := ht
    subst t
    simp [hp,area]

/-- A true vertical-section return secant has the characteristic multiplier.
Only the vector field is differentiated in space. -/
theorem return_secant_limit
    {X : Field} {U : Set Plane} {F : ℝ × ℝ → Plane}
    {p : Plane} {L T C : ℝ} {τ R : ℝ → ℝ} {l : Filter ℝ}
    (hl : l ≤ 𝓝 0) (hne : ∀ᶠ h in l, h ≠ 0)
    (hL : 0 < L) (hT : T ∈ Icc 0 L) (hC : 0 ≤ C)
    (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hRef : ∀ t ∈ Icc 0 L, F (0,t) ∈ U)
    (hc : ∀ t ∈ Icc 0 L, ContinuousAt F (0,t))
    (hDR : ∀ t ∈ Icc 0 L, HasDerivAt (fun s => F (0,s)) (X (F (0,t))) t)
    (hDE : ∀ᶠ h in l, ∀ t ∈ Icc 0 L, HasDerivAt (fun s => F (h,s)) (X (F (h,t))) t)
    (hLip : ∀ᶠ h in l, ∀ t ∈ Icc 0 L, ‖F (h,t)-F (0,t)‖ ≤ C*|h|)
    (h0 : F (0,0) = p) (hT0 : F (0,T) = p) (hTrans : (X p).1 ≠ 0)
    (hInit : ∀ᶠ h in l, F (h,0) = p + (0,h))
    (hτ : Tendsto τ l (𝓝 T))
    (hHit : ∀ᶠ h in l, τ h ∈ Icc 0 L ∧ F (h,τ h) = (p.1,R h)) :
    Tendsto (fun h => (R h-p.2)/h) l
      (𝓝 (Real.exp (∫ t in (0:ℝ)..T, Perko.Standard.divergence X (F (0,t))))) := by
  let V (t : ℝ) := X (F (0,t))
  let A (t : ℝ) := fderiv ℝ X (F (0,t))
  let D (h t : ℝ) := F (h,t)-F (0,t)
  let err (h t : ℝ) := X (F (h,t))-X (F (0,t))-A t (D h t)
  let w (h t : ℝ) := area (D h t) (V t)
  let c := -(X p).1
  let clamp (t : ℝ) := max 0 (min t L)
  have hClamp : ∀ t ∈ Icc 0 L, clamp t=t := fun t ht => by
    dsimp [clamp]
    rw [min_eq_left ht.2,max_eq_right ht.1]
  have hClampMem (t : ℝ) : clamp t ∈ Icc 0 L :=
    ⟨le_max_left _ _, max_le hL.le (min_le_right _ _)⟩
  let a (t : ℝ) := trace (A (clamp t))
  have hA (t : ℝ) (ht : t∈Icc 0 L) : ContinuousAt A t :=
    (((hX.contDiffAt (hU.mem_nhds (hRef t ht))).continuousAt_fderiv (by decide : (1:ℕ∞ω) ≠ 0))).comp
      (f := fun s => F (0,s)) (hDR t ht).continuousAt
  have ha : Continuous a := by
    have hca : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
    have hAA : Continuous (A ∘ clamp) := continuous_iff_continuousAt.mpr
      (fun t => (hA _ (hClampMem t)).comp hca.continuousAt)
    exact ((ContinuousLinearMap.apply ℝ Plane (1,0)).continuous.comp hAA).fst.add
      (((ContinuousLinearMap.apply ℝ Plane (0,1)).continuous.comp hAA).snd)
  have hwD : ∀ᶠ h in l, ∀ t ∈ Icc 0 L,
      HasDerivAt (w h) (a t*w h t+area (err h t) (V t)) t := by
    filter_upwards [hDE] with h hh
    intro t ht
    have hDf : HasDerivAt (D h) (A t (D h t)+err h t) t := by
      convert (hh t ht).sub (hDR t ht) using 1
      dsimp [err]
      abel
    have hv : HasDerivAt V (A t (V t)) t :=
      ((hX.contDiffAt (hU.mem_nhds (hRef t ht))).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hDR t ht)
    simpa only [a,hClamp t ht] using area_defect_derivative hDf hv
  have hw0 : ∀ᶠ h in l, w h 0=h*c := by
    filter_upwards [hInit] with h hh
    simp [w,D,V,c,area,hh,h0]
  have hInt : (∫ t in (0:ℝ)..T, a t) =
      ∫ t in (0:ℝ)..T, Perko.Standard.divergence X (F (0,t)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.1]
    intro t ht
    exact show trace (A (clamp t)) = trace (A t) by rw [hClamp t ⟨ht.1,ht.2.trans hT.2⟩]
  have hw := trace_at_moving_time hne hL hT ha hτ (hHit.mono fun _ h => h.1) hwD hw0
    (area_remainder_along_reference hU hX hRef hc hC hl hLip)
  rw [hInt] at hw
  have hVT : Tendsto (V ∘ τ) l (𝓝 (X p)) := by
    rw [← hT0]
    exact ((hX.contDiffAt (hU.mem_nhds (hRef T hT))).continuousAt.comp
      (f := fun s => F (0,s)) (hDR T hT).continuousAt).tendsto.comp hτ
  have hDrT : HasDerivAt (fun t => F (0,t)) (X p) T := hT0 ▸ hDR T hT
  have h1 : Tendsto (fun h => area (D h (τ h)) (X p-V (τ h))/h) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hη : 0 < ε/(2*(C+1)) := by positivity
    have hV := Metric.tendsto_nhds.mp hVT _ hη
    filter_upwards [hne,hLip,hHit,hV] with h hhn hh hHit hV
    have hd := hh (τ h) hHit.1
    have hV' : ‖X p-V (τ h)‖ < ε/(2*(C+1)) := by
      simpa [dist_comm,dist_eq_norm] using hV
    rw [Real.dist_eq,sub_zero,abs_div,div_lt_iff₀ (abs_pos.mpr hhn)]
    calc
      _ ≤ 2*‖D h (τ h)‖*‖X p-V (τ h)‖ := area_abs_le _ _
      _ ≤ 2*(C*|h|)*(ε/(2*(C+1))) := by
        gcongr
      _ < ε*|h| := by
        have hpos := mul_pos hε (abs_pos.mpr hhn)
        calc
          _ = (2*(C*|h|)*ε)/(2*(C+1)) := by ring
          _ < _ := by
            apply (div_lt_iff₀ (show 0 < 2*(C+1) by positivity)).mpr
            linarith only [hpos]
  have h2 : Tendsto (fun h => area (F (0,τ h)-p) (X p)/h) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hη : 0 < ε/(C+1) := by positivity
    have hS := hτ.eventually (transverse_reference hT0 hDrT hTrans hη)
    filter_upwards [hne,hLip,hHit,hS] with h hhn hh hHit hS
    have hb : |(F (0,τ h)).1-p.1| ≤ C*|h| := by
      have hz := norm_fst_le (D h (τ h))
      rw [Real.norm_eq_abs] at hz
      dsimp [D] at hz
      rw [hHit.2,abs_sub_comm] at hz
      exact hz.trans (by simpa only [hHit.2] using hh (τ h) hHit.1)
    rw [Real.dist_eq,sub_zero,abs_div,div_lt_iff₀ (abs_pos.mpr hhn)]
    calc
      _ ≤ (ε/(C+1))*(C*|h|) := hS.trans (mul_le_mul_of_nonneg_left hb hη.le)
      _ < _ := by
        have hpos := mul_pos hε (abs_pos.mpr hhn)
        calc
          _ = (ε*(C*|h|))/(C+1) := by ring
          _ < _ := by
            apply (div_lt_iff₀ (show 0 < C+1 by positivity)).mpr
            linarith only [hpos]
  have hh := (hw.add h1).add h2
  rw [add_zero,add_zero] at hh
  have hcNe : c ≠ 0 := neg_ne_zero.mpr hTrans
  have hFin := hh.div_const c
  simp only [mul_div_cancel_right₀ _ hcNe] at hFin
  apply hFin.congr'
  filter_upwards [hHit] with h ht
  change ((w h (τ h)/h + area (D h (τ h)) (X p - V (τ h))/h) +
    area (F (0,τ h)-p) (X p)/h)/c = _
  have heq : w h (τ h) + area (D h (τ h)) (X p - V (τ h)) +
      area (F (0,τ h)-p) (X p) = (R h-p.2)*c := by
    simp only [w,D,area,Prod.fst_sub,Prod.snd_sub,ht.2,c]
    ring
  rw [← add_div,← add_div,heq]
  field_simp [hcNe]

end Perko.LocalReturn
