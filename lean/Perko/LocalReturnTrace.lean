import Perko.Dynamics

/-! Scalar determinant control along a genuine reference orbit. This
does not assume differentiability of the flow in its initial point. -/

namespace Perko.LocalReturn

open Set Filter MeasureTheory
open scoped Topology

noncomputable def area (x y : Plane) := x.1*y.2-x.2*y.1

noncomputable def trace (A : Plane →L[ℝ] Plane) :=
  (A (1,0)).1+(A (0,1)).2

theorem area_linear_trace (A : Plane →L[ℝ] Plane) (x y : Plane) :
    area (A x) y+area x (A y)=trace A*area x y := by
  have aux (u : Plane) : A u =
      (u.1*(A (1,0)).1+u.2*(A (0,1)).1,u.1*(A (1,0)).2+u.2*(A (0,1)).2) := by
    have hu : u=u.1 • ((1:ℝ),(0:ℝ))+u.2 • ((0:ℝ),(1:ℝ)) := by
      apply Prod.ext <;> simp
    have h := congrArg A hu
    rw [map_add,map_smul,map_smul] at h
    exact h
  rw [aux x,aux y]
  dsimp [area,trace]
  ring

theorem area_abs_le (x y : Plane) : |area x y|≤2*‖x‖*‖y‖ := by
  have hx1 : |x.1|≤‖x‖ := by rw [←Real.norm_eq_abs]; exact norm_fst_le x
  have hx2 : |x.2|≤‖x‖ := by rw [←Real.norm_eq_abs]; exact norm_snd_le x
  have hy1 : |y.1|≤‖y‖ := by rw [←Real.norm_eq_abs]; exact norm_fst_le y
  have hy2 : |y.2|≤‖y‖ := by rw [←Real.norm_eq_abs]; exact norm_snd_le y
  calc
    |area x y|≤|x.1*y.2|+|x.2*y.1| := by simpa only [area,sub_eq_add_neg,abs_neg] using abs_add_le (x.1*y.2) (-(x.2*y.1))
    _=|x.1| * |y.2|+|x.2| * |y.1| := by rw [abs_mul,abs_mul]
    _≤‖x‖*‖y‖+‖x‖*‖y‖ := add_le_add
      (mul_le_mul hx1 hy2 (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul hx2 hy1 (abs_nonneg _) (norm_nonneg _))
    _=2*‖x‖*‖y‖ := by ring

theorem area_defect_derivative {d v : ℝ → Plane} {t : ℝ}
    {A : Plane →L[ℝ] Plane} {e : Plane}
    (hd : HasDerivAt d (A (d t)+e) t) (hv : HasDerivAt v (A (v t)) t) :
    HasDerivAt (fun u => area (d u) (v u))
      (trace A*area (d t) (v t)+area e (v t)) t := by
  have hd1 : HasDerivAt (fun u => (d u).1) ((A (d t)).1+e.1) t := hd.fst
  have hd2 : HasDerivAt (fun u => (d u).2) ((A (d t)).2+e.2) t := hd.snd
  have hv1 : HasDerivAt (fun u => (v u).1) (A (v t)).1 t := hv.fst
  have hv2 : HasDerivAt (fun u => (v u).2) (A (v t)).2 t := hv.snd
  have h := ((hd1.mul hv2).sub (hd2.mul hv1))
  convert h using 1
  · rfl
  · have he := area_linear_trace A (d t) (v t)
    unfold area at he ⊢
    linear_combination -he

/-- Compact-time first-order trace estimate. The inhomogeneity is
uniformly o(h) on the compact time segment. The terminal time may
vary with h, without any derivative of that time. -/
theorem trace_at_moving_time
    {a time : ℝ → ℝ} {w e : ℝ → ℝ → ℝ} {L T c : ℝ} {l : Filter ℝ}
    (hNe : ∀ᶠ h in l, h ≠ 0)
    (hL : 0<L) (hT : T ∈ Icc 0 L)
    (ha : Continuous a)
    (hTime : Tendsto time l (𝓝 T))
    (hRange : ∀ᶠ h in l, time h ∈ Icc 0 L)
    (hODE : ∀ᶠ h in l, ∀ t ∈ Icc 0 L,
      HasDerivAt (w h) (a t*w h t+e h t) t)
    (h0 : ∀ᶠ h in l, w h 0=h*c)
    (hSmall : ∀ ε>0, ∀ᶠ h in l, ∀ t ∈ Icc 0 L, |e h t|≤ε*|h|) :
    Tendsto (fun h => w h (time h)/h) l
      (𝓝 (Real.exp (∫ t in (0:ℝ)..T, a t)*c)) := by
  let A (t : ℝ) := ∫ s in (0:ℝ)..t, a s
  let μ (t : ℝ) := Real.exp (-A t)
  have hAd (t : ℝ) : HasDerivAt A (a t) t := (ha.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hμ (t : ℝ) : HasDerivAt μ (-μ t*a t) t := by
    have h := (hAd t).neg.exp
    convert h using 1
    simp only [μ,Pi.neg_apply]
    ring
  have hμC : Continuous μ := continuous_iff_continuousAt.mpr (fun t => (hμ t).continuousAt)
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) L)).exists_bound_of_continuousOn hμC.continuousOn
  let B := |M|+1
  have hB : 0<B := by dsimp [B]; positivity
  have hμB (t : ℝ) (ht : t ∈ Icc 0 L) : |μ t|≤B := by
    have hh := hM t ht
    rw [Real.norm_eq_abs] at hh
    dsimp [B]
    exact hh.trans (by linarith [le_abs_self M])
  let z (h t : ℝ) := μ t*w h t
  have hLim : Tendsto (fun h => z h (time h)/h) l (𝓝 c) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε/(B*(L+1))
    have hL1 : 0<L+1 := by linarith
    have hη : 0<η := div_pos hε (mul_pos hB hL1)
    filter_upwards [hNe,hRange,hODE,h0,hSmall η hη] with h hn hR hO hw he
    have hn0 : h≠0 := hn
    have hzD (t : ℝ) (ht : t∈Icc 0 L) : HasDerivAt (z h) (μ t*e h t) t := by
      convert (hμ t).mul (hO t ht) using 1
      ring
    have heBound (t : ℝ) (ht : t∈Ico 0 L) : ‖μ t*e h t‖≤B*(η*|h|) := by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hμB t (Ico_subset_Icc_self ht)) (he t (Ico_subset_Icc_self ht))
        (abs_nonneg _) hB.le
    have hz0 : z h 0=h*c := by simp [z,μ,A,hw]
    have hBound := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (hzD t ht).hasDerivWithinAt) heBound _ hR
    rw [Real.norm_eq_abs,hz0,sub_zero] at hBound
    rw [Real.dist_eq]
    have hEq : z h (time h)/h-c=(z h (time h)-h*c)/h := by field_simp <;> ring
    rw [hEq,abs_div]
    apply (div_lt_iff₀ (abs_pos.mpr hn0)).mpr
    have hr : time h≤L := hR.2
    have hr' : |z h (time h)-h*c|≤ B*η*|h| * L := by
      calc
        _ ≤ B*(η*|h|)*time h := hBound
        _ ≤ B*(η*|h|)*L := mul_le_mul_of_nonneg_left hr
          (mul_nonneg hB.le (mul_nonneg hη.le (abs_nonneg _)))
        _ = B*η*|h| * L := by ring
    have hηeq : B*η*(L+1)=ε := by dsimp [η]; field_simp [hB.ne',hL1.ne']
    have hstrict : B*η*L<ε := by
      have hz := mul_pos hB hη
      nlinarith only [hηeq,hz]
    exact hr'.trans_lt (by
      have h := mul_lt_mul_of_pos_right hstrict (abs_pos.mpr hn0)
      linarith only [h])
  have hμt := hμC.continuousAt.tendsto.comp hTime
  have hNZ : μ T≠0 := (Real.exp_pos _).ne'
  have hFinal := hLim.div hμt hNZ
  have hEq : c/μ T = Real.exp (∫ t in (0:ℝ)..T, a t)*c := by
    simp [μ,A,Real.exp_neg,div_eq_mul_inv,mul_comm]
  rw [hEq] at hFinal
  apply hFinal.congr'
  filter_upwards with h
  have hz : μ (time h)≠0 := (Real.exp_pos _).ne'
  change (μ (time h)*w h (time h)/h)/μ (time h) = _
  field_simp [hz]

end Perko.LocalReturn
