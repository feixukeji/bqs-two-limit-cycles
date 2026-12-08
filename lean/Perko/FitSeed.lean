import Perko.AxisTransport

/-! Strict-convexity seed for (5.17)–(5.18) without a small-arc
expansion of the width derivative. -/

namespace Perko.ArcComparison

open Set Filter
open scoped Topology

/-- The local convexity seed. Here p(h,t) is the partial derivative of
fitted curvature with respect to width at fixed base, evaluated on
the arc whose top is t. The derivative of K(h,t) in t is consequently
p(h,t) times the positive derivative of width in t. -/
theorem seed_nonneg_of_strict_fit
    {p K T source widthRate : ℝ → ℝ → ℝ} {q : ℝ → ℝ} {h0 t0 U : ℝ}
    (hbase : h0 < t0) (htop : t0 < U)
    (hp0c : ContinuousAt (p h0) t0) (hq : ContinuousAt q t0)
    (hpc : ∀ t ∈ Ioo t0 U, ContinuousOn (fun h => p h t) (Icc h0 t0))
    (hTc : ∀ t ∈ Ioo t0 U, ContinuousOn (fun h => T h t) (Icc h0 t0))
    (hD : ∀ t ∈ Ioo t0 U, ∀ h ∈ Ioo h0 t0,
      HasDerivAt (fun u => p u t) (T h t*p h t-source h t) h)
    (hS : ∀ t ∈ Ioo t0 U, ∀ h ∈ Ioo h0 t0, 0 ≤ source h t)
    (hfit : ∀ t ∈ Ioo t0 U, q t0 < K t0 t ∧ K t0 t < q t)
    (hK : ∀ t ∈ Ioo t0 U, HasDerivAt (K t0) (p t0 t*widthRate t0 t) t)
    (hwidth : ∀ t ∈ Ioo t0 U, 0 < widthRate t0 t) :
    0 ≤ p h0 t0 := by
  by_contra! hn
  have he : ∀ᶠ t in 𝓝[>] t0, p h0 t < 0 :=
    (hp0c.eventually_lt continuousAt_const hn).filter_mono nhdsWithin_le_nhds
  obtain ⟨V,hV,hneg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  let B := min U V
  have hb : t0 < B := lt_min htop hV
  have hsub : Ioo t0 B ⊆ Ioo t0 U := fun _ h => ⟨h.1,h.2.trans_le (min_le_left ..)⟩
  have hwrong (t : ℝ) (ht : t ∈ Ioo t0 B) : p t0 t < 0 := by
    by_contra! hP
    have ht' := hsub ht
    have hTB : BddBelow ((fun h => T h t) '' Ioo h0 t0) :=
      ((isCompact_Icc.image_of_continuousOn (hTc t ht')).bddBelow).mono
        (image_mono Ioo_subset_Icc_self)
    have h0P := transport_nonneg_backward hbase.le (hpc t ht') hP
      (hD t ht') (hS t ht') hTB
    exact (not_le_of_gt (hneg ⟨ht.1,ht.2.trans_le (min_le_right ..)⟩)) h0P
  have hKA : StrictAntiOn (K t0) (Ioo t0 B) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo t0 B)
      (fun t ht => (hK t (hsub ht)).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Ioo] at ht
    rw [(hK t (hsub ht)).deriv]
    exact mul_neg_of_neg_of_pos (hwrong t ht) (hwidth t (hsub ht))
  have hKL : Tendsto (K t0) (𝓝[>] t0) (𝓝 (q t0)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hq.tendsto.mono_left nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT htop] with t ht
      exact (hfit t ht).1.le
    · filter_upwards [Ioo_mem_nhdsGT htop] with t ht
      exact (hfit t ht).2.le
  let t := (t0+B)/2
  have ht : t ∈ Ioo t0 B := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
  have hKt : K t0 t ≤ q t0 := by
    apply ge_of_tendsto hKL
    filter_upwards [Ioo_mem_nhdsGT ht.1] with u hu
    exact (hKA ⟨hu.1,hu.2.trans ht.2⟩ ht hu.2).le
  exact (not_le_of_gt (hfit t (hsub ht)).1) hKt

end Perko.ArcComparison
