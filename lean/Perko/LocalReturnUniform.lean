import Perko.LocalReturnTrace

/-! Compact-time uniform linearization along a true reference
trajectory. Only the vector field, not the flow in its initial
point, is differentiated. -/

namespace Perko.LocalReturn

open Set Filter
open scoped Topology ContDiff

theorem uniform_remainder_along_reference
    {X : Field} {U : Set Plane} {F : ℝ × ℝ → Plane} {L : ℝ}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hRef : ∀ t ∈ Icc 0 L, F (0,t)∈U)
    (hc : ∀ t ∈ Icc 0 L, ContinuousAt F (0,t)) :
    ∀ ε>0, ∀ᶠ h in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 L,
      ‖X (F (h,t))-X (F (0,t))-(fderiv ℝ X (F (0,t))) (F (h,t)-F (0,t))‖ ≤
        ε*‖F (h,t)-F (0,t)‖ := by
  intro ε hε
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  let z := F (0,t)
  have hz : z∈U := hRef t ht
  have hDz : ContDiffAt ℝ 1 X z := hX.contDiffAt (hU.mem_nhds hz)
  have hC := hDz.continuousAt_fderiv (by decide : (1:ℕ∞ω)≠0)
  have hOpen : U ∩ (fderiv ℝ X ⁻¹' Metric.ball (fderiv ℝ X z) (ε/2)) ∈ 𝓝 z :=
    Filter.inter_mem (hU.mem_nhds hz) (hC (Metric.ball_mem_nhds _ (half_pos hε)))
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hOpen
  have hF0 : ContinuousAt (fun q : ℝ × ℝ => F (0,q.2)) (0,t) := by
    have hh : ContinuousAt (fun q : ℝ × ℝ => ((0:ℝ),q.2)) (0,t) :=
      continuousAt_const.prodMk continuousAt_snd
    exact (hc t ht).comp (f:=fun q : ℝ × ℝ => ((0:ℝ),q.2)) (g:=F) hh
  filter_upwards [hc t ht (Metric.ball_mem_nhds z hδ),hF0 (Metric.ball_mem_nhds z hδ)]
    with q hq hbase
  apply Convex.norm_image_sub_le_of_norm_fderiv_le'
    (s := Metric.ball z δ) (φ := fderiv ℝ X (F (0,q.2)))
    (fun u hu => (hX.contDiffAt (hU.mem_nhds (hBall hu).1)).differentiableAt (by decide))
    _ (convex_ball _ _) hbase hq
  intro u hu
  have h1 : ‖fderiv ℝ X u-fderiv ℝ X z‖<ε/2 := by
    exact (show fderiv ℝ X u∈Metric.ball (fderiv ℝ X z) (ε/2) from (hBall hu).2)
      |> (fun h => by simpa only [Metric.mem_ball,dist_eq_norm] using h)
  have h2 : ‖fderiv ℝ X (F (0,q.2))-fderiv ℝ X z‖<ε/2 := by
    exact (show fderiv ℝ X (F (0,q.2))∈Metric.ball (fderiv ℝ X z) (ε/2) from (hBall hbase).2)
      |> (fun h => by simpa only [Metric.mem_ball,dist_eq_norm] using h)
  have h3 : ‖fderiv ℝ X z - fderiv ℝ X (F (0,q.2))‖ < ε/2 := by rwa [norm_sub_rev]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ X z) _).trans (by linarith)

theorem area_remainder_along_reference
    {X : Field} {U : Set Plane} {F : ℝ × ℝ → Plane} {L : ℝ}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hRef : ∀ t ∈ Icc 0 L, F (0,t)∈U)
    (hc : ∀ t ∈ Icc 0 L, ContinuousAt F (0,t))
    {C : ℝ} (hC : 0≤C) {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    (hLip : ∀ᶠ h in l, ∀ t∈Icc 0 L, ‖F (h,t)-F (0,t)‖≤C*|h|) :
    ∀ ε>0, ∀ᶠ h in l, ∀ t∈Icc 0 L,
      |area (X (F (h,t))-X (F (0,t)) - (fderiv ℝ X (F (0,t))) (F (h,t)-F (0,t)))
        (X (F (0,t)))| ≤ ε*|h| := by
  intro ε hε
  have hV : ContinuousOn (fun t => X (F (0,t))) (Icc 0 L) := by
    have hp : ContinuousOn (fun t : ℝ => F (0,t)) (Icc 0 L) := by
      intro t ht
      have hu : ContinuousAt (fun t : ℝ => ((0:ℝ),t)) t := continuousAt_const.prodMk continuousAt_id
      exact ((hc t ht).comp (f:=fun t : ℝ => ((0:ℝ),t)) (g:=F) hu).continuousWithinAt
    exact hX.continuousOn.comp hp hRef
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) L)).exists_bound_of_continuousOn hV
  let M := |B|+1
  have hM : 0<M := by dsimp [M]; positivity
  let d := 2*M*(C+1)
  have hd : 0<d := by dsimp [d]; positivity
  have ha := (uniform_remainder_along_reference hU hX hRef hc (ε/d) (div_pos hε hd)).filter_mono
    hl
  filter_upwards [ha,hLip] with h ha hLip
  intro t ht
  have hB' : ‖X (F (0,t))‖≤M := by dsimp [M]; exact (hB t ht).trans (by linarith [le_abs_self B])
  have hη := (div_pos hε hd).le
  have hc1 : ‖F (h,t)-F (0,t)‖≤(C+1)*|h| :=
    (hLip t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  calc
    _ ≤ 2*‖X (F (h,t))-X (F (0,t)) - (fderiv ℝ X (F (0,t))) (F (h,t)-F (0,t))‖*‖X (F (0,t))‖ :=
      area_abs_le _ _
    _ ≤ 2*((ε/d)*((C+1)*|h|))*M := by
      apply mul_le_mul
        (mul_le_mul_of_nonneg_left ((ha t ht).trans (mul_le_mul_of_nonneg_left hc1 hη)) (by norm_num))
        hB' (norm_nonneg _) (by positivity)
    _ = ε*|h| := by dsimp [d]; field_simp [hM.ne',show C+1≠0 by positivity]

end Perko.LocalReturn
