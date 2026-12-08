import Perko.LocalReturnSecant
import OAI.Analysis.LienardCycles.GlobalODE

namespace Perko.LocalReturn

open Set Filter MeasureTheory OAI.QuinticLienard.GlobalODE
open scoped Topology ContDiff NNReal

/-- Vertical return secants for the global bounded Lipschitz cutoff flow;
the cutoff only needs to agree locally along the true orbit segment. -/
theorem cutoff_return_secant_limit
    {X W : Field} {U : Set Plane} {p : Plane} {L T : ℝ}
    {τ R : ℝ → ℝ} {l : Filter ℝ} {K B : ℝ≥0}
    (hK : LipschitzWith K W) (hB : ∀ x, ‖W x‖ ≤ B)
    (hl : l ≤ 𝓝 0) (hne : ∀ᶠ h in l, h ≠ 0)
    (hL : 0<L) (hT : T ∈ Icc 0 L)
    (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hRef : ∀ t ∈ Icc 0 L, flow W hK hB p t ∈ U)
    (hAgree : ∀ t ∈ Icc 0 L, W =ᶠ[𝓝 (flow W hK hB p t)] X)
    (hRet : flow W hK hB p T = p) (hTrans : (X p).1 ≠ 0)
    (hτ : Tendsto τ l (𝓝 T))
    (hHit : ∀ᶠ h in l, τ h ∈ Icc 0 L ∧
      flow W hK hB (p+(0,h)) (τ h) = (p.1,R h)) :
    Tendsto (fun h => (R h-p.2)/h) l
      (𝓝 (Real.exp (∫ t in (0:ℝ)..T, Perko.Standard.divergence X
        (flow W hK hB p t)))) := by
  let F (q : ℝ × ℝ) := flow W hK hB (p+(0,q.1)) q.2
  have hc : Continuous F := by
    have hJ : Continuous (fun q : ℝ × ℝ => (p + ((0:ℝ),q.1),q.2)) := by fun_prop
    exact (continuous_flow W hK hB).comp hJ
  have hz (t : ℝ) : F (0,t) = flow W hK hB p t := by
    have hh : ((0:ℝ),(0:ℝ)) = (0:Plane) := rfl
    simp only [F,hh,add_zero]
  have hA : ∀ᶠ h in l, ∀ t ∈ Icc 0 L, W (F (h,t)) = X (F (h,t)) := by
    apply Filter.Eventually.filter_mono hl
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hEq : ∀ᶠ z in 𝓝 (F (0,t)), W z = X z := by
      rw [hz]
      exact (hAgree t ht).mono (fun z he => he)
    exact (hc.continuousAt (x := (0,t))).eventually hEq
  have hDR : ∀ t ∈ Icc 0 L, HasDerivAt (fun s => F (0,s)) (X (F (0,t))) t := by
    intro t ht
    simpa only [hz,(hAgree t ht).eq_of_nhds] using flow_deriv W hK hB p t
  have hDE : ∀ᶠ h in l, ∀ t ∈ Icc 0 L, HasDerivAt (fun s => F (h,s)) (X (F (h,t))) t := by
    filter_upwards [hA] with h hA
    intro t ht
    rw [← hA t ht]
    exact flow_deriv W hK hB (p + (0,h)) t
  have hLip : ∀ᶠ h in l, ∀ t ∈ Icc 0 L, ‖F (h,t)-F (0,t)‖ ≤ Real.exp (K*L)*|h| := by
    filter_upwards with h
    intro t ht
    have hbase := flow_dist_initial W hK hB (p+(0,h)) p t
    rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left] at hbase
    have he : Real.exp ((K:ℝ)*|t|) ≤ Real.exp ((K:ℝ)*L) := by
      rw [abs_of_nonneg ht.1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)
    have hn : ‖((0:ℝ),h)‖ = |h| := by
      simp [Prod.norm_def,Real.norm_eq_abs,abs_nonneg]
    rw [hn] at hbase
    rw [mul_comm (Real.exp _),hz]
    exact hbase.trans (mul_le_mul_of_nonneg_left he (abs_nonneg h))
  have hh := return_secant_limit (F:=F) hl hne hL hT (Real.exp_pos ((K:ℝ)*L)).le
    hU hX (by simpa only [hz] using hRef) (fun _ _ => hc.continuousAt) hDR hDE hLip
    (by simp [hz]) (by simpa [hz] using hRet) hTrans
    (.of_forall fun h => flow_zero W hK hB _) hτ hHit
  simpa only [hz] using hh

/-- A return secant with limit below one pushes signed displacement strictly
toward the base ordinate on either side. -/
theorem eventual_return_crossing
    {R : ℝ → ℝ} {v a : ℝ} {l : Filter ℝ}
    (hlim : Tendsto (fun h => (R h-v)/h) l (𝓝 a)) (ha : a < 1) :
    ∀ᶠ h in l, (0 < h → R h < v+h) ∧ (h < 0 → v+h < R h) := by
  filter_upwards [hlim.eventually (Iio_mem_nhds ha)] with h hh
  change (R h-v)/h < 1 at hh
  constructor
  · intro hpos
    have he := (div_lt_iff₀ hpos).mp hh
    linarith
  · intro hneg
    have he := (div_lt_iff_of_neg hneg).mp hh
    linarith

end Perko.LocalReturn
