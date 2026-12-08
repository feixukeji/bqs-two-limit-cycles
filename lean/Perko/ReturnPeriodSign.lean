import Perko.TrappedReturn
import Perko.Divergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace Perko.Standard

open Set Filter MeasureTheory TuriMath.BendixsonDulac
open scoped Topology ContDiff

/-- A positive first return to the initial state gives the fundamental
period. Integrals over every other positive period, at any phase of the
same orbit, are positive integer multiples of the first-return integral. -/
theorem first_return_integral_multiple
    {X : Field} {U K : Set Plane} {γ β : ℝ → Plane} {A : Plane → ℝ}
    {T₀ s T : ℝ}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hγ : Solves X γ) (hβ : Solves X β)
    (hγK : ∀ t, γ t ∈ K) (hβK : ∀ t, β t ∈ K)
    (hRange : range γ = range β)
    (hT₀ : 0 < T₀) (hRet : γ T₀ = γ 0)
    (hFirst : ∀ t ∈ Ioo 0 T₀, γ t ≠ γ 0)
    (hT : 0 < T) (hPer : Function.Periodic β T)
    (hA : ContinuousOn A U) :
    ∃ n : ℤ, 0 < n ∧
      (∫ t in s..s+T, A (β t)) = (n:ℝ)*(∫ t in (0:ℝ)..T₀, A (γ t)) := by
  have hp : Function.Periodic γ T₀ := by
    have he := ode_unique hU hX hK hKU
      (y := fun t => γ (t+T₀)) (z := γ)
      (fun t => (hγ (t+T₀)).comp_add_const t T₀) (fun t => hγK (t+T₀))
      hγ hγK (t₀ := 0) (by simpa using hRet)
    exact fun t => congrFun he t
  have hm : β 0 ∈ range γ := hRange.symm ▸ mem_range_self 0
  obtain ⟨r,hr⟩ := hm
  have hphase : (fun t => γ (t+r)) = β :=
    ode_unique hU hX hK hKU
      (fun t => (hγ (t+r)).comp_add_const t r) (fun t => hγK (t+r))
      hβ hβK (t₀:=0) (by simpa using hr)
  have hγT : Function.Periodic γ T := by
    intro t
    have he := hPer (t-r)
    rw [←hphase] at he
    change γ ((t-r+T)+r) = γ ((t-r)+r) at he
    simpa only [show t-r+T+r = t+T by ring, sub_add_cancel] using he
  let n := toIcoDiv hT₀ 0 T
  let rem := toIcoMod hT₀ 0 T
  have hnrem : T - n • T₀ = rem := self_sub_toIcoDiv_zsmul hT₀ 0 T
  have hmem : rem ∈ Ico 0 T₀ := toIcoMod_mem_Ico' hT₀ T
  have hrem : γ rem = γ 0 := by
    rw [← hnrem, hp.sub_zsmul_eq, show γ T = γ 0 by simpa using hγT 0]
  have hrz : rem = 0 := by
    by_contra hn
    exact hFirst rem ⟨lt_of_le_of_ne hmem.1 (Ne.symm hn),hmem.2⟩ hrem
  have heq : T = n • T₀ := sub_eq_zero.mp (hnrem.trans hrz)
  have hnR : (0:ℝ) < (n:ℝ) := by
    have hp : 0 < (n:ℝ)*T₀ := by simpa [heq,zsmul_eq_mul] using hT
    exact pos_of_mul_pos_left hp hT₀.le
  refine ⟨n,by exact_mod_cast hnR,?_⟩
  have hAγ : Continuous (fun t => A (γ t)) :=
    hA.comp_continuous (continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt)
      (fun _ => hKU (hγK _))
  have hAp : Function.Periodic (fun t => A (γ t)) T₀ := fun t => congrArg A (hp t)
  rw [← hphase]
  simp only
  rw [intervalIntegral.integral_comp_add_right (fun t => A (γ t)) r]
  have hends : s+T+r = (s+r)+n • T₀ := by rw [heq]; ring
  rw [hends,hAp.intervalIntegral_add_zsmul_eq n (s+r) (fun _ _ => hAγ.intervalIntegrable _ _)]
  simp only [zsmul_eq_mul]
  congr 1
  simpa using hAp.intervalIntegral_add_eq (s+r) 0

/-- The sign on a witness period is precisely the sign on the first return.
The positive-multiple identity also implies that zero is preserved. -/
theorem Setup.first_positive_hit_integral_sign
    {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I)
    {K : Set Plane} {γ β : ℝ → Plane} {A : Plane → ℝ} {T₀ s T : ℝ}
    (hK : IsCompact K) (hKU : K ⊆ InStrip I)
    (hγ : Solves (field F g) γ) (hβ : Solves (field F g) β)
    (hγK : ∀ t, γ t ∈ K) (hRange : range γ = range β)
    (hHit : FirstPositiveHit γ T₀) (hRet : γ T₀ = γ 0)
    (hT : 0 < T) (hPer : Function.Periodic β T) (hA : ContinuousOn A (InStrip I)) :
    ((∫ t in s..s+T, A (β t)) < 0 ↔ (∫ t in (0:ℝ)..T₀, A (γ t)) < 0) ∧
    (0 < (∫ t in s..s+T, A (β t)) ↔ 0 < (∫ t in (0:ℝ)..T₀, A (γ t))) := by
  have hβK (t : ℝ) : β t ∈ K := by
    have h : β t ∈ range γ := hRange.symm ▸ mem_range_self t
    obtain ⟨r,hr⟩ := h
    exact hr ▸ hγK r
  have hFirst (t : ℝ) (ht : t ∈ Ioo 0 T₀) : γ t ≠ γ 0 := by
    intro he
    have hx : (γ t).1=1 := by rw [he,←hRet]; exact hHit.2.1
    have hy := hHit.2.2.2 t ht hx
    rw [he,←hRet] at hy
    exact (not_lt_of_gt hHit.2.2.1) hy
  obtain ⟨n,hn,he⟩ := first_return_integral_multiple
    (S.isOpen.preimage continuous_fst) S.field_smooth hK hKU hγ hβ hγK hβK hRange
    hHit.1 hRet hFirst hT hPer hA
  have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  rw [he]
  constructor <;> constructor <;> intro h
  · by_contra! hh; exact (not_lt_of_ge (mul_nonneg hn'.le hh)) h
  · exact mul_neg_of_pos_of_neg hn' h
  · by_contra! hh; exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hn'.le hh)) h
  · exact mul_pos hn' h

theorem Setup.divergence_eq_neg_deriv
    {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I) {z : Plane}
    (hz : z ∈ InStrip I) : divergence (field F g) z = -deriv F z.1 := by
  have hF := ((S.smoothF.contDiffAt (S.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hg := ((S.smoothG.contDiffAt (S.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have a := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=z)
  have b := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=z)
  have he : HasFDerivAt (field F g) _ z := (b.sub (hF.comp z a)).prodMk (hg.comp z a).neg
  rw [divergence,he.fderiv]
  simp

theorem Setup.continuousOn_divergence
    {F g V : ℝ → ℝ} {I : Set ℝ} (S : Setup F g V I) :
    ContinuousOn (divergence (field F g)) (InStrip I) := by
  intro p hp
  have h := (S.field_smooth.contDiffAt ((S.isOpen.preimage continuous_fst).mem_nhds hp)).continuousAt_fderiv
    (by decide : (1:ℕ∞ω) ≠ 0)
  exact ((((ContinuousLinearMap.apply ℝ Plane (1,0)).continuous.continuousAt.comp h).fst).add
    (((ContinuousLinearMap.apply ℝ Plane (0,1)).continuous.continuousAt.comp h).snd)).continuousWithinAt

end Perko.Standard
