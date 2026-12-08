import Perko.AxisDomain
import Perko.PhysicalWidthGerm
import Perko.CanonicalFit

/-! Finite physical travel time of a transverse scalar arch. Near the
vertical axis the ordinate is singular as a clock, so its physical
time density is controlled by the derivative of the position and the
nonzero transverse velocity. -/

namespace Perko.StandardAnalyticFlow

open Perko.Standard Perko.Residues
open Set Filter MeasureTheory
open scoped Topology

private theorem integrable_signed_derivative {z d : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hZ : ContinuousOn z (Icc a b))
    (hD : ∀ y ∈ Ioo a b, HasDerivAt z (d y) y)
    (hS : (∀ y ∈ Ioo a b, 0 ≤ d y) ∨ (∀ y ∈ Ioo a b, d y ≤ 0)) :
    IntervalIntegrable d volume a b := by
  have hZ' : ContinuousOn z (uIcc a b) := by rwa [uIcc_of_le hab]
  have hD' : ∀ y ∈ Ioo (min a b) (max a b), HasDerivAt z (d y) y := by
    simpa only [min_eq_left hab,max_eq_right hab] using hD
  rcases hS with hp|hn
  · apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hZ' hD'
    simpa only [min_eq_left hab,max_eq_right hab] using hp
  · have h := intervalIntegral.intervalIntegrable_deriv_of_nonneg hZ'.neg
      (fun y hy => (hD' y hy).neg) (fun y hy => neg_nonneg.mpr (hn y (by
        simpa only [min_eq_left hab,max_eq_right hab] using hy)))
    have h' : IntervalIntegrable (-d) volume a b := h
    simpa only [neg_neg] using h'.neg

private theorem integrable_using_position_clock {z v σ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hZ : ContinuousOn z (Icc a b)) (hV : ContinuousOn v (Icc a b))
    (hNZ : ∀ y ∈ Icc a b, v y ≠ 0)
    (hD : ∀ y ∈ Ioo a b, HasDerivAt z (v y*σ y) y)
    (hSign : (∀ y ∈ Ioo a b, 0 ≤ v y*σ y) ∨ (∀ y ∈ Ioo a b, v y*σ y ≤ 0)) :
    IntervalIntegrable σ volume a b := by
  have hI := integrable_signed_derivative hab hZ hD hSign
  have hc : ContinuousOn (fun y => (v y)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hV.inv₀ hNZ
  have hInt := hI.mul_continuousOn hc
  exact (intervalIntegrable_congr_uIoo (f:=fun y => (v y*σ y)*(v y)⁻¹) (g:=σ) (by
    intro x hx
    have hm : x ∈ Icc a b := by
      rw [uIoo_of_le hab] at hx
      exact Ioo_subset_Icc_self hx
    field_simp [hNZ x hm])).mp hInt

/-- The physical time density is integrable up to both transverse axis
ends. Interior integration uses the ordinate and endpoint integration
uses the position derivative divided by a nonzero velocity. -/
theorem finite_physical_time_density {z v σ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hZ : ContinuousOn z (Icc a b)) (hV : ContinuousOn v (Icc a b))
    (hVa : v a<0) (hVb : 0<v b)
    (hD : ∀ y ∈ Ioo a b, HasDerivAt z (v y*σ y) y)
    (hSign : (∀ y ∈ Ioo a b, 0 ≤ σ y) ∨ (∀ y ∈ Ioo a b, σ y ≤ 0))
    (hσ : ContinuousOn σ (Ioo a b)) :
    IntervalIntegrable σ volume a b := by
  have haN : {y | v y < 0} ∈ 𝓝[≥] a := by
    rw [←nhdsWithin_Icc_eq_nhdsGE hab]
    exact (hV a ⟨le_rfl,hab.le⟩) (gt_mem_nhds hVa)
  have hbN : {y | 0 < v y} ∈ 𝓝[≤] b := by
    rw [←nhdsWithin_Icc_eq_nhdsLE hab]
    exact (hV b ⟨hab.le,le_rfl⟩) (lt_mem_nhds hVb)
  obtain ⟨l,hl,hL⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp haN
  obtain ⟨u,hu,hU⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp hbN
  let L := (a+min l b)/2
  let U := (max u L+b)/2
  have hLa : a < L := by dsimp [L]; linarith [lt_min hl hab]
  have hLl : L < l := by dsimp [L]; linarith [min_le_left l b]
  have hLb : L < b := by dsimp [L]; linarith [min_le_right l b]
  have hLu : L < U := by dsimp [U]; linarith [le_max_right u L]
  have hUu : u < U := by dsimp [U]; linarith [le_max_left u L]
  have hUb : U < b := by dsimp [U]; linarith [max_lt hu hLb]
  have hSubL : Icc a L ⊆ Icc a b := Icc_subset_Icc_right hLb.le
  have hSubU : Icc U b ⊆ Icc a b := Icc_subset_Icc_left (hLa.trans hLu).le
  have hL' (y : ℝ) (hy : y ∈ Icc a L) : v y < 0 := hL ⟨hy.1,hy.2.trans hLl.le⟩
  have hU' (y : ℝ) (hy : y ∈ Icc U b) : 0 < v y := hU ⟨hUu.le.trans hy.1,hy.2⟩
  have hIL : IntervalIntegrable σ volume a L := by
    apply integrable_using_position_clock hLa.le (hZ.mono hSubL) (hV.mono hSubL)
      (fun y hy => (hL' y hy).ne) (fun y hy => hD y ⟨hy.1,hy.2.trans hLb⟩)
    rcases hSign with hp|hn
    · exact Or.inr (fun y hy => mul_nonpos_of_nonpos_of_nonneg (hL' y (Ioo_subset_Icc_self hy)).le
        (hp y ⟨hy.1,hy.2.trans hLb⟩))
    · exact Or.inl (fun y hy => mul_nonneg_of_nonpos_of_nonpos (hL' y (Ioo_subset_Icc_self hy)).le
        (hn y ⟨hy.1,hy.2.trans hLb⟩))
  have hIU : IntervalIntegrable σ volume U b := by
    apply integrable_using_position_clock hUb.le (hZ.mono hSubU) (hV.mono hSubU)
      (fun y hy => (hU' y hy).ne') (fun y hy => hD y ⟨hLa.trans (hLu.trans hy.1),hy.2⟩)
    rcases hSign with hp|hn
    · exact Or.inl (fun y hy => mul_nonneg (hU' y (Ioo_subset_Icc_self hy)).le
        (hp y ⟨hLa.trans (hLu.trans hy.1),hy.2⟩))
    · exact Or.inr (fun y hy => mul_nonpos_of_nonneg_of_nonpos (hU' y (Ioo_subset_Icc_self hy)).le
        (hn y ⟨hLa.trans (hLu.trans hy.1),hy.2⟩))
  have hSubM : Icc L U ⊆ Ioo a b := fun _ h => ⟨hLa.trans_le h.1,h.2.trans_lt hUb⟩
  have hIM : IntervalIntegrable σ volume L U :=
    (hσ.mono hSubM).intervalIntegrable_of_Icc hLu.le
  exact (hIL.trans hIM).trans hIU


/-- Extend a continuous compact solution that is differentiable in the
open interval, by integrating the continuous field along a clamped copy.
The resulting curve solves the true equation at the two endpoints as well. -/
theorem extend_compact_solution {X : Field} {γ : ℝ → Plane} {l u : ℝ}
    (hlu : l ≤ u) (hγ : ContinuousOn γ (Icc l u))
    (hX : ContinuousOn (X ∘ γ) (Icc l u))
    (hD : ∀ t ∈ Ioo l u, HasDerivAt γ (X (γ t)) t) :
    ∃ Γ : ℝ → Plane, Continuous Γ ∧ (∀ t ∈ Icc l u, Γ t=γ t) ∧
      ∀ t ∈ Icc l u, HasDerivAt Γ (X (Γ t)) t := by
  let clamp (t : ℝ) := max l (min u t)
  have hC : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hMem (t : ℝ) : clamp t ∈ Icc l u := ⟨le_max_left ..,max_le hlu (min_le_left ..)⟩
  have hfix (t : ℝ) (ht : t ∈ Icc l u) : clamp t=t := by
    dsimp [clamp]
    rw [min_eq_right ht.2,max_eq_right ht.1]
  let w (t : ℝ) := X (γ (clamp t))
  have hw : Continuous w := hX.comp_continuous hC hMem
  let Γ (t : ℝ) := γ l+∫ x in l..t, w x
  have hDer (t : ℝ) : HasDerivAt Γ (w t) t :=
    (hw.integral_hasStrictDerivAt l t).hasDerivAt.const_add (γ l)
  have hCont : Continuous Γ := continuous_iff_continuousAt.mpr (fun t => (hDer t).continuousAt)
  have heq (t : ℝ) (ht : t ∈ Icc l u) : Γ t=γ t := by
    have hl : Γ l=γ l := by simp [Γ]
    let a (t : ℝ) := (Γ t).1-(γ t).1
    let b (t : ℝ) := (Γ t).2-(γ t).2
    have ca : ContinuousOn a (Icc l u) := hCont.fst.continuousOn.sub hγ.fst
    have cb : ContinuousOn b (Icc l u) := hCont.snd.continuousOn.sub hγ.snd
    have d0 (s : ℝ) (hs : s ∈ Ioo l u) : HasDerivAt (fun t => Γ t-γ t) 0 s := by
      have hd := (hDer s).sub (hD s hs)
      have hws : w s=X (γ s) := by simp [w,hfix s (Ioo_subset_Icc_self hs)]
      rw [hws,sub_self] at hd
      exact hd
    have fa (s : ℝ) (hs : s ∈ Ioo l u) : HasDerivAt a 0 s := (d0 s hs).fst
    have fb (s : ℝ) (hs : s ∈ Ioo l u) : HasDerivAt b 0 s := (d0 s hs).snd
    have hConst {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l u))
        (hd : ∀ x ∈ Ioo l u, HasDerivAt f 0 x) : f t=f l := by
      have fd : ∀ x ∈ interior (Icc l u), DifferentiableWithinAt ℝ f (interior (Icc l u)) x := by
        intro x hx
        rw [interior_Icc] at hx
        exact (hd x hx).differentiableAt.differentiableWithinAt
      have h0 : ∀ x ∈ interior (Icc l u), deriv f x=0 := by
        intro x hx
        rw [interior_Icc] at hx
        exact (hd x hx).deriv
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc l u) hf fd (fun x hx => (h0 x hx).ge)
      have ha := antitoneOn_of_deriv_nonpos (convex_Icc l u) hf fd (fun x hx => (h0 x hx).le)
      exact le_antisymm (ha ⟨le_rfl,hlu⟩ ht ht.1) (hm ⟨le_rfl,hlu⟩ ht ht.1)
    have h₁ := hConst ca fa
    have h₂ := hConst cb fb
    apply Prod.ext
    · dsimp [a] at h₁
      rw [hl,sub_self] at h₁
      exact sub_eq_zero.mp h₁
    · dsimp [b] at h₂
      rw [hl,sub_self] at h₂
      exact sub_eq_zero.mp h₂
  refine ⟨Γ,hCont,heq,?_⟩
  intro t ht
  have hEq : w t=X (Γ t) := by dsimp [w]; rw [hfix t ht,heq t ht]
  rw [←hEq]
  exact hDer t

end Perko.StandardAnalyticFlow
